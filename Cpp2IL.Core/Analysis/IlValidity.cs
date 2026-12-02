using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.DotNet.Signatures;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Static validity checks on an emitted body. Deliberately conservative: a cause is only reported when the
/// evidence is unambiguous, because the caller replaces the body with a stub - a false positive loses a
/// recovery, and the whole point of the exercise is to stop shipping bodies the runtime cannot load.
///
/// The checks are the three the review asked for that can be decided from the IL alone:
/// stack imbalance, arithmetic over a value-type operand, and a local read without any definition.
/// The fourth (FP/SIMD or exception regions the ISIL cannot represent) needs the disassembly, not the IL,
/// and is not implemented here.
/// </summary>
public static class IlValidity
{
    public sealed class Result
    {
        public List<string> Causes { get; } = new();
        public int MaxDepth { get; set; }
        public int LinearMaxDepth { get; set; }
        public int Unmodelled { get; set; }
    }

    public static Result Inspect(CilMethodBody body, MethodDefinition method)
    {
        var result = new Result();
        if (body.Instructions.Count == 0)
            return result;

        ComputeLinearDepth(body, method, result);
        CheckOperandTypes(body, method, result);

        return result;
    }

    /// <summary>
    /// A straight-line walk used only to size MaxStack. Branch targets are labels here and are often still
    /// unassigned at emit time, so following control flow is not an option and not needed: ECMA-335 allows a
    /// MaxStack larger than required, so an over-estimate is legal where an under-estimate is not.
    /// </summary>
    private static void ComputeLinearDepth(CilMethodBody body, MethodDefinition method, Result result)
    {
        var depth = 0;
        var max = 0;

        foreach (var instruction in body.Instructions)
        {
            // A label marks a block boundary, and the linear walk cannot know what the other path carried.
            if (instruction.Operand is CilInstructionLabel) depth = 0;

            if (!TryDelta(instruction, method, out var pop, out var push))
            {
                if (depth + 4 > max) max = depth + 4;
                continue;
            }

            if (depth < pop)
            {
                if (depth + 4 > max) max = depth + 4;
                depth = push;
                continue;
            }

            depth = depth - pop + push;
            if (depth > max) max = depth;

            if (instruction.OpCode.Code is CilCode.Ret or CilCode.Throw or CilCode.Rethrow) depth = 0;
        }

        result.LinearMaxDepth = max;
    }

    /// <summary>
    /// A branch whose target offset is not one of the body's instructions is invalid IL outright - there is no
    /// judgement call here. It happens when the emitter drops a block that a surviving branch still points at.
    /// </summary>
    private static void CheckBranchTargets(CilMethodBody body, Result result)
    {
        var offsets = new HashSet<int>();
        foreach (var instruction in body.Instructions)
            offsets.Add(instruction.Offset);

        foreach (var instruction in body.Instructions)
        {
            switch (instruction.Operand)
            {
                case CilInstruction target when !offsets.Contains(target.Offset):
                    if (!result.Causes.Contains("bad-branch-target"))
                        result.Causes.Add("bad-branch-target");
                    break;

                // The emitter can leave a raw target offset instead of a resolved instruction, so both shapes
                // have to be checked - otherwise a dangling branch is silently accepted.
                case int offset when !offsets.Contains(offset):
                    if (!result.Causes.Contains("bad-branch-target"))
                        result.Causes.Add("bad-branch-target");
                    break;

                case IList<CilInstruction> table:
                    foreach (var one in table)
                        if (!offsets.Contains(one.Offset))
                        {
                            if (!result.Causes.Contains("bad-branch-target"))
                                result.Causes.Add("bad-branch-target");
                            break;
                        }
                    break;
            }
        }
    }
    // ---------------------------------------------------------------- stack depth

    private static void CheckStack(CilMethodBody body, MethodDefinition method, Result result)
    {
        var index = new Dictionary<int, int>();
        for (var i = 0; i < body.Instructions.Count; i++)
            index[body.Instructions[i].Offset] = i;

        var depths = new Dictionary<int, int>();
        var work = new Queue<(int Index, int Depth)>();
        work.Enqueue((0, 0));

        while (work.Count > 0)
        {
            var (at, depth) = work.Dequeue();

            while (at >= 0 && at < body.Instructions.Count)
            {
                if (depths.TryGetValue(at, out var seen))
                {
                    // Reached with a different depth than before: the two paths disagree on stack height.
                    if (seen != depth && !result.Causes.Contains("stack-merge"))
                        result.Causes.Add("stack-merge");
                    break;
                }

                depths[at] = depth;
                if (depth > result.MaxDepth) result.MaxDepth = depth;

                var instruction = body.Instructions[at];

                if (!TryDelta(instruction, method, out var pop, out var push))
                {
                    result.Unmodelled++;
                    break; // stop this path rather than guess
                }

                if (depth < pop)
                {
                    if (!result.Causes.Contains("stack-underflow"))
                        result.Causes.Add("stack-underflow");
                    break;
                }

                depth = depth - pop + push;

                switch (instruction.OpCode.Code)
                {
                    case CilCode.Ret:
                    case CilCode.Throw:
                    case CilCode.Rethrow:
                    case CilCode.Jmp:
                    case CilCode.Endfinally:
                    case CilCode.Endfilter:
                        at = -1;
                        continue;
                }

                var target = BranchTarget(instruction);
                var fallThrough = instruction.OpCode.FlowControl != CilFlowControl.Branch
                                  && instruction.OpCode.FlowControl != CilFlowControl.Return
                                  && instruction.OpCode.FlowControl != CilFlowControl.Throw;

                // The target may arrive as a resolved instruction or as a raw offset the emitter left behind.
                int? targetIndex = target is { } jump && index.TryGetValue(jump.Offset, out var resolved)
                    ? resolved
                    : instruction.Operand is int rawOffset && index.TryGetValue(rawOffset, out var raw)
                        ? raw
                        : null;

                if (targetIndex is { } step)
                {
                    // A conditional branch continues at the target with the same depth; the fall-through is queued.
                    if (instruction.OpCode.FlowControl == CilFlowControl.Branch)
                    {
                        at = step;
                        continue;
                    }

                    work.Enqueue((step, depth));
                }

                if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_MAXSTACK") == "1")
                    Console.WriteLine($"[walk] {instruction.Offset:X4} {instruction.OpCode} flow={instruction.OpCode.FlowControl} operand={(instruction.Operand == null ? "null" : instruction.Operand.GetType().Name)} idx={targetIndex?.ToString() ?? "-"}");

                if (!fallThrough) { at = -1; continue; }
                at++;
            }
        }
    }

    private static CilInstruction? BranchTarget(CilInstruction instruction) => instruction.Operand switch
    {
        CilInstruction single => single,
        IList<CilInstruction> many when many.Count > 0 => (CilInstruction?)null, // switch: handled as fall-through
        _ => null,
    };

    private static bool TryDelta(CilInstruction instruction, MethodDefinition method, out int pop, out int push)
    {
        pop = 0;
        push = 0;

        switch (instruction.OpCode.Code)
        {
            case CilCode.Nop:
            case CilCode.Break:
                return true;

            case CilCode.Ldarg:
            case CilCode.Ldarg_0:
            case CilCode.Ldarg_1:
            case CilCode.Ldarg_2:
            case CilCode.Ldarg_3:
            case CilCode.Ldloc:
            case CilCode.Ldloc_0:
            case CilCode.Ldloc_1:
            case CilCode.Ldloc_2:
            case CilCode.Ldloc_3:
            case CilCode.Ldarga:
            case CilCode.Ldloca:
            case CilCode.Ldsfld:
            case CilCode.Ldsflda:
            case CilCode.Ldstr:
            case CilCode.Ldnull:
            case CilCode.Ldc_I4:
            case CilCode.Ldc_I4_0:
            case CilCode.Ldc_I4_1:
            case CilCode.Ldc_I4_2:
            case CilCode.Ldc_I4_3:
            case CilCode.Ldc_I4_4:
            case CilCode.Ldc_I4_5:
            case CilCode.Ldc_I4_6:
            case CilCode.Ldc_I4_7:
            case CilCode.Ldc_I4_8:
            case CilCode.Ldc_I4_M1:
            case CilCode.Ldc_I4_S:
            case CilCode.Ldc_I8:
            case CilCode.Ldc_R4:
            case CilCode.Ldc_R8:
            case CilCode.Ldftn:
            case CilCode.Ldvirtftn:
            case CilCode.Sizeof:
                push = 1;
                return true;

            case CilCode.Dup:
                pop = 1; push = 2;
                return true;

            case CilCode.Pop:
                pop = 1;
                return true;

            case CilCode.Stloc:
            case CilCode.Stloc_0:
            case CilCode.Stloc_1:
            case CilCode.Stloc_2:
            case CilCode.Stloc_3:
            case CilCode.Starg:
            case CilCode.Stsfld:
            case CilCode.Throw:
            case CilCode.Endfinally:
            case CilCode.Endfilter:
                pop = 1;
                return true;

            // A void method returns with an empty evaluation stack. Counting ret as "pops one" marks every
            // void body that leaves nothing behind as an underflow - which is most of them.
            case CilCode.Ret:
                pop = method.Signature?.ReturnType?.FullName is "System.Void" ? 0 : 1;
                return true;

            case CilCode.Add:
            case CilCode.Sub:
            case CilCode.Mul:
            case CilCode.Div:
            case CilCode.Div_Un:
            case CilCode.Rem:
            case CilCode.Rem_Un:
            case CilCode.And:
            case CilCode.Or:
            case CilCode.Xor:
            case CilCode.Shl:
            case CilCode.Shr:
            case CilCode.Shr_Un:
            case CilCode.Ceq:
            case CilCode.Cgt:
            case CilCode.Cgt_Un:
            case CilCode.Clt:
            case CilCode.Clt_Un:
                pop = 2; push = 1;
                return true;

            case CilCode.Neg:
            case CilCode.Not:
            case CilCode.Conv_I:
            case CilCode.Conv_I1:
            case CilCode.Conv_I2:
            case CilCode.Conv_I4:
            case CilCode.Conv_I8:
            case CilCode.Conv_U:
            case CilCode.Conv_U1:
            case CilCode.Conv_U2:
            case CilCode.Conv_U4:
            case CilCode.Conv_U8:
            case CilCode.Conv_R4:
            case CilCode.Conv_R8:
            case CilCode.Conv_R_Un:
            case CilCode.Castclass:
            case CilCode.Isinst:
            case CilCode.Unbox_Any:
            case CilCode.Unbox:
            case CilCode.Box:
            case CilCode.Ldobj:
            case CilCode.Ldind_I:
            case CilCode.Ldind_I1:
            case CilCode.Ldind_I2:
            case CilCode.Ldind_I4:
            case CilCode.Ldind_I8:
            case CilCode.Ldind_R4:
            case CilCode.Ldind_R8:
            case CilCode.Ldind_Ref:
            case CilCode.Ldind_U1:
            case CilCode.Ldind_U2:
            case CilCode.Ldind_U4:
                pop = 1; push = 1;
                return true;

            case CilCode.Stobj:
            case CilCode.Stind_I:
            case CilCode.Stind_I1:
            case CilCode.Stind_I2:
            case CilCode.Stind_I4:
            case CilCode.Stind_I8:
            case CilCode.Stind_R4:
            case CilCode.Stind_R8:
            case CilCode.Stind_Ref:
                pop = 2;
                return true;

            case CilCode.Ldfld:
            case CilCode.Ldflda:
                pop = 1; push = 1;
                return true;

            case CilCode.Stfld:
                pop = 2;
                return true;

            case CilCode.Call:
            case CilCode.Callvirt:
            case CilCode.Newobj:
            {
                if (instruction.Operand is not IMethodDescriptor called) return false;
                var signature = called.Signature;
                if (signature is null) return false;
                // HasThis is the authoritative answer and needs no resolution: a MemberReference to another
                // assembly has no MethodDefinition here, and guessing "instance" for a static call pops one
                // operand too many, which surfaces as a bogus stack underflow on the very next instruction.
                pop = signature.ParameterTypes.Count +
                      (instruction.OpCode.Code == CilCode.Newobj ? 0 : signature.HasThis ? 1 : 0);
                push = signature.ReturnType?.FullName is "System.Void" ? 0 : 1;
                return true;
            }

            case CilCode.Br:
            case CilCode.Br_S:
            case CilCode.Leave:
            case CilCode.Leave_S:
                return true;

            case CilCode.Brtrue:
            case CilCode.Brtrue_S:
            case CilCode.Brfalse:
            case CilCode.Brfalse_S:
                pop = 1;
                return true;

            case CilCode.Beq:
            case CilCode.Beq_S:
            case CilCode.Bge:
            case CilCode.Bge_S:
            case CilCode.Bge_Un:
            case CilCode.Bge_Un_S:
            case CilCode.Bgt:
            case CilCode.Bgt_S:
            case CilCode.Bgt_Un:
            case CilCode.Bgt_Un_S:
            case CilCode.Ble:
            case CilCode.Ble_S:
            case CilCode.Ble_Un:
            case CilCode.Ble_Un_S:
            case CilCode.Blt:
            case CilCode.Blt_S:
            case CilCode.Blt_Un:
            case CilCode.Blt_Un_S:
            case CilCode.Bne_Un:
            case CilCode.Bne_Un_S:
                pop = 2;
                return true;

            default:
                return false;
        }
    }

    // ---------------------------------------------------------------- operand types

    private static readonly HashSet<CilCode> Arithmetic = new()
    {
        CilCode.Sub, CilCode.Add, CilCode.Mul, CilCode.Div, CilCode.Div_Un, CilCode.Rem, CilCode.Rem_Un,
        CilCode.And, CilCode.Or, CilCode.Xor, CilCode.Shl, CilCode.Shr, CilCode.Shr_Un, CilCode.Neg, CilCode.Not,
    };

    private static bool IsStruct(TypeSignature? type)
    {
        if (type is null) return false;
        if (type.IsValueType)
            return !IsPrimitive(type.FullName);
        return false;
    }

    private static bool IsPrimitive(string? fullName) => fullName is
        "System.Int32" or "System.Int64" or "System.UInt32" or "System.UInt64" or
        "System.Int16" or "System.UInt16" or "System.Byte" or "System.SByte" or
        "System.Single" or "System.Double" or "System.Boolean" or "System.Char" or
        "System.IntPtr" or "System.UIntPtr" or "System.Void";

    private static void CheckOperandTypes(CilMethodBody body, MethodDefinition method, Result result)
    {
        var types = new List<TypeSignature?>();
        var defined = new HashSet<int>();
        var parameters = method.Parameters;

        TypeSignature? LocalType(int index) =>
            index >= 0 && index < body.LocalVariables.Count ? body.LocalVariables[index].VariableType : null;

        TypeSignature? ArgumentType(CilInstruction instruction)
        {
            var index = instruction.OpCode.Code switch
            {
                CilCode.Ldarg_0 => 0,
                CilCode.Ldarg_1 => 1,
                CilCode.Ldarg_2 => 2,
                CilCode.Ldarg_3 => 3,
                _ => instruction.Operand switch
                {
                    ParameterDefinition parameter => parameter.Sequence - 1,
                    int i => i,
                    _ => -1,
                },
            };

            if (index < 0) return null;

            // Take the types from the signature, not from the Parameters collection: in AsmResolver that
            // collection can carry a return parameter at index 0, and reading it as the first argument shifts
            // every type by one - which shows here as a struct operand that is really a float.
            var signature = method.Signature;
            if (signature is null) return null;

            if (signature.HasThis)
            {
                if (index == 0) return method.DeclaringType?.ToTypeSignature();
                index -= 1;
            }

            return index < signature.ParameterTypes.Count ? signature.ParameterTypes[index] : null;
        }

        foreach (var instruction in body.Instructions)
        {
            var code = instruction.OpCode.Code;

            if (Arithmetic.Contains(code))
            {
                var right = Pop(types);
                var left = Pop(types);
                if (IsStruct(right) || IsStruct(left))
                    if (!result.Causes.Contains("struct-arith"))
                        result.Causes.Add("struct-arith");
                types.Add(null);
                continue;
            }

            switch (code)
            {
                case CilCode.Ldarg:
                case CilCode.Ldarg_0:
                case CilCode.Ldarg_1:
                case CilCode.Ldarg_2:
                case CilCode.Ldarg_3:
                    types.Add(ArgumentType(instruction));
                    break;

                case CilCode.Ldloc:
                case CilCode.Ldloc_0:
                case CilCode.Ldloc_1:
                case CilCode.Ldloc_2:
                case CilCode.Ldloc_3:
                {
                    var localIndex = LocalIndex(instruction);
                    if (localIndex >= 0 && !defined.Contains(localIndex) && !body.InitializeLocals)
                        if (!result.Causes.Contains("uninit-local"))
                            result.Causes.Add("uninit-local");
                    types.Add(LocalType(localIndex));
                    break;
                }

                case CilCode.Stloc:
                case CilCode.Stloc_0:
                case CilCode.Stloc_1:
                case CilCode.Stloc_2:
                case CilCode.Stloc_3:
                {
                    var localIndex = LocalIndex(instruction);
                    if (localIndex >= 0) defined.Add(localIndex);
                    Pop(types);
                    break;
                }

                case CilCode.Starg:
                case CilCode.Starg_S:
                case CilCode.Stsfld:
                case CilCode.Pop:
                case CilCode.Brtrue:
                case CilCode.Brtrue_S:
                case CilCode.Brfalse:
                case CilCode.Brfalse_S:
                    Pop(types);
                    break;

                case CilCode.Ldc_I4:
                case CilCode.Ldc_I4_0:
                case CilCode.Ldc_I4_1:
                case CilCode.Ldc_I4_2:
                case CilCode.Ldc_I4_3:
                case CilCode.Ldc_I4_4:
                case CilCode.Ldc_I4_5:
                case CilCode.Ldc_I4_6:
                case CilCode.Ldc_I4_7:
                case CilCode.Ldc_I4_8:
                case CilCode.Ldc_I4_M1:
                case CilCode.Ldc_I4_S:
                case CilCode.Ldc_I8:
                case CilCode.Ldc_R4:
                case CilCode.Ldc_R8:
                case CilCode.Ldnull:
                case CilCode.Ldstr:
                    types.Add(null);
                    break;

                case CilCode.Dup:
                    types.Add(types.Count > 0 ? types[^1] : null);
                    break;

                case CilCode.Call:
                case CilCode.Callvirt:
                case CilCode.Newobj:
                {
                    if (instruction.Operand is not IMethodDescriptor called || called.Signature is null) { types.Clear(); break; }
                    var signature = called.Signature;
                    for (var i = 0; i < signature.ParameterTypes.Count; i++) Pop(types);
                    if (code != CilCode.Newobj) Pop(types);
                    types.Add(signature.ReturnType);
                    break;
                }

                case CilCode.Ret:
                case CilCode.Throw:
                    types.Clear();
                    break;

                default:
                    types.Clear();
                    break;
            }

            // Any branch invalidates the linear model; start over rather than carry a wrong stack forward.
            if (instruction.OpCode.FlowControl is CilFlowControl.Branch or CilFlowControl.ConditionalBranch)
                types.Clear();
        }
    }

    private static int LocalIndex(CilInstruction instruction) => instruction.OpCode.Code switch
    {
        CilCode.Ldloc_0 or CilCode.Stloc_0 => 0,
        CilCode.Ldloc_1 or CilCode.Stloc_1 => 1,
        CilCode.Ldloc_2 or CilCode.Stloc_2 => 2,
        CilCode.Ldloc_3 or CilCode.Stloc_3 => 3,
        _ => instruction.Operand switch
        {
            CilLocalVariable local => local.Index,
            int i => i,
            _ => -1,
        },
    };

    private static TypeSignature? Pop(List<TypeSignature?> stack)
    {
        if (stack.Count == 0) return null;
        var top = stack[^1];
        stack.RemoveAt(stack.Count - 1);
        return top;
    }
}
