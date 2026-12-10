using System;
using System.Threading;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Extensions;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Il2CppApiFunctions;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL;

namespace Cpp2IL.Core.Analysis;

public static class MetadataResolver
{
    public static void ResolveAll(MethodAnalysisContext method)
    {
        ResolveStringLiteralAccessors(method);
        ResolveCalls(method);
        ResolveGetter(method);
        ResolveMetadataUsages(method);
    }

    private static void ResolveStringLiteralAccessors(MethodAnalysisContext method)
    {
        var libContext = method.AppContext.LibCpp2IlContext;

        var definitions = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction.Destination is LocalVariable destination)
                definitions[destination] = instruction;

        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (instruction.OpCode != OpCode.Call || instruction.Operands[1] is not LocalVariable result)
                continue;

            for (var i = 2; i < instruction.Operands.Count; i++)
            {
                if (LiteralSlotAddress(instruction.Operands[i], definitions) is not { } address
                    || libContext.GetLiteralByAddress(address) is not { } literal)
                    continue;

                instruction.OpCode = OpCode.Move;
                instruction.SetOperands(result, new StringLiteral(literal));
                break;
            }
        }
    }

    private static ulong? LiteralSlotAddress(IOperand operand, Dictionary<LocalVariable, Instruction> definitions) =>
        operand switch
        {
            Immediate immediate => immediate.UnsignedValue,
            LocalVariable local when definitions.TryGetValue(local, out var definition)
                && definition is { OpCode: OpCode.Move, Operands: [_, Immediate immediate] } => immediate.UnsignedValue,
            _ => null,
        };

    /// <summary>
    /// Resolves <c>Move local, [absoluteAddress]</c> loads of IL2CPP metadata-usage globals into a
    /// strongly-typed operand: a string literal, a <see cref="TypeAnalysisContext"/> (an Il2CppType*/
    /// Il2CppClass* usage) or, for a MethodInfo* usage, a <see cref="RuntimeMethodInfoAnalysisContext"/>
    /// naming the method it refers to (also used to type the local - see <see cref="LocalVariables"/>),
    /// or likewise a <see cref="RuntimeFieldInfoAnalysisContext"/> for a FieldInfo* usage.
    /// </summary>
    private static void ResolveMetadataUsages(MethodAnalysisContext method)
    {
        var libContext = method.AppContext.LibCpp2IlContext;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move)
                continue;

            if (instruction.Operands[0] is not LocalVariable)
                continue;

            var address = instruction.Operands[1] switch
            {
                MemoryOperand { Base: null, Index: null, Scale: 0 } memory => (ulong)memory.Addend,
                Immediate immediate => immediate.UnsignedValue,
                _ => 0ul,
            };

            if (address == 0)
                continue;

            // String literal.
            var stringLiteral = libContext.GetLiteralByAddress(address);
            if (stringLiteral != null)
            {
                instruction.SetOperand(1, new StringLiteral(stringLiteral));
                continue;
            }

            // Type metadata usage (Il2CppType* / Il2CppClass*).
            if (method.DeclaringType is { } declaringType)
            {
                var typeGlobal = libContext.GetTypeGlobalByAddress(address);
                if (typeGlobal != null)
                {
                    instruction.SetOperand(1, declaringType.AppContext.ResolveIl2CppType(typeGlobal));
                    continue;
                }
            }

            // Method metadata usage (MethodInfo*). On metadata v27+ GetMethodGlobalByAddress can return
            // any global, so confirm it is actually a method before resolving - the resolver's switch
            // throws on other usage kinds.
            var methodUsage = libContext.GetMethodGlobalByAddress(address);
            if (methodUsage?.Type is MetadataUsageType.MethodDef or MetadataUsageType.MethodRef
                && method.AppContext.ResolveContextForMethod(methodUsage) is { DeclaringType: { } methodDeclaringType } methodContext)
            {
                instruction.SetOperand(1, new RuntimeMethodInfoAnalysisContext(methodContext, methodDeclaringType.DeclaringAssembly));
                continue;
            }

            // Field metadata usage (FieldInfo*), e.g. the RuntimeFieldHandle passed to InitializeArray.
            if (libContext.GetRawFieldGlobalByAddress(address) is { Type: MetadataUsageType.FieldInfo } fieldUsage
                && method.AppContext.ResolveContextForField(fieldUsage.AsField()) is { DeclaringType.DeclaringAssembly: { } fieldAssembly } fieldContext)
                instruction.SetOperand(1, new RuntimeFieldInfoAnalysisContext(fieldContext, fieldAssembly));
        }
    }

    /// <summary>
    /// Replaces every <c>[base + addend]</c> memory operand whose base is a typed local with a
    /// <see cref="FieldReference"/> to the field at that offset. Returns whether any operand was
    /// resolved this pass, so the type/field fixpoint can detect convergence: as more bases become
    /// typed (a field load types its result, which is the base of the next load), more offsets
    /// resolve, so this is re-run until it stops finding new fields.
    /// </summary>
    /// <summary>
    /// Rewrites `Add destination, base, constant` into a field reference when the constant is exactly
    /// where a field starts on the base's type.
    ///
    /// This shape is how a **value-type** field's address is taken. The native code computes
    /// `base + offset` so it can pass a byref `this` to an instance method of that value type
    /// (`Rect get_x(this ref Rect)`) - see the `add x19, x1, #0x134` before a `Rect.get_x` call.
    /// Cpp2IL models the addition literally, nothing types the destination, and the consumer call then
    /// retypes it as the value type itself. The result is source that C# cannot express:
    /// `Rect r = (Rect)(t + 308); ((Rect*)r)->x`.
    ///
    /// Naming the field removes the need for the address entirely: `t.endValue.x = v` compiles to
    /// `ldflda` + `call set_x`, so both the read and the write land on the field itself.
    ///
    /// Only where the offset resolves to a field *and* that field's type is the value type the address
    /// is consumed as. Anything else - an offset inside a field, an unresolved offset - is left alone
    /// rather than guessed at.
    /// </summary>
    public static bool ResolveValueTypeFieldAddress(MethodAnalysisContext method)
    {
        var changed = false;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Add || instruction.Operands.Count != 3)
                continue;

            if (instruction.Operands[0] is not LocalVariable destination)
                continue;

            var left = instruction.Operands[1];
            var right = instruction.Operands[2];

            LocalVariable baseLocal;
            long addend;

            if (left is LocalVariable { Type: not null } leftLocal && right is Immediate rightOffset)
                (baseLocal, addend) = (leftLocal, rightOffset.Value);
            else if (right is LocalVariable { Type: not null } rightLocal && left is Immediate leftOffset)
                (baseLocal, addend) = (rightLocal, leftOffset.Value);
            else
                continue;

            if (addend <= 0 || addend > int.MaxValue)
                continue;

            var declaring = baseLocal.Type is GenericInstanceTypeAnalysisContext instance ? instance.GenericType : baseLocal.Type!;
            var arguments = baseLocal.Type is GenericInstanceTypeAnalysisContext generic ? generic.GenericArguments : null;

            if (GenericInstanceFieldLayout.FindFieldAtOffset(declaring, addend, arguments, forceExtended: true) is not { } foundField)
                continue;

            // The layout walk returns the field as declared on the generic *definition*. Emitting that
            // names `TweenerCore<T1,T2,TPOptions>::endValue`, an owner that is open, which is not legal
            // for an instance that is closed - ILSpy then has to cast the receiver and writes
            // ((TweenerCore<, , >)(object)t).endValue. Wrapping it in the instantiation makes the
            // reference name the closed type, which is what the IL always meant.
            var field = baseLocal.Type is GenericInstanceTypeAnalysisContext instanceType
                ? new ConcreteGenericFieldAnalysisContext(foundField, instanceType)
                : foundField;

            // The address is only redeemed when it is consumed as the field's own value type. If the
            // destination was typed as something else, this is not that shape and rewriting it would be
            // a guess. A field declared with a type parameter carries that parameter as its type, so it
            // cannot be compared against the substituted one - the field reference itself names it.
            if (field.FieldType is not GenericParameterTypeAnalysisContext
                && destination.Type != null
                && !destination.Type.FullName.Equals(field.FieldType.FullName, StringComparison.Ordinal))
                continue;

            instruction.OpCode = OpCode.Move;
            // addressOf: the native code took this field's address to pass a byref this, so the
            // reference has to stay an address - reading the value would make a setter write into a copy.
            instruction.SetOperands(new List<IOperand> { destination, new FieldReference(field, baseLocal, (int)addend, addressOf: true) });

            if (destination.Type == null)
                destination.Type = field.FieldType;

            changed = true;
        }

        return changed;
    }

    /// <summary>
    /// Whether this field's type is the same type the read is consumed as. A generic-parameter field
    /// carries the parameter rather than the substituted type, so it cannot be compared here.
    /// </summary>
    private static bool FieldTypeMatches(FieldAnalysisContext field, TypeAnalysisContext consumedAs)
    {
        var declared = field.FieldType;

        if (declared is GenericParameterTypeAnalysisContext)
            return true;

        if (declared.FullName.Equals(consumedAs.FullName, StringComparison.Ordinal))
            return true;

        // An enum and its underlying type are interchangeable at the IL level.
        if (declared.IsEnumType)
            return true;

        return false;
    }
    public static bool ResolveFieldOffsets(MethodAnalysisContext method)
    {
        var changed = false;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                var operand = instruction.Operands[i];

                if (operand is not MemoryOperand memory)
                    continue;

                // Has to be [base (local) + addend (field offset)]
                if (memory.Index != null || memory.Scale != 0)
                    continue;

                if (memory.Base is not LocalVariable local || local?.Type == null)
                    continue;

                // check if static field access
                var staticOwner = (local.Type as StaticFieldStorageTypeAnalysisContext)?.OwnerType;
                var owner = staticOwner ?? local.Type;
                if (staticOwner != null)
                    LocalVariables.SfDiagPub("rf_static_base_seen");
                var genericOwner = owner as GenericInstanceTypeAnalysisContext;

                FieldAnalysisContext? field;
                if (genericOwner != null && staticOwner == null)
                {
                    // metadata has all-0 offsets for generic definitions, so recompute layout
                    // TODO support user-defined value types
                    if (genericOwner.GenericArguments.Any(a => a.IsValueType))
                        continue;

                    field = GenericInstanceFieldLayout.FindFieldAtOffset(genericOwner.GenericType, memory.Addend);
                }
                else if (staticOwner == null && owner.GenericParameters.Count > 0)
                {
                    field = GenericInstanceFieldLayout.FindFieldAtOffset(owner, memory.Addend);
                }
                else
                {
                    // an inherited field exists on the base type but sits at the same offset in the
                    // derived layout, so the whole chain is searched
                    field = null;
                    for (var candidateOwner = genericOwner?.GenericType ?? owner; candidateOwner != null && field == null; candidateOwner = candidateOwner.BaseType)
                        field = candidateOwner.Fields.FirstOrDefault(f => f.IsStatic == (staticOwner != null)
                            && (f.Attributes & FieldAttributes.Literal) == 0 // consts have no storage but their metadata offset is 0, which would match
                            && f.BackingData?.FieldOffset == memory.Addend);
                }

                if (field == null) // TODO: Support nested fields (Field1.Field2.Field3)
                {
                    // Distinguishes the two candidate root causes for "static field reads never
                    // resolve": either the base was not recognised as a storage block at all, or it
                    // was but no static field carries that offset (e.g. all static FieldOffsets are 0
                    // in this metadata version, so `== 0x8` can never hold).
                    LocalVariables.SfDiagPub(staticOwner == null ? "rf_no_field_instance_path" : "rf_no_field_static_path");
                    continue;
                }

                // make sure we have a full GIT for field access. open type is bad.
                if (genericOwner != null)
                    field = new ConcreteGenericFieldAnalysisContext(field, genericOwner);

                instruction.SetOperand(i, new FieldReference(field, local, (int)memory.Addend));
                LocalVariables.SfDiagPub(staticOwner != null ? "rf_static_match" : "rf_instance_match");
                changed = true;
            }
        }

        return changed;
    }

    private static void ResolveCalls(MethodAnalysisContext method)
    {
        foreach (var block in method.ControlFlowGraph!.Blocks)
        {
            if (block.BlockType != BlockType.Call && block.BlockType != BlockType.TailCall)
                continue;

            var callInstruction = block.Instructions[^1];
            if (callInstruction.Operands[0] is not Immediate dest)
                continue;

            var target = dest.UnsignedValue;

            var keyFunctionAddresses = method.AppContext.GetOrCreateKeyFunctionAddresses();

            if (keyFunctionAddresses.IsKeyFunctionAddress(target))
            {
                HandleKeyFunction(method.AppContext, callInstruction, target, keyFunctionAddresses);

                if (target == keyFunctionAddresses.il2cpp_codegen_initialize_runtime_metadata_inline
                    && callInstruction is { OpCode: OpCode.Call, Operands: [_, var initResult, var handle, ..] })
                {
                    callInstruction.OpCode = OpCode.Move;
                    callInstruction.SetOperands(initResult, handle);
                }

                continue;
            }

            //Non-key function call. Try to find a single match
            if (!method.AppContext.MethodsByAddress.TryGetValue(target, out var targetMethods))
            {
                // Not a managed method at all. It may be one of the runtime helpers built around an exception
                // type, which either throw it themselves or build it and hand it back for the caller to raise.
                if (ThrowHelperRecovery.GetThrownException(method.AppContext, target) is { } thrown)
                {
                    if (callInstruction.Destination is LocalVariable produced && method.ControlFlowGraph!.Instructions.Any(i => i.Sources.Any(s => ReferenceEquals(s, produced))))
                    {
                        callInstruction.OpCode = OpCode.Newobj;
                        callInstruction.SetOperands(produced, thrown);
                    }
                    else
                    {
                        callInstruction.OpCode = OpCode.Throw;
                        callInstruction.SetOperands(thrown);
                    }

                    continue;
                }

                // Otherwise it may be one of the raisers, which throw the exception they are given
                var raisedIndex = callInstruction.OpCode == OpCode.CallVoid ? 1 : 2;
                var conventions = method.AppContext.InstructionSet.CallingConventionResolver;

                // 栈 ABI 上两个来源都不可用：Operands[raisedIndex] 是 x86 上不存在的寄存器（实测 emit 成
                // ldarg.0 -> throw this），直接塞 StackOffset(0) 又会被解析成 ldnull -> throw null。
                // 两者都是"编得过但行为假"，所以这里**不转换**，留在 placeholder（诚实的洞）。
                // 前提是栈槽先成为真正的局部变量（STAGES 2.4b*），届时再打开。
                IOperand? raisedOperand = null;
                if (conventions?.ArgumentsOnStack(method.AppContext) != true && callInstruction.Operands.Count > raisedIndex)
                    raisedOperand = callInstruction.Operands[raisedIndex];

                // 诊断用（CPP2IL_TRACE_RAISER=1）：这里为什么没把调用改成 Throw。
                // 只打印未知目标（TryGetValue 已失败）的那些，量可控。
                if (ThrowHelperRecovery.TraceRaiser)
                    Console.WriteLine($"[mres]\t{target:X}\tcount={callInstruction.Operands.Count}\tidx={raisedIndex}\top={callInstruction.OpCode}\tstack={conventions?.ArgumentsOnStack(method.AppContext)}\tcaller={method.DeclaringType?.FullName}::{method.Name}");

                if (raisedOperand != null && ThrowHelperRecovery.IsExceptionRaiser(method.AppContext, target))
                {
                    callInstruction.OpCode = OpCode.Throw;
                    callInstruction.SetOperands(raisedOperand);
                }

                continue;
            }

            // Duplicated/Shared method bodies are resolved later in ResolveCallsViaMethodInfo/ResolveAmbiguousCalls.
            if (targetMethods is not [{ } singleTargetMethod])
                continue;

            callInstruction.SetOperand(0, singleTargetMethod);
            singleTargetMethod.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(callInstruction, singleTargetMethod);
            NoteGenericCoverage(method, target, singleTargetMethod);
        }

        method.ControlFlowGraph.MergeCallBlocks();
    }

    /// <summary>
    /// Resolves calls whose address maps to more than one method by matching the receiver's known
    /// type against the candidates' declaring types. Runs inside the type/field fixpoint and so
    /// re-fires as receivers become typed - a resolved call types its return value, which can type
    /// the receiver of a further call. Returns whether any call was resolved this pass.
    ///
    /// Conservative by design: it commits only when exactly one non-static candidate's declaring
    /// type matches the receiver's type. Anything still untyped or ambiguous is left for a later
    /// pass, or left unresolved - it never guesses.
    /// </summary>
    public static bool ResolveAmbiguousCalls(MethodAnalysisContext method)
    {
        var changed = false;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (!instruction.IsCall)
                continue;

            // A resolved call's target is a method/key-function name; only unresolved ones are still numeric.
            if (instruction.Operands[0] is not Immediate target)
                continue;

            if (!method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var candidates) || candidates.Count < 2)
                continue;

            // 链接器会把实现完全相同的方法折叠到同一地址，于是同一个地址下的候选可能参数个数天差地别
            // （实测：一个地址既有 0 参 getter，也有带 1 个 bool 的方法）。而这条指令携带的操作数个数是固定的：
            // 目标 + （Call 才有返回值槽）+ （实例方法才有接收者）+ 每个参数一个。
            // 所以"参数个数对不上"的候选**不可能是被调用者** —— 这是演绎排除，不是猜测。
            var operandCount = instruction.Operands.Count;
            var operandBase = instruction.OpCode == OpCode.Call ? 2 : 1;
            var arityMatched = candidates.Where(c => operandBase + (c.IsStatic ? 0 : 1) + c.Parameters.Count == operandCount).ToList();

            // 一个都匹配不上说明前提有错（操作数已被别的 pass 改过等），此时保持原样，不缩小搜索空间。
            if (arityMatched.Count > 0 && arityMatched.Count < candidates.Count)
            {
                candidates = arityMatched;
                Interlocked.Increment(ref _ambArityFiltered);
            }


            // e.g. string.Equals and string.op_Equality, identical params, instance type, and bodies are shared
            // we can't differentiate which is being called but it doesn't matter
            if (AreInterchangeable(candidates))
            {
                var preferred = PreferredOf(candidates);
                instruction.SetOperand(0, preferred);
                preferred.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(instruction, preferred);
                changed = true;
                continue;
            }

            // Shared generic bodies: IL2CPP emits ONE native body for an open generic method and shares
            // it across every concrete instantiation (List<T>::.ctor, Component::GetComponent<T>, ...).
            // When ALL candidates are instantiations of the same base method, the call can't be
            // disambiguated to a concrete instance, and picking one would silently bind the wrong
            // generic arguments. The faithful choice is the open generic representative: keep the
            // method generic and let the (often still-passed) hidden MethodInfo carry the runtime type.
            if (ShareBodyViaOpenGeneric(candidates, out var openGeneric))
            {
                instruction.SetOperand(0, openGeneric);
                openGeneric.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(instruction, openGeneric);
                NoteGenericCoverage(method, target.UnsignedValue, openGeneric);
                changed = true;
                continue;
            }

            if (GetReceiver(instruction) is not { Type: { } receiverType } receiver)
            {
                Interlocked.Increment(ref _ambNoReceiver);
                var receiverIndex = instruction.OpCode == OpCode.Call ? 2 : 1;
                var receiverOperand = receiverIndex < instruction.Operands.Count ? instruction.Operands[receiverIndex] : null;
                var receiverDesc = receiverOperand switch
                {
                    null => "<missing>",
                    LocalVariable lv => $"Local({lv.Register.Name}, type={(lv.Type?.FullName ?? "null")})",
                    _ => $"{receiverOperand.GetType().Name}({receiverOperand})"
                };
                NoteAmbiguousSample($"no-receiver\t0x{target.UnsignedValue:X}\tcandidates={candidates.Count}\toperandCount={instruction.Operands.Count}\treceiver={receiverDesc}");
                continue;
            }

            // Prefer picking base ctor if we are a ctor
            var callerIsCtor = method.Name == ".ctor" && receiver.IsThis;

            var matchRoot = receiverType;

            // Handle methods with shared bodies
            var match = default(MethodAnalysisContext);

            // 诊断用：记录是"歧义 break"还是"链走完没匹配"
            var brokeOnAmbiguity = false;
            var deepestType = receiverType;

            for (var type = receiverType; type != null && match == null; type = type.BaseType)
            {
                deepestType = type;
                var matches = candidates.Where(c => !c.IsStatic && IsSameType(c.DeclaringType, type)).ToList();

                if (matches.Count > 1 && callerIsCtor)
                    matches = matches.Where(c => c.Name == ".ctor").ToList();

                if (matches.Count > 1)
                {
                    brokeOnAmbiguity = true;
                    Interlocked.Increment(ref _ambAmbiguous);
                    NoteAmbiguousSample($"ambiguous\t0x{target.UnsignedValue:X}\treceiver={receiverType.FullName}\tat={type.FullName}\tmatches={matches.Count}\tcandidates={candidates.Count}");
                    break;
                }

                match = matches.SingleOrDefault();
            }

            if (match == null)
            {
                if (!brokeOnAmbiguity)
                    Interlocked.Increment(ref _ambNoMatch);
                    NoteAmbiguousSample($"no-match-in-chain\t0x{target.UnsignedValue:X}\treceiver={receiverType.FullName}\tdeepest={deepestType?.FullName}\tcandidates={candidates.Count}");

                continue;
            }

            Interlocked.Increment(ref _ambResolved);

            instruction.SetOperand(0, match);
            match.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(instruction, match);
            changed = true;
        }

        return changed;
    }

    // 诊断：多候选地址解析失败在哪一步。clsy 的 44,017 个 placeholder 里 18,484 是 "Method not found"，
    // 其中 8,714 的地址在 MethodsByAddress 里有几百万个候选（IL2CPP 代码折叠），必须知道它卡在哪。
    /// <summary>诊断：被 <see cref="ResolveVirtualCalls"/> 成功解析的槽位 addend 直方图（CPP2IL_VT_DIAG=1）。</summary>
    public static readonly System.Collections.Concurrent.ConcurrentDictionary<long, int> VtDiagAddend = new();
    private static long _ambResolved;
    private static long _ambNoReceiver;
    private static long _ambAmbiguous;
    private static long _ambNoMatch;
    private static long _ambArityFiltered;
    private static long _ambStaticFirstArg;
    private static readonly List<string> _ambSamples = [];

    private static void NoteAmbiguousSample(string sample)
    {
        lock (_ambSamples)
        {
            if (_ambSamples.Count < 400)
                _ambSamples.Add(sample);
        }
    }

    public static (long Resolved, long NoReceiver, long Ambiguous, long NoMatch, long ArityFiltered, List<string> Samples) AmbiguousResolutionStats()
    {
        lock (_ambSamples)
            return (_ambResolved, _ambNoReceiver, _ambAmbiguous, _ambNoMatch, _ambArityFiltered, [.. _ambSamples]);
    }

    private static bool AreInterchangeable(List<MethodAnalysisContext> candidates)
    {
        var first = candidates[0];

        return candidates.All(c => c.IsStatic == first.IsStatic
            && ReferenceEquals(c.DeclaringType, first.DeclaringType)
            && ReferenceEquals(c.ReturnType, first.ReturnType)
            && c.Parameters.Count == first.Parameters.Count
            && SameParameterTypes(c, first));
    }

    private static bool SameParameterTypes(MethodAnalysisContext a, MethodAnalysisContext b)
    {
        for (var i = 0; i < a.Parameters.Count; i++)
        {
            if (!ReferenceEquals(a.Parameters[i].ParameterType, b.Parameters[i].ParameterType))
                return false;
        }

        return true;
    }

    // Prefer operators if possible
    private static MethodAnalysisContext PreferredOf(List<MethodAnalysisContext> candidates) =>
        candidates.FirstOrDefault(c => c.Name.StartsWith("op_")) ?? candidates[0];

    /// <summary>
    /// True when every candidate in <paramref name="candidates"/> is an instantiation of the same
    /// base method (a shared generic body), and <paramref name="representative"/> is the open generic
    /// member to call instead. The representative prefers the non-instantiated base method so the
    /// emitted C# stays generic rather than hard-coding one concrete instantiation's type arguments.
    /// </summary>
    private static bool ShareBodyViaOpenGeneric(List<MethodAnalysisContext> candidates, [NotNullWhen(true)] out MethodAnalysisContext? representative)
    {
        var first = candidates[0];
        var anchor = first is ConcreteGenericMethodAnalysisContext concrete ? concrete.BaseMethodContext : first;

        // Every candidate must be the same base method; otherwise the bodies may differ and this is
        // a real ambiguity, not a shared generic body.
        if (!candidates.All(c => (c is ConcreteGenericMethodAnalysisContext c2 ? c2.BaseMethodContext : c) is var baseC && ReferenceEquals(baseC, anchor)))
        {
            representative = null;
            return false;
        }

        // Prefer the open generic (a plain MethodAnalysisContext that IS the base method) so the emitted
        // call stays generic; fall back to the base method itself when only instantiations are present.
        representative = candidates.FirstOrDefault(c => ReferenceEquals(c, anchor)) ?? anchor;
        return true;
    }

    // The receiver ('this') of a call is the first integer-slot argument: operand 1 for CallVoid
    // (after the target), operand 2 for Call (after the target and the return value).
    // A value type receiver is passed byref, so it arrives as an AddressOf over the local.
    private static LocalVariable? GetReceiver(Instruction call)
    {
        var index = call.OpCode == OpCode.CallVoid ? 1 : 2;

        return index < call.Operands.Count
            ? call.Operands[index] switch
            {
                LocalVariable local => local,
                AddressOf { Target: LocalVariable addressed } => addressed,
                _ => null
            }
            : null;
    }

    // Concrete generic method contexts build their declaring type fresh rather than via the
    // GetOrCreate cache, so generic instances also need comparing structurally.
    // TODO Fix this, concrete generic methods should use GetOrCreate
    private static bool IsSameType(TypeAnalysisContext? a, TypeAnalysisContext? b)
    {
        if (ReferenceEquals(a, b))
            return true;

        if (a is not GenericInstanceTypeAnalysisContext leftInstance
            || b is not GenericInstanceTypeAnalysisContext rightInstance
            || !ReferenceEquals(leftInstance.GenericType, rightInstance.GenericType)
            || leftInstance.GenericArguments.Count != rightInstance.GenericArguments.Count)
            return false;

        for (var i = 0; i < leftInstance.GenericArguments.Count; i++)
        {
            if (!IsSameType(leftInstance.GenericArguments[i], rightInstance.GenericArguments[i]))
                return false;
        }

        return true;
    }

    /// <summary>
    /// Resolves any Call (theoretically should always be a CallVoid) target directly after a Newobj to a constructor call.
    /// </summary>
    public static bool ResolveConstructorCalls(MethodAnalysisContext method)
    {
        var definitions = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction.Destination is LocalVariable definition)
                definitions[definition] = instruction;

        var changed = false;

        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (!instruction.IsCall || instruction.Operands[0] is not Immediate callTarget)
                continue;

            if (!method.AppContext.MethodsByAddress.TryGetValue(callTarget.UnsignedValue, out var candidates))
                continue;

            if (GetReceiver(instruction) is not { } receiver || AllocatedType(receiver, definitions) is not { } allocatedType)
                continue;

            var constructor = candidates.FirstOrDefault(c => !c.IsStatic && c.Name == ".ctor" && ReferenceEquals(c.DeclaringType, allocatedType))
                              ?? FindConstructorForSharedBody(allocatedType, candidates);
            if (constructor == null)
                continue;

            instruction.SetOperand(0, constructor);
            constructor.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(instruction, constructor);
            changed = true;
        }

        return changed;
    }

    private static MethodAnalysisContext? FindConstructorForSharedBody(TypeAnalysisContext allocatedType, List<MethodAnalysisContext> candidates)
    {
        var candidateParamCounts = new HashSet<int>(candidates
            .Where(c => c is { IsStatic: false, Name: ".ctor" })
            .Select(c => c.Parameters.Count));

        if (candidateParamCounts.Count == 0)
            return null;

        var definition = allocatedType is GenericInstanceTypeAnalysisContext genericInstance ? genericInstance.GenericType : allocatedType;
        var matches = definition.Methods
            .Where(m => m is { IsStatic: false, Name: ".ctor" } && candidateParamCounts.Contains(m.Parameters.Count))
            .ToList();

        if (matches is not [{ } match])
            return null;

        return allocatedType is GenericInstanceTypeAnalysisContext instance
            ? new ConcreteGenericMethodAnalysisContext(match, instance.GenericArguments, [])
            : match;
    }

    // Follow SSA copies from a local back to the Newobj that produced the value
    private static TypeAnalysisContext? AllocatedType(LocalVariable local, Dictionary<LocalVariable, Instruction> definitions)
    {
        var visited = new HashSet<LocalVariable>();

        while (visited.Add(local) && definitions.TryGetValue(local, out var definition))
        {
            switch (definition.OpCode)
            {
                case OpCode.Newobj:
                    return (definition.Operands[0] as LocalVariable)?.Type;
                case OpCode.Move when definition.Operands[1] is LocalVariable source:
                    local = source;
                    continue;
            }

            break;
        }

        return null;
    }

    /// <summary>
    /// Resolves calls whose address maps to more than one method by reading the runtime
    /// <c>MethodInfo*</c> the caller passes in, if there is one.
    /// </summary>
    public static bool ResolveCallsViaMethodInfo(MethodAnalysisContext method)
    {
        var changed = false;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (!instruction.IsCall)
                continue;

            if (instruction.Operands[0] is not Immediate target)
                //Already resolved
                continue;

            if (GetMethodInfoArgument(instruction) is not { RepresentedMethod: { } representedMethod })
                //No MethodInfo to work with
                continue;

            if (!method.AppContext.MethodsByAddress.TryGetValue(target.UnsignedValue, out var candidates))
            {
                // Some shared generic bodies aren't in the address map at all (todo investigate?).
                // Il2cpp still passes the concrete MethodInfo as the hidden final parameter, so we can use a methodof there if we have one.
                // However, make sure it isn't our OWN hidden MethodInfo arg, because that would turn all unknown calls into recursion
                if (ReferenceEquals(representedMethod, method))
                    continue;

                var firstArg = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
                var hiddenParamIndex = firstArg
                    + (representedMethod.AppContext.InstructionSet.CallingConventionResolver?.ReturnsViaHiddenBuffer(representedMethod) == true ? 1 : 0)
                    + (representedMethod.IsStatic ? 0 : 1) + representedMethod.Parameters.Count;

                if (hiddenParamIndex >= instruction.Operands.Count
                    || AsMethodInfo(instruction.Operands[hiddenParamIndex]) == null)
                {
                    // Fallback: a call to a key function (e.g. il2cpp_codegen_initialize_method) passes its
                    // hidden MethodInfo argument in x1 (the second register), but that argument often isn't
                    // typed as a RuntimeMethodInfo yet when we get here. If the argument is a typed local
                    // whose type is a RuntimeMethodInfo, use the method it represents.
                    var lastOperand = instruction.Operands[^1];
                    var rep2 = lastOperand switch
                    {
                        RuntimeMethodInfoAnalysisContext mi => mi.RepresentedMethod,
                        LocalVariable { Type: RuntimeMethodInfoAnalysisContext mi2 } => mi2.RepresentedMethod,
                        _ => null
                    };

                    if (rep2 is null
                        || ReferenceEquals(rep2, method))
                        continue;

                    instruction.SetOperand(0, rep2);
                    rep2.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(instruction, rep2);
                    changed = true;
                    continue;
                }

                instruction.SetOperand(0, representedMethod);
                representedMethod.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(instruction, representedMethod);
                NoteGenericCoverage(method, target.UnsignedValue, representedMethod);
                changed = true;
                continue;
            }

            if (candidates.Count < 2)
                continue;

            //Try to actually match on the method name so we don't just replace a call with something else.
            var representedBase = BaseMethodOf(representedMethod);
            if (!candidates.Any(candidate => ReferenceEquals(BaseMethodOf(candidate), representedBase)))
                continue;

            instruction.SetOperand(0, representedMethod);
            representedMethod.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(instruction, representedMethod);
            changed = true;
        }

        return changed;
    }

    // Offset of Il2CppClass::vtable, VirtualInvokeData entries of {methodPtr, MethodInfo*}.
    // TODO this is almost certainly not correct on every version
    private const long VTableOffset64 = 0x138;
    private const long VTableOffset32 = 0xC0;

    // Verified per-target override for the vtable offset (64-bit, metadata 24.x).
    // Evidence from this target (Unity 2019.4.21 / Android ARM64 / metadata 24.5):
    //   * every virtual-slot load observed in the corpus has an addend that is a multiple of 16,
    //     while 0x138 (= 312) is 8 mod 16 - that constant can never address a 16-byte entry;
    //   * the smallest observed addend is exactly 0x130 (= slot 0) and slot 1 is unobserved while
    //     slots 0 and 2..479 are, which is the shape of a real vtable with a reserved entry;
    //   * 0x130 sits immediately after the Il2CppClass initialized bitfield byte at 0x12F, which
    //     was verified independently when the class-init guards were fixed (be0769ff).
    // A wrong value here can only make a slot fail the `slot < VtableCount` check (i.e. stay
    // unresolved, exactly as before), never silently bind a different method.
    private const long VTableOffset24X64 = 0x130;

    // Resolves virtual dispatch through <c>[klass + vtableOffset + slot * sizeof(VirtualInvokeData)]</c>
    // as long as the klass local's represented type is known.
    public static bool ResolveVirtualCalls(MethodAnalysisContext method)
    {
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var vtableOffset = pointerSize != 8
            ? VTableOffset32
            : method.AppContext.MetadataVersion is >= 24f and < 27f
                ? VTableOffset24X64
                : VTableOffset64;
        var invokeDataSize = 2L * pointerSize;
        var changed = false;

        var loads = new Dictionary<LocalVariable, MemoryOperand>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode == OpCode.Move
                && instruction.Operands[0] is LocalVariable destination
                && instruction.Operands[1] is MemoryOperand { Index: null, Scale: 0 } load)
                loads[destination] = load;
        }

        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (instruction.OpCode != OpCode.IndirectCall)
                continue;

            if (SlotLoad(instruction.Operands[0]) is not { } target
                || target.Base is not LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: { } receiverType } } klassLocal)
                continue;

            var offset = target.Addend - vtableOffset;
            if (offset < 0 || offset % invokeDataSize != 0)
                continue;

            var slot = (int)(offset / invokeDataSize);
            if (ResolveVTableSlot(method.AppContext, receiverType, slot) is not { } resolved)
                continue;

            var assembly = resolved.DeclaringType?.DeclaringAssembly ?? method.DeclaringType?.DeclaringAssembly;

            // 诊断：记录被成功解析的槽位偏移。这一条能**定案** vtable 起点是 0x130 还是 0x138 ——
            // 因为解析只在「addend − vtableOffset 恰为 16 的整数倍」时发生，两个假设互斥：
            //   真实起点 0x130 ⇒ 命中的 addend 必为 0x130 + 16k
            //   真实起点 0x138 ⇒ 命中的 addend 必为 0x138 + 16k
            if (System.Environment.GetEnvironmentVariable("CPP2IL_VT_DIAG") == "1")
                VtDiagAddend.AddOrUpdate(target.Addend, 1, (_, v) => v + 1);

            instruction.OpCode = OpCode.Call; // same operand layout as IndirectCall, and we've resolved it now
            instruction.SetOperand(0, resolved);
            resolved.AppContext.InstructionSet.CallingConventionResolver?.RemapRawArguments(instruction, resolved);

            // the MethodInfo field is also the same method, name it, for cleanliness and so it can
            // serve as a hidden final parameter if needed
            for (var i = 1; i < instruction.Operands.Count && assembly != null; i++)
            {
                if (SlotLoad(instruction.Operands[i]) is { } methodInfoLoad
                    && ReferenceEquals(methodInfoLoad.Base, klassLocal)
                    && methodInfoLoad.Addend == target.Addend + pointerSize)
                    instruction.SetOperand(i, new RuntimeMethodInfoAnalysisContext(resolved, assembly));
            }

            changed = true;
        }

        return changed;

        MemoryOperand? SlotLoad(IOperand operand) => operand switch
        {
            MemoryOperand { Index: null, Scale: 0 } inlined => inlined,
            LocalVariable local when loads.TryGetValue(local, out var load) => load,
            _ => null
        };
    }

    private static MethodAnalysisContext? ResolveVTableSlot(ApplicationAnalysisContext appContext, TypeAnalysisContext type, int slot)
    {
        var definition = (type as GenericInstanceTypeAnalysisContext)?.GenericType.Definition ?? type.Definition;

        if (definition == null || slot >= definition.VtableCount)
            return null;

        if (appContext.ResolveContextForMethod(definition.VTable[slot]) is { } implementation)
            return implementation;

        // an abstract method has no implementation, try to resolve it
        for (var declarer = type; declarer != null; declarer = declarer.BaseType)
        {
            if (declarer.Methods.FirstOrDefault(m => m.Definition?.slot == slot) is { } declaration)
                return declaration;
        }

        return null;
    }

    private static bool ContainsTypeParameter(TypeAnalysisContext? type) => type switch
    {
        null => false,
        GenericParameterTypeAnalysisContext => true,
        GenericInstanceTypeAnalysisContext instance => instance.GenericArguments.Any(ContainsTypeParameter)
                                                    || ContainsTypeParameter(instance.GenericType),
        _ => ContainsTypeParameter(type.DeclaringType),
    };

    private static readonly bool GenericCoverageProbeEnabled =
        !string.IsNullOrEmpty(Environment.GetEnvironmentVariable("CPP2IL_GENERIC_COVERAGE"));

    /// <summary>
    /// Measures whether the by-address generic-implementation list can answer for calls bound to an open
    /// generic definition. Coverage has to be known before any binding rule is worth writing: with no entry
    /// there is nothing to bind, and the call stays unnamable however the rule is phrased.
    /// </summary>
    private static void NoteGenericCoverage(MethodAnalysisContext caller, ulong target, MethodAnalysisContext bound)
    {
        if (!GenericCoverageProbeEnabled)
            return;

        // "Unnamable" means the type mentions a type parameter, not that it is a definition: a shared body is
        // bound as an *instance* whose arguments are the definition's own parameters (ScriptPlayable`1<T>),
        // which cannot be written at a call site whose caller is not generic over them.
        if (!ContainsTypeParameter(bound.DeclaringType) && bound.GenericParameters.Count == 0)
            return;

        var has = caller.AppContext.Binary.ConcreteGenericImplementationsByAddress.TryGetValue(target, out var impls);
        var known = has ? impls!.Count : 0;

        var inByRef = 0;
        if (has)
            for (var i = 0; i < impls!.Count; i++)
                if (caller.AppContext.ConcreteGenericMethodsByRef.ContainsKey(impls[i]))
                    inByRef++;

        Console.WriteLine($"[generic-cov]\t{target:X}\t{known}\t{inByRef}\t{bound.FullName}");
    }

    private static MethodAnalysisContext BaseMethodOf(MethodAnalysisContext method) =>
        method is ConcreteGenericMethodAnalysisContext { BaseMethodContext: { } baseMethod } ? baseMethod : method;

    private static RuntimeMethodInfoAnalysisContext? GetMethodInfoArgument(Instruction call)
    {
        var firstArg = call.OpCode == OpCode.CallVoid ? 1 : 2;

        for (var i = call.Operands.Count - 1; i >= firstArg; i--)
        {
            if (AsMethodInfo(call.Operands[i]) is { } methodInfo)
                return methodInfo;
        }

        return null;
    }

    private static RuntimeMethodInfoAnalysisContext? AsMethodInfo(IOperand operand) =>
        operand switch
        {
            RuntimeMethodInfoAnalysisContext methodInfo => methodInfo,
            LocalVariable { Type: RuntimeMethodInfoAnalysisContext methodInfoLocal } => methodInfoLocal,
            _ => null
        };

    private static void HandleKeyFunction(ApplicationAnalysisContext appContext, Instruction instruction, ulong target, BaseKeyFunctionAddresses kFA)
    {
        var method = "";
        if (target == kFA.il2cpp_codegen_initialize_method || target == kFA.il2cpp_codegen_initialize_runtime_metadata)
        {
            if (appContext.MetadataVersion < 27)
            {
                method = nameof(kFA.il2cpp_codegen_initialize_method);
            }
            else
            {
                method = nameof(kFA.il2cpp_codegen_initialize_runtime_metadata);
            }
        }
        else
        {
            var pairs = kFA.Pairs.ToList();
            var key = pairs.FirstOrDefault(pair => pair.Value == target).Key;
            if (key == null)
                return;
            method = key;
        }

        if (method != "")
        {
            instruction.SetOperand(0, new StringLiteral(method));
        }
    }

    // Because of il2cpp fields (like cctor_finished_or_no_cctor) [local @ reg+offset] sometimes can't be resolved, but this works for now
    private static void ResolveGetter(MethodAnalysisContext method)
    {
        if (!method.Name.StartsWith("get_"))
            return;

        // Default get: Return [this @ reg+offset]
        var instructions = method.ControlFlowGraph!.Instructions;
        if (instructions.Count == 1)
        {
            var instr = instructions[0];

            if (instr.OpCode != OpCode.Return
                || instr.Operands.Count < 1
                || instr.Operands[0] is not MemoryOperand memory
                || memory.Index != null || memory.Scale != 0
                || memory.Base is not LocalVariable local)
                return;

            var fieldName = $"<{method.Name[4..]}>k__BackingField";

            var field = method.DeclaringType!.Fields.Find(f => f.Name == fieldName);
            if (field == null)
                return;

            instr.SetOperand(0, new FieldReference(field, local, (int)memory.Addend));
        }
    }
}
