using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Gives types to locals the recovery left untyped, by collecting constraints from every place the value is
/// produced or consumed rather than from the arithmetic sibling alone.
/// </summary>
/// <remarks>
/// An untyped local is not an <c>object</c>: it has no type at all, and the decompiled C# has to print something,
/// so it prints <c>object</c>. That is why `object + int` appears - there is no such operator and no cast rescues
/// it. The first attempt at this only looked at the operand on the other side of the operator, which left every
/// `object + object` site untouched and vetoed most of the rest, and it was withdrawn for gaining 7 errors while
/// changing what a local means (docs/FINDING-070).
///
/// This version asks a wider set of questions: what is written into the local, what does it get written into, what
/// does the field or parameter it flows through say. A local is only retyped when the answers agree, and never when
/// something in the method genuinely consumes it as an object.
/// </remarks>
public static class LocalTypeInference
{
    /// <summary>
    /// Applies the inference in place and returns how many locals were retyped. The count is reported by the caller
    /// so the change is visible rather than silent.
    /// </summary>
    public static int Apply(MethodAnalysisContext context)
    {
        var instructions = context.ControlFlowGraph?.Instructions;
        if (instructions is null)
            return 0;

        var retyped = 0;

        // Two rounds are enough in practice: the first one types the values that have a typed neighbour, the second
        // picks up the ones that were only reachable through a now-typed local. More rounds cost time per method and
        // stop adding anything, so the bound is explicit instead of "until it settles".
        for (var round = 0; round < 2; round++)
        {
            var candidates = new Dictionary<LocalVariable, TypeAnalysisContext>();
            var conflicted = new HashSet<LocalVariable>();

            void Offer(IOperand? operand, TypeAnalysisContext? type)
            {
                if (operand is not LocalVariable local || type is null)
                    return;

                if (!IsUntyped(local) || IsObject(type))
                    return;

                if (!candidates.TryGetValue(local, out var existing))
                {
                    candidates[local] = type;
                    return;
                }

                if (!SameType(existing, type))
                    conflicted.Add(local);
            }

            // A value that is genuinely consumed as an object must keep its object type; retyping it would just move
            // the error somewhere less obvious.
            var usedAsObject = new HashSet<LocalVariable>();

            void Refuse(IOperand? operand)
            {
                if (operand is LocalVariable local)
                    usedAsObject.Add(local);
            }

            foreach (var instruction in instructions)
            {
                var operands = instruction.Operands;

                // A local that something addresses - as a field's receiver or as the base of a raw memory operand -
                // has to stay a reference. Retyping it to a number does not fix the arithmetic it appears in, it
                // turns `[local+0x10]` into `[int+0x10]` and pushes a stack-type error into the IL instead
                // (measured: ILVerify +238 and 14 bodies demoted when this was missing).
                foreach (var operand in operands)
                {
                    if (operand is FieldReference { Local: { } fieldReceiver })
                        usedAsObject.Add(fieldReceiver);

                    if (operand is MemoryOperand { Base: LocalVariable memoryBase })
                        usedAsObject.Add(memoryBase);

                    if (operand is AddressOf { Target: LocalVariable addressed })
                        usedAsObject.Add(addressed);
                }

                switch (instruction.OpCode)
                {
                    case OpCode.Move:
                        if (operands.Count >= 2)
                        {
                            Offer(operands[0], TypeOf(operands[1]));
                            Offer(operands[1], TypeOf(operands[0]));
                        }

                        break;

                    case OpCode.Add:
                    case OpCode.Subtract:
                    case OpCode.Multiply:
                    case OpCode.Divide:
                    case OpCode.Modulo:
                    case OpCode.ShiftLeft:
                    case OpCode.ShiftRight:
                    case OpCode.And:
                    case OpCode.Or:
                    case OpCode.Xor:
                    case OpCode.CheckEqual:
                    case OpCode.CheckGreater:
                    case OpCode.CheckLess:
                    case OpCode.CheckNotEqual:
                    case OpCode.CheckGreaterOrEqual:
                    case OpCode.CheckLessOrEqual:
                        if (operands.Count >= 3)
                        {
                            Offer(operands[1], TypeOf(operands[2]));
                            Offer(operands[2], TypeOf(operands[1]));
                        }

                        break;

                    case OpCode.Call:
                    case OpCode.CallVoid:
                        if (operands.Count > 0 && operands[0] is MethodAnalysisContext callTarget)
                            ConstrainCall(callTarget, instruction.OpCode, operands, Offer, Refuse);

                        break;

                    case OpCode.Return:
                        if (operands.Count == 1)
                        {
                            if (context.IsVoid || IsObject(context.ReturnType))
                                Refuse(operands[0]);
                            else
                                Offer(operands[0], context.ReturnType);
                        }

                        break;

                    case OpCode.Box:
                        // The boxed value is read at the type it is boxed as, so that type is a real constraint.
                        if (operands.Count >= 3 && operands[2] is LocalVariable boxed && operands[1] is TypeAnalysisContext boxedAs)
                            Offer(boxed, boxedAs);

                        break;
                }
            }

            foreach (var (local, type) in candidates)
            {
                if (conflicted.Contains(local) || usedAsObject.Contains(local))
                    continue;

                local.Type = type;
                retyped++;
            }

            if (retyped == 0)
                break;
        }

        return retyped;
    }

    private static void ConstrainCall(
        MethodAnalysisContext target,
        OpCode opCode,
        IReadOnlyList<IOperand> operands,
        System.Action<IOperand?, TypeAnalysisContext?> offer,
        System.Action<IOperand?> refuse)
    {
        // Operand layout, matching the emitter: Call carries a return slot after the target, so parameters start one
        // later; an instance call carries the receiver in front of the parameters.
        var thisParamIndex = opCode == OpCode.Call ? 2 : 1;
        var callParamIndex = opCode == OpCode.Call
            ? (target.IsStatic ? 2 : 3)
            : (target.IsStatic ? 1 : 2);

        if (!target.IsStatic && operands.Count > thisParamIndex && operands[thisParamIndex] is LocalVariable receiver && IsObject(target.DeclaringType))
            refuse(receiver);

        for (var i = 0; i < target.Parameters.Count; i++)
        {
            var index = callParamIndex + i;
            if (index >= operands.Count)
                break;

            var parameterType = target.Parameters[i].ParameterType;

            if (IsObject(parameterType))
                refuse(operands[index]);
            else
                offer(operands[index], parameterType);
        }
    }

    private static TypeAnalysisContext? TypeOf(IOperand? operand) => operand switch
    {
        LocalVariable local => local.Type,
        FieldReference field => field.Field.FieldType,
        AddressOf { Target: LocalVariable target } => target.Type,
        AddressOf { Target: FieldReference target } => target.Field.FieldType,
        _ => null
    };

    private static bool IsUntyped(LocalVariable local) =>
        local.Type is null || IsObject(local.Type);

    private static bool IsObject(TypeAnalysisContext? type) =>
        type is { Namespace: "System", Name: "Object" };

    private static bool SameType(TypeAnalysisContext left, TypeAnalysisContext right) =>
        left.FullName == right.FullName;
}
