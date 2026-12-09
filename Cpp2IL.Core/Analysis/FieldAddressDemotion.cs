using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// 把「取引用类型字段的地址」降级成「读该字段的值」。
///
/// <para>
/// <see cref="FieldReference.AddressOf"/> 的本意只有一种：原生代码取一个**值类型字段**的地址，
/// 好把这个 byref <c>this</c> 传给该值类型的实例方法（见 <see cref="FieldReference"/> 上的注释）。
/// 对**引用类型**字段来说这条理由不成立：引用类型字段的值本身就是引用，取地址不会带来任何额外能力。
/// </para>
///
/// <para>
/// 而如果这个地址又被存进一个**非 byref** 的局部变量，下游就彻底无路可走：那是一个指针，
/// 而局部变量声明成了字段的类型。实测后果（Reso_CN / ARM64）是 ILSpy 把这段渲染成
/// <c>material = (Material)Unsafe.AsPointer(ref presetMaterial);</c> ——
/// 既引用了产物中并不存在的 <c>System.Runtime.CompilerServices.Unsafe</c>（256 条 CS0103 全是它），
/// 又把 <c>void*</c> 转成类类型（CS0030）。而这些位置的原码就是一次普通字段读取。
/// </para>
///
/// <para>
/// 判据刻意收得很紧，两条同时满足才降级：字段不是值类型，且目标局部不是 byref。
/// 值类型字段一律不动 —— 那正是 <see cref="FieldReference.AddressOf"/> 存在的理由，
/// 改成读值会让 setter 写进副本、字段永远不更新。
/// </para>
/// </summary>
public static class FieldAddressDemotion
{
    /// <summary>返回被降级的引用数，便于在诊断里观察规则是否真的命中。</summary>
    public static int Run(MethodAnalysisContext method)
    {
        var instructions = method.ControlFlowGraph?.Instructions;
        if (instructions == null)
            return 0;

        var demoted = 0;

        foreach (var instruction in instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is not LocalVariable destination)
                continue;

            if (instruction.Operands[1] is not FieldReference { AddressOf: true } fieldReference)
                continue;

            // 值类型字段：取地址是有意义的，保持原样。
            //
            // 曾经试着放宽到"目标类型与字段类型不同时也降级"（想解决
            // `flag5 = (byte)Unsafe.AsPointer(ref bReached) != 0;` 这类），实测**一次都没命中** ——
            // 那些位置的字段引用并不是直接作为 Move 的源出现，规则够不到。留着只会变成不触发的死代码，
            // 所以收回，只保留这条真正生效的判据。
            if (fieldReference.Field.FieldType.IsValueType)
                continue;

            // 目标本身是 byref：地址确实要传出去，保持原样。
            if (destination.Type is ByRefTypeAnalysisContext)
                continue;

            fieldReference.AddressOf = false;
            demoted++;
        }

        return demoted;
    }
}
