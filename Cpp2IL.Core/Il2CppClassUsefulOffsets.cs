using System;
using System.Collections.Generic;
using System.Linq;

namespace Cpp2IL.Core;

public static class Il2CppClassUsefulOffsets
{
    public const int X86_INTERFACE_OFFSETS_OFFSET = 0x50;
    public const int X86_64_INTERFACE_OFFSETS_OFFSET = 0xB0;

    /// <summary>
    /// 32 位侧的 vtable 偏移**未知**（历史上这里是 0x999 的 TODO 占位）。
    ///
    /// 用哨兵值而不是 0x999 的原因：0x999 会让 <see cref="IsPointerIntoVtable"/> 对一切更小的偏移
    /// 返回 false，于是 32 位构建上"vtable 这一桶恒为 0" —— 看上去像"这个构建没有这种形状"，
    /// 实际是"表没写"。审计（11-增量审核 D-21）指出过这一点。
    /// 现在调用方可以先用 <see cref="IsVtableOffsetKnown"/> 判断，把"未支持"显式说出来。
    /// </summary>
    public const int UnsupportedVtableOffset = int.MaxValue;

    public static bool IsVtableOffsetKnown(float metadataVersion, bool is32Bit) => !is32Bit;

    public static int GetVtableOffset(float metadataVersion, bool is32Bit) =>
        !is32Bit
            ? metadataVersion >= 24.2f ? 0x138 : 0x128
            : UnsupportedVtableOffset;

    public static readonly List<UsefulOffset> UsefulOffsets =
    [
        new("cctor_finished", 0x74, typeof(uint), true),
        new("flags1", 0xBB, typeof(byte), true),
        //new UsefulOffset("interface_offsets_count", 0x12A, typeof(ushort), true), //TODO
        // new UsefulOffset("rgctx_data", 0xC0, typeof(IntPtr), true), //TODO
        new("interfaceOffsets", X86_INTERFACE_OFFSETS_OFFSET, typeof(IntPtr), true),
        new("static_fields", 0x5C, typeof(IntPtr), true),
        //new UsefulOffset("vtable", 0x138, typeof(IntPtr), true), //TODO

        //64-bit offsets:
        new("elementType", 0x40, typeof(IntPtr), false),
        new("interfaceOffsets", X86_64_INTERFACE_OFFSETS_OFFSET, typeof(IntPtr), false),
        new("static_fields", 0xB8, typeof(IntPtr), false),
        new("rgctx_data", 0xC0, typeof(IntPtr), false),
        new("cctor_finished", 0xE0, typeof(uint), false),
        new("interface_offsets_count", 0x12A, typeof(ushort), false),
        new("flags1", 0x132, typeof(byte), false),
        new("flags2", 0x133, typeof(byte), false),
        new("vtable", 0x138, typeof(IntPtr), false)
    ];

    public static bool IsStaticFieldsPtr(uint offset, bool is32Bit)
    {
        return GetOffsetName(offset, is32Bit) == "static_fields";
    }

    public static bool IsInterfaceOffsetsPtr(uint offset, bool is32Bit)
    {
        return GetOffsetName(offset, is32Bit) == "interfaceOffsets";
    }

    public static bool IsInterfaceOffsetsCount(uint offset, bool is32Bit)
    {
        return GetOffsetName(offset, is32Bit) == "interface_offsets_count";
    }

    public static bool IsRGCTXDataPtr(uint offset, bool is32Bit)
    {
        return GetOffsetName(offset, is32Bit) == "rgctx_data";
    }

    public static bool IsElementTypePtr(uint offset, bool is32Bit)
    {
        return GetOffsetName(offset, is32Bit) == "elementType";
    }

    public static bool IsPointerIntoVtable(uint offset, float metadataVersion, bool is32Bit)
    {
        var vtableOffset = GetVtableOffset(metadataVersion, is32Bit);

        // 哨兵表示"32 位偏移未知"，此时任何结论都是编造的，一律返回 false。
        if (vtableOffset == UnsupportedVtableOffset)
            return false;

        return offset >= vtableOffset;
    }

    public static string? GetOffsetName(uint offset, bool is32Bit) =>
        UsefulOffsets.FirstOrDefault(o => o.is32Bit == is32Bit && o.offset == offset)?.name;

    public class UsefulOffset(string name, uint offset, Type type, bool is32Bit)
    {
        public string name = name;
        public uint offset = offset;
        public Type type = type;
        public bool is32Bit = is32Bit;
    }
}
