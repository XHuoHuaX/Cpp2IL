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

    /// <summary>
    /// 64 位下 vtable 的起始偏移。
    ///
    /// **metadata [24, 27) 用 0x130，不是 0x138。**
    /// 依据是行为证据，不是推导：`MetadataResolver.ResolveVirtualCalls` 只在
    /// 「addend − 起点 恰为 16 的整数倍」时解析槽位，实测它在本构建上成功解析了 **8,921 次**，
    /// 命中的 104 个 addend（0x2D0 / 0x220 / 0x190 / 0x180 …）**全部**满足
    /// `(addend − 0x130) % 16 == 0`，而 `(addend − 0x138) % 16` 全部等于 8。
    ///
    /// 此前这里返回 0x138，是把从**某份 `il2cpp-class-internals.h`**（版本与本构建不一致）
    /// 逐字段推导的结果当成了真值（FINDING-080 §3.2 / FINDING-086）。
    /// </summary>
    public static int GetVtableOffset(float metadataVersion, bool is32Bit) =>
        !is32Bit
            ? metadataVersion is >= 24f and < 27f
                ? 0x130
                : metadataVersion >= 24.2f ? 0x138 : 0x128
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

        //64-bit offsets.
        //
        // 依据 libil2cpp/il2cpp-class-internals.h 的字段顺序推导（Il2CppType 在 64 位为 16 字节）。
        // **自校验**：推导出的 interface_offsets_count=0x12A 与 flags1=0x132 与下表原有条目逐字节吻合，
        // 说明整条推导链没错；0x126/0x128 因此在 Reso_CN（metadata 24.5）上命中 759 / 3,682 次。
        //
        // 注意：补表只改善**分类**，不减少 issue —— 名字有了，那个原生指针依然无法在 C# 里表示。
        // （审计 I-14 期望"issues 应下降约 4,480"，实测不会；差距由此产生。）
        new("image", 0x00, typeof(IntPtr), false),
        new("gc_desc", 0x08, typeof(IntPtr), false),
        new("name", 0x10, typeof(IntPtr), false),
        new("namespaze", 0x18, typeof(IntPtr), false),
        new("byval_arg", 0x20, typeof(byte), false),
        new("this_arg", 0x30, typeof(byte), false),
        new("elementType", 0x40, typeof(IntPtr), false),
        new("castClass", 0x48, typeof(IntPtr), false),
        new("declaringType", 0x50, typeof(IntPtr), false),
        new("parent", 0x58, typeof(IntPtr), false),
        new("generic_class", 0x60, typeof(IntPtr), false),
        new("typeMetadataHandle", 0x68, typeof(IntPtr), false),
        new("interopData", 0x70, typeof(IntPtr), false),
        new("klass", 0x78, typeof(IntPtr), false),
        new("fields", 0x80, typeof(IntPtr), false),
        new("events", 0x88, typeof(IntPtr), false),
        new("properties", 0x90, typeof(IntPtr), false),
        new("methods", 0x98, typeof(IntPtr), false),
        new("nestedTypes", 0xA0, typeof(IntPtr), false),
        new("implementedInterfaces", 0xA8, typeof(IntPtr), false),
        new("typeHierarchy", 0xC8, typeof(IntPtr), false),
        new("unity_user_data", 0xD0, typeof(IntPtr), false),
        new("genericContainerHandle", 0xF0, typeof(IntPtr), false),
        new("instance_size", 0xF8, typeof(uint), false),
        new("actualSize", 0xFC, typeof(uint), false),
        new("element_size", 0x100, typeof(uint), false),
        new("native_size", 0x104, typeof(int), false),
        new("static_fields_size", 0x108, typeof(uint), false),
        new("thread_static_fields_size", 0x10C, typeof(uint), false),
        new("thread_static_fields_offset", 0x110, typeof(int), false),
        new("flags", 0x114, typeof(uint), false),
        new("token", 0x118, typeof(uint), false),
        new("method_count", 0x11C, typeof(ushort), false),
        new("property_count", 0x11E, typeof(ushort), false),
        new("field_count", 0x120, typeof(ushort), false),
        new("event_count", 0x122, typeof(ushort), false),
        new("nested_type_count", 0x124, typeof(ushort), false),
        new("vtable_count", 0x126, typeof(ushort), false),
        new("interfaces_count", 0x128, typeof(ushort), false),
        new("typeHierarchyDepth", 0x12C, typeof(byte), false),
        new("genericRecursionDepth", 0x12D, typeof(byte), false),
        new("rank", 0x12E, typeof(byte), false),
        new("minimumAlignment", 0x12F, typeof(byte), false),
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
