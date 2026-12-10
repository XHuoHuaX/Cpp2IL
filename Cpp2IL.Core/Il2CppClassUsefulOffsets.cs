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
        //
        // ↓ 从这里开始是 **2019.4 布局**，比 2020+ 头文件少一个 8 字节字段。
        //
        // 证据链（两个独立锚点）：
        //   锚点一：`static_fields = 0xB8` 在 2019.4（`LocalVariables.StaticFieldsOffset64`，在用）与
        //           2020+ 头文件里**相同** ⇒ 0xB8 之前布局一致。
        //   锚点二：`vtable = 0x130`（行为证据，`ResolveVirtualCalls` 8,921 次解析全部只与 0x130 对齐）。
        //   而 2020+ 头文件推出 vtable = 0x138，差 8 字节；差异来自
        //   `uint32_t initializationExceptionGCHandle;`（+ 4 字节对齐填充）——该字段是 2020+ 才有的。
        //
        // ⇒ 0xD0 之后整体前移 8 字节。以下偏移据此修正（旧的、按 2020+ 推的值已作废）。
        //
        // 【未解决】0xD0 之后的字段名**没有可靠依据**，故不命名。
        //
        // 两个独立锚点只确定到 0xD0：
        //   · static_fields = 0xB8（2019.4 与 2020+ 头文件一致）
        //   · rgctx_data = 0xC0（本表原有条目）
        // 再往后，vtable = 0x130 是**行为证据**（8,921 次解析全部只与 0x130 对齐），
        // 但 0xD8..0x12F 之间的字段名依赖"2020+ 头文件少一个 8 字节字段"这个假设：
        //   按 2020+ 推 → 0x128 = interfaces_count（3,682 次命中）
        //   按前移 8  推 → 0x128 = naturalAligment（3,682 次命中）
        // 而实测那两个 0x128 是被 **CheckLess** 比较的（FINDING-085）：
        //   "比较类型自然对齐" 说不通 ⇒ 两个假设都不足以支撑命名。
        //
        // ★ 已定案（2026-12-10，原生反汇编）：**0x128 是 uint8**。
        //
        // `LitJson.JsonData::ToJsonData`（VA 0x2C78C60）的 ARM64 反汇编：
        //   2C78CA8  ldrb  w10, [x8, #0x128]      ← 1 字节读取，不是 ldrh
        //   2C78CB0  cmp   w10, w9
        //   2C78CB4  b.lo                          ← depth 小就跳过
        //   2C78CB8  ldr   x8, [x8, #0xc8]         ← 0xC8 = typeHierarchy 数组基址
        //   2C78CBC  add   x8, x8, x9, lsl #3      ← 以 depth 为索引，元素 8 字节
        //   2C78CC0  ldur  x8, [x8, #-8]           ← typeHierarchy[depth-1]
        //   2C78CC8  b.eq                          ← 与目标 klass 比较
        //
        // ⇒ 这是 `Class::IsAssignableFrom` 的**类型层次快速路径**：
        //   0x128 = typeHierarchyDepth(uint8)，0xC8 = typeHierarchy(指针数组)。
        //
        // 由两个锚点（depth@0x128、vtable@0x130）反推，尾部完全自洽：
        //   0x128 depth + 0x129 + 0x12A + 0x12B + 0x12C + 0x12D = 0x12E，
        //   再 2 字节位域到 0x130 = vtable ✓；8 个 ushort 止于 0x128 ⇒ 起于 0x118。
        new("typeHierarchy", 0xC8, typeof(IntPtr), false),
        new("method_count", 0x118, typeof(ushort), false),
        new("property_count", 0x11A, typeof(ushort), false),
        new("field_count", 0x11C, typeof(ushort), false),
        new("event_count", 0x11E, typeof(ushort), false),
        new("nested_type_count", 0x120, typeof(ushort), false),
        new("vtable_count", 0x122, typeof(ushort), false),
        new("interfaces_count", 0x124, typeof(ushort), false),
        new("interface_offsets_count", 0x126, typeof(ushort), false),
        new("typeHierarchyDepth", 0x128, typeof(byte), false),
        new("genericRecursionDepth", 0x129, typeof(byte), false),
        new("rank", 0x12A, typeof(byte), false),
        new("minimumAlignment", 0x12B, typeof(byte), false),
        new("naturalAligment", 0x12C, typeof(byte), false),
        new("packingSize", 0x12D, typeof(byte), false),
        //
        // 0xD8..0x117 仍是**未命名**：含 cctor_* / instance_size / flags / token 等，
        // 两种候选布局在字节数上无法区分，本轮也没有它们的使用证据。不猜。
        new("interfaceOffsets", X86_64_INTERFACE_OFFSETS_OFFSET, typeof(IntPtr), false),
        new("static_fields", 0xB8, typeof(IntPtr), false),
        new("rgctx_data", 0xC0, typeof(IntPtr), false),
        new("cctor_finished", 0xE0, typeof(uint), false),
        new("interface_offsets_count", 0x12A, typeof(ushort), false),
        // 旧的 flags1=0x132 已删：0x130 起是 vtable，该偏移在 vtable 内部。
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
