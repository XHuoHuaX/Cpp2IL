using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Text.RegularExpressions;
using System.Threading;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL;

namespace Cpp2IL.Core.OutputFormats;

/// <summary>
/// dll_il_recovery, but "safe" plus diagnostic:
///
/// 1) SAFE: after IL generation, any method whose body still carries a placeholder
///    (a call to the injected Cpp2ILHelpers.NoteDecompilerIssue helper, i.e. an unresolved
///    operation that would otherwise silently produce a fake value such as
///    ldstr + Ldc_I4_0 + Conv_I) has its WHOLE body replaced by a stub.
///    => no silent fake values: every shipped body is either recovered or explicitly stubbed.
///
/// 2) DIAGNOSTIC: it also writes a per-method issue manifest (reason + assembly + method + detail)
///    and per-assembly counts, so the remaining IR gaps can be ranked and attacked by frequency
///    instead of by guesswork. This is the instrument that drives IR completion work.
/// </summary>
public class AsmResolverDllOutputFormatIlRecoverySafe : AsmResolverDllOutputFormatIlRecovery
{
    private const string NoteIssueMethodName = "NoteDecompilerIssue";

    private int _demotedByList;

    /// <summary>
    /// 外部降级清单（`CPP2IL_DEMOTE_LIST` 指向的文件）。null 表示没有清单，一切照旧。
    /// 懒加载一次，之后按 `类型简单名` 或 `完整类型名::方法名` 匹配。
    /// </summary>
    private static readonly Lazy<(HashSet<string> Types, HashSet<string> Methods)> DemoteList = new(() =>
    {
        var types = new HashSet<string>(StringComparer.Ordinal);
        var methods = new HashSet<string>(StringComparer.Ordinal);

        var path = Environment.GetEnvironmentVariable("CPP2IL_DEMOTE_LIST");
        if (string.IsNullOrWhiteSpace(path) || !File.Exists(path))
            return (types, methods);

        foreach (var raw in File.ReadAllLines(path))
        {
            var line = raw.Trim();
            if (line.Length == 0 || line.StartsWith('#'))
                continue;

            var separator = line.IndexOf("::", StringComparison.Ordinal);
            if (separator < 0)
            {
                // 类型级：既按完整名存，也按简单名存，因为反编译文件名用的是简单名。
                types.Add(line);
                var lastDot = line.LastIndexOf('.');
                if (lastDot >= 0 && lastDot + 1 < line.Length)
                    types.Add(line[(lastDot + 1)..]);
            }
            else
                methods.Add(line);
        }

        Logger.InfoNewline($"[IlRecoverySafe] demote list: {types.Count} type key(s), {methods.Count} method key(s) from {path}", "IlRecoverySafe");
        return (types, methods);
    });

    private static bool DemoteListMatches(MethodAnalysisContext method)
    {
        var (types, methods) = DemoteList.Value;
        if (types.Count == 0 && methods.Count == 0)
            return false;

        var declaringType = method.DeclaringType;
        var rawFullName = declaringType?.FullName;
        if (rawFullName == null)
            return false;

        // 泛型实例的名字带 `<T, U>`，清单里写的是定义名，所以两种形式都试。
        var typeFullName = StripGenericArguments(rawFullName);

        if (methods.Contains($"{rawFullName}::{method.Name}") || methods.Contains($"{typeFullName}::{method.Name}"))
            return true;

        // 精确匹配
        if (types.Contains(typeFullName))
            return true;

        // 按**段**匹配：清单里存的是简单名，而完整名可能是
        // `Battle.BattleUIConfig.CardViewOperationDelay` 这种（命名空间 + 嵌套类型）。
        // 只要任一段命中就降级 —— 降级清单本来就是"宁可多降"的工具，
        // 而精确匹配会漏掉嵌套类型，导致它们的方法照样产出编译错误。见 FINDING-110。
        foreach (var segment in typeFullName.Split(NestedSeparators, StringSplitOptions.RemoveEmptyEntries))
            if (types.Contains(segment))
                return true;

        return false;
    }

    private static readonly char[] NestedSeparators = ['/', '.', '+'];

    /// <summary>
    /// 去掉元数据里的泛型痕迹，得到清单里用的定义名：
    /// `<c>Ns.Pair`2&lt;TKey, TValue&gt;</c> → <c>Ns.Pair</c>。
    /// 两处都要处理 —— `&lt;...&gt;` 是实例形式，`` `2 `` 是定义形式的 arity 后缀。
    /// </summary>
    private static string StripGenericArguments(string name)
    {
        var builder = new System.Text.StringBuilder(name.Length);
        var depth = 0;
        for (var i = 0; i < name.Length; i++)
        {
            var c = name[i];
            if (c == '<') { depth++; continue; }
            if (c == '>') { depth--; continue; }
            if (depth > 0) continue;

            // 跳过 `` ` `` 与紧随的数字
            if (c == '`')
            {
                while (i + 1 < name.Length && char.IsDigit(name[i + 1]))
                    i++;
                continue;
            }

            builder.Append(c);
        }

        return builder.ToString();
    }

    public override string OutputFormatId => "dll_il_recovery_safe";
    public override string OutputFormatName => "DLL files with safe IL Recovery (methods with placeholders are stubbed)";

    /// <summary>
    /// Accessibility is a compile-time notion; the native code these bodies were translated from has
    /// none. A method legitimately reads a private field of its own base type, or of a sibling type it
    /// reaches through a pointer, and C# then refuses to compile the - correct - translation (CS0122).
    /// Widening the fields of the assemblies we emit restores the access the native code had without
    /// changing any behaviour: visibility is not semantics.
    ///
    /// The *types* have to be widened with them, or a now-public field whose type is an internal or
    /// nested-private class becomes an inconsistent-accessibility error (CS0052) - the same trade in a
    /// different spelling.
    ///
    /// Members that are not fields are left alone, deliberately. Widening a *method* can break the rule
    /// that an override keeps its base's accessibility (CS0507); fields and types have no such rule.
    /// </summary>
    /// <summary>
    /// Whether the emitted assemblies declare each other as friend assemblies.
    ///
    /// IL2CPP does not care about C# visibility: the native code reads every field of every type, across
    /// assembly boundaries. Rebuilding that in C# needs some relaxation, and there are two ways to get it:
    /// make the members public, or keep them internal and let the sibling assemblies in through
    /// <c>InternalsVisibleTo</c>.
    ///
    /// Public is the one that costs: a public field may not name a type that is not publicly reachable, and
    /// the type cannot be widened either (measured, far worse). That is exactly the CS0052 cluster. Internal
    /// plus a friend declaration has no such constraint - see docs/EXPERIMENT-IVT-001.
    /// </summary>
    private static readonly bool UseFriendAssemblies = Environment.GetEnvironmentVariable("CPP2IL_IVT") == "1";

    /// <summary>
    /// Declares every emitted assembly as a friend of every other one, so `internal` members stay reachable
    /// from the sibling assemblies the native code crossed freely.
    /// </summary>
    private static int DeclareFriendAssemblies(List<AssemblyDefinition> assemblies)
    {
        var names = assemblies
            .Select(a => a.Name?.ToString())
            .Where(n => !string.IsNullOrEmpty(n))
            .Distinct()
            .ToList();

        var declared = 0;

        foreach (var assembly in assemblies)
        {
            var own = assembly.Name?.ToString();

            if (own == null || assembly.ManifestModule is not { } module)
                continue;

            var factory = module.CorLibTypeFactory;
            var attributeType = factory.CorLibScope.CreateTypeReference("System.Runtime.CompilerServices", "InternalsVisibleToAttribute");
            var constructor = attributeType.CreateMemberReference(".ctor",
                MethodSignature.CreateInstance(factory.Void, [factory.String]));

            foreach (var friend in names)
            {
                if (friend == own)
                    continue;

                var argument = new CustomAttributeArgument(factory.String, friend);
                assembly.CustomAttributes.Add(new CustomAttribute((ICustomAttributeType)constructor,
                    new CustomAttributeSignature(argument)));
                declared++;
            }
        }

        return declared;
    }

    /// <summary>
    /// Whether a field's declared type can be named from a public field without tripping CS0052.
    ///
    /// A type is nameable when it and its entire declaring chain are public; a private nested type is
    /// not, so a field of that type must stay at its original visibility instead of being widened.
    /// </summary>
    private static bool IsPubliclyNameable(TypeSignature? type, ModuleDefinition module)
    {
        switch (type)
        {
            case null:
                return false;

            // Arrays and pointers take their accessibility from the element type.
            case SzArrayTypeSignature array:
                return IsPubliclyNameable(array.BaseType, module);

            case GenericInstanceTypeSignature generic:
                return IsDeclaredPubliclyReachable(generic.GenericType, module);

            case TypeDefOrRefSignature reference:
                return IsDeclaredPubliclyReachable(reference.Type, module);

            // A corlib primitive or a generic parameter - nothing to hide.
            default:
                return true;
        }
    }

    private static bool IsDeclaredPubliclyReachable(ITypeDefOrRef? type, ModuleDefinition module)
    {
        if (type is not { } definition)
            return false;

        var resolved = definition as TypeDefinition;

        if (resolved == null)
        {
            if (definition.Resolve(module.RuntimeContext, out var found) != ResolutionStatus.Success || found == null)
                return false;

            resolved = found;
        }

        for (var current = resolved; current != null; current = current.DeclaringType as TypeDefinition)
            if (!current.Attributes.HasFlag(TypeAttributes.Public) && !current.Attributes.HasFlag(TypeAttributes.NestedPublic))
                return false;

        return true;
    }
    /// <summary>
    /// Raises a field's named type - and its whole declaring chain - to internal visibility.
    /// Only ever *raises to internal*, never to public: internal is enough for an internal field, and
    /// publishing a type publicly is what rebinds references to our stubs.
    /// </summary>
    private static void RaiseFieldTypeToInternal(TypeSignature? type, ModuleDefinition module)
    {
        switch (type)
        {
            case SzArrayTypeSignature array:
                RaiseFieldTypeToInternal(array.BaseType, module);
                return;

            case GenericInstanceTypeSignature generic:
                RaiseTypeDefToInternal(generic.GenericType, module);

                // A generic instance's accessibility is the minimum over the definition *and every type
                // argument* - `List<PrivateNested>` is no more nameable than PrivateNested. Handling only
                // the definition left 35 CS0052 behind, all of them of exactly that shape.
                foreach (var argument in generic.TypeArguments)
                    RaiseFieldTypeToInternal(argument, module);

                return;

            case TypeDefOrRefSignature reference:
                RaiseTypeDefToInternal(reference.Type, module);
                return;
        }
    }

    private static void RaiseTypeDefToInternal(ITypeDefOrRef? type, ModuleDefinition module)
    {
        if (type is not { } definition)
            return;

        var resolved = definition as TypeDefinition;

        if (resolved == null)
        {
            if (definition.Resolve(module.RuntimeContext, out var found) != ResolutionStatus.Success || found == null)
                return;

            resolved = found;
        }

        // The chain has to move together, or the nested type stays as unreachable as before.
        for (var current = resolved; current != null; current = current.DeclaringType as TypeDefinition)
        {
            var visibility = current.Attributes & TypeAttributes.VisibilityMask;

            if (visibility is TypeAttributes.Public or TypeAttributes.NestedPublic or TypeAttributes.NotPublic or TypeAttributes.NestedAssembly)
                continue;

            var raised = current.IsNested ? TypeAttributes.NestedAssembly : TypeAttributes.NotPublic;
            current.Attributes = (current.Attributes & ~TypeAttributes.VisibilityMask) | raised;
        }
    }
    protected override void OnAssembliesBuilt(List<AssemblyDefinition> assemblies)
    {
        var declaredFriends = UseFriendAssemblies ? DeclareFriendAssemblies(assemblies) : 0;

        var widenedFields = 0;
        var skippedFields = 0;
        var widenedTypes = 0;
        var renamedFields = 0;
        var widenedMethods = 0;

        foreach (var module in assemblies.Select(a => a.ManifestModule).OfType<ModuleDefinition>())
        {
            foreach (var type in module.GetAllTypes())
            {
                // IL2CPP metadata keeps the compiler-generated backing field of an event, and that field
                // carries the event's own name; emitting both declarations is CS0102. The C# decompiler
                // normally sidesteps this by renaming the field, but only while the field is private -
                // once widened it keeps its name and the collision survives. Rename it here instead, so
                // the field can stay accessible: the definition is renamed, so every reference to it
                // follows, and nothing about the value or layout changes.
                var takenByOtherKinds = new HashSet<string>();
                foreach (var method in type.Methods)
                    if (method.Name is { } methodName)
                        takenByOtherKinds.Add(methodName.ToString());
                foreach (var property in type.Properties)
                    if (property.Name is { } propertyName)
                        takenByOtherKinds.Add(propertyName.ToString());
                foreach (var ev in type.Events)
                    if (ev.Name is { } eventName)
                        takenByOtherKinds.Add(eventName.ToString());
                foreach (var nested in type.NestedTypes)
                    if (nested.Name is { } nestedName)
                        takenByOtherKinds.Add(nestedName.ToString());

                var fieldNames = new HashSet<string>(type.Fields.Select(f => f.Name.ToString()));

                foreach (var field in type.Fields)
                {
                    if (field.Name is not { } fieldName || !takenByOtherKinds.Contains(fieldName.ToString()))
                        continue;

                    var name = fieldName.ToString();
                    var candidate = "m_" + name;
                    for (var suffix = 2; takenByOtherKinds.Contains(candidate) || fieldNames.Contains(candidate); suffix++)
                        candidate = "m_" + name + "_" + suffix;

                    fieldNames.Remove(name);
                    field.Name = candidate;
                    fieldNames.Add(candidate);
                    renamedFields++;
                }

                // Types are deliberately NOT widened. Measured twice, both worse: widening every type
                // (B1 468 -> 5,641) let the emitted stubs publish the same names as the real BCL/engine
                // assemblies the consumer references, so references rebound to the stubs; widening only
                // nested types (B1 468 -> 561) traded CS0052 -12 for CS0122 +39, CS0426 +16, CS0030 +31.
                // The inconsistent-accessibility cases (CS0052, 140) stay, and are the cheaper trade.

                // With friend assemblies declared, `internal` is enough: every assembly we emit can see it, and
                // unlike `public` it may name a type that is not publicly reachable - which is exactly what
                // CS0052 reports. That matters more than it looks: while a single CS0052 is present the
                // assembly's method bodies are never compiled at all, so its error count is only the
                // declaration phase and B1 reads far lower than the truth (see docs/FINDING-032).
                //
                // The cost is real and is paid here: once the declaration phase passes, the bodies compile
                // and the errors they always had become visible. That is a truer number, not a regression.
// Fields can be kept internal when friend assemblies are declared. CS0052 (a public field naming a
// non-public type) is the only reason ten assemblies end up with bodies=SUPPRESSED, and that hides every
// method-body error they have - see docs/FINDING-032. Whether this is safe depends on the decompiler,
// which reads InternalsVisibleTo (S49), so it is an experiment switch rather than a policy.
                // Fields are raised to *internal*, not public.
                //
                // public is what costs: a public field may not name a non-public type (CS0052, 66 of them),
                // and public is also unnecessary - every emitted assembly is a friend of every other, so
                // internal already covers cross-assembly access, and internal still covers access from
                // another class in the same assembly, which is what the private fields actually needed
                // (CS0122, 149 of them when widening is off). Unity serialisation treats internal exactly
                // like private, so nothing about the data changes either.
                var target = FieldAttributes.Assembly;

                foreach (var field in type.Fields)
                {
                    if ((field.Attributes & FieldAttributes.FieldAccessMask) == target)
                        continue;

                    if (Environment.GetEnvironmentVariable("CPP2IL_NO_FIELD_WIDENING") == "1")
                        break;

                    // Raise the named type first, for *every* field - including ones already public, which
                    // the loop below skips. Those are the last 9 CS0052: a field that was public in the game
                    // naming a private nested type (`HyperlinkText.HyperlinkInfo.clickAreas` of type
                    // `List<ClickAreas>`) never entered the widening path, so its type was never raised.
                    RaiseFieldTypeToInternal(field.Signature?.FieldType, module);

                    if ((field.Attributes & FieldAttributes.FieldAccessMask) == FieldAttributes.Public)
                        continue;


                    // Widening raises a field's *effective* accessibility, and if its type is a private
                    // nested type that then fails CS0052 - `internal Level[] m_Pyramid` against
                    // `private struct Level`. Those were the 66 CS0052 errors. Widening also cannot simply
                    // be switched off: 45 of them are same-assembly private fields (`Debugger._logPriority`)
                    // which the decompiled code reads from other classes, and InternalsVisibleTo does not
                    // reach a same-assembly private. So skip exactly the fields whose type cannot be named
                    // publicly, and keep widening the rest.


                    field.Attributes = (field.Attributes & ~FieldAttributes.FieldAccessMask) | target;
                    widenedFields++;
                }

                // Methods are widened too. A public method may not expose a less-accessible parameter (CS0051) or
                // return type (CS0050), so the types its signature mentions are widened with it - but only
                // when they are declared in this same module. A type from another module cannot be widened
                // here without publishing that assembly's stubs (measured, far worse), so in that case the
                // method keeps its original accessibility instead of trading one error for another.
                foreach (var method in type.Methods)
                {
                    if ((method.Attributes & MethodAttributes.MemberAccessMask) == MethodAttributes.Public)
                        continue;

                    if (!MakeSignatureExpressible(method.Signature, module, ref widenedTypes))
                        continue;

                    method.Attributes = (method.Attributes & ~MethodAttributes.MemberAccessMask) | MethodAttributes.Public;
                    widenedMethods++;
                }
            }
        }


          // A member the game already declared public may still name a type the widening pass only raised to
          // internal (it deliberately never publishes). That is CS0052/CS0050, and one such error makes the
          // compiler skip every method body, collapsing the assemblys error count to that single line
          // (FINDING-065). Demote the member: nothing outside the assembly could use it anyway.
          DemoteMembersExposingHiddenTypes(assemblies);
        Logger.InfoNewline($"[IlRecoverySafe] accessibility: {widenedFields} field(s), {widenedMethods} method(s) and {widenedTypes} type(s) widened to public; {renamedFields} field(s) renamed to avoid a member-name collision; {_demoted.Count} member(s) demoted to internal to keep CS0050/CS0052 out", "IlRecoverySafe");
    }

    /// <summary>
    /// Whether every type in this signature is namable at public visibility. Used to keep a widened member
    /// from tripping the inconsistent-accessibility rules (CS0050/CS0051/CS0052/CS0053).
    /// </summary>
    /// <summary>
    /// Makes every type named by this signature namable at public visibility, widening the ones this module
    /// declares. Returns false when a type would have to be widened in *another* module, because publishing
    /// another assembly's stubs as public is measured to be far worse than leaving the member as it is.
    /// </summary>
    private static bool MakeSignatureExpressible(MethodSignature? signature, ModuleDefinition module, ref int widenedTypes)
    {
        if (signature == null)
            return true;

        var localTypes = new HashSet<TypeDefinition>(module.GetAllTypes());

        foreach (var referenced in ReferencedTypeDefinitions(signature.ReturnType)
                     .Concat(signature.ParameterTypes.SelectMany(ReferencedTypeDefinitions))
                     .Distinct())
        {
            if (IsPubliclyReachable(referenced))
                continue;

            if (!localTypes.Contains(referenced))
                return false;

            // The declaring chain has to be public too, or the nested type stays just as unreachable.
            for (var current = referenced; current != null; current = current.DeclaringType as TypeDefinition)
            {
                var wanted = current.IsNested ? TypeAttributes.NestedPublic : TypeAttributes.Public;
                if ((current.Attributes & TypeAttributes.VisibilityMask) == wanted)
                    continue;

                current.Attributes = (current.Attributes & ~TypeAttributes.VisibilityMask) | wanted;
                widenedTypes++;
            }
        }

        return true;
    }

    private static bool IsPubliclyReachable(TypeDefinition definition)
    {
        for (var current = definition; current != null; current = current.DeclaringType as TypeDefinition)
        {
            var wanted = current.IsNested ? TypeAttributes.NestedPublic : TypeAttributes.Public;
            if ((current.Attributes & TypeAttributes.VisibilityMask) != wanted)
                return false;
        }

        return true;
    }

    /// <summary>Every type a signature mentions, including generic arguments and element types.</summary>
    private static IEnumerable<TypeDefinition> ReferencedTypeDefinitions(TypeSignature? signature)
    {
        switch (signature)
        {
            case null:
                yield break;
            case GenericInstanceTypeSignature generic:
                foreach (var definition in ReferencedTypeDefinitions(generic.GenericType.ToTypeSignature(false)))
                    yield return definition;
                foreach (var argument in generic.TypeArguments)
                    foreach (var definition in ReferencedTypeDefinitions(argument))
                        yield return definition;
                yield break;
            case SzArrayTypeSignature array:
                foreach (var definition in ReferencedTypeDefinitions(array.BaseType))
                    yield return definition;
                yield break;
            case ByReferenceTypeSignature byRef:
                foreach (var definition in ReferencedTypeDefinitions(byRef.BaseType))
                    yield return definition;
                yield break;
            case PointerTypeSignature pointer:
                foreach (var definition in ReferencedTypeDefinitions(pointer.BaseType))
                    yield return definition;
                yield break;
            case TypeDefOrRefSignature { Type: TypeDefinition definition }:
                yield return definition;
                yield break;
        }
    }

    // [0]=clean [1]=placeholder [2]=analysis exception [3]=skipped engine assembly
    private readonly ConcurrentDictionary<string, int[]> _perAssembly = new();
    private readonly ConcurrentBag<string> _issues = new(); // "reason\tassembly\tmethod\tdetail"
    private readonly ConcurrentBag<string> _issueCounts = new(); // "count\treason\tassembly\tmethod\tdetail"
    private int _clean, _placeholder, _exception, _skipped;
    // Bodies that passed FindIssue but cannot be loaded by the runtime. Counted separately from the
    // placeholder bucket because the cause is different: the ISIL was recovered, the emitted IL is malformed.
    // Every method this format produced, with the bucket it landed in. The metric has to join against a
    // per-method list: with only the aggregate counters, uncounted methods inflate the numerator.
    private readonly ConcurrentBag<string> _methods = new(); // "assembly\tmethod\tbucket"

    private readonly ConcurrentBag<string> _invalid = new(); // "assembly\tmethod\tcauses\tmaxDepth"
    private readonly ConcurrentDictionary<string, int> _invalidCauses = new();
    private int _invalidDemoted;

    private static readonly bool SetMaxStackFromWalk =
        Environment.GetEnvironmentVariable("CPP2IL_SET_MAXSTACK") == "1";

    private static readonly bool IlValidityDisabled =
        !string.IsNullOrEmpty(Environment.GetEnvironmentVariable("CPP2IL_NO_IL_VALIDITY"));

    // ---- address diagnostics: is a "Unmanaged memory load: [ADDR]" address a real metadata-usage slot? ----
    private static readonly Regex BracketHex = new(@"\[([0-9A-Fa-f]+)\]", RegexOptions.Compiled);
    private readonly ConcurrentDictionary<long, int> _addrDelta = new(); // (addr - nearestSlot) -> count
    private long _addrHit, _addrMiss, _addrNoSlotSet;
    private ulong[]? _slotAddrs;
    private readonly object _slotLock = new();

    // ---- "Method not found @ADDR" classification ----
    private static readonly Regex MethodNotFoundAt = new(@"Method not found @([0-9A-Fa-f]+)", RegexOptions.Compiled);
    private readonly ConcurrentDictionary<string, int> _mnfClass = new(); // class -> count
    private readonly ConcurrentDictionary<ulong, int> _mnfUnresolved = new(); // unresolved-address -> method count
    private readonly ConcurrentDictionary<ulong, string> _mnfInMba = new(); // addr -> "count\tsample signatures"
    private int _mnfInMethodsByAddress, _mnfInGenericImpl, _mnfInKeyFunctions, _mnfNearKnown, _mnfUnknown;
    private int _mnfThrowHelperName, _mnfThrowHelperRaiser; // unknown_native split
    private int _mnfOtherUnknown;

    // ---- untyped-base provenance: WHY does [ vN @ XREG+off ] have no type on its base? ----
    // Matches both "Unmanaged memory load: [v45 @ X0_v2+12F]" and the typed variant
    // "Unmanaged memory load: [v45 @ X0_v2 (Il2CppClass<...>)+128]" (group 3 = optional type).
    private static readonly Regex UntypedMemLoad = new(
        @"Unmanaged memory load: \[(\S+) @ ([^\s(]+)(?: \(([^)]*)\))?\+([0-9A-F]+)\]$", RegexOptions.Compiled);
    private readonly ConcurrentDictionary<string, int> _ubChain = new(); // provenance chain -> count
    private readonly ConcurrentDictionary<string, int> _ubConstAddr = new(); // terminal const addr -> count
    private readonly ConcurrentDictionary<string, int> _ubConstAddrKnown = new(); // of the above: known metadata global?
    private int _ubTotal, _ubConstTotal, _ubConstKnownTotal;

    // "Method ends with non empty stack" methods, with their native address, so the prologue/epilogue can
    // be read back from the binary and compared with what the lifter emitted.
    private static readonly Regex NonEmptyStack = new(@"ends with non empty stack", RegexOptions.Compiled);
    private readonly ConcurrentBag<string> _stackUnderflow = new();

    // Optional targeted ISIL dump for a name filter (env CPP2IL_DUMP_ISIL_FOR, ';'-separated substrings).
    // Used to obtain exact ground truth for a handful of failing methods without a full 450MB ISIL dump.
    private static readonly string[] IsilDumpFilter =
        (Environment.GetEnvironmentVariable("CPP2IL_DUMP_ISIL_FOR") ?? "")
        .Split(new[] { ';' }, StringSplitOptions.RemoveEmptyEntries).Select(part => part.Trim()).ToArray();
    private readonly ConcurrentBag<string> _isilDump = new();
    private int _isilDumped;

    // Same idea, but keyed on the method's first issue text (regex) so a whole failure family can be
    // sampled without knowing any method names:
    //   CPP2IL_DUMP_ISSUE_RE='Indirect call:.*\+2D0'
    private static readonly Regex? IsilDumpIssueFilter =
        (Environment.GetEnvironmentVariable("CPP2IL_DUMP_ISSUE_RE") ?? "") is { Length: > 0 } issuePattern
            ? new Regex(issuePattern, RegexOptions.Compiled)
            : null;

    // Debug-only: analyse a single method (substring of its full name) so a fix can be iterated on in
    // seconds instead of a ~25 minute full run. Every other method is emitted as a stub, unanalysed.
    private static readonly string? OnlyMethodFilter =
        (Environment.GetEnvironmentVariable("CPP2IL_ONLY_METHOD") ?? "") is { Length: > 0 } only ? only : null;

    protected override void FillMethodBody(MethodDefinition methodDefinition, MethodAnalysisContext methodContext)
    {
        // Fast path for single-method debugging: don't even analyse the rest.
        if (OnlyMethodFilter != null
            && !methodContext.FullName.Contains(OnlyMethodFilter, StringComparison.Ordinal))
        {
            FillMethodBodyWithStub(methodDefinition);
            MarkStubInitLocals(methodDefinition);
            return;
        }

        // The base releases ISIL/CFG at the end of its FillMethodBody. Because our diagnostics need
        // the CFG (to walk a placeholder's operand provenance), BuildAssemblies defers that release
        // and we drop it here in a finally - retention stays bounded to one method at a time.
        try
        {
            base.FillMethodBody(methodDefinition, methodContext);

            var assemblyName = methodContext.DeclaringType?.DeclaringAssembly?.Name ?? "?";
            var slot = _perAssembly.GetOrAdd(assemblyName, _ => new int[4]);

            if (methodDefinition.CilMethodBody is not { } body || body.Instructions.Count == 0)
            {
                Interlocked.Increment(ref slot[3]);
                Interlocked.Increment(ref _skipped);
                return;
            }


            // ECMA-335 requires the initlocals flag whenever a body declares locals, and ILVerify reports every
            // body without it. IlGenerator asks for it at creation, but bodies produced on other paths - including
            // the engine assemblies skipped just below - arrive with it cleared, so it is set here for all of them.
            if (body.LocalVariables.Count > 0)
                body.InitializeLocals = true;

            // Engine/BCL assemblies are deliberately stubbed by the base class; don't count them as IR gaps.
            if (IsSkippedAssembly(methodDefinition))
            {
                Interlocked.Increment(ref slot[3]);
                Interlocked.Increment(ref _skipped);
                return;
            }

                body.InitializeLocals = true;

            // 外部降级清单：把"修不动"的方法直接换成响亮桩，让它不再产生 C# 编译错误。
            //
            // 这是"编译错误归零"的机制（DECISION-2026-12-23 / 外部复核 §1.1）：
            // 有编译错误的方法本来就进不了 Play 模式（Unity 要求全部程序集 0 错误），
            // 所以把它降级成"能编译、被调用时响亮抛出"的桩**没有损失任何东西**，
            // 反而让工程进入可运行状态。修得动的照常修，修不动的降级。
            //
            // 清单格式（UTF-8，每行一项，# 开头为注释）：
            //   TypeSimpleName            降级该类型的所有方法
            //   Namespace.Type::Method    只降级该方法
            if (DemoteListMatches(methodContext))
            {
                SuccessfulMethodCount--;
                FillMethodBodyWithStub(methodDefinition);
                MarkStubInitLocals(methodDefinition);
                Interlocked.Increment(ref _demotedByList);
                _methods.Add($"{assemblyName}\t0x{methodDefinition.MetadataToken.ToUInt32():X8}\t{methodContext.FullName}\tdemoted-by-list");
                return;
            }

            var (reason, detail) = FindIssue(body, out var issueCount);

            if (reason == null)
            {
                Interlocked.Increment(ref slot[0]);
                Interlocked.Increment(ref _clean);

                // Static validity gate. "Recovered" has to mean the runtime will load it, so a body that
                // fails the checks is downgraded here instead of being counted as clean. The body is still
                // analysed above, so the issue pipelines keep seeing the real IR.
                if (!IlValidityDisabled)
                {
                    var validity = IlValidity.Inspect(body, methodDefinition);

                    // The body survived the checks, so the depth walk can now be trusted to state a
                    // MaxStack. Without this the header keeps MaxStack = 0, which is itself invalid IL and is
                    // the single largest remaining cause of rejected bodies.
                    if (Environment.GetEnvironmentVariable("CPP2IL_TRACE_MAXSTACK") == "1" && OnlyMethodFilter != null)
                        Logger.InfoNewline($"[maxstack] {methodContext.FullName} depth={validity.MaxDepth} unmodelled={validity.Unmodelled} causes={string.Join(",", validity.Causes)}", "IlRecoverySafe");

                    if (validity.Causes.Count == 0 && SetMaxStackFromWalk && validity.LinearMaxDepth > 0)
                        // A generous MaxStack is legal (ECMA-335 rejects only one that is too small), and the linear walk
                    // cannot see the depth a block inherited from the branch that entered it. Sizing generously is
                    // therefore both safe and more accurate than the walk: an under-estimate is what makes a body
                    // unloadable, an over-estimate costs nothing.
                    body.MaxStack = (ushort)Math.Min(1024, Math.Max(64, validity.LinearMaxDepth + 8));

                    if (validity.Causes.Count > 0)
                    {
                        Interlocked.Decrement(ref _clean);
                        Interlocked.Increment(ref slot[3]);
                        Interlocked.Increment(ref _invalidDemoted);
                        _methods.Add($"{assemblyName}\t0x{methodDefinition.MetadataToken.ToUInt32():X8}\t{methodContext.FullName}\tinvalid-demoted");

                        foreach (var cause in validity.Causes)
                            _invalidCauses.AddOrUpdate(cause, 1, (_, seen) => seen + 1);

                        _invalid.Add($"{assemblyName}\t{methodContext.FullName}\t{string.Join("+", validity.Causes)}\t{validity.MaxDepth}");

                        FillMethodBodyWithStub(methodDefinition);
            MarkStubInitLocals(methodDefinition);
                        return;
                    }
                }

                // In single-method debug mode the whole point is to look at this method, so dump it
                // even when it came out clean - a clean body can still be wrong (e.g. a mistyped
                // operand that only shows up as a compile error after decompilation).
                if (OnlyMethodFilter != null)
                    MaybeDumpIsil(methodContext, "(clean method)");


                _methods.Add($"{assemblyName}\t0x{methodDefinition.MetadataToken.ToUInt32():X8}\t{methodContext.FullName}\tclean");
                return;
            }

            Interlocked.Increment(ref slot[reason == "placeholder" ? 1 : 2]);
            _issues.Add($"{reason}\t{assemblyName}\t{methodContext.FullName}\t{Flatten(detail)}");

            // How far each body is from clean: a body needs ALL of its issues gone to count, so the
            // methods sitting at one issue are where the next gain actually is.
            _issueCounts.Add($"{issueCount}\t{reason}\t{assemblyName}\t{methodContext.FullName}\t{Flatten(detail)}");

            if (NonEmptyStack.IsMatch(detail))
                _stackUnderflow.Add($"{methodContext.FullName}\t0x{methodContext.UnderlyingPointer:X}\t{Flatten(detail)}");

            if (reason == "placeholder")
            {
                // Safe mode: base counted this as a successful decompile; it is not - it would silently
                // carry fake values. Replace the whole body with a minimal implementation.
                SuccessfulMethodCount--;
                FillMethodBodyWithStub(methodDefinition);
            MarkStubInitLocals(methodDefinition);
                Interlocked.Increment(ref _placeholder);
            _methods.Add($"{assemblyName}\t0x{methodDefinition.MetadataToken.ToUInt32():X8}\t{methodContext.FullName}\tplaceholder");
                AnalyzePlaceholderAddress(methodContext, detail);
                AnalyzeMethodNotFound(methodContext, detail);
                AnalyzeUntypedBase(methodContext, detail);
                MaybeDumpIsil(methodContext, detail);
            }
            else
            {
                Interlocked.Increment(ref _exception);
            }
        }
        finally
        {
            // Drop the ISIL/CFG that BuildAssemblies asked the base to defer.
            methodContext.ReleaseAnalysisDataNow();
        }
    }

    /// <summary>
    /// For a "Unmanaged memory load: [ADDR]" placeholder, checks whether ADDR really is a metadata-usage
    /// global slot address. If not, it records the delta to the nearest real slot address, so a systematic
    /// address miscomputation (e.g. an ADRP page added twice) shows up as a tight, page-aligned delta.
    /// </summary>
    private void AnalyzePlaceholderAddress(MethodAnalysisContext methodContext, string detail)
    {
        var match = BracketHex.Match(detail);
        if (!match.Success)
            return;
        if (!ulong.TryParse(match.Groups[1].Value, NumberStyles.HexNumber, CultureInfo.InvariantCulture, out var address))
            return;

        var lib = methodContext.AppContext.LibCpp2IlContext;

        if (lib.GetAnyGlobalByAddress(address) != null)
        {
            Interlocked.Increment(ref _addrHit);
            return;
        }

        Interlocked.Increment(ref _addrMiss);

        var slots = GetSlotAddresses(lib);
        if (slots.Length == 0)
        {
            Interlocked.Increment(ref _addrNoSlotSet);
            return;
        }

        // binary search for the nearest slot address
        var idx = Array.BinarySearch(slots, address);
        if (idx < 0)
            idx = ~idx;

        var best = long.MaxValue;
        if (idx < slots.Length)
            best = Math.Min(best, Math.Abs((long)slots[idx] - (long)address));
        if (idx > 0)
            best = Math.Min(best, Math.Abs((long)slots[idx - 1] - (long)address));

        // keep the sign so an "address too large" artefact is distinguishable from "too small"
        var signedBest = idx < slots.Length && (idx == 0 || Math.Abs((long)slots[idx] - (long)address) <= Math.Abs((long)slots[idx - 1] - (long)address))
            ? (long)address - (long)slots[idx]
            : (long)address - (long)slots[idx - 1];

        _addrDelta.AddOrUpdate(signedBest, 1, (_, n) => n + 1);
    }

    /// <summary>
    /// Classifies a "Method not found @ADDR" placeholder: is ADDR actually known somewhere?
    ///  - MethodsByAddress                           => anomaly: lookup should have succeeded
    ///  - Binary.ConcreteGenericImplementationsByAddress => generic method impl known but not registered
    ///  - a key function (runtime internal helper)   => not a managed method; KeyFunctionRecovery gap
    ///  - within 64 bytes of a MethodsByAddress key  => thunk/veneer offset guess
    ///  - otherwise                                  => genuinely unknown native target
    /// </summary>
    private void AnalyzeMethodNotFound(MethodAnalysisContext methodContext, string detail)
    {
        var match = MethodNotFoundAt.Match(detail);
        if (!match.Success)
            return;
        if (!ulong.TryParse(match.Groups[1].Value, NumberStyles.HexNumber, CultureInfo.InvariantCulture, out var address))
            return;

        var app = methodContext.AppContext;
        var keyFuncs = app.GetOrCreateKeyFunctionAddresses();

        if (app.MethodsByAddress.ContainsKey(address))
        {
            Interlocked.Increment(ref _mnfInMethodsByAddress);
            _mnfClass.AddOrUpdate("in_MethodsByAddress_ANOMALY", 1, (_, n) => n + 1);
            if (app.MethodsByAddress.TryGetValue(address, out var list))
            {
                var sample = string.Join(" | ", list.Take(3).Select(m => m.FullNameWithSignature));
                _mnfInMba.AddOrUpdate(address, $"{list.Count}\t{sample}", (_, old) =>
                {
                    var c = int.Parse(old.Split('\t')[0]);
                    return $"{c + list.Count}\t{sample}";
                });
            }
            return;
        }

        if (app.Binary.ConcreteGenericImplementationsByAddress.ContainsKey(address))
        {
            Interlocked.Increment(ref _mnfInGenericImpl);
            _mnfClass.AddOrUpdate("in_ConcreteGenericImpl_but_not_registered", 1, (_, n) => n + 1);
            return;
        }

        if (keyFuncs.IsKeyFunctionAddress(address))
        {
            Interlocked.Increment(ref _mnfInKeyFunctions);
            _mnfClass.AddOrUpdate("key_function_runtime_helper", 1, (_, n) => n + 1);
            return;
        }

        var nearKnown = app.MethodsByAddress.Keys.Any(k => Math.Abs((long)k - (long)address) <= 64);
        if (nearKnown)
        {
            Interlocked.Increment(ref _mnfNearKnown);
            _mnfClass.AddOrUpdate("within_64B_of_known_method", 1, (_, n) => n + 1);
            return;
        }

        Interlocked.Increment(ref _mnfUnknown);
        _mnfClass.AddOrUpdate("unknown_native", 1, (_, n) => n + 1);
        _mnfUnresolved.AddOrUpdate(address, 1, (_, n) => n + 1);
        ClassifyUnknownNative(app, address);
    }

    /// <summary>Splits "unknown_native" into (a) throw-helper that names an exception type
    /// and (b) raiser that throws its argument, matching what ThrowHelperRecovery already
    /// resolves in MetadataResolver. If neither, keep the generic "unknown_native" label
    /// but record that it's a runtime helper (not a managed method) so the report can be
    /// filtered.</summary>
    private void ClassifyUnknownNative(ApplicationAnalysisContext app, ulong address)
    {
        if (ThrowHelperRecovery.GetThrownException(app, address) is not null)
        {
            Interlocked.Increment(ref _mnfThrowHelperName);
            _mnfClass.AddOrUpdate("unknown_throwhelper_named", 1, (_, n) => n + 1);
            return;
        }
        if (ThrowHelperRecovery.IsExceptionRaiser(app, address))
        {
            Interlocked.Increment(ref _mnfThrowHelperRaiser);
            _mnfClass.AddOrUpdate("unknown_throwhelper_raiser", 1, (_, n) => n + 1);
            return;
        }
        Interlocked.Increment(ref _mnfOtherUnknown);
        _mnfClass.AddOrUpdate("unknown_other_runtime_helper", 1, (_, n) => n + 1);
    }

    /// <summary>
    /// For a memory-load placeholder whose base local has NO type, walks the def chain of that base
    /// (up to 4 hops) and records a provenance signature, so the family can be split into actionable
    /// root causes: "loaded from a metadata global we DID resolve" vs "from a global we never
    /// resolved" vs "call result" vs "copy/phi", etc.
    /// </summary>
    private void AnalyzeUntypedBase(MethodAnalysisContext methodContext, string detail)
    {
        var match = UntypedMemLoad.Match(detail);
        if (!match.Success)
            return;

        // Group 3 present => the base carries a type: that is the other family (offset resolution).
        if (match.Groups[3].Success && match.Groups[3].Value.Length > 0)
            return;

        Interlocked.Increment(ref _ubTotal);

        var cfg = methodContext.ControlFlowGraph;
        if (cfg == null)
        {
            _ubChain.AddOrUpdate("no_cfg", 1, (_, n) => n + 1);
            return;
        }

        var chain = new List<string>();
        var current = match.Groups[1].Value;
        var visited = new HashSet<string>();

        for (var hop = 0; hop < 4 && visited.Add(current); hop++)
        {
            var def = FindDefinition(cfg.Instructions, current);
            if (def == null)
            {
                chain.Add("no_def(" + current + ")");
                break;
            }

            if (def.OpCode == Cpp2IL.Core.ISIL.OpCode.Call)
            {
                var target = def.Operands.Count > 0 ? def.Operands[0] : null;
                chain.Add("<-call(" + (target is MethodAnalysisContext tm ? tm.Name : target?.GetType().Name ?? "?") + ")");
                break;
            }

            if (def.OpCode == Cpp2IL.Core.ISIL.OpCode.Phi)
            {
                chain.Add("<-phi");
                break;
            }

            if (def.OpCode != Cpp2IL.Core.ISIL.OpCode.Move)
            {
                chain.Add("<-" + def.OpCode);
                break;
            }

            var src = def.Operands.Count > 1 ? def.Operands[1] : null;

            if (src is Cpp2IL.Core.ISIL.MemoryOperand mem)
            {
                if (mem.Base == null && mem.Index == null)
                {
                    var addr = (ulong)mem.Addend;
                    var known = methodContext.AppContext.LibCpp2IlContext.GetAnyGlobalByAddress(addr) != null;
                    chain.Add(known ? "<-metaglobal_KNOWN" : "<-const_addr_UNKNOWN");
                    Interlocked.Increment(ref _ubConstTotal);
                    _ubConstAddr.AddOrUpdate($"0x{addr:X}", 1, (_, n) => n + 1);
                    if (known)
                    {
                        Interlocked.Increment(ref _ubConstKnownTotal);
                        _ubConstAddrKnown.AddOrUpdate($"0x{addr:X}", 1, (_, n) => n + 1);
                    }

                    break;
                }

                if (mem.Base is Cpp2IL.Core.ISIL.LocalVariable baseLocal)
                {
                    chain.Add("<-load_of:" + baseLocal.Name);
                    current = baseLocal.Name;
                    continue;
                }

                chain.Add("<-memop_base_other");
                break;
            }

            if (src is Cpp2IL.Core.ISIL.LocalVariable copy)
            {
                chain.Add("<-copy_of:" + copy.Name);
                current = copy.Name;
                continue;
            }

            if (src is Cpp2IL.Core.ISIL.Immediate imm)
            {
                chain.Add($"<-imm_0x{imm.UnsignedValue:X}");
                break;
            }

            chain.Add("<-" + (src?.GetType().Name ?? "null"));
            break;
        }

        // Prefix the chain with the accessed offset so families like +0x12F can be told apart from
        // genuine managed field reads at the same offset.
        var addendKey = match.Groups[4].Success ? "+0x" + match.Groups[4].Value : "+?";
        _ubChain.AddOrUpdate($"{addendKey} {string.Join(" ", chain)}", 1, (_, n) => n + 1);
    }

    /// <summary>
    /// When CPP2IL_DUMP_ISIL_FOR matches the method name, writes the full ISIL (with operand types and
    /// the type of each operand's defining local) for that method, so a fix can be designed against
    /// exact ground truth. Bounded to a handful of methods by the filter.
    /// </summary>
    private void MaybeDumpIsil(MethodAnalysisContext methodContext, string detail)
    {
        var fullName = methodContext.FullName;

        // single-method debug mode implies "dump it"
        var byOnly = OnlyMethodFilter != null && fullName.Contains(OnlyMethodFilter, StringComparison.Ordinal);

        if (!byOnly && ((IsilDumpFilter.Length == 0 && IsilDumpIssueFilter == null) || _isilDumped >= 40))
            return;

        var byName = IsilDumpFilter.Length > 0
                     && IsilDumpFilter.Any(f => fullName.Contains(f, StringComparison.Ordinal));
        var byIssue = IsilDumpIssueFilter?.IsMatch(detail) == true;

        if (!byOnly && !byName && !byIssue)
            return;

        Interlocked.Increment(ref _isilDumped);

        var sb = new System.Text.StringBuilder();
        sb.AppendLine($"===== {methodContext.DeclaringType?.DeclaringAssembly?.Name} :: {fullName}");
        sb.AppendLine($"first issue: {detail}");
        sb.AppendLine($"native address: 0x{methodContext.UnderlyingPointer:X} (rva 0x{methodContext.Rva:X})");
        sb.AppendLine("globals/locals:");

        foreach (var l in methodContext.Locals.OrderBy(l => l.Name, StringComparer.Ordinal))
            sb.AppendLine($"    local {l.Name} @ {l.Register}  type={(l.Type?.FullName ?? "<null>")}" +
                          (l.IsThis ? " [this]" : "") + (l.IsReturn ? " [ret]" : "") + (l.IsMethodInfo ? " [mi]" : ""));

        if (methodContext.ControlFlowGraph is { } cfg)
        {
            sb.AppendLine("instructions:");
            for (var i = 0; i < cfg.Instructions.Count; i++)
                sb.AppendLine($"    {i,4}: {cfg.Instructions[i]}");
        }
        else
        {
            sb.AppendLine("instructions: <no CFG>");
        }

        if (Cpp2IL.Core.Analysis.StackAnalyzer.LastAnalysisTrace is { } trace)
        {
            sb.AppendLine(trace);
            Cpp2IL.Core.Analysis.StackAnalyzer.LastAnalysisTrace = null;
        }

        _isilDump.Add(sb.ToString());
    }

    /// <summary>The instruction that defines <paramref name="localName"/>, or null.</summary>
    private static Cpp2IL.Core.ISIL.Instruction? FindDefinition(
        IEnumerable<Cpp2IL.Core.ISIL.Instruction> instructions, string localName)
    {
        foreach (var ins in instructions)
        {
            if (ins.OpCode == Cpp2IL.Core.ISIL.OpCode.Call)
            {
                // a call's result is operand 1; operand 0 is the call target
                if (ins.Operands.Count > 1 && ins.Operands[1] is Cpp2IL.Core.ISIL.LocalVariable c && c.Name == localName)
                    return ins;
                continue;
            }

            if (ins.Operands.Count > 0 && ins.Operands[0] is Cpp2IL.Core.ISIL.LocalVariable d && d.Name == localName)
                return ins;
        }

        return null;
    }

    /// <summary>All metadata-usage global slot addresses known from the metadata (pre-27 path).</summary>
    private ulong[] GetSlotAddresses(LibCpp2IlContext lib)
    {
        if (_slotAddrs != null)
            return _slotAddrs;

        lock (_slotLock)
        {
            if (_slotAddrs != null)
                return _slotAddrs;

            var set = new SortedSet<ulong>();
            try
            {
                var dic = lib.Metadata.metadataUsageDic;
                if (dic != null)
                {
                    foreach (var perType in dic.Values)
                    {
                        foreach (var index in perType.Keys)
                        {
                            try
                            {
                                set.Add(lib.Binary.GetRawMetadataUsage(index));
                            }
                            catch
                            {
                                // out-of-range usage index - ignore
                            }
                        }
                    }
                }
            }
            catch (Exception e)
            {
                Logger.WarnNewline($"[IlRecoverySafe] could not enumerate metadata-usage slots: {e.Message}", "IlRecoverySafe");
            }

            _slotAddrs = set.ToArray();
            return _slotAddrs;
        }
    }

    private static bool IsSkippedAssembly(MethodDefinition methodDefinition)
    {
        var moduleName = methodDefinition.DeclaringModule?.Name?.ToString() ?? "";
        return moduleName.StartsWith("UnityEngine.") || moduleName.StartsWith("Unity.") ||
               moduleName.StartsWith("System.") || moduleName == "System" ||
               moduleName.StartsWith("mscorlib");
    }

    /// <summary>
    /// Reads the diagnostic out of a generated body:
    ///  - "placeholder": the body contains a call to Cpp2ILHelpers.NoteDecompilerIssue, whose
    ///    preceding ldstr holds the reason (e.g. "Unmanaged memory load: [v1 @ X0+128]").
    ///  - "exception":   the base class replaced the body with ldstr detail; newobj Exception; throw.
    /// </summary>
    /// <summary>
    /// The stub bodies are created by the base class with the initlocals flag cleared, which ILVerify reports for
    /// every stub that happens to declare a local. One line here keeps that class of report at zero.
    /// </summary>
    private static void MarkStubInitLocals(MethodDefinition method)
    {
        if (method.CilMethodBody is { } body && body.LocalVariables.Count > 0)
            body.InitializeLocals = true;
    }

    /// <summary>
    /// Promotes a type that another assembly references but whose metadata marks it internal.
    /// </summary>
    /// <remarks>
    /// The decompiled C# cannot name such a type: `using System.Runtime.CompilerServices;` is present, the type
    /// exists, and the reference still fails with CS0103. That combination is also a contradiction, because a
    /// caller in a different assembly could not have compiled against it - so the visibility recorded for the
    /// type is the thing that is wrong, not the caller. Opening it up restores what the call site proves.
    /// </remarks>
    private static void PromoteCrossAssemblyReferencedTypes(List<AssemblyDefinition> assemblies)
    {
        var definitions = new Dictionary<string, List<(ModuleDefinition Module, TypeDefinition Type)>>(StringComparer.Ordinal);

        foreach (var module in assemblies.SelectMany(assembly => assembly.Modules))
        foreach (var type in module.GetAllTypes())
        {
            if (!definitions.TryGetValue(type.FullName, out var list))
                definitions[type.FullName] = list = [];

            list.Add((module, type));
        }

        // Evidence comes from the emitted IL operands rather than from a TypeRef table, because that is where the
        // cross-assembly use actually is, and it needs no resolver.
        foreach (var module in assemblies.SelectMany(assembly => assembly.Modules))
        foreach (var method in module.GetAllTypes().SelectMany(type => type.Methods))
        {
            if (method.CilMethodBody is not { } body)
                continue;

            foreach (var instruction in body.Instructions)
            {
                var usedType = instruction.Operand switch
                {
                    IMethodDescriptor called => called.DeclaringType,
                    IFieldDescriptor field => field.DeclaringType,
                    _ => null
                };

                if (usedType?.FullName is not { } usedName || !definitions.TryGetValue(usedName, out var candidates))
                    continue;

                foreach (var (declaringModule, definition) in candidates)
                {
                    // Only a use that crosses an assembly boundary proves the type has to be reachable.
                    if (declaringModule == module || IsTypeVisible(definition))
                        continue;

                    var was = definition.Attributes & TypeAttributes.VisibilityMask;
                    definition.Attributes = definition.DeclaringType is null
                        ? (definition.Attributes & ~TypeAttributes.VisibilityMask) | TypeAttributes.Public
                        : (definition.Attributes & ~TypeAttributes.VisibilityMask) | TypeAttributes.NestedPublic;

                    _promoted.Add($"{declaringModule.Name}\t{definition.FullName}\t{was}\t{module.Name}\t{method.Name}");
                }
            }
        }
    }

    /// <summary>诊断：统计"公开成员暴露了本程序集内不可见类型"的情形，以及签名读不出来的数量。</summary>
    private static void ReportAccessibilityMismatches(List<AssemblyDefinition> assemblies)
    {
        var nullSignatures = 0;
        var mismatches = 0;

        foreach (var module in assemblies.SelectMany(a => a.Modules))
        {
            var hidden = module.GetAllTypes()
                .Where(t => !IsTypeVisible(t))
                .Select(t => t.FullName)
                .ToHashSet(StringComparer.Ordinal);

            foreach (var type in module.GetAllTypes())
            {
                if (!IsTypeVisible(type))
                    continue;

                foreach (var field in type.Fields)
                {
                    if (!field.IsPublic)
                        continue;

                    if (field.Signature is null)
                    {
                        nullSignatures++;
                        continue;
                    }

                    if (hidden.Contains(field.Signature.FieldType.FullName))
                        mismatches++;
                }
            }
        }

        Logger.InfoNewline($"[IlRecoverySafe] accessibility diag: nullSignatures={nullSignatures} mismatches={mismatches}", "IlRecoverySafe");
    }
    /// <summary>
    /// Demotes a public member whose signature names a type that is not visible outside this assembly.
    /// </summary>
    /// <remarks>
    /// The widening pass raises member visibility and their types only as far as internal, deliberately never
    /// public. A field the game *already* declared public and whose type is internal therefore stays inconsistent,
    /// which is CS0052 in the decompiled C# - and one such error is enough to stop the compiler binding any
    /// method body, so the whole assemblys error count collapses to that single line (FINDING-065).
    ///
    /// Demoting the member rather than publishing the type follows the existing rule: nothing outside the
    /// assembly can legitimately use a member whose type it cannot name.
    /// </remarks>
    private static void DemoteMembersExposingHiddenTypes(List<AssemblyDefinition> assemblies)
    {
        foreach (var module in assemblies.SelectMany(assembly => assembly.Modules))
        {
            var hidden = module.GetAllTypes()
                .Where(type => !IsTypeVisible(type))
                .Select(type => type.FullName)
                .ToHashSet(StringComparer.Ordinal);

            _accessibilityScanned += module.GetAllTypes().Count();

            foreach (var type in module.GetAllTypes())
            {
                // A member of a type that is itself hidden cannot clash: the whole surface is already internal.
                if (!IsTypeVisible(type))
                    continue;

                foreach (var field in type.Fields)
                {
                    if (!field.IsPublic)
                        continue;

                    if (field.Signature is null)
                    {
                        _nullSignatures++;
                        continue;
                    }

                    if (Environment.GetEnvironmentVariable("CPP2IL_ACCESS_DIAG") == "1" && type.FullName.Contains("FsmContext"))
                        _diag.Add($"field {type.FullName}::{field.Name} isPublic={field.IsPublic} type={field.Signature.FieldType?.FullName} sig={field.Signature.FieldType?.GetType().Name} inHidden={hidden.Contains(field.Signature.FieldType?.FullName ?? "")} hiddenCount={hidden.Count} lexerInHidden={hidden.Contains("LitJson.Lexer")}");
                    if (!NamesHiddenType(field.Signature.FieldType, hidden))
                        continue;

                    field.Attributes = (field.Attributes & ~FieldAttributes.FieldAccessMask) | FieldAttributes.Assembly;
                    _demoted.Add($"field`t{module.Name}`t{type.FullName}::{field.Name}`t{field.Signature.FieldType.FullName}");
                }

                foreach (var method in type.Methods)
                {
                    if (!method.IsPublic || method.Signature is null)
                        continue;

                    var offending = NamesHiddenType(method.Signature.ReturnType, hidden)
                        ? method.Signature.ReturnType?.FullName
                        : method.Signature.ParameterTypes.FirstOrDefault(p => NamesHiddenType(p, hidden))?.FullName;

                    if (offending is null)
                        continue;

                    method.Attributes = (method.Attributes & ~MethodAttributes.MemberAccessMask) | MethodAttributes.Assembly;
                    _demoted.Add($"method`t{module.Name}`t{type.FullName}::{method.Name}`t{offending}");
                }
            }
        }
    }

    /// <summary>Whether the signature names a type from <paramref name="hidden"/>, looking through wrappers.</summary>
    private static bool NamesHiddenType(TypeSignature? signature, HashSet<string> hidden)
    {
        switch (signature)
        {
            case null: return false;
            case ByReferenceTypeSignature byRef: return NamesHiddenType(byRef.BaseType, hidden);
            case PointerTypeSignature pointer: return NamesHiddenType(pointer.BaseType, hidden);
            case SzArrayTypeSignature array: return NamesHiddenType(array.BaseType, hidden);
            case GenericInstanceTypeSignature generic:
                if (generic.GenericType is { } definition && hidden.Contains(definition.FullName)) return true;
                return generic.TypeArguments.Any(argument => NamesHiddenType(argument, hidden));
            default: return hidden.Contains(signature.FullName);
        }
    }

    private static readonly List<string> _diag = [];
    private static int _accessibilityScanned;
    private static int _nullSignatures;
    private static readonly List<string> _demoted = [];

    private static readonly List<string> _promoted = [];

    private static bool IsTypeVisible(TypeDefinition type)
    {
        for (var current = type; current is not null; current = current.DeclaringType)
        {
            if (current.DeclaringType is null)
            {
                if (!current.IsPublic) return false;
            }
            else if (!(current.IsNestedPublic || current.IsNestedFamily || current.IsNestedFamilyOrAssembly))
                return false;
        }

        return true;
    }

    private static (string? Reason, string Detail) FindIssue(CilMethodBody body)
        => FindIssue(body, out _);

    /// <summary>
    /// Classifies a method body and also reports <paramref name="issueCount"/>: how many
    /// <c>NoteDecompilerIssue</c> calls the body carries.
    /// </summary>
    /// <remarks>
    /// The count matters because the headline metric is all-or-nothing per method: a body is only clean
    /// when it carries none. A change that eliminates one issue kind therefore only moves the metric
    /// when it happens to be the LAST issue in a method, so knowing the per-method count (and which
    /// kinds remain in the methods sitting at one) is what tells us where the next real gain is.
    /// </remarks>
    private static (string? Reason, string Detail) FindIssue(CilMethodBody body, out int issueCount)
    {
        var ins = body.Instructions;

        issueCount = 0;
        var firstDetail = "";
        var found = false;

        for (var i = 0; i < ins.Count; i++)
        {
            if (ins[i].OpCode.Code != CilCode.Call || ins[i].Operand is not IMethodDescriptor md)
                continue;
            if (md.Name != NoteIssueMethodName)
                continue;

            issueCount++;

            if (found)
                continue;

            found = true;
            firstDetail = i > 0 && ins[i - 1].OpCode.Code == CilCode.Ldstr && ins[i - 1].Operand is string s
                ? s
                : "";
        }

        if (found)
            return ("placeholder", firstDetail);

        // Analysis-exception stub: ldstr <reason>; newobj System.Exception; throw
        if (ins.Count >= 3
            && ins[^1].OpCode.Code == CilCode.Throw
            && ins[^2].OpCode.Code == CilCode.Newobj)
        {
            var detail = ins
                .Where(x => x.OpCode.Code == CilCode.Ldstr && x.Operand is string)
                .Select(x => (string)x.Operand!)
                .FirstOrDefault() ?? "";
            return ("exception", detail);
        }

        return (null, "");
    }

    private static string Flatten(string s)
        => s.Replace('\t', ' ').Replace('\r', ' ').Replace('\n', ' ').Trim();

    public override List<AssemblyDefinition> BuildAssemblies(ApplicationAnalysisContext context)
    {
        // Defer the per-method ISIL/CFG release so FillMethodBody can walk operand provenance; each
        // method is released in FillMethodBody's finally, so peak retention is one method's CFG.
        MethodAnalysisContext.DeferAnalysisDataRelease = true;

        List<AssemblyDefinition> ret;
        try
        {
            ret = base.BuildAssemblies(context);
        }
        finally
        {
            MethodAnalysisContext.DeferAnalysisDataRelease = false;
        }

        // Accessibility fixup. IL does not enforce visibility, but C# does: a public member whose signature mentions
        // A type another assembly calls into cannot be internal, whatever the metadata recorded: the caller could
        // Off by default: promoting these types takes the compile from 2,587 errors to 1, which is far too large to
        // accept without understanding, and an isolated probe still reproduces the error it is meant to remove.
        // A public member naming an internal type is CS0052/CS0050, and one such error stops the compiler
        // binding any method body - the whole error count then collapses to that single line (FINDING-065).
        // Unconditional: this is a correctness fix, not an experiment.

        if (Environment.GetEnvironmentVariable("CPP2IL_PROMOTE_VISIBILITY") == "1")
        {
            PromoteCrossAssemblyReferencedTypes(ret);
            Logger.InfoNewline($"[IlRecoverySafe] types promoted to public: {_promoted.Count}", "IlRecoverySafe");
        }
        var stubPlaceholder = _placeholder;
        var issues = _issues.Count;
        Logger.InfoNewline(
            $"[IlRecoverySafe] game methods: clean={_clean}, placeholder={stubPlaceholder}, exception={_exception} " +
            $"(issues={issues}); invalid_demoted={_invalidDemoted}; demoted_by_list={_demotedByList}; engine/skipped={_skipped}; TotalCounted={TotalMethodCount}, Successful={SuccessfulMethodCount}",
            "IlRecoverySafe");

        var root = Environment.CurrentDirectory;
        try
        {
            if (_diag.Count > 0)
                File.WriteAllLines(Path.Combine(root, "dll_il_recovery_safe.accessdiag.tsv"), _diag);

            // 多候选地址解析的失败点：clsy 上 42% 的 placeholder 源于"一个地址对应几百万个方法"（代码折叠），
            // 必须知道它卡在哪一步，否则只能猜。
            var ambiguous = MetadataResolver.AmbiguousResolutionStats();
            Logger.InfoNewline($"[IlRecoverySafe] ambiguous calls: resolved={ambiguous.Resolved} noReceiver={ambiguous.NoReceiver} ambiguousInChain={ambiguous.Ambiguous} noMatchInChain={ambiguous.NoMatch} arityFiltered={ambiguous.ArityFiltered}", "IlRecoverySafe");
            if (ambiguous.Samples.Count > 0)
                File.WriteAllLines(Path.Combine(root, "dll_il_recovery_safe.ambiguous.tsv"), ambiguous.Samples);

            // 静态字段识别失败的直方图：它一直在收集，但从未落盘，等于没有。
            // `Unmanaged memory load` 占 clsy 的 35%，而这些读里最高频的偏移正好是静态字段指针，
            // 所以"为什么没被识别成 ldsfld"是下一步必须先看清的事。
            // vtable 起点定案用：被成功解析的槽位 addend 全落在 0x130+16k 还是 0x138+16k。
            if (Analysis.MetadataResolver.VtDiagAddend.Count > 0)
            {
                var vtLines = Analysis.MetadataResolver.VtDiagAddend
                    .OrderByDescending(kv => kv.Value)
                    .Select(kv => $"0x{kv.Key:X}`t{kv.Value}");
                File.WriteAllLines(Path.Combine(root, "dll_il_recovery_safe.vtslots.tsv"),
                    new[] { "addend`tcount" }.Concat(vtLines));
                Logger.InfoNewline($"[IlRecoverySafe] vtable slot diag: {Analysis.MetadataResolver.VtDiagAddend.Count} distinct addend(s), {Analysis.MetadataResolver.VtDiagAddend.Values.Sum()} hit(s)", "IlRecoverySafe");
            }
            if (Analysis.LocalVariables.StaticFieldDiag.Count > 0)
            {
                var sfLines = Analysis.LocalVariables.StaticFieldDiag
                    .OrderByDescending(kv => kv.Value)
                    .Select(kv => $"{kv.Key}`t{kv.Value}");
                File.WriteAllLines(Path.Combine(root, "dll_il_recovery_safe.staticfields.tsv"),
                    new[] { "reason`tcount" }.Concat(sfLines));
                Logger.InfoNewline($"[IlRecoverySafe] static-field diagnostics: {Analysis.LocalVariables.StaticFieldDiag.Count} reason(s)", "IlRecoverySafe");
            }
            var summary = Path.Combine(root, "dll_il_recovery_safe.summary.tsv");
            var lines = new List<string> { "assembly\tclean\tplaceholder\texception\tskipped" };
            lines.AddRange(_perAssembly
                .OrderByDescending(kv => kv.Value[1] + kv.Value[2])
                .ThenBy(kv => kv.Key, StringComparer.OrdinalIgnoreCase)
                .Select(kv => $"{kv.Key}\t{kv.Value[0]}\t{kv.Value[1]}\t{kv.Value[2]}\t{kv.Value[3]}"));
            File.WriteAllLines(summary, lines);

            // Traceability: every visibility change is listed with the use that justified it.
            if (_promoted.Count > 0)
                File.WriteAllLines(Path.Combine(root, "dll_il_recovery_safe.visibility.tsv"),
                    new[] { "assembly`ttype`twas`tusedBy`tcaller" }.Concat(_promoted));

            var issuesPath = Path.Combine(root, "dll_il_recovery_safe.issues.tsv");
            File.WriteAllLines(issuesPath, new[] { "reason\tassembly\tmethod\tdetail" }
                .Concat(_issues.OrderBy(x => x, StringComparer.OrdinalIgnoreCase)));

            var countsPath = Path.Combine(root, "dll_il_recovery_safe.issuecounts.tsv");
            File.WriteAllLines(countsPath, new[] { "issueCount\treason\tassembly\tmethod\tfirstDetail" }
                .Concat(_issueCounts.OrderBy(x => x, StringComparer.OrdinalIgnoreCase)));

            Logger.InfoNewline($"[IlRecoverySafe] summary: {summary}", "IlRecoverySafe");
            Logger.InfoNewline($"[IlRecoverySafe] issues : {issuesPath}", "IlRecoverySafe");
            Logger.InfoNewline($"[IlRecoverySafe] counts : {countsPath}", "IlRecoverySafe");

            // Per-method buckets, so a JIT scan can be joined exactly instead of estimated from aggregates.
            var methodsPath = Path.Combine(root, "dll_il_recovery_safe.methods.tsv");
            File.WriteAllLines(methodsPath, new[] { "assembly\ttoken\tmethod\tbucket" }
                .Concat(_methods.OrderBy(x => x, StringComparer.OrdinalIgnoreCase)));
            Logger.InfoNewline($"[IlRecoverySafe] methods: {methodsPath} ({_methods.Count})", "IlRecoverySafe");

            if (_invalid.Count > 0)
            {
                var invalidPath = Path.Combine(root, "dll_il_recovery_safe.invalid.tsv");
                File.WriteAllLines(invalidPath, new[] { "assembly\tmethod\tcauses\tmaxDepth" }
                    .Concat(_invalid.OrderBy(x => x, StringComparer.OrdinalIgnoreCase)));
                Logger.InfoNewline($"[IlRecoverySafe] invalid ({_invalid.Count}): {invalidPath}", "IlRecoverySafe");

                foreach (var pair in _invalidCauses.OrderByDescending(kv => kv.Value))
                    Logger.InfoNewline($"[IlRecoverySafe]   cause {pair.Key} = {pair.Value}", "IlRecoverySafe");
            }

            if (_stackUnderflow.Count > 0)
            {
                var stackPath = Path.Combine(root, "dll_il_recovery_safe.stackunderflow.tsv");
                File.WriteAllLines(stackPath, new[] { "method\tnativeAddr\tdetail" }
                    .Concat(_stackUnderflow.OrderBy(x => x, StringComparer.OrdinalIgnoreCase)));
                Logger.InfoNewline($"[IlRecoverySafe] stackunderflow ({_stackUnderflow.Count}): {stackPath}", "IlRecoverySafe");
            }

            ReportAddressDiagnostics(root);
        }
        catch (Exception e)
        {
            Logger.ErrorNewline($"[IlRecoverySafe] failed to write manifest: {e.Message}", "IlRecoverySafe");
        }

        return ret;
    }

    private void ReportAddressDiagnostics(string root)
    {
        var hit = Interlocked.Read(ref _addrHit);
        var miss = Interlocked.Read(ref _addrMiss);
        var noSet = Interlocked.Read(ref _addrNoSlotSet);
        Logger.InfoNewline(
            $"[IlRecoverySafe][addr] bracketed-address placeholders: hit={hit}, miss={miss}, noSlotSet={noSet} " +
            $"(slotAddresses={_slotAddrs?.Length ?? 0})",
            "IlRecoverySafe");

        var top = _addrDelta.OrderByDescending(kv => kv.Value).Take(20).ToList();

        // Note: no early return when there is nothing to report here - the remaining diagnostics (and
        // the ISIL dump) live further down and used to be skipped whenever this one was empty.
        if (top.Count > 0)
        {
            var lines = new List<string> { "delta_to_nearest_slot\tcount\tpage_aligned" };
            foreach (var (delta, count) in top)
            {
                var aligned = delta != 0 && delta % 0x1000 == 0;
                lines.Add($"{(delta < 0 ? "-" : "+")}0x{Math.Abs(delta):X}\t{count}\t{aligned}");
                Logger.InfoNewline($"[IlRecoverySafe][addr] delta={(delta < 0 ? "-" : "+")}0x{Math.Abs(delta):X} " +
                                   $"x{count} pageAligned={aligned}", "IlRecoverySafe");
            }

            try
            {
                var path = Path.Combine(root, "dll_il_recovery_safe.addrtest.tsv");
                File.WriteAllLines(path, lines);
                Logger.InfoNewline($"[IlRecoverySafe] addrtest: {path}", "IlRecoverySafe");
            }
            catch (Exception e)
            {
                Logger.ErrorNewline($"[IlRecoverySafe] failed to write addrtest: {e.Message}", "IlRecoverySafe");
            }
        }

        ReportMethodNotFoundDiagnostics(root);
        ReportUntypedBaseDiagnostics(root);
        ReportGuardRemoverDiagnostics(root);
        ReportStaticFieldDiagnostics(root);

        if (_isilDump.Count > 0)
        {
            try
            {
                var path = Path.Combine(root, "dll_il_recovery_safe.isildump.txt");
                File.WriteAllText(path, string.Join("\n", _isilDump));
                Logger.InfoNewline($"[IlRecoverySafe] isildump ({_isilDump.Count} methods): {path}", "IlRecoverySafe");
            }
            catch (Exception e)
            {
                Logger.ErrorNewline($"[IlRecoverySafe] failed to write isildump: {e.Message}", "IlRecoverySafe");
            }
        }
    }

    private void ReportUntypedBaseDiagnostics(string root)
    {
        var total = Volatile.Read(ref _ubTotal);
        var constTotal = Volatile.Read(ref _ubConstTotal);
        var constKnown = Volatile.Read(ref _ubConstKnownTotal);
        Logger.InfoNewline(
            $"[IlRecoverySafe][ub] untyped-base memory loads: total={total}, terminal-const-addr={constTotal}, " +
            $"of which known-metadata-global={constKnown} ({KnownPct(constKnown, constTotal)})",
            "IlRecoverySafe");

        foreach (var (chain, count) in _ubChain.OrderByDescending(kv => kv.Value).Take(25))
            Logger.InfoNewline($"[IlRecoverySafe][ub]   x{count}\t{chain}", "IlRecoverySafe");

        try
        {
            var lines = new List<string> { "chain\tcount" };
            lines.AddRange(_ubChain.OrderByDescending(kv => kv.Value).Select(kv => $"{kv.Key}\t{kv.Value}"));
            lines.Add("--- terminal const addr (addr | count | known_metadata_global) ---");
            lines.AddRange(_ubConstAddr.OrderByDescending(kv => kv.Value).Take(40)
                .Select(kv => $"{kv.Key}\t{kv.Value}\t{(_ubConstAddrKnown.ContainsKey(kv.Key) ? 1 : 0)}"));
            var path = Path.Combine(root, "dll_il_recovery_safe.untypedbase.tsv");
            File.WriteAllLines(path, lines);
            Logger.InfoNewline($"[IlRecoverySafe] untypedbase: {path}", "IlRecoverySafe");
        }
        catch (Exception e)
        {
            Logger.ErrorNewline($"[IlRecoverySafe] failed to write untypedbase: {e.Message}", "IlRecoverySafe");
        }
    }

    private void ReportGuardRemoverDiagnostics(string root)
    {

        var diags = Cpp2IL.Core.Analysis.MetadataInitGuardRemover.Diagnostics;

        var sb = new System.Text.StringBuilder();
        sb.AppendLine("key\tcount");
        foreach (var (key, count) in diags.OrderByDescending(kv => kv.Value))
            sb.AppendLine($"{key}\t{count}");

        sb.AppendLine("--- guard shape samples (as seen by TryRemoveGuard) ---");
        foreach (var sample in Cpp2IL.Core.Analysis.MetadataInitGuardRemover.GuardShapeSamples.Take(16))
            sb.AppendLine(sample);

        sb.AppendLine("--- flag-test guards that failed to excise ---");
        foreach (var sample in Cpp2IL.Core.Analysis.MetadataInitGuardRemover.GuardFailureSamples.Take(12))
            sb.AppendLine(sample);

        foreach (var (key, count) in diags.OrderByDescending(kv => kv.Value).Take(30))
            Logger.InfoNewline($"[IlRecoverySafe][guard]   x{count}\t{key}", "IlRecoverySafe");

        try
        {
            var path = Path.Combine(root, "dll_il_recovery_safe.guarddiag.tsv");
            File.WriteAllText(path, sb.ToString());
            Logger.InfoNewline($"[IlRecoverySafe] guarddiag: {path}", "IlRecoverySafe");
        }
        catch (Exception e)
        {
            Logger.ErrorNewline($"[IlRecoverySafe] failed to write guarddiag: {e.Message}", "IlRecoverySafe");
        }
    }

    /// <summary>
    /// Writes the static-field propagation histogram (see LocalVariables.StaticFieldDiag).
    /// Motivation: an ISIL dump showed 82 accesses to [..+0xB8] (static_fields) and ZERO resolutions
    /// to a FieldReference across 40 sampled methods, i.e. static field reads never become ldsfld.
    /// These counters say which guard rejects them - evidence before changing behaviour.
    /// </summary>
    private void ReportStaticFieldDiagnostics(string root)
    {
        var diags = Cpp2IL.Core.Analysis.LocalVariables.StaticFieldDiag;
        if (diags.IsEmpty)
            return;

        var sb = new System.Text.StringBuilder();
        sb.AppendLine("key\tcount");
        foreach (var (key, count) in diags.OrderByDescending(kv => kv.Value))
            sb.AppendLine($"{key}\t{count}");

        foreach (var (key, count) in diags.OrderByDescending(kv => kv.Value).Take(12))
            Logger.InfoNewline($"[IlRecoverySafe][sf]   x{count}\t{key}", "IlRecoverySafe");

        try
        {
            var path = Path.Combine(root, "dll_il_recovery_safe.sfdiag.tsv");
            File.WriteAllText(path, sb.ToString());
            Logger.InfoNewline($"[IlRecoverySafe] sfdiag: {path}", "IlRecoverySafe");
        }
        catch (Exception e)
        {
            Logger.ErrorNewline($"[IlRecoverySafe] failed to write sfdiag: {e.Message}", "IlRecoverySafe");
        }
    }

    private static string KnownPct(int known, int total)
        => total == 0 ? "n/a" : $"{100.0 * known / total:F1}%";

    private void ReportMethodNotFoundDiagnostics(string root)
    {
        var mb = Volatile.Read(ref _mnfInMethodsByAddress);
        var gi = Volatile.Read(ref _mnfInGenericImpl);
        var kf = Volatile.Read(ref _mnfInKeyFunctions);
        var nk = Volatile.Read(ref _mnfNearKnown);
        var uk = Volatile.Read(ref _mnfUnknown);
        Logger.InfoNewline(
            $"[IlRecoverySafe][mnf] Method-not-found totals: inMethodsByAddress={mb}, " +
            $"genericKnownButNotRegistered={gi}, keyFunction={kf}, nearKnown={nk}, unknown={uk}",
            "IlRecoverySafe");

        foreach (var (cls, count) in _mnfClass.OrderByDescending(kv => kv.Value))
            Logger.InfoNewline($"[IlRecoverySafe][mnf]   {cls}: {count}", "IlRecoverySafe");

        try
        {
            var lines = new List<string> { "class\tcount" };
            lines.AddRange(_mnfClass.OrderByDescending(kv => kv.Value).Select(kv => $"{kv.Key}\t{kv.Value}"));
            var topUnresolved = _mnfUnresolved.OrderByDescending(kv => kv.Value).Take(40)
                .Select(kv => $"0x{kv.Key:X}\t{kv.Value}");
            lines.AddRange(topUnresolved);
            lines.Add("--- in MethodsByAddress (addr | totalCandidates | sample) ---");
            lines.AddRange(_mnfInMba.OrderByDescending(kv => int.Parse(kv.Value.Split('\t')[0])).Take(15)
                .Select(kv => $"0x{kv.Key:X}\t{kv.Value}"));
            var path = Path.Combine(root, "dll_il_recovery_safe.mnfclassify.tsv");
            File.WriteAllLines(path, lines);
            Logger.InfoNewline($"[IlRecoverySafe] mnfclassify: {path}", "IlRecoverySafe");
        }
        catch (Exception e)
        {
            Logger.ErrorNewline($"[IlRecoverySafe] failed to write mnfclassify: {e.Message}", "IlRecoverySafe");
        }
    }
}
