#!/usr/bin/env python3
"""Candidate small-footprint `FnSpec` synthesizer and zero-`sorry` Lean proof generator.

Consumes static AST / call-graph triage records from `scripts/triage_functions.py` together
with project-wide C99 declarations (`c_enum`, `c_global`, `c_struct`, `c_typedef`) and
synthesizes candidate step-indexed separation-logic specifications (`C99.Logic.FnSpec`)
and deterministic proof scripts across Tiers 0–3:

  - `CLASS_0_TRIVIAL`     : empty-heap `RetCanon` / `emp` specification discharged via
                            `c_accessor` / `c_auto_small` / `c_switch_leaf` (with enum
                            constant hypotheses when referenced).
  - `CLASS_1_ACCESSOR`    :
      * static global address (`&g`), array (`g`), or scalar/pointer (`FVal`) getters
        discharged via `c_global_get` / `c_accessor`;
      * single-struct field getters, null-guarded getters (`OptFObj`), and field setters
        (`sobj`) discharged via `c_accessor`;
      * pure-helper callers (calling only `CLASS_0_TRIVIAL` callees) discharged via
        `c_wrapper`.
  - `CLASS_2_WRAPPER`     :
      * direct, unused-opaque, and null-guarded `free` wrappers (`freeSpec` / `orNull`)
        discharged via `c_free_wrap`;
      * thin `malloc` wrappers (`mallocSpec` / `heapBlock`) discharged via `c_call_forward`;
      * bottom-up forwarding and chained wrappers over already-specified `CLASS_0..2`
        callees discharged via `c_wrapper`.
  - `CLASS_3_SIMPLE_LOOP` :
      * bounded prefix fill (`arr` + `PrefixEq`) discharged via `c_loop_buf_fill`;
      * bounded prefix copy (`arr` + `FArr` + `PrefixInit`) discharged via `c_loop_buf_copy`;
      * counted read-only array/byte scan (`FArr`) discharged via `c_loop_counted_scan`;
      * NUL-terminated C-string scan (`CStr`) discharged via `c_loop_cstr_scan`.

Used by both `scripts/triage_functions.py scaffold` and `scripts/auto_prove.py`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
import re
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    import triage_functions as tf


@dataclass
class GlobalInfo:
    name: str
    raw_type: str
    is_array: bool
    array_len: int | None
    is_const: bool
    lean_cty: str
    scalar_kind: str | None  # e.g. ".int .i64", ".ptr", or None for aggregates/arrays


@dataclass
class StructFieldInfo:
    name: str
    raw_type: str
    lean_cty: str
    scalar_kind: str | None


@dataclass
class StructInfo:
    tag: str
    aliases: list[str]
    fields: list[StructFieldInfo]
    has_bitfield: bool = False
    has_nested_agg: bool = False
    is_union: bool = False


@dataclass
class ProjectDeclMeta:
    enums: dict[str, int] = field(default_factory=dict)
    enum_types: dict[str, bool] = field(default_factory=dict)  # enum tag -> isUnsigned
    globals: dict[str, GlobalInfo] = field(default_factory=dict)
    structs: dict[str, StructInfo] = field(default_factory=dict)
    typedefs: dict[str, str] = field(default_factory=dict)


@dataclass
class GeneratedSpec:
    fn_name: str
    tier: str
    pattern: str
    is_provable: bool
    uses_tags: bool
    spec_name: str
    body_thm: str
    fnvalid_thm: str
    tactic_name: str
    spec_code: str
    body_code: str
    fnvalid_code: str
    extra_imports: list[str] = field(default_factory=list)
    callee_deps: list[str] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)


_IDENT_RE = re.compile(r"\b[A-Za-z_][A-Za-z0-9_]*\b")
_INT_LIT_RE = re.compile(r"^[+-]?(?:0[xX][0-9A-Fa-f]+|\d+)$")


def sanitize_ident(name: str) -> str:
    s = re.sub(r"[^A-Za-z0-9_]", "_", name)
    if not s or s[0].isdigit():
        s = "u_" + s
    return s


def _strip_comments_minimal(text: str) -> str:
    # Remove Lean line comments (`-- ...`) and block comments (`/- ... -/`) and C comments (`/* ... */`)
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def _eval_int_const(expr: str, env: dict[str, int]) -> int | None:
    s = expr.strip()
    if not s:
        return None
    if _INT_LIT_RE.match(s):
        return int(s, 0)
    if s in env:
        return env[s]
    # Strip simple leading C integer casts like `(int)` / `(unsigned long)` / `(uint32_t)`
    s = re.sub(
        r"\(\s*(?:(?:signed|unsigned|short|long|int|char|size_t|uint\d+_t|int\d+_t)\s*)+\)",
        " ",
        s,
    )
    # Simple arithmetic over already-known enum constants / literals (e.g. `1 << 4`, `A + 1`)
    tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_]*|0[xX][0-9A-Fa-f]+|\d+|[()+\-*/|&^<>~]", s)
    if not tokens:
        return None
    rebuilt: list[str] = []
    for tok in tokens:
        if re.match(r"^[A-Za-z_]", tok):
            if tok not in env:
                return None
            rebuilt.append(str(env[tok]))
        else:
            rebuilt.append(tok)
    expr_py = " ".join(rebuilt).replace("< <", "<<").replace("> >", ">>").replace("/", "//")
    # Reject malformed adjacent parens/literals like `) (` or `1 (` that trigger Python SyntaxWarning
    if re.search(r"(?:\)|\d)\s*\(", expr_py):
        return None
    try:
        val = eval(expr_py, {"__builtins__": {}}, {})  # noqa: S307
        return int(val) if isinstance(val, int) else None
    except Exception:
        return None


def _parse_enum_body(body: str, enums: dict[str, int]) -> bool:
    """Parse `A = 0, B, C = -1` into `enums`; return `isUnsigned`."""
    cur = 0
    is_unsigned = True
    for raw_item in body.split(","):
        item = raw_item.strip()
        if not item:
            continue
        if "=" in item:
            lhs, rhs = item.split("=", 1)
            name = lhs.strip()
            val = _eval_int_const(rhs, enums)
            if val is None:
                continue
            cur = val
        else:
            name = item.strip()
        if not re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", name):
            continue
        enums[name] = cur
        if cur < 0:
            is_unsigned = False
        cur += 1
    return is_unsigned


def resolve_typedef(type_str: str, typedefs: dict[str, str], max_depth: int = 8) -> str:
    s = " ".join(type_str.split())
    for _ in range(max_depth):
        changed = False
        # Replace standalone typedef alias tokens (preserving const / * modifiers)
        parts = re.findall(r"[A-Za-z_][A-Za-z0-9_]*|\*|\[|\]|\d+", s)
        out: list[str] = []
        for idx, p in enumerate(parts):
            prev = parts[idx - 1] if idx > 0 else ""
            if prev in ("struct", "union", "enum"):
                out.append(p)
            elif p in typedefs and p != typedefs[p]:
                out.append(typedefs[p])
                changed = True
            else:
                out.append(p)
        s = " ".join(out)
        if not changed:
            break
    return s


def c_type_to_lean_cty(
    type_str: str,
    meta: ProjectDeclMeta,
) -> tuple[str, str | None]:
    """Map a C type string to `(lean_CTy_expr, optional_ScalarKind_expr)`.

    Returns e.g. `(".ptr (.const_ (.int .i8))", ".ptr")` or `(".int .u64", ".int .u64")`.
    """
    raw = " ".join(type_str.strip().split())
    if not raw:
        return ".void", None

    # Strip storage/function qualifiers
    raw = re.sub(r"\b(static|extern|inline|register|restrict|volatile|__restrict)\b", "", raw)
    raw = " ".join(raw.split())

    # Pointer handling: split trailing `*` (and optional trailing `const`)
    m_ptr = re.match(r"^(.*)\*\s*(const\s*)?$", raw)
    if m_ptr:
        base_str = m_ptr.group(1).strip()
        outer_const = bool(m_ptr.group(2))
        inner_cty, _ = c_type_to_lean_cty(base_str, meta)
        cty = f".ptr ({inner_cty})" if " " in inner_cty else f".ptr {inner_cty}"
        if outer_const:
            cty = f".const_ ({cty})"
        return cty, ".ptr"

    # Peel leading/trailing `const`
    is_const = False
    if re.search(r"\bconst\b", raw):
        is_const = True
        raw_nc = " ".join(re.sub(r"\bconst\b", "", raw).split())
    else:
        raw_nc = raw

    # Resolve typedefs (without losing pointer detection!)
    resolved = resolve_typedef(raw_nc, meta.typedefs)
    if "*" in resolved:
        cty, sk = c_type_to_lean_cty(resolved, meta)
        if is_const and not cty.startswith(".const_"):
            cty = f".const_ ({cty})"
        return cty, sk

    def wrap_const(cty_expr: str) -> str:
        if is_const:
            return f".const_ ({cty_expr})" if " " in cty_expr else f".const_ {cty_expr}"
        return cty_expr

    # Standard scalar integer types
    norm = " ".join(resolved.split())
    int_map: dict[str, str] = {
        "void": ".void",
        "char": ".int .i8",
        "signed char": ".int .i8",
        "int8_t": ".int .i8",
        "unsigned char": ".int .u8",
        "uint8_t": ".int .u8",
        "short": ".int .i16",
        "short int": ".int .i16",
        "signed short": ".int .i16",
        "signed short int": ".int .i16",
        "int16_t": ".int .i16",
        "unsigned short": ".int .u16",
        "unsigned short int": ".int .u16",
        "uint16_t": ".int .u16",
        "int": ".int .i32",
        "signed": ".int .i32",
        "signed int": ".int .i32",
        "int32_t": ".int .i32",
        "_Bool": ".int .i32",
        "bool": ".int .i32",
        "unsigned": ".int .u32",
        "unsigned int": ".int .u32",
        "uint32_t": ".int .u32",
        "long": ".int .i64",
        "long int": ".int .i64",
        "signed long": ".int .i64",
        "signed long int": ".int .i64",
        "long long": ".int .i64",
        "long long int": ".int .i64",
        "int64_t": ".int .i64",
        "ssize_t": ".int .i64",
        "ptrdiff_t": ".int .i64",
        "time_t": ".int .i64",
        "intptr_t": ".int .i64",
        "unsigned long": ".int .u64",
        "unsigned long int": ".int .u64",
        "unsigned long long": ".int .u64",
        "unsigned long long int": ".int .u64",
        "uint64_t": ".int .u64",
        "size_t": ".int .u64",
        "uintptr_t": ".int .u64",
    }
    if norm in int_map:
        base = int_map[norm]
        sk = None if base == ".void" else base
        return wrap_const(base), sk

    # Named struct / union / enum
    m_st = re.match(r"^struct\s+([A-Za-z_][A-Za-z0-9_]*)$", norm)
    if m_st:
        return wrap_const(f'.structTy "{m_st.group(1)}"'), None
    m_un = re.match(r"^union\s+([A-Za-z_][A-Za-z0-9_]*)$", norm)
    if m_un:
        return wrap_const(f'.unionTy "{m_un.group(1)}"'), None
    m_en = re.match(r"^enum\s+([A-Za-z_][A-Za-z0-9_]*)$", norm)
    if m_en:
        tag = m_en.group(1)
        is_u = meta.enum_types.get(tag, True)
        sk = ".int .u32" if is_u else ".int .i32"
        return wrap_const(f'.enumTy "{tag}" {"true" if is_u else "false"}'), sk

    # Enum typedef directly matching known enum tag
    if norm in meta.enum_types:
        is_u = meta.enum_types[norm]
        sk = ".int .u32" if is_u else ".int .i32"
        return wrap_const(f'.enumTy "{norm}" {"true" if is_u else "false"}'), sk

    # Struct/union typedef directly matching known aggregate
    if norm in meta.structs:
        si = meta.structs[norm]
        ctor = ".unionTy" if si.is_union else ".structTy"
        return wrap_const(f'{ctor} "{si.tag}"'), None

    return wrap_const(".void"), None


def _extract_balanced_brace_body(txt: str, open_brace_idx: int) -> tuple[str, int] | None:
    """Given the index of `{` in `txt`, return `(inner_body, close_brace_idx)` or None."""
    n = len(txt)
    if open_brace_idx >= n or txt[open_brace_idx] != "{":
        return None
    depth = 0
    i = open_brace_idx
    while i < n:
        ch = txt[i]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return txt[open_brace_idx + 1 : i], i
        i += 1
    return None


def _split_top_level_semicolons(body: str) -> list[str]:
    """Split a struct/union body at top-level `;` (brace depth 0)."""
    parts: list[str] = []
    start = 0
    depth = 0
    for idx, ch in enumerate(body):
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth = max(0, depth - 1)
        elif ch == ";" and depth == 0:
            parts.append(body[start:idx])
            start = idx + 1
    if start < len(body):
        parts.append(body[start:])
    return parts


def scan_project_decls(code_dir: Path) -> ProjectDeclMeta:
    """Scan all `*.h.lean` and `*.c.lean` files under `code_dir` for C99 declaration metadata."""
    meta = ProjectDeclMeta()
    files = sorted(code_dir.rglob("*.h.lean")) + sorted(code_dir.rglob("*.c.lean"))

    raw_texts: list[str] = []
    for f in files:
        try:
            raw_texts.append(_strip_comments_minimal(f.read_text(encoding="utf-8", errors="ignore")))
        except OSError:
            continue

    # Pass 1: enums and typedefs
    for txt in raw_texts:
        # `c_typedef enum [tag] { ... } alias;`
        for m in re.finditer(
            r"\bc_typedef\s+enum\s*([A-Za-z_][A-Za-z0-9_]*)?\s*\{([^}]*)\}\s*([A-Za-z_][A-Za-z0-9_]*)\s*;",
            txt,
            re.S,
        ):
            tag = m.group(1) or m.group(3)
            alias = m.group(3)
            is_u = _parse_enum_body(m.group(2), meta.enums)
            meta.enum_types[tag] = is_u
            meta.enum_types[alias] = is_u
            meta.typedefs[alias] = f"enum {tag}"

        # `c_enum [tag] { ... };`
        for m in re.finditer(
            r"\bc_enum\s*([A-Za-z_][A-Za-z0-9_]*)?\s*\{([^}]*)\}\s*;",
            txt,
            re.S,
        ):
            is_u = _parse_enum_body(m.group(2), meta.enums)
            if m.group(1):
                meta.enum_types[m.group(1)] = is_u

        # `c_typedef <target> <alias>;` (non-struct/non-enum/non-fnptr)
        for m in re.finditer(r"\bc_typedef\s+([^{};()]+?)\s+([A-Za-z_][A-Za-z0-9_]*)\s*;", txt):
            target = " ".join(m.group(1).split())
            alias = m.group(2)
            if alias not in meta.typedefs:
                meta.typedefs[alias] = target

    # Pass 2: structs & unions with balanced-brace scanning (handles nested anonymous aggregates!)
    for txt in raw_texts:
        # `c_struct tag { ... };` and `c_union tag { ... };`
        for m in re.finditer(r"\b(c_struct|c_union)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{", txt):
            is_u = m.group(1) == "c_union"
            tag = m.group(2)
            extracted = _extract_balanced_brace_body(txt, m.end() - 1)
            if extracted is None:
                continue
            body_str, close_idx = extracted
            tail = txt[close_idx + 1 : close_idx + 20].lstrip()
            if not tail.startswith(";"):
                continue
            fields, has_bf, has_agg = _parse_struct_fields(body_str, meta)
            si = StructInfo(
                tag=tag,
                aliases=[tag],
                fields=fields,
                has_bitfield=has_bf,
                has_nested_agg=has_agg,
                is_union=is_u,
            )
            meta.structs[tag] = si

        # `c_typedef struct|union [tag] { ... } alias;`
        for m in re.finditer(r"\bc_typedef\s+(struct|union)\s*([A-Za-z_][A-Za-z0-9_]*)?\s*\{", txt):
            is_u = m.group(1) == "union"
            extracted = _extract_balanced_brace_body(txt, m.end() - 1)
            if extracted is None:
                continue
            body_str, close_idx = extracted
            m_alias = re.match(r"\s*([A-Za-z_][A-Za-z0-9_]*)\s*;", txt[close_idx + 1 : close_idx + 120])
            if not m_alias:
                continue
            alias = m_alias.group(1)
            tag = m.group(2) or alias
            fields, has_bf, has_agg = _parse_struct_fields(body_str, meta)
            si = StructInfo(
                tag=tag,
                aliases=[tag, alias],
                fields=fields,
                has_bitfield=has_bf,
                has_nested_agg=has_agg,
                is_union=is_u,
            )
            meta.structs[tag] = si
            meta.structs[alias] = si
            meta.typedefs[alias] = f"{'union' if is_u else 'struct'} {tag}"

    # Link struct/union typedef aliases (`c_typedef struct foo bar;` / `c_typedef union foo bar;`)
    for alias, target in list(meta.typedefs.items()):
        m_st = re.match(r"^(?:struct|union)\s+([A-Za-z_][A-Za-z0-9_]*)$", target)
        if m_st and m_st.group(1) in meta.structs:
            si = meta.structs[m_st.group(1)]
            if alias not in si.aliases:
                si.aliases.append(alias)
            meta.structs[alias] = si

    # Pass 3: `c_global ...` declarations
    for txt in raw_texts:
        for m in re.finditer(r"\bc_global\s+([^=;{}]+?)(?:\s*=|;)", txt):
            decl = " ".join(m.group(1).split())
            ginfo = _parse_global_decl(decl, meta)
            if ginfo is not None:
                meta.globals[ginfo.name] = ginfo

    return meta


def _parse_struct_fields(
    body: str,
    meta: ProjectDeclMeta,
) -> tuple[list[StructFieldInfo], bool, bool]:
    fields: list[StructFieldInfo] = []
    has_bf = False
    has_agg = False
    for raw_stmt in _split_top_level_semicolons(body):
        stmt = " ".join(raw_stmt.split())
        if not stmt:
            continue
        if "{" in stmt or "}" in stmt:  # nested anonymous struct/union field
            has_agg = True
            continue
        if ":" in stmt:
            has_bf = True
            continue
        if "(" in stmt:  # function pointer field
            has_agg = True
            continue
        if "[" in stmt:  # embedded array field
            has_agg = True
            continue
        m = re.match(r"^(.*?)([A-Za-z_][A-Za-z0-9_]*)$", stmt)
        if not m:
            continue
        raw_ty = m.group(1).strip()
        fname = m.group(2)
        cty, sk = c_type_to_lean_cty(raw_ty, meta)
        if sk is None:
            has_agg = True
        fields.append(StructFieldInfo(name=fname, raw_type=raw_ty, lean_cty=cty, scalar_kind=sk))
    return fields, has_bf, has_agg


def _parse_global_decl(decl: str, meta: ProjectDeclMeta) -> GlobalInfo | None:
    is_const = bool(re.search(r"\bconst\b", decl))
    # Array global: `... name[N]` or `... name[]`
    m_arr = re.match(r"^(.*?)([A-Za-z_][A-Za-z0-9_]*)\s*\[\s*(\d*)\s*\]$", decl)
    if m_arr:
        raw_ty = m_arr.group(1).strip()
        name = m_arr.group(2)
        arr_len = int(m_arr.group(3)) if m_arr.group(3) else None
        el_cty, _ = c_type_to_lean_cty(raw_ty, meta)
        len_expr = f"(some {arr_len})" if arr_len is not None else "none"
        lean_cty = f".array ({el_cty}) {len_expr}"
        return GlobalInfo(
            name=name,
            raw_type=raw_ty,
            is_array=True,
            array_len=arr_len,
            is_const=is_const,
            lean_cty=lean_cty,
            scalar_kind=None,
        )
    # Scalar / pointer / struct global: `... name`
    m_var = re.match(r"^(.*?)([A-Za-z_][A-Za-z0-9_]*)$", decl)
    if not m_var:
        return None
    raw_ty = m_var.group(1).strip()
    name = m_var.group(2)
    lean_cty, sk = c_type_to_lean_cty(raw_ty, meta)
    return GlobalInfo(
        name=name,
        raw_type=raw_ty,
        is_array=False,
        array_len=None,
        is_const=is_const,
        lean_cty=lean_cty,
        scalar_kind=sk,
    )


def _extract_fn_local_statics(body: str, meta: ProjectDeclMeta) -> list[GlobalInfo]:
    """Detect function-local `static <type> <name> = ...;` declarations inside a function body."""
    res: list[GlobalInfo] = []
    for m in re.finditer(r"\bstatic\s+([^=;{}]+?)\s*=", body):
        decl = " ".join(m.group(1).split())
        g = _parse_global_decl(decl, meta)
        if g is not None:
            res.append(g)
    return res


def _referenced_enum_consts(body: str, meta: ProjectDeclMeta) -> list[tuple[str, int]]:
    """Return enum constants referenced as expressions (excluding `case E:` switch labels)."""
    # Strip `case <ident>:` labels since C99.DSL resolves switch case constants at elaboration time.
    no_case = re.sub(r"\bcase\s+[A-Za-z_][A-Za-z0-9_]*\s*:", " ", body)
    # Strip string literals
    no_str = re.sub(r'"(?:\\.|[^"\\])*"', " ", no_case)
    seen: set[str] = set()
    out: list[tuple[str, int]] = []
    for tok in _IDENT_RE.findall(no_str):
        if tok in meta.enums and tok not in seen:
            seen.add(tok)
            out.append((tok, meta.enums[tok]))
    return out


def _fn_sym(fn: "tf.FnRecord", qualified: bool = False) -> str:
    base = f"{fn.tu_name}_fn_{fn.name}"
    if qualified and fn.namespace:
        return f"{fn.namespace}.{base}"
    return base


def _needs_extra_heartbeats(fn: "tf.FnRecord") -> bool:
    return (
        fn.features.loc >= 6
        or fn.features.switch_arms >= 8
        or ">>" in fn.body
        or "<<" in fn.body
        or fn.tier in ("CLASS_2_WRAPPER", "CLASS_3_SIMPLE_LOOP")
    )


def _hb_prefix(fn: "tf.FnRecord", mult: int = 1) -> str:
    if _needs_extra_heartbeats(fn) or mult > 1:
        budget = 2000000 if (fn.features.switch_arms >= 20 or mult > 1) else 1000000
        return f"set_option maxHeartbeats {budget} in\n"
    return ""


def _render_enum_hyps(fn_name: str, enum_refs: list[tuple[str, int]]) -> list[str]:
    hyps: list[str] = []
    for ename, eval_int in enum_refs:
        eid = sanitize_ident(ename)
        hyps.append(f'    (_hlook_{eid} : (prog.fnStatics "{fn_name}" ++ prog.globalEnv).lookup "{ename}" = none)')
        val_str = f"({eval_int})" if eval_int < 0 else str(eval_int)
        hyps.append(f'    (_henum_{eid} : enumConst? prog.tags "{ename}" = some {val_str})')
    return hyps


def _render_global_hyps(
    fn_name: str,
    body: str,
    globals_list: list[GlobalInfo],
) -> tuple[list[str], bool]:
    """Build lookup + optional `FVal` / `Canon` hypotheses for globals accessed by `fn_name`.

    Returns `(hyps, ok)` where `ok` is False if a global has an unsupported/unknown scalar kind
    when read by value.
    """
    hyps: list[str] = []
    for g in globals_list:
        gid = sanitize_ident(g.name)
        addr_only = bool(re.search(rf"&\s*{re.escape(g.name)}\b", body)) and not bool(
            re.search(rf"(?<!&)\b{re.escape(g.name)}\b", re.sub(rf"&\s*{re.escape(g.name)}\b", "", body))
        )
        if addr_only:
            hyps.append(f"    {{b_{gid} : BlockId}} {{ty_{gid} : CTy}}")
            hyps.append(
                f'    (_hlook_{gid} : (prog.fnStatics "{fn_name}" ++ prog.globalEnv).lookup "{g.name}" = some (b_{gid}, ty_{gid}))'
            )
        elif g.is_array:
            hyps.append(f"    {{b_{gid} : BlockId}}")
            hyps.append(
                f'    (_hlook_{gid} : (prog.fnStatics "{fn_name}" ++ prog.globalEnv).lookup "{g.name}" = some (b_{gid}, {g.lean_cty}))'
            )
        else:
            if g.scalar_kind is None:
                return [], False
            hyps.append(f"    {{b_{gid} : BlockId}} {{v_{gid} : Val}}")
            hyps.append(
                f'    (_hlook_{gid} : (prog.fnStatics "{fn_name}" ++ prog.globalEnv).lookup "{g.name}" = some (b_{gid}, {g.lean_cty}))'
            )
            hyps.append(f"    (_hval_{gid} : FVal prog.tags G b_{gid} ({g.lean_cty}) v_{gid})")
            hyps.append(f"    (_hcan_{gid} : Canon ({g.scalar_kind}) v_{gid})")
    return hyps, True


def _render_callee_hyps(
    caller_name: str,
    callees: list[tuple[str, str, str, str]],
) -> list[str]:
    """Emit `FnValid` + lookup/enum/proto hypotheses for each callee.

    Each tuple is `(callee_c_name, spec_expr, ret_ty_expr, param_tys_expr)`.
    """
    hyps: list[str] = []
    for cname, spec_expr, ret_ty_expr, param_tys_expr in callees:
        cid = sanitize_ident(cname)
        hyps.append(f'    (_hfn_{cid} : FnValid prog cfg ext G n "{cname}" {spec_expr})')
        hyps.append(f'    (_hlook_{cid} : (prog.fnStatics "{caller_name}" ++ prog.globalEnv).lookup "{cname}" = none)')
        hyps.append(f'    (_henum_{cid} : enumConst? prog.tags "{cname}" = none)')
        hyps.append(f'    (_hproto_{cid} : prog.fnProtos "{cname}" = some ({ret_ty_expr}, {param_tys_expr}, false))')
    return hyps


def _can_emit_fnvalid_export(has_fnvalid_dep: bool) -> bool:
    return not has_fnvalid_dep


def _writes_global(body: str, gname: str) -> bool:
    """Return True if `body` mutates the global variable `gname`."""
    assign_op = r"(?:[+\-*/%&|^]|<<|>>)?=(?!=)"
    return bool(
        re.search(rf"(?<!->)(?<!\.)\b{re.escape(gname)}\s*{assign_op}", body)
        or re.search(rf"(?:\+\+|--)\s*{re.escape(gname)}\b|\b{re.escape(gname)}\s*(?:\+\+|--)", body)
    )


def _returns_only_string_literals(fn: "tf.FnRecord") -> bool:
    """Return True if `fn` returns `const char *` / `char *` and EVERY `return` returns a string literal."""
    if not re.match(r"^(?:const\s+)?char\s*\*$", " ".join(fn.ret_type.split())):
        return False
    rets = re.findall(r"\breturn\s+([^;]+);", fn.body)
    if not rets:
        return False
    return all(re.match(r'^"(?:\\.|[^"\\])*"$', r.strip()) for r in rets)


def synthesize_fn_spec(
    fn: "tf.FnRecord",
    meta: ProjectDeclMeta,
    known_specs: dict[str, GeneratedSpec],
    all_fns: dict[str, "tf.FnRecord"],
    *,
    prefer_ret_canon: bool = True,
    compat_c0_tactics: bool = False,
    engine: str = "seplogic",
) -> GeneratedSpec:
    """Synthesize a candidate `FnSpec`/`PCMFnSpec` + zero-`sorry` Lean proof (or structured template)
    for a single triaged function `fn`."""
    if engine == "pcm":
        return _synthesize_fn_spec_pcm(fn, meta, known_specs, all_fns)

    sym = _fn_sym(fn)
    ident = sanitize_ident(fn.name)
    spec_name = f"{ident}AutoSpec"
    body_thm = f"{ident}_auto_body"
    fnvalid_thm = f"{ident}_auto_fnValid"
    enum_refs = _referenced_enum_consts(fn.body, meta)
    local_statics = _extract_fn_local_statics(fn.body, meta)

    # ------------------------------------------------------------------
    # CLASS_0_TRIVIAL: pure leaves & switches
    # ------------------------------------------------------------------
    if fn.tier == "CLASS_0_TRIVIAL":
        # Check for function-local static variables (e.g., Zstd `ERR_getErrorString`)
        if local_statics:
            ghyps, gok = _render_global_hyps(fn.name, fn.body, local_statics)
            if gok:
                ehyps = _render_enum_hyps(fn.name, enum_refs)
                spec_code = "\n".join([
                    f"/-- Small-footprint specification for `{fn.name}` (`CLASS_0_TRIVIAL` + static local). -/",
                    f"def {spec_name} : FnSpec where",
                    f"  paramTys := {sym}.params.map (·.ty)",
                    f"  retTy := {sym}.retTy",
                    f"  pre := fun _ _ => emp",
                    f"  post := fun _ _ rv => hpure (RetCanon {sym}.retTy rv)",
                ])
                all_hyps = ehyps + ghyps
                hyp_block = ("\n" + "\n".join(all_hyps)) if all_hyps else ""
                tactic = "c_enter_atoms\n  repeat (any_goals (first | c_struct_step | c_small_step))\n  all_goals c_struct_exit"
                body_code = "\n".join([
                    f"{_hb_prefix(fn, mult=2)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                    f"    {{G : PMem}} {{n : Nat}}{hyp_block} :",
                    f'    BodyValid prog cfg ext G n "{fn.name}" {sym} {spec_name} := by',
                    f"  {tactic}",
                ])
                return GeneratedSpec(
                    fn_name=fn.name,
                    tier=fn.tier,
                    pattern="c0_switch_static" if fn.features.has_switch else "c0_static",
                    is_provable=True,
                    uses_tags=False,
                    spec_name=spec_name,
                    body_thm=body_thm,
                    fnvalid_thm=fnvalid_thm,
                    tactic_name="c_struct_step+c_small_step",
                    spec_code=spec_code,
                    body_code=body_code,
                    fnvalid_code="",
                    notes=["switch/leaf with function-local static constant"],
                )

        ehyps = _render_enum_hyps(fn.name, enum_refs)
        use_ret_canon = prefer_ret_canon and not compat_c0_tactics
        if use_ret_canon:
            post_line = f"  post := fun _ _ rv => hpure (RetCanon {sym}.retTy rv)"
            if fn.features.has_switch:
                tactic_name = "c_switch_leaf+c_struct_exit"
                tactic_body = "c_enter_atoms\n  repeat (any_goals (first | c_struct_step | c_small_step))\n  all_goals c_struct_exit"
            else:
                tactic_name = "c_accessor"
                tactic_body = "c_accessor"
        else:
            post_line = "  post := fun _ _ _ => emp"
            tactic_name = "c_switch_leaf" if fn.features.has_switch else "c_auto_small"
            tactic_body = tactic_name

        spec_code = "\n".join([
            f"/-- Small-footprint specification for `{fn.name}` (`CLASS_0_TRIVIAL`). -/",
            f"def {spec_name} : FnSpec where",
            f"  paramTys := {sym}.params.map (·.ty)",
            f"  retTy := {sym}.retTy",
            f"  pre := fun _ _ => emp",
            post_line,
        ])
        hyp_block = ("\n" + "\n".join(ehyps)) if ehyps else ""
        body_code = "\n".join([
            f"{_hb_prefix(fn)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
            f"    {{G : PMem}} {{n : Nat}}{hyp_block} :",
            f'    BodyValid prog cfg ext G n "{fn.name}" {sym} {spec_name} := by',
            f"  {tactic_body}",
        ])
        fnvalid_code = ""
        if not ehyps:
            fnvalid_code = "\n".join([
                f"theorem {fnvalid_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                f"    {{G : PMem}} {{n : Nat}}",
                f'    (hfn : prog.fns "{fn.name}" = some {sym}) :',
                f'    FnValid prog cfg ext G n "{fn.name}" {spec_name} :=',
                f"  FnValid.ofBody hfn ⟨rfl, rfl, rfl⟩ (fun i => {body_thm} (n := i)) n",
            ])
        return GeneratedSpec(
            fn_name=fn.name,
            tier=fn.tier,
            pattern="c0_switch" if fn.features.has_switch else "c0_leaf",
            is_provable=True,
            uses_tags=False,
            spec_name=spec_name,
            body_thm=body_thm,
            fnvalid_thm=fnvalid_thm,
            tactic_name=tactic_name,
            spec_code=spec_code,
            body_code=body_code,
            fnvalid_code=fnvalid_code,
            notes=["pure leaf with empty-heap specification"],
        )

    # ------------------------------------------------------------------
    # CLASS_1_ACCESSOR: global getters, pure-helper callers, struct accessors
    # ------------------------------------------------------------------
    if fn.tier == "CLASS_1_ACCESSOR":
        # Sub-pattern 1a/1b: static global getter (no pointer deref, no pointer write, no global write, no calls)
        if (
            fn.features.uses_globals
            and not fn.features.has_ptr_deref
            and not fn.features.has_ptr_write
            and not any(_writes_global(fn.body, gname) for gname in fn.features.uses_globals)
            and not fn.internal_calls
            and not fn.external_calls
        ):
            g_infos: list[GlobalInfo] = []
            all_found = True
            for gname in fn.features.uses_globals:
                if gname in meta.globals:
                    g_infos.append(meta.globals[gname])
                else:
                    all_found = False
                    break
            if all_found and g_infos:
                ghyps, gok = _render_global_hyps(fn.name, fn.body, g_infos)
                if gok:
                    ehyps = _render_enum_hyps(fn.name, enum_refs)
                    all_hyps = ehyps + ghyps
                    hyp_block = "\n" + "\n".join(all_hyps)
                    spec_code = "\n".join([
                        f"/-- Small-footprint global-accessor specification for `{fn.name}` (`CLASS_1_ACCESSOR`). -/",
                        f"def {spec_name} : FnSpec where",
                        f"  paramTys := {sym}.params.map (·.ty)",
                        f"  retTy := {sym}.retTy",
                        f"  pre := fun _ _ => emp",
                        f"  post := fun _ _ rv => hpure (RetCanon {sym}.retTy rv)",
                    ])
                    body_code = "\n".join([
                        f"{_hb_prefix(fn)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                        f"    {{G : PMem}} {{n : Nat}}{hyp_block} :",
                        f'    BodyValid prog cfg ext G n "{fn.name}" {sym} {spec_name} := by',
                        f"  c_global_get",
                    ])
                    return GeneratedSpec(
                        fn_name=fn.name,
                        tier=fn.tier,
                        pattern="c1_global_get",
                        is_provable=True,
                        uses_tags=False,
                        spec_name=spec_name,
                        body_thm=body_thm,
                        fnvalid_thm=fnvalid_thm,
                        tactic_name="c_global_get",
                        spec_code=spec_code,
                        body_code=body_code,
                        fnvalid_code="",
                        notes=[f"reads/addresses static global(s): {', '.join(g.name for g in g_infos)}"],
                    )

        # Sub-pattern 1c: Class 1 function calling ONLY empty-heap Class 0 internal callees
        if (
            fn.internal_calls
            and not fn.external_calls
            and not fn.features.has_ptr_deref
            and not fn.features.has_ptr_write
            and not fn.features.uses_globals
        ):
            res = _try_synth_empty_call_forward(fn, meta, known_specs, all_fns, enum_refs)
            if res is not None:
                return res

        # Sub-pattern 1d: Single-struct field getter / null-guarded getter / field setter
        if (
            not fn.internal_calls
            and not fn.external_calls
            and not fn.features.uses_globals
            and fn.features.has_ptr_deref
        ):
            res = _try_synth_struct_accessor(fn, meta, enum_refs)
            if res is not None:
                return res

    # ------------------------------------------------------------------
    # CLASS_2_WRAPPER: free/malloc thin wrappers & bottom-up forwarders
    # ------------------------------------------------------------------
    if fn.tier == "CLASS_2_WRAPPER":
        # Sub-pattern 2a: `free` wrapper (`idn2_free`, `BrotliDefaultFreeFunc`, `psl_free_string`)
        if fn.external_calls == ["free"] and not fn.internal_calls and not fn.features.uses_globals:
            res = _try_synth_free_wrapper(fn)
            if res is not None:
                return res

        # Sub-pattern 2b: thin `malloc` wrapper (`BrotliDefaultAllocFunc`)
        if fn.external_calls == ["malloc"] and not fn.internal_calls and not fn.features.uses_globals:
            res = _try_synth_malloc_wrapper(fn)
            if res is not None:
                return res

        # Sub-pattern 2c: Forwarding / chained wrapper over already-specified empty-heap callees
        if (
            fn.internal_calls
            and not fn.external_calls
            and not fn.features.has_ptr_deref
            and not fn.features.has_ptr_write
            and not fn.features.uses_globals
        ):
            res = _try_synth_empty_call_forward(fn, meta, known_specs, all_fns, enum_refs)
            if res is not None:
                return res

    # ------------------------------------------------------------------
    # CLASS_3_SIMPLE_LOOP: fill, copy, counted scan, NUL-terminated CStr scan
    # ------------------------------------------------------------------
    if fn.tier == "CLASS_3_SIMPLE_LOOP" and not fn.internal_calls and not fn.external_calls and not fn.features.uses_globals:
        res = _try_synth_simple_loop(fn, meta, enum_refs)
        if res is not None:
            return res

    # Fallback: structured template comment (zero `sorry`, compiles cleanly in scaffold)
    return _make_template(fn)


def _try_synth_empty_call_forward(
    fn: "tf.FnRecord",
    meta: ProjectDeclMeta,
    known_specs: dict[str, GeneratedSpec],
    all_fns: dict[str, "tf.FnRecord"],
    enum_refs: list[tuple[str, int]],
) -> GeneratedSpec | None:
    """Synthesize a `c_wrapper` proof for a function whose callees all have empty-heap specs."""
    callees_info: list[tuple[str, str, str, str]] = []
    extra_imports: list[str] = []
    callee_deps: list[str] = []

    for cname in fn.internal_calls:
        c_rec = all_fns.get(cname)
        if c_rec is None:
            return None
        c_gen = known_specs.get(cname)
        if c_gen is None or not c_gen.is_provable or c_gen.uses_tags:
            return None
        # Only compose empty-heap specs automatically here
        if not (c_gen.pattern.startswith("c0_") or c_gen.pattern in ("c1_global_get", "c1_call_c0", "c2_call_forward")):
            return None
        callee_deps.append(cname)
        if c_rec.file == fn.file:
            spec_expr = c_gen.spec_name
            c_sym = _fn_sym(c_rec)
        else:
            # Cross-TU callee: import callee's `.c.lean` module and reference an inline equivalent spec
            if c_rec.lean_module and c_rec.lean_module not in extra_imports:
                extra_imports.append(c_rec.lean_module)
            c_sym = _fn_sym(c_rec, qualified=True)
            spec_expr = (
                f"({{ paramTys := {c_sym}.params.map (·.ty), retTy := {c_sym}.retTy, "
                f"pre := fun _ _ => emp, post := fun _ _ rv => hpure (RetCanon {c_sym}.retTy rv) }} : FnSpec)"
            )
        callees_info.append((cname, spec_expr, f"{c_sym}.retTy", f"{c_sym}.params.map (·.ty)"))

    sym = _fn_sym(fn)
    ident = sanitize_ident(fn.name)
    spec_name = f"{ident}AutoSpec"
    body_thm = f"{ident}_auto_body"
    fnvalid_thm = f"{ident}_auto_fnValid"

    spec_code = "\n".join([
        f"/-- Small-footprint forwarding specification for `{fn.name}` (`{fn.tier}`). -/",
        f"def {spec_name} : FnSpec where",
        f"  paramTys := {sym}.params.map (·.ty)",
        f"  retTy := {sym}.retTy",
        f"  pre := fun _ _ => emp",
        f"  post := fun _ _ rv => hpure (RetCanon {sym}.retTy rv)",
    ])
    ehyps = _render_enum_hyps(fn.name, enum_refs)
    chyps = _render_callee_hyps(fn.name, callees_info)
    hyp_block = "\n" + "\n".join(ehyps + chyps)
    body_code = "\n".join([
        f"{_hb_prefix(fn)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
        f"    {{G : PMem}} {{n : Nat}}{hyp_block} :",
        f'    BodyValid prog cfg ext G n "{fn.name}" {sym} {spec_name} := by',
        f"  c_wrapper",
    ])
    pattern = "c1_call_c0" if fn.tier == "CLASS_1_ACCESSOR" else "c2_call_forward"
    return GeneratedSpec(
        fn_name=fn.name,
        tier=fn.tier,
        pattern=pattern,
        is_provable=True,
        uses_tags=False,
        spec_name=spec_name,
        body_thm=body_thm,
        fnvalid_thm=fnvalid_thm,
        tactic_name="c_wrapper",
        spec_code=spec_code,
        body_code=body_code,
        fnvalid_code="",
        extra_imports=extra_imports,
        callee_deps=callee_deps,
        notes=[f"composes callee specs: {', '.join(callee_deps)}"],
    )


def _try_synth_free_wrapper(fn: "tf.FnRecord") -> GeneratedSpec | None:
    """Synthesize a `c_free_wrap` proof for a direct, null-guarded, or unused-opaque `free` wrapper."""
    if fn.ret_type.strip() != "void":
        return None
    m_call = re.search(r"\bfree\s*\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)", fn.body)
    if not m_call:
        return None
    freed_param = m_call.group(1)
    pnames = [p.name for p in fn.params]
    if freed_param not in pnames:
        return None
    freed_idx = pnames.index(freed_param)

    sym = _fn_sym(fn)
    ident = sanitize_ident(fn.name)
    spec_name = f"{ident}AutoSpec"
    body_thm = f"{ident}_auto_body"
    fnvalid_thm = f"{ident}_auto_fnValid"

    if len(fn.params) == 1:
        spec_code = "\n".join([
            f"/-- Small-footprint `free`-wrapper specification for `{fn.name}` (`CLASS_2_WRAPPER`). -/",
            f"def {spec_name} : FnSpec where",
            f"  paramTys := {sym}.params.map (·.ty)",
            f"  retTy := {sym}.retTy",
            f"  pre := freeSpec.pre",
            f"  post := freeSpec.post",
        ])
    elif len(fn.params) == 2:
        if freed_idx == 1:
            args_expr = "[g.1, g.2.1]"
            target_g = "g.2.1"
        else:
            args_expr = "[g.2.1, g.1]"
            target_g = "g.2.1"
        spec_code = "\n".join([
            f"/-- Small-footprint `free`-wrapper specification for `{fn.name}` (`CLASS_2_WRAPPER`). -/",
            f"def {spec_name} : FnSpec where",
            f"  paramTys := {sym}.params.map (·.ty)",
            f"  retTy := {sym}.retTy",
            f"  ghost := Val × Val × BlockId × Nat",
            f"  pre := fun g args h =>",
            f"    args = {args_expr} ∧ orNull {target_g} (.ptr g.2.2.1 0) (heapBlock g.2.2.1 g.2.2.2) h",
            f"  post := fun _ _ rv h => rv = .void ∧ h = PMem.empty",
        ])
    else:
        return None

    chyps = _render_callee_hyps(fn.name, [("free", "freeSpec", ".void", "[.ptr .void]")])
    hyp_block = "\n" + "\n".join(chyps)
    body_code = "\n".join([
        f"{_hb_prefix(fn)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
        f"    {{G : PMem}} {{n : Nat}}{hyp_block} :",
        f'    BodyValid prog cfg ext G n "{fn.name}" {sym} {spec_name} := by',
        f"  c_free_wrap",
    ])
    return GeneratedSpec(
        fn_name=fn.name,
        tier=fn.tier,
        pattern="c2_free_wrap",
        is_provable=True,
        uses_tags=False,
        spec_name=spec_name,
        body_thm=body_thm,
        fnvalid_thm=fnvalid_thm,
        tactic_name="c_free_wrap",
        spec_code=spec_code,
        body_code=body_code,
        fnvalid_code="",
        notes=[f"deallocates parameter `{freed_param}` via `freeSpec`"],
    )


def _try_synth_malloc_wrapper(fn: "tf.FnRecord") -> GeneratedSpec | None:
    """Synthesize a `c_call_forward` proof for a thin `malloc` wrapper (e.g. `BrotliDefaultAllocFunc`)."""
    if "*" not in fn.ret_type:
        return None
    m_call = re.search(r"\breturn\s+malloc\s*\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)", fn.body)
    if not m_call:
        return None
    sz_param = m_call.group(1)
    pnames = [p.name for p in fn.params]
    if sz_param not in pnames:
        return None
    sz_idx = pnames.index(sz_param)

    sym = _fn_sym(fn)
    ident = sanitize_ident(fn.name)
    spec_name = f"{ident}AutoSpec"
    body_thm = f"{ident}_auto_body"
    fnvalid_thm = f"{ident}_auto_fnValid"

    if len(fn.params) == 1:
        spec_code = "\n".join([
            f"/-- Small-footprint `malloc`-wrapper specification for `{fn.name}` (`CLASS_2_WRAPPER`). -/",
            f"def {spec_name} : FnSpec where",
            f"  paramTys := {sym}.params.map (·.ty)",
            f"  retTy := {sym}.retTy",
            f"  ghost := BitVec 64",
            f"  pre := fun g args => hpure (args = [.int .u64 g])",
            f"  post := fun g _ rv h =>",
            f"    (rv = .null ∧ h = PMem.empty) ∨ ∃ b, rv = .ptr b 0 ∧ heapBlock b g.toNat h",
        ])
    elif len(fn.params) == 2:
        args_expr = "[g.1, .int .u64 g.2]" if sz_idx == 1 else "[.int .u64 g.2, g.1]"
        spec_code = "\n".join([
            f"/-- Small-footprint `malloc`-wrapper specification for `{fn.name}` (`CLASS_2_WRAPPER`). -/",
            f"def {spec_name} : FnSpec where",
            f"  paramTys := {sym}.params.map (·.ty)",
            f"  retTy := {sym}.retTy",
            f"  ghost := Val × BitVec 64",
            f"  pre := fun g args => hpure (args = {args_expr})",
            f"  post := fun g _ rv h =>",
            f"    (rv = .null ∧ h = PMem.empty) ∨ ∃ b, rv = .ptr b 0 ∧ heapBlock b g.2.toNat h",
        ])
    else:
        return None

    chyps = _render_callee_hyps(fn.name, [("malloc", "mallocSpec", ".ptr .void", "[.int .u64]")])
    hyp_block = "\n" + "\n".join(chyps)
    body_code = "\n".join([
        f"{_hb_prefix(fn)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
        f"    {{G : PMem}} {{n : Nat}}{hyp_block} :",
        f'    BodyValid prog cfg ext G n "{fn.name}" {sym} {spec_name} := by',
        f"  c_call_forward",
    ])
    return GeneratedSpec(
        fn_name=fn.name,
        tier=fn.tier,
        pattern="c2_malloc_wrap",
        is_provable=True,
        uses_tags=False,
        spec_name=spec_name,
        body_thm=body_thm,
        fnvalid_thm=fnvalid_thm,
        tactic_name="c_call_forward",
        spec_code=spec_code,
        body_code=body_code,
        fnvalid_code="",
        notes=[f"allocates `{sz_param}` bytes via `mallocSpec`"],
    )


def _try_synth_struct_accessor(
    fn: "tf.FnRecord",
    meta: ProjectDeclMeta,
    enum_refs: list[tuple[str, int]],
) -> GeneratedSpec | None:
    """Synthesize a `c_accessor` proof for a single-struct field getter, null-guarded getter,
    or field setter when the struct's scalar fields are statically known."""
    # Require exactly 1 pointer param to a known struct (plus optional scalar params for setters)
    ptr_params = [p for p in fn.params if p.is_ptr]
    if len(ptr_params) != 1:
        return None
    pp = ptr_params[0]
    base_ty = re.sub(r"\bconst\b", "", pp.type_str).replace("*", "").strip()
    base_ty = resolve_typedef(base_ty, meta.typedefs)
    m_st = re.match(r"^struct\s+([A-Za-z_][A-Za-z0-9_]*)$", base_ty)
    tag = m_st.group(1) if m_st else base_ty
    si = meta.structs.get(tag)
    if si is None or si.has_bitfield or si.has_nested_agg or not si.fields:
        return None

    # Find accessed fields `pp.name->field`
    accessed = list(dict.fromkeys(re.findall(rf"\b{re.escape(pp.name)}\s*->\s*([A-Za-z_][A-Za-z0-9_]*)", fn.body)))
    if not accessed:
        return None
    field_map = {f.name: f for f in si.fields}
    if any(a not in field_map or field_map[a].scalar_kind is None for a in accessed):
        return None
    # Reject double-dereference or indexing through the struct field (e.g. `v->entry[pos]`)
    if re.search(rf"\b{re.escape(pp.name)}\s*->\s*[A-Za-z_][A-Za-z0-9_]*\s*(\[|->)", fn.body):
        return None

    sym = _fn_sym(fn)
    ident = sanitize_ident(fn.name)
    spec_name = f"{ident}AutoSpec"
    body_thm = f"{ident}_auto_body"
    fnvalid_thm = f"{ident}_auto_fnValid"
    ehyps = _render_enum_hyps(fn.name, enum_refs)

    # Read-only getter (with or without null guard) when 1 parameter (`const struct S *p`)
    if not fn.features.has_ptr_write and len(fn.params) == 1:
        f0 = field_map[accessed[0]]
        if len(accessed) != 1:
            return None
        is_opt = fn.features.has_null_guard
        if f0.scalar_kind and f0.scalar_kind.startswith(".int "):
            ik = f0.scalar_kind.split()[1]
            bits = {".i8": 8, ".u8": 8, ".i16": 16, ".u16": 16, ".i32": 32, ".u32": 32, ".i64": 64, ".u64": 64}.get(ik)
            if bits is None:
                return None
            val_ghost = f"BitVec {bits}"
            val_expr = f".int {ik} g.2"
        else:
            return None

        if is_opt:
            spec_code = "\n".join([
                f"/-- Small-footprint null-guarded struct-getter specification for `{fn.name}` (`CLASS_1_ACCESSOR`). -/",
                f"def {spec_name} (tags : TypeEnv) (L : SLayout) : FnSpec where",
                f"  paramTys := {sym}.params.map (·.ty)",
                f"  retTy := {sym}.retTy",
                f"  ghost := Val × {val_ghost}",
                f"  pre := fun g args => hpure (args = [g.1])",
                f'  ro := fun g _ F => OptFObj tags F g.1 L (recOf [("{f0.name}", {val_expr})])',
                f"  post := fun _ _ rv => hpure (RetCanon {sym}.retTy rv)",
            ])
            tactic = "c_null_struct_get"
            pattern = "c1_null_struct_get"
        else:
            spec_code = "\n".join([
                f"/-- Small-footprint struct-getter specification for `{fn.name}` (`CLASS_1_ACCESSOR`). -/",
                f"def {spec_name} (tags : TypeEnv) (L : SLayout) : FnSpec where",
                f"  paramTys := {sym}.params.map (·.ty)",
                f"  retTy := {sym}.retTy",
                f"  ghost := BlockId × {val_ghost}",
                f"  pre := fun g args => hpure (args = [.ptr g.1 0])",
                f'  ro := fun g _ F => FObj tags F g.1 L (recOf [("{f0.name}", {val_expr})])',
                f"  post := fun _ _ rv => hpure (RetCanon {sym}.retTy rv)",
            ])
            tactic = "c_struct_get"
            pattern = "c1_struct_get"

        lay_hyps = [
            f"    {{L : SLayout}} {{off_{f0.name} : Nat}}",
            f'    (_hlay : HasLayout prog.tags (.structTy "{si.tag}") L)',
            f'    (_hfld : L.fields.lookup "{f0.name}" = some (off_{f0.name}, {f0.lean_cty}))',
        ]
        hyp_block = "\n" + "\n".join(ehyps + lay_hyps)
        body_code = "\n".join([
            f"{_hb_prefix(fn)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
            f"    {{G : PMem}} {{n : Nat}}{hyp_block} :",
            f'    BodyValid prog cfg ext G n "{fn.name}" {sym} ({spec_name} prog.tags L) := by',
            f"  {tactic}",
        ])
        return GeneratedSpec(
            fn_name=fn.name,
            tier=fn.tier,
            pattern=pattern,
            is_provable=True,
            uses_tags=True,
            spec_name=spec_name,
            body_thm=body_thm,
            fnvalid_thm=fnvalid_thm,
            tactic_name=tactic,
            spec_code=spec_code,
            body_code=body_code,
            fnvalid_code="",
            notes=[f"struct `{si.tag}` field `{f0.name}` accessor"],
        )

    # Single-field setter `void set_x(struct S *p, T v) { p->x = v; }`
    if fn.features.has_ptr_write and len(fn.params) == 2 and fn.ret_type.strip() == "void" and len(accessed) == 1:
        f0 = field_map[accessed[0]]
        if not (f0.scalar_kind and f0.scalar_kind.startswith(".int ")):
            return None
        ik = f0.scalar_kind.split()[1]
        bits = {".i8": 8, ".u8": 8, ".i16": 16, ".u16": 16, ".i32": 32, ".u32": 32, ".i64": 64, ".u64": 64}.get(ik)
        if bits is None:
            return None
        p_idx = fn.params.index(pp)
        args_expr = f"[.ptr g.2.1 0, .int {ik} g.2.2.1]" if p_idx == 0 else f"[.int {ik} g.2.2.1, .ptr g.2.1 0]"
        spec_code = "\n".join([
            f"/-- Small-footprint struct-setter specification for `{fn.name}` (`CLASS_1_ACCESSOR`). -/",
            f"def {spec_name} (tags : TypeEnv) (L : SLayout) : FnSpec where",
            f"  paramTys := {sym}.params.map (·.ty)",
            f"  retTy := {sym}.retTy",
            f"  ghost := AllocKind × BlockId × BitVec {bits} × (String → Option Val)",
            f"  pre := fun g args h =>",
            f"    args = {args_expr} ∧ sobj tags g.1 g.2.1 L g.2.2.2 h",
            f"  post := fun g _ rv h =>",
            f'    rv = .void ∧ ∃ vals\', StaysInit g.2.2.2 vals\' ∧ AllSet vals\' [("{f0.name}", .int {ik} g.2.2.1)] ∧',
            f"      sobj tags g.1 g.2.1 L vals' h",
        ])
        lay_hyps = [
            f"    {{L : SLayout}} {{off_{f0.name} : Nat}}",
            f'    (_hlay : HasLayout prog.tags (.structTy "{si.tag}") L)',
            f'    (_hfld : L.fields.lookup "{f0.name}" = some (off_{f0.name}, {f0.lean_cty}))',
        ]
        hyp_block = "\n" + "\n".join(ehyps + lay_hyps)
        body_code = "\n".join([
            f"{_hb_prefix(fn)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
            f"    {{G : PMem}} {{n : Nat}}{hyp_block} :",
            f'    BodyValid prog cfg ext G n "{fn.name}" {sym} ({spec_name} prog.tags L) := by',
            f"  c_struct_set",
        ])
        return GeneratedSpec(
            fn_name=fn.name,
            tier=fn.tier,
            pattern="c1_struct_set",
            is_provable=True,
            uses_tags=True,
            spec_name=spec_name,
            body_thm=body_thm,
            fnvalid_thm=fnvalid_thm,
            tactic_name="c_struct_set",
            spec_code=spec_code,
            body_code=body_code,
            fnvalid_code="",
            notes=[f"struct `{si.tag}` field `{f0.name}` setter"],
        )

    return None


def _int_bits_of_type(type_str: str, meta: ProjectDeclMeta) -> tuple[str, int] | None:
    cty, sk = c_type_to_lean_cty(type_str, meta)
    if sk is None or not sk.startswith(".int "):
        return None
    ik = sk.split()[1]
    bits = {".i8": 8, ".u8": 8, ".i16": 16, ".u16": 16, ".i32": 32, ".u32": 32, ".i64": 64, ".u64": 64}.get(ik)
    if bits is None:
        return None
    return ik, bits


def _elem_int_kind_of_ptr(type_str: str, meta: ProjectDeclMeta) -> tuple[str, str, int] | None:
    """For a scalar pointer parameter `const T *` / `T *`, return `(lean_elem_cty, int_kind, bits)`."""
    if "*" not in type_str:
        return None
    base = re.sub(r"\bconst\b", "", type_str).replace("*", "").strip()
    cty, sk = c_type_to_lean_cty(base, meta)
    if sk is None or not sk.startswith(".int "):
        return None
    ik = sk.split()[1]
    bits = {".i8": 8, ".u8": 8, ".i16": 16, ".u16": 16, ".i32": 32, ".u32": 32, ".i64": 64, ".u64": 64}.get(ik)
    if bits is None:
        return None
    return cty, ik, bits


def _try_synth_simple_loop(
    fn: "tf.FnRecord",
    meta: ProjectDeclMeta,
    enum_refs: list[tuple[str, int]],
) -> GeneratedSpec | None:
    """Synthesize a Class 3 single-loop `FnSpec` + `c_loop_*` proof."""
    sym = _fn_sym(fn)
    ident = sanitize_ident(fn.name)
    spec_name = f"{ident}AutoSpec"
    body_thm = f"{ident}_auto_body"
    fnvalid_thm = f"{ident}_auto_fnValid"
    ehyps = _render_enum_hyps(fn.name, enum_refs)
    hyp_block = ("\n" + "\n".join(ehyps)) if ehyps else ""

    ptr_params = [p for p in fn.params if p.is_ptr]
    scalar_params = [p for p in fn.params if not p.is_ptr]

    # Pattern 3a: Bounded prefix fill (`void fill(T *dst, size_t n, T v) { ... dst[i] = v; }`)
    if (
        fn.features.has_ptr_write
        and len(ptr_params) == 1
        and len(scalar_params) == 2
        and fn.ret_type.strip() == "void"
        and "for" in fn.body
    ):
        dst = ptr_params[0]
        el_info = _elem_int_kind_of_ptr(dst.type_str, meta)
        s0 = _int_bits_of_type(scalar_params[0].type_str, meta)
        s1 = _int_bits_of_type(scalar_params[1].type_str, meta)
        if el_info and s0 and s1:
            el_cty, el_ik, el_bits = el_info
            # Identify which scalar param is the unsigned count `n` and which is fill value `v`
            if s0[0] in (".u64", ".u32") and s1[0] == el_ik:
                n_param, n_ik, n_bits = scalar_params[0], s0[0], s0[1]
                v_param, v_ik, v_bits = scalar_params[1], s1[0], s1[1]
            elif s1[0] in (".u64", ".u32") and s0[0] == el_ik:
                n_param, n_ik, n_bits = scalar_params[1], s1[0], s1[1]
                v_param, v_ik, v_bits = scalar_params[0], s0[0], s0[1]
            else:
                n_param = None
            if n_param is not None and re.search(rf"\b{re.escape(dst.name)}\s*\[[^\]]+\]\s*=\s*{re.escape(v_param.name)}\b", fn.body):
                arg_map = {
                    dst.name: ".ptr g.2.1 0",
                    n_param.name: f".int {n_ik} g.2.2.1",
                    v_param.name: f".int {v_ik} g.2.2.2.1",
                }
                args_list = ", ".join(arg_map[p.name] for p in fn.params)
                spec_code = "\n".join([
                    f"/-- Small-footprint bounded-fill specification for `{fn.name}` (`CLASS_3_SIMPLE_LOOP`). -/",
                    f"def {spec_name} (tags : TypeEnv) : FnSpec where",
                    f"  paramTys := {sym}.params.map (·.ty)",
                    f"  retTy := {sym}.retTy",
                    f"  ghost := AllocKind × BlockId × BitVec {n_bits} × BitVec {v_bits} × (Nat → Option Val)",
                    f"  pre := fun g args h =>",
                    f"    args = [{args_list}] ∧",
                    f"    arr tags g.1 g.2.1 ({el_cty}) g.2.2.1.toNat g.2.2.2.2 h",
                    f"  post := fun g _ rv h =>",
                    f"    rv = .void ∧ ∃ vals',",
                    f"      arr tags g.1 g.2.1 ({el_cty}) g.2.2.1.toNat vals' h ∧",
                    f"      PrefixEq vals' g.2.2.1.toNat (.int {v_ik} g.2.2.2.1)",
                ])
                body_code = "\n".join([
                    f"{_hb_prefix(fn, mult=2)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                    f"    {{G : PMem}} {{n : Nat}}{hyp_block} :",
                    f'    BodyValid prog cfg ext G n "{fn.name}" {sym} ({spec_name} prog.tags) := by',
                    f"  c_loop_buf_fill",
                ])
                return GeneratedSpec(
                    fn_name=fn.name,
                    tier=fn.tier,
                    pattern="c3_buf_fill",
                    is_provable=True,
                    uses_tags=True,
                    spec_name=spec_name,
                    body_thm=body_thm,
                    fnvalid_thm=fnvalid_thm,
                    tactic_name="c_loop_buf_fill",
                    spec_code=spec_code,
                    body_code=body_code,
                    fnvalid_code="",
                    notes=[f"bounded prefix fill of `{dst.name}[0..{n_param.name})` with `{v_param.name}`"],
                )

    # Pattern 3b: Bounded prefix copy (`void copy(T *dst, const T *src, size_t n) { ... dst[i] = src[i]; }`)
    if (
        fn.features.has_ptr_write
        and len(ptr_params) == 2
        and len(scalar_params) == 1
        and fn.ret_type.strip() == "void"
        and "for" in fn.body
    ):
        n_info = _int_bits_of_type(scalar_params[0].type_str, meta)
        const_ptrs = [p for p in ptr_params if "const" in p.type_str]
        mut_ptrs = [p for p in ptr_params if "const" not in p.type_str]
        if n_info and n_info[0] in (".u64", ".u32") and len(const_ptrs) == 1 and len(mut_ptrs) == 1:
            dst, src = mut_ptrs[0], const_ptrs[0]
            el_dst = _elem_int_kind_of_ptr(dst.type_str, meta)
            el_src = _elem_int_kind_of_ptr(src.type_str, meta)
            if el_dst and el_src and el_dst[0] == el_src[0]:
                n_param, n_ik, n_bits = scalar_params[0], n_info[0], n_info[1]
                el_cty = el_dst[0]
                arg_map = {
                    dst.name: ".ptr g.2.1 0",
                    src.name: ".ptr g.2.2.1 0",
                    n_param.name: f".int {n_ik} g.2.2.2.1",
                }
                args_list = ", ".join(arg_map[p.name] for p in fn.params)
                spec_code = "\n".join([
                    f"/-- Small-footprint bounded-copy specification for `{fn.name}` (`CLASS_3_SIMPLE_LOOP`). -/",
                    f"def {spec_name} (tags : TypeEnv) : FnSpec where",
                    f"  paramTys := {sym}.params.map (·.ty)",
                    f"  retTy := {sym}.retTy",
                    f"  ghost := AllocKind × BlockId × BlockId × BitVec {n_bits} × (Nat → Option Val)",
                    f"  pre := fun g args h =>",
                    f"    args = [{args_list}] ∧",
                    f"    arr tags g.1 g.2.1 ({el_cty}) g.2.2.2.1.toNat g.2.2.2.2 h",
                    f"  ro := fun g _ F => FArr tags F g.2.2.1 ({el_cty}) g.2.2.2.1.toNat",
                    f"  post := fun g _ rv h =>",
                    f"    rv = .void ∧ ∃ vals',",
                    f"      arr tags g.1 g.2.1 ({el_cty}) g.2.2.2.1.toNat vals' h ∧",
                    f"      PrefixInit vals' g.2.2.2.1.toNat",
                ])
                body_code = "\n".join([
                    f"{_hb_prefix(fn, mult=2)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                    f"    {{G : PMem}} {{n : Nat}}{hyp_block} :",
                    f'    BodyValid prog cfg ext G n "{fn.name}" {sym} ({spec_name} prog.tags) := by',
                    f"  c_loop_buf_copy",
                ])
                return GeneratedSpec(
                    fn_name=fn.name,
                    tier=fn.tier,
                    pattern="c3_buf_copy",
                    is_provable=True,
                    uses_tags=True,
                    spec_name=spec_name,
                    body_thm=body_thm,
                    fnvalid_thm=fnvalid_thm,
                    tactic_name="c_loop_buf_copy",
                    spec_code=spec_code,
                    body_code=body_code,
                    fnvalid_code="",
                    notes=[f"bounded prefix copy `{src.name}` -> `{dst.name}` of length `{n_param.name}`"],
                )

    # Pattern 3c: Counted read-only array/byte scan (`const T *s, size_t n`)
    if not fn.features.has_ptr_write and len(ptr_params) == 1 and len(scalar_params) == 1:
        p = ptr_params[0]
        n_param = scalar_params[0]
        el_info = _elem_int_kind_of_ptr(p.type_str, meta)
        n_info = _int_bits_of_type(n_param.type_str, meta)
        if el_info and n_info and n_info[0] in (".u64", ".u32"):
            el_cty, _, _ = el_info
            n_ik, n_bits = n_info
            arg_map = {p.name: ".ptr g.1 0", n_param.name: f".int {n_ik} g.2"}
            args_list = ", ".join(arg_map[x.name] for x in fn.params)
            spec_code = "\n".join([
                f"/-- Small-footprint counted-scan specification for `{fn.name}` (`CLASS_3_SIMPLE_LOOP`). -/",
                f"def {spec_name} (tags : TypeEnv) : FnSpec where",
                f"  paramTys := {sym}.params.map (·.ty)",
                f"  retTy := {sym}.retTy",
                f"  ghost := BlockId × BitVec {n_bits}",
                f"  pre := fun g args => hpure (args = [{args_list}])",
                f"  ro := fun g _ F => FArr tags F g.1 ({el_cty}) g.2.toNat",
                f"  post := fun _ _ rv => hpure (RetCanon {sym}.retTy rv)",
            ])
            body_code = "\n".join([
                f"{_hb_prefix(fn, mult=2)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                f"    {{G : PMem}} {{n : Nat}}{hyp_block} :",
                f'    BodyValid prog cfg ext G n "{fn.name}" {sym} ({spec_name} prog.tags) := by',
                f"  c_loop_counted_scan",
            ])
            return GeneratedSpec(
                fn_name=fn.name,
                tier=fn.tier,
                pattern="c3_counted_scan",
                is_provable=True,
                uses_tags=True,
                spec_name=spec_name,
                body_thm=body_thm,
                fnvalid_thm=fnvalid_thm,
                tactic_name="c_loop_counted_scan",
                spec_code=spec_code,
                body_code=body_code,
                fnvalid_code="",
                notes=[f"counted read-only scan over `{p.name}[0..{n_param.name})`"],
            )

    # Pattern 3d: NUL-terminated C-string scan (`const char *s`)
    if not fn.features.has_ptr_write and len(ptr_params) == 1 and len(scalar_params) == 0:
        p = ptr_params[0]
        el_info = _elem_int_kind_of_ptr(p.type_str, meta)
        if el_info and el_info[1] in (".i8", ".u8"):
            el_cty = el_info[0]
            spec_code = "\n".join([
                f"/-- Small-footprint C-string scan specification for `{fn.name}` (`CLASS_3_SIMPLE_LOOP`). -/",
                f"def {spec_name} (tags : TypeEnv) : FnSpec where",
                f"  paramTys := {sym}.params.map (·.ty)",
                f"  retTy := {sym}.retTy",
                f"  ghost := StrG",
                f"  pre := fun g args => hpure (args = [.ptr g.b (Int64.ofInt g.o)])",
                f"  ro := fun g _ F => CStr tags F g.b ({el_cty}) g.o g.n",
                f"  post := fun _ _ rv => hpure (RetCanon {sym}.retTy rv)",
            ])
            body_code = "\n".join([
                f"{_hb_prefix(fn, mult=2)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                f"    {{G : PMem}} {{n : Nat}}{hyp_block} :",
                f'    BodyValid prog cfg ext G n "{fn.name}" {sym} ({spec_name} prog.tags) := by',
                f"  c_loop_cstr_scan",
            ])
            return GeneratedSpec(
                fn_name=fn.name,
                tier=fn.tier,
                pattern="c3_cstr_scan",
                is_provable=True,
                uses_tags=True,
                spec_name=spec_name,
                body_thm=body_thm,
                fnvalid_thm=fnvalid_thm,
                tactic_name="c_loop_cstr_scan",
                spec_code=spec_code,
                body_code=body_code,
                fnvalid_code="",
                notes=[f"NUL-terminated C-string scan over `{p.name}` (`CStr`)"],
            )

    return None


def _make_template(fn: "tf.FnRecord", *, engine: str = "seplogic") -> GeneratedSpec:
    sym = _fn_sym(fn)
    ident = sanitize_ident(fn.name)
    spec_name = f"{ident}Spec"
    body_thm = f"{ident}_body"
    callees = fn.internal_calls + fn.external_calls
    globs = ", ".join(fn.features.uses_globals) or "none"
    extra_meta = f"globals: {globs}" if fn.tier == "CLASS_1_ACCESSOR" else f"callees: {', '.join(callees) or 'none'}"
    if engine == "pcm":
        comment_block = "\n".join([
            f"/- PCM TEMPLATE (`{fn.tier}`: {'; '.join(fn.reasons)}; {extra_meta})",
            f"def {spec_name} : PCMFnSpec where",
            f"  paramTys := {sym}.params.map (·.ty)",
            f"  retTy := {sym}.retTy",
            f"  pre := fun _ _ => pemp -- TODO: supply byte-granular PCM spatial precondition (arbitrary offset / OptUninitSlice)",
            f"  post := fun _ _ rv => ⌜PCMRetCanon {sym}.retTy rv⌝",
            "",
            f"theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}} {{n : Nat}} :",
            f'    PCMBodyValid prog cfg ext n "{fn.name}" {sym} {spec_name} := by',
            f"  pcm_enter",
            f"  -- TODO: discharge residual PCM goals (e.g. `WP.while_framed` / `WP.call_args_pcm`)",
            f"  pcm_steps",
            "-/",
        ])
    else:
        guard_line = "  c_null_guard\n" if fn.features.has_null_guard else ""
        comment_block = "\n".join([
            f"/- TEMPLATE (`{fn.tier}`: {'; '.join(fn.reasons)}; {extra_meta})",
            f"def {spec_name} : FnSpec where",
            f"  paramTys := {sym}.params.map (·.ty)",
            f"  retTy := {sym}.retTy",
            f"  pre := fun _ _ => emp -- TODO: supply small-footprint spatial precondition / frame invariant",
            f"  post := fun _ _ rv => hpure (RetCanon {sym}.retTy rv)",
            "",
            f"theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
            f"    {{G : PMem}} {{n : Nat}} :",
            f'    BodyValid prog cfg ext G n "{fn.name}" {sym} {spec_name} := by',
            f"  c_enter_atoms",
            f"{guard_line}  -- TODO: discharge residual proof obligations",
            f"  c_struct_steps",
            f"  all_goals c_struct_exit",
            "-/",
        ])
    return GeneratedSpec(
        fn_name=fn.name,
        tier=fn.tier,
        pattern="template",
        is_provable=False,
        uses_tags=False,
        spec_name=spec_name,
        body_thm=body_thm,
        fnvalid_thm="",
        tactic_name="template",
        spec_code=comment_block,
        body_code="",
        fnvalid_code="",
        notes=["requires manual representation predicate or callee contract"],
    )


# ---------------------------------------------------------------------------
# `SepLogic.PCM` (`--engine pcm`) Specification & Proof Synthesizer
# ---------------------------------------------------------------------------


def _pcm_resolve_struct_ptr(type_str: str, meta: ProjectDeclMeta) -> StructInfo | None:
    """Resolve a single-level struct/union pointer type string to its `StructInfo`."""
    if type_str.count("*") != 1:
        return None
    base_ty = re.sub(r"\bconst\b", "", type_str).replace("*", "").strip()
    base_ty = resolve_typedef(base_ty, meta.typedefs)
    m_st = re.match(r"^(?:struct|union)\s+([A-Za-z_][A-Za-z0-9_]*)$", base_ty)
    tag = m_st.group(1) if m_st else base_ty
    return meta.structs.get(tag)


def _pcm_struct_cty(si: StructInfo) -> str:
    return f'.unionTy "{si.tag}"' if si.is_union else f'.structTy "{si.tag}"'


def _pcm_tuple_proj(idx: int, total: int, root: str = "g") -> str:
    """Emit right-nested Lean product projection (`g.1`, `g.2.1`, ..., `g.2...2`)."""
    if total <= 1:
        return root
    prefix = root + (".2" * idx)
    return prefix if idx == total - 1 else prefix + ".1"


def _try_synth_pcm_struct_accessor(
    fn: "tf.FnRecord",
    meta: ProjectDeclMeta,
    enum_refs: list[tuple[str, int]],
) -> GeneratedSpec | None:
    """Synthesize a `SepLogic.PCM` arbitrary-offset partial-struct/union accessor proof.

    Key upgrades over legacy `seplogic`:
      1. Arbitrary pointer offset `o : Nat` with `o + off < ptrDiffLimit` (fixes M3!).
      2. Partial-struct framing: untouched bitfields, embedded arrays, nested structs,
         and function-pointer fields NEVER block verification (`fieldLayout?` per accessed field!).
      3. Supports `.ptr` fields, multi-field getters (1..4 fields), multi-field setters/initializers
         (1..4 fields), null-guarded getters (`OptStruct`), and 2-struct read-only comparators!
    """
    ptr_params = [p for p in fn.params if p.is_ptr]
    if not ptr_params or len(ptr_params) > 2:
        return None

    sym = _fn_sym(fn)
    ident = sanitize_ident(fn.name)
    spec_name = f"{ident}AutoSpec"
    body_thm = f"{ident}_auto_body"
    fnvalid_thm = f"{ident}_auto_fnValid"
    ehyps = _render_enum_hyps(fn.name, enum_refs)

    # Reject pointer arithmetic on struct pointers (e.g. `p++`)
    if fn.features.has_ptr_arith:
        return None

    # ---- Case A: 2-struct read-only comparator (`const struct S *a, const struct T *b`) ----
    if len(ptr_params) == 2 and len(fn.params) == 2 and not fn.features.has_ptr_write and not fn.features.has_null_guard:
        p1, p2 = fn.params[0], fn.params[1]
        s1 = _pcm_resolve_struct_ptr(p1.type_str, meta)
        s2 = _pcm_resolve_struct_ptr(p2.type_str, meta)
        if s1 is None or s2 is None or not s1.fields or not s2.fields:
            return None
        acc1 = list(dict.fromkeys(re.findall(rf"\b{re.escape(p1.name)}\s*->\s*([A-Za-z_][A-Za-z0-9_]*)", fn.body)))
        acc2 = list(dict.fromkeys(re.findall(rf"\b{re.escape(p2.name)}\s*->\s*([A-Za-z_][A-Za-z0-9_]*)", fn.body)))
        if not acc1 or not acc2 or len(acc1) > 4 or len(acc2) > 4:
            return None
        if re.search(rf"\b(?:{re.escape(p1.name)}|{re.escape(p2.name)})\s*->\s*[A-Za-z_][A-Za-z0-9_]*\s*(\[|->)", fn.body):
            return None
        fm1 = {f.name: f for f in s1.fields}
        fm2 = {f.name: f for f in s2.fields}
        if any(a not in fm1 or fm1[a].scalar_kind is None for a in acc1):
            return None
        if any(a not in fm2 or fm2[a].scalar_kind is None for a in acc2):
            return None
        # Build field layout params/hyps (deduplicating if s1.tag == s2.tag)
        fl_decls: list[tuple[str, StructInfo, StructFieldInfo]] = []
        fl_key_to_var: dict[tuple[str, str], str] = {}
        for si, acc, fm in ((s1, acc1, fm1), (s2, acc2, fm2)):
            for fname in acc:
                key = (si.tag, fname)
                if key not in fl_key_to_var:
                    vname = f"off_{sanitize_ident(si.tag)}_{sanitize_ident(fname)}"
                    fl_key_to_var[key] = vname
                    fl_decls.append((vname, si, fm[fname]))
        off_params = " ".join(f"({v} : Nat)" for v, _, _ in fl_decls)
        off_args = " ".join(v for v, _, _ in fl_decls)
        ghost_names = (
            ["b1", "o1", "q1"]
            + [f"v1_{i}" for i in range(len(acc1))]
            + ["b2", "o2", "q2"]
            + [f"v2_{i}" for i in range(len(acc2))]
        )
        ghost_tys = (
            ["BlockId", "Nat", "Frac"]
            + ["Val"] * len(acc1)
            + ["BlockId", "Nat", "Frac"]
            + ["Val"] * len(acc2)
        )
        lim_conj = (
            [f"o1 + {fl_key_to_var[(s1.tag, a)]} < ptrDiffLimit" for a in acc1]
            + [f"o2 + {fl_key_to_var[(s2.tag, a)]} < ptrDiffLimit" for a in acc2]
        )
        pts = (
            [f"PointsTo tags b1 (o1 + {fl_key_to_var[(s1.tag, a)]}) q1 ({fm1[a].lean_cty}) v1_{i}" for i, a in enumerate(acc1)]
            + [f"PointsTo tags b2 (o2 + {fl_key_to_var[(s2.tag, a)]}) q2 ({fm2[a].lean_cty}) v2_{i}" for i, a in enumerate(acc2)]
        )
        pts_str = " ∗\n    ".join(pts)
        lim_names = [f"_hlim{i}" for i in range(len(lim_conj))]
        lim_pat = ", ".join(["heq", *lim_names])
        spec_code = "\n".join([
            f"/-- Arbitrary-offset 2-struct PCM specification for `{fn.name}` (`CLASS_1_ACCESSOR`). -/",
            f"def {spec_name} (tags : TypeEnv) {off_params} : PCMFnSpec where",
            f"  paramTys := {sym}.params.map (·.ty)",
            f"  retTy := {sym}.retTy",
            f"  ghost := {' × '.join(ghost_tys)}",
            f"  pre := fun g args =>",
            f"    let ({', '.join(ghost_names)}) := g",
            f"    ⌜args = [.ptr b1 (Int64.ofInt (o1 : Int)), .ptr b2 (Int64.ofInt (o2 : Int))] ∧ {' ∧ '.join(lim_conj)}⌝ ∗",
            f"    {pts_str}",
            f"  post := fun g _ rv =>",
            f"    let ({', '.join(ghost_names)}) := g",
            f"    ⌜PCMRetCanon {sym}.retTy rv⌝ ∗",
            f"    {pts_str}",
        ])
        fl_hyps = [f"    {{{v} : Nat}}" for v, _, _ in fl_decls] + [
            f'    (_hfl_{v} : fieldLayout? prog.tags ({_pcm_struct_cty(si)}) "{fld.name}" = some ({v}, {fld.lean_cty}))'
            for v, si, fld in fl_decls
        ]
        hyp_block = "\n" + "\n".join(ehyps + fl_hyps)
        body_code = "\n".join([
            f"{_hb_prefix(fn)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
            f"    {{n : Nat}}{hyp_block} :",
            f'    PCMBodyValid prog cfg ext n "{fn.name}" {sym} ({spec_name} prog.tags {off_args}) := by',
            f"  pcm_enter",
            f"  rcases _g with ⟨{', '.join(ghost_names)}⟩",
            f"  have ⟨⟨{lim_pat}⟩, _hSt⟩ := _hSt.elim_pure_sep_right",
            f"  injection heq with ha1 htail",
            f"  injection htail with ha2 _",
            f"  subst ha1; subst ha2",
            f"  pcm_steps",
        ])
        return GeneratedSpec(
            fn_name=fn.name,
            tier=fn.tier,
            pattern="c1_multi_struct_get_pcm",
            is_provable=True,
            uses_tags=True,
            spec_name=spec_name,
            body_thm=body_thm,
            fnvalid_thm=fnvalid_thm,
            tactic_name="pcm_auto_accessor",
            spec_code=spec_code,
            body_code=body_code,
            fnvalid_code="",
            notes=[f"2-struct arbitrary-offset PCM comparator (`{s1.tag}`, `{s2.tag}`)"],
        )

    # ---- Case B: Single-struct pointer parameter ----
    if len(ptr_params) != 1:
        return None
    pp = ptr_params[0]
    p_idx = fn.params.index(pp)
    si = _pcm_resolve_struct_ptr(pp.type_str, meta)
    if si is None or not si.fields:
        return None

    accessed = list(dict.fromkeys(re.findall(rf"\b{re.escape(pp.name)}\s*->\s*([A-Za-z_][A-Za-z0-9_]*)", fn.body)))
    if not accessed or len(accessed) > 4:
        return None
    field_map = {f.name: f for f in si.fields}
    if any(a not in field_map or field_map[a].scalar_kind is None for a in accessed):
        return None
    if re.search(rf"\b{re.escape(pp.name)}\s*->\s*[A-Za-z_][A-Za-z0-9_]*\s*(\[|->)", fn.body):
        return None

    tag_cty = _pcm_struct_cty(si)
    off_vars = [f"off_{sanitize_ident(a)}" for a in accessed]
    off_params = " ".join(f"({v} : Nat)" for v in off_vars)
    off_args = " ".join(off_vars)
    fl_hyps = [f"    {{{v} : Nat}}" for v in off_vars] + [
        f'    (_hfl_{v} : fieldLayout? prog.tags ({tag_cty}) "{a}" = some ({v}, {field_map[a].lean_cty}))'
        for v, a in zip(off_vars, accessed)
    ]

    # Case B1: Read-only getter (null-guarded or non-null, single or multi-field, 1+ scalar extra params!)
    if not fn.features.has_ptr_write:
        if fn.features.has_null_guard and len(fn.params) == 1 and len(accessed) == 1:
            f0 = field_map[accessed[0]]
            ov0 = off_vars[0]
            spec_code = "\n".join([
                f"/-- Null-guarded arbitrary-offset PCM struct getter for `{fn.name}` (`CLASS_1_ACCESSOR`). -/",
                f"def {spec_name} (tags : TypeEnv) ({ov0} : Nat) : PCMFnSpec where",
                f"  paramTys := {sym}.params.map (·.ty)",
                f"  retTy := {sym}.retTy",
                f"  ghost := Val × Frac × Val",
                f"  pre := fun g args =>",
                f"    ⌜args = [g.1]⌝ ∗",
                f"    OptStruct g.1 (fun b o => ⌜o + {ov0} < ptrDiffLimit⌝ ∗ PointsTo tags b (o + {ov0}) g.2.1 ({f0.lean_cty}) g.2.2)",
                f"  post := fun g _ rv =>",
                f"    ⌜PCMRetCanon {sym}.retTy rv⌝ ∗",
                f"    OptStruct g.1 (fun b o => ⌜o + {ov0} < ptrDiffLimit⌝ ∗ PointsTo tags b (o + {ov0}) g.2.1 ({f0.lean_cty}) g.2.2)",
            ])
            hyp_block = "\n" + "\n".join(ehyps + fl_hyps)
            body_code = "\n".join([
                f"{_hb_prefix(fn)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                f"    {{n : Nat}}{hyp_block} :",
                f'    PCMBodyValid prog cfg ext n "{fn.name}" {sym} ({spec_name} prog.tags {ov0}) := by',
                f"  pcm_enter",
                f"  rcases _g with ⟨pV, q, hv⟩",
                f"  dsimp only at _hSt hk",
                f"  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right",
                f"  injection heq.symm with harg; subst harg",
                f"  pcm_steps",
                f"  obtain ⟨o, rfl, ho, _hSt⟩ := PCMSt.elim_optStruct_ptr (_hSt.conseq (by pcm_frame))",
                f"  have ⟨_hlim, _hSt⟩ := _hSt.elim_pure_left",
                f"  pcm_steps",
                f"  refine (psep_pure_intro_left _hlim (Entails.refl _)).trans (OptStruct.intro_ptr (body := fun b o => ⌜o + {ov0} < ptrDiffLimit⌝ ∗ PointsTo prog.tags b (o + {ov0}) q ({f0.lean_cty}) hv) ho)",
            ])
            return GeneratedSpec(
                fn_name=fn.name,
                tier=fn.tier,
                pattern="c1_null_struct_get_pcm",
                is_provable=True,
                uses_tags=True,
                spec_name=spec_name,
                body_thm=body_thm,
                fnvalid_thm=fnvalid_thm,
                tactic_name="pcm_auto_accessor",
                spec_code=spec_code,
                body_code=body_code,
                fnvalid_code="",
                notes=[f"null-guarded arbitrary-offset PCM getter on `{si.tag}.{f0.name}`"],
            )

        if not fn.features.has_null_guard and p_idx == 0:
            ghost_names = ["b", "o", "q"] + [f"v{i}" for i in range(len(accessed))]
            ghost_tys = ["BlockId", "Nat", "Frac"] + ["Val"] * len(accessed)
            lim_conj = [f"o + {ov} < ptrDiffLimit" for ov in off_vars]
            pts = [
                f"PointsTo tags b (o + {ov}) q ({field_map[a].lean_cty}) v{i}"
                for i, (ov, a) in enumerate(zip(off_vars, accessed))
            ]
            pts_str = " ∗\n    ".join(pts)
            lim_names = [f"_hlim{i}" for i in range(len(lim_conj))]
            spec_code = "\n".join([
                f"/-- Arbitrary-offset partial-struct PCM getter for `{fn.name}` (`CLASS_1_ACCESSOR`). -/",
                f"def {spec_name} (tags : TypeEnv) {off_params} : PCMFnSpec where",
                f"  paramTys := {sym}.params.map (·.ty)",
                f"  retTy := {sym}.retTy",
                f"  ghost := {' × '.join(ghost_tys)}",
                f"  pre := fun g args =>",
                f"    let ({', '.join(ghost_names)}) := g",
                f"    ⌜args.head? = some (.ptr b (Int64.ofInt (o : Int))) ∧ {' ∧ '.join(lim_conj)}⌝ ∗",
                f"    {pts_str}",
                f"  post := fun g _ rv =>",
                f"    let ({', '.join(ghost_names)}) := g",
                f"    ⌜PCMRetCanon {sym}.retTy rv⌝ ∗",
                f"    {pts_str}",
            ])
            hyp_block = "\n" + "\n".join(ehyps + fl_hyps)
            body_code = "\n".join([
                f"{_hb_prefix(fn)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                f"    {{n : Nat}}{hyp_block} :",
                f'    PCMBodyValid prog cfg ext n "{fn.name}" {sym} ({spec_name} prog.tags {off_args}) := by',
                f"  pcm_enter",
                f"  rcases _g with ⟨{', '.join(ghost_names)}⟩",
                f"  have ⟨⟨heq, {', '.join(lim_names)}⟩, _hSt⟩ := _hSt.elim_pure_sep_right",
                f"  simp only [List.head?_cons, Option.some.injEq] at heq",
                f"  subst heq",
                f"  pcm_steps",
            ])
            pat = "c1_struct_get_pcm" if len(accessed) == 1 else "c1_struct_multi_get_pcm"
            return GeneratedSpec(
                fn_name=fn.name,
                tier=fn.tier,
                pattern=pat,
                is_provable=True,
                uses_tags=True,
                spec_name=spec_name,
                body_thm=body_thm,
                fnvalid_thm=fnvalid_thm,
                tactic_name="pcm_auto_accessor",
                spec_code=spec_code,
                body_code=body_code,
                fnvalid_code="",
                notes=[f"arbitrary-offset partial-struct PCM getter on `{si.tag}` ({', '.join(accessed)})"],
            )

    # Case B2: Struct setter / initializer (`void set(struct S *p, ...) { p->f0 = ...; }`)
    if fn.features.has_ptr_write and not fn.features.has_null_guard and fn.ret_type.strip() == "void" and p_idx == 0:
        # Match direct `p->fld = param;` assignments so postcondition can state exact written values
        param_idx_map = {p.name: idx for idx, p in enumerate(fn.params)}
        written_map: dict[str, str] = {}
        for a in accessed:
            m_asgn = re.search(rf"\b{re.escape(pp.name)}\s*->\s*{re.escape(a)}\s*=\s*([A-Za-z_][A-Za-z0-9_]*)\s*;", fn.body)
            if m_asgn and m_asgn.group(1) in param_idx_map:
                arg_i = param_idx_map[m_asgn.group(1)]
                written_map[a] = f"(args[{arg_i}]?.getD .undef)"
        if len(written_map) == len(accessed):
            ghost_names = ["b", "o"] + [f"v{i}" for i in range(len(accessed))]
            post_ghost_names = ["b", "o"] + ["_"] * len(accessed)
            ghost_tys = ["BlockId", "Nat"] + ["Val"] * len(accessed)
            lim_conj = [f"o + {ov} < ptrDiffLimit" for ov in off_vars]
            pre_pts = [
                f"PointsToRW tags b (o + {ov}) ({field_map[a].lean_cty}) v{i}"
                for i, (ov, a) in enumerate(zip(off_vars, accessed))
            ]
            post_pts = [
                f"PointsToRW tags b (o + {ov}) ({field_map[a].lean_cty}) {written_map[a]}"
                for ov, a in zip(off_vars, accessed)
            ]
            lim_names = [f"_hlim{i}" for i in range(len(lim_conj))]
            spec_code = "\n".join([
                f"/-- Arbitrary-offset partial-struct PCM setter for `{fn.name}` (`CLASS_1_ACCESSOR`). -/",
                f"def {spec_name} (tags : TypeEnv) {off_params} : PCMFnSpec where",
                f"  paramTys := {sym}.params.map (·.ty)",
                f"  retTy := {sym}.retTy",
                f"  ghost := {' × '.join(ghost_tys)}",
                f"  pre := fun g args =>",
                f"    let ({', '.join(ghost_names)}) := g",
                f"    ⌜args.head? = some (.ptr b (Int64.ofInt (o : Int))) ∧ {' ∧ '.join(lim_conj)}⌝ ∗",
                f"    {' ∗\n    '.join(pre_pts)}",
                f"  post := fun g args rv =>",
                f"    let ({', '.join(post_ghost_names)}) := g",
                f"    ⌜rv = .void⌝ ∗",
                f"    {' ∗\n    '.join(post_pts)}",
            ])
            hyp_block = "\n" + "\n".join(ehyps + fl_hyps)
            body_code = "\n".join([
                f"{_hb_prefix(fn)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                f"    {{n : Nat}}{hyp_block} :",
                f'    PCMBodyValid prog cfg ext n "{fn.name}" {sym} ({spec_name} prog.tags {off_args}) := by',
                f"  pcm_enter",
                f"  rcases _g with ⟨{', '.join(ghost_names)}⟩",
                f"  have ⟨⟨heq, {', '.join(lim_names)}⟩, _hSt⟩ := _hSt.elim_pure_sep_right",
                f"  simp only [List.head?_cons, Option.some.injEq] at heq",
                f"  subst heq",
                f"  pcm_steps",
            ])
            pat = "c1_struct_set_pcm" if len(accessed) == 1 else "c1_struct_multi_set_pcm"
            return GeneratedSpec(
                fn_name=fn.name,
                tier=fn.tier,
                pattern=pat,
                is_provable=True,
                uses_tags=True,
                spec_name=spec_name,
                body_thm=body_thm,
                fnvalid_thm=fnvalid_thm,
                tactic_name="pcm_auto_accessor",
                spec_code=spec_code,
                body_code=body_code,
                fnvalid_code="",
                notes=[f"arbitrary-offset partial-struct PCM setter on `{si.tag}` ({', '.join(accessed)})"],
            )

    return None


def _try_synth_pcm_scalar_ptr_accessor(
    fn: "tf.FnRecord",
    meta: ProjectDeclMeta,
    enum_refs: list[tuple[str, int]],
) -> GeneratedSpec | None:
    """Synthesize an arbitrary-offset PCM getter/setter for a scalar pointer deref (`*p`)."""
    ptr_params = [p for p in fn.params if p.is_ptr]
    if len(ptr_params) != 1 or fn.features.has_null_guard or fn.features.has_ptr_arith:
        return None
    pp = ptr_params[0]
    if fn.params.index(pp) != 0:
        return None
    if pp.type_str.count("*") != 1:
        return None
    # Reject array indexing `p[i]` here (only direct `*p` deref)
    if re.search(rf"\b{re.escape(pp.name)}\s*\[", fn.body):
        return None
    if not re.search(rf"\*\s*{re.escape(pp.name)}\b", fn.body):
        return None
    base_ty = re.sub(r"\bconst\b", "", pp.type_str).replace("*", "").strip()
    el_cty, el_sk = c_type_to_lean_cty(base_ty, meta)
    if el_sk is None:
        return None

    sym = _fn_sym(fn)
    ident = sanitize_ident(fn.name)
    spec_name = f"{ident}AutoSpec"
    body_thm = f"{ident}_auto_body"
    fnvalid_thm = f"{ident}_auto_fnValid"
    ehyps = _render_enum_hyps(fn.name, enum_refs)
    hyp_block = ("\n" + "\n".join(ehyps)) if ehyps else ""

    if not fn.features.has_ptr_write:
        spec_code = "\n".join([
            f"/-- Arbitrary-offset scalar-pointer PCM getter for `{fn.name}` (`CLASS_1_ACCESSOR`). -/",
            f"def {spec_name} (tags : TypeEnv) : PCMFnSpec where",
            f"  paramTys := {sym}.params.map (·.ty)",
            f"  retTy := {sym}.retTy",
            f"  ghost := BlockId × Nat × Frac × Val",
            f"  pre := fun g args =>",
            f"    let (b, o, q, v) := g",
            f"    ⌜args.head? = some (.ptr b (Int64.ofInt (o : Int))) ∧ o < ptrDiffLimit⌝ ∗",
            f"    PointsTo tags b o q ({el_cty}) v",
            f"  post := fun g _ rv =>",
            f"    let (b, o, q, v) := g",
            f"    ⌜PCMRetCanon {sym}.retTy rv⌝ ∗",
            f"    PointsTo tags b o q ({el_cty}) v",
        ])
        body_code = "\n".join([
            f"{_hb_prefix(fn)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
            f"    {{n : Nat}}{hyp_block} :",
            f'    PCMBodyValid prog cfg ext n "{fn.name}" {sym} ({spec_name} prog.tags) := by',
            f"  pcm_enter",
            f"  rcases _g with ⟨b, o, q, v⟩",
            f"  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right",
            f"  simp only [List.head?_cons, Option.some.injEq] at heq",
            f"  subst heq",
            f"  pcm_steps",
        ])
        return GeneratedSpec(
            fn_name=fn.name,
            tier=fn.tier,
            pattern="c1_scalar_ptr_get_pcm",
            is_provable=True,
            uses_tags=True,
            spec_name=spec_name,
            body_thm=body_thm,
            fnvalid_thm=fnvalid_thm,
            tactic_name="pcm_auto_accessor",
            spec_code=spec_code,
            body_code=body_code,
            fnvalid_code="",
            notes=[f"arbitrary-offset scalar-pointer PCM getter on `*{pp.name}`"],
        )

    if fn.ret_type.strip() == "void" and len(fn.params) == 2:
        val_param = fn.params[1]
        if re.search(rf"\*\s*{re.escape(pp.name)}\s*=\s*{re.escape(val_param.name)}\s*;", fn.body):
            spec_code = "\n".join([
                f"/-- Arbitrary-offset scalar-pointer PCM setter for `{fn.name}` (`CLASS_1_ACCESSOR`). -/",
                f"def {spec_name} (tags : TypeEnv) : PCMFnSpec where",
                f"  paramTys := {sym}.params.map (·.ty)",
                f"  retTy := {sym}.retTy",
                f"  ghost := BlockId × Nat × Val",
                f"  pre := fun g args =>",
                f"    let (b, o, v) := g",
                f"    ⌜args.head? = some (.ptr b (Int64.ofInt (o : Int))) ∧ o < ptrDiffLimit⌝ ∗",
                f"    PointsToRW tags b o ({el_cty}) v",
                f"  post := fun g args rv =>",
                f"    let (b, o, _) := g",
                f"    ⌜rv = .void⌝ ∗",
                f"    PointsToRW tags b o ({el_cty}) (args[1]?.getD .undef)",
            ])
            body_code = "\n".join([
                f"{_hb_prefix(fn)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                f"    {{n : Nat}}{hyp_block} :",
                f'    PCMBodyValid prog cfg ext n "{fn.name}" {sym} ({spec_name} prog.tags) := by',
                f"  pcm_enter",
                f"  rcases _g with ⟨b, o, v⟩",
                f"  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right",
                f"  simp only [List.head?_cons, Option.some.injEq] at heq",
                f"  subst heq",
                f"  pcm_steps",
            ])
            return GeneratedSpec(
                fn_name=fn.name,
                tier=fn.tier,
                pattern="c1_scalar_ptr_set_pcm",
                is_provable=True,
                uses_tags=True,
                spec_name=spec_name,
                body_thm=body_thm,
                fnvalid_thm=fnvalid_thm,
                tactic_name="pcm_auto_accessor",
                spec_code=spec_code,
                body_code=body_code,
                fnvalid_code="",
                notes=[f"arbitrary-offset scalar-pointer PCM setter on `*{pp.name}`"],
            )

    return None


def _synthesize_fn_spec_pcm(
    fn: "tf.FnRecord",
    meta: ProjectDeclMeta,
    known_specs: dict[str, GeneratedSpec],
    all_fns: dict[str, "tf.FnRecord"],
) -> GeneratedSpec:
    """Synthesize a `SepLogic.PCM` (`PCMFnSpec` / `PCMBodyValid`) specification & proof."""
    sym = _fn_sym(fn)
    ident = sanitize_ident(fn.name)
    spec_name = f"{ident}AutoSpec"
    body_thm = f"{ident}_auto_body"
    fnvalid_thm = f"{ident}_auto_fnValid"
    enum_refs = _referenced_enum_consts(fn.body, meta)
    local_statics = _extract_fn_local_statics(fn.body, meta)
    ehyps = _render_enum_hyps(fn.name, enum_refs)

    # ------------------------------------------------------------------
    # CLASS_0_TRIVIAL: pure leaves, switches, and M8 `CStrVal` string-literal returns
    # ------------------------------------------------------------------
    if fn.tier == "CLASS_0_TRIVIAL":
        is_cstr = _returns_only_string_literals(fn)
        post_expr = (
            "pexists fun bs => CStrVal rv Frac.full bs"
            if is_cstr
            else f"⌜PCMRetCanon {sym}.retTy rv⌝"
        )
        if local_statics:
            # Handle addr-only or array function-local statics cleanly
            ghyps: list[str] = []
            ok = True
            for g in local_statics:
                gid = sanitize_ident(g.name)
                addr_only = bool(re.search(rf"&\s*{re.escape(g.name)}\b", fn.body)) and not bool(
                    re.search(rf"(?<!&)\b{re.escape(g.name)}\b", re.sub(rf"&\s*{re.escape(g.name)}\b", "", fn.body))
                )
                if addr_only:
                    ghyps.append(f"    {{b_{gid} : BlockId}} {{ty_{gid} : CTy}}")
                    ghyps.append(
                        f'    (_hlook_{gid} : (prog.fnStatics "{fn.name}" ++ prog.globalEnv).lookup "{g.name}" = some (b_{gid}, ty_{gid}))'
                    )
                elif g.is_array:
                    ghyps.append(f"    {{b_{gid} : BlockId}}")
                    ghyps.append(
                        f'    (_hlook_{gid} : (prog.fnStatics "{fn.name}" ++ prog.globalEnv).lookup "{g.name}" = some (b_{gid}, {g.lean_cty}))'
                    )
                else:
                    ok = False
                    break
            if ok:
                all_hyps = ehyps + ghyps
                hyp_block = ("\n" + "\n".join(all_hyps)) if all_hyps else ""
                spec_code = "\n".join([
                    f"/-- Small-footprint PCM specification for `{fn.name}` (`CLASS_0_TRIVIAL` + static local). -/",
                    f"def {spec_name} : PCMFnSpec where",
                    f"  paramTys := {sym}.params.map (·.ty)",
                    f"  retTy := {sym}.retTy",
                    f"  pre := fun _ _ => pemp",
                    f"  post := fun _ _ rv => {post_expr}",
                ])
                body_code = "\n".join([
                    f"{_hb_prefix(fn, mult=2)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                    f"    {{n : Nat}}{hyp_block} :",
                    f'    PCMBodyValid prog cfg ext n "{fn.name}" {sym} {spec_name} := by',
                    f"  pcm_auto_leaf",
                ])
                return GeneratedSpec(
                    fn_name=fn.name,
                    tier=fn.tier,
                    pattern="c0_switch_static_pcm" if fn.features.has_switch else "c0_static_pcm",
                    is_provable=True,
                    uses_tags=False,
                    spec_name=spec_name,
                    body_thm=body_thm,
                    fnvalid_thm=fnvalid_thm,
                    tactic_name="pcm_auto_leaf",
                    spec_code=spec_code,
                    body_code=body_code,
                    fnvalid_code="",
                    notes=["PCM leaf/switch with static local"],
                )
            return _make_template(fn, engine="pcm")

        spec_code = "\n".join([
            f"/-- Small-footprint PCM specification for `{fn.name}` (`CLASS_0_TRIVIAL`{', M8 CStrVal' if is_cstr else ''}). -/",
            f"def {spec_name} : PCMFnSpec where",
            f"  paramTys := {sym}.params.map (·.ty)",
            f"  retTy := {sym}.retTy",
            f"  pre := fun _ _ => pemp",
            f"  post := fun _ _ rv => {post_expr}",
        ])
        hyp_block = ("\n" + "\n".join(ehyps)) if ehyps else ""
        body_code = "\n".join([
            f"{_hb_prefix(fn)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
            f"    {{n : Nat}}{hyp_block} :",
            f'    PCMBodyValid prog cfg ext n "{fn.name}" {sym} {spec_name} := by',
            f"  pcm_auto_leaf",
        ])
        fnvalid_code = ""
        if not ehyps:
            fnvalid_code = "\n".join([
                f"theorem {fnvalid_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                f"    {{n : Nat}}",
                f'    (hfn : prog.fns "{fn.name}" = some {sym}) :',
                f'    PCMFnValid prog cfg ext n "{fn.name}" {spec_name} :=',
                f"  PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩ (fun i => {body_thm} (n := i)) n",
            ])
        if is_cstr:
            pat = "c0_str_switch_pcm" if fn.features.has_switch else "c0_str_leaf_pcm"
        else:
            pat = "c0_switch_pcm" if fn.features.has_switch else "c0_leaf_pcm"
        return GeneratedSpec(
            fn_name=fn.name,
            tier=fn.tier,
            pattern=pat,
            is_provable=True,
            uses_tags=False,
            spec_name=spec_name,
            body_thm=body_thm,
            fnvalid_thm=fnvalid_thm,
            tactic_name="pcm_auto_leaf",
            spec_code=spec_code,
            body_code=body_code,
            fnvalid_code=fnvalid_code,
            notes=["PCM empty-heap leaf" + (" with M8 CStrVal postcondition" if is_cstr else "")],
        )

    # ------------------------------------------------------------------
    # CLASS_1_ACCESSOR: globals (read & write!), arbitrary-offset partial structs, scalar ptrs
    # ------------------------------------------------------------------
    if fn.tier == "CLASS_1_ACCESSOR":
        # Sub-pattern 1a/1b: global getter OR mutable global setter (`PointsToRW`)
        if (
            fn.features.uses_globals
            and not fn.features.has_ptr_deref
            and not fn.features.has_ptr_write
            and not fn.internal_calls
            and not fn.external_calls
        ):
            g_infos = [meta.globals[g] for g in fn.features.uses_globals if g in meta.globals]
            if len(g_infos) == len(fn.features.uses_globals) and g_infos:
                written = [g for g in g_infos if _writes_global(fn.body, g.name)]
                # Mutable global setter (`void set_g(T v) { g = v; }`)
                if (
                    len(written) == 1
                    and len(g_infos) == 1
                    and fn.ret_type.strip() == "void"
                    and len(fn.params) == 1
                    and written[0].scalar_kind is not None
                    and re.search(rf"\b{re.escape(written[0].name)}\s*=\s*{re.escape(fn.params[0].name)}\s*;", fn.body)
                ):
                    g0 = written[0]
                    gid = sanitize_ident(g0.name)
                    spec_code = "\n".join([
                        f"/-- Mutable global-setter PCM specification for `{fn.name}` (`CLASS_1_ACCESSOR`). -/",
                        f"def {spec_name} (tags : TypeEnv) (b_{gid} : BlockId) : PCMFnSpec where",
                        f"  paramTys := {sym}.params.map (·.ty)",
                        f"  retTy := {sym}.retTy",
                        f"  ghost := Val",
                        f"  pre := fun g _ => PointsToRW tags b_{gid} 0 ({g0.lean_cty}) g",
                        f"  post := fun _ args rv => ⌜rv = .void⌝ ∗ PointsToRW tags b_{gid} 0 ({g0.lean_cty}) (args.head?.getD .undef)",
                    ])
                    ghyps = [
                        f"    {{b_{gid} : BlockId}}",
                        f'    (_hlook_{gid} : (prog.fnStatics "{fn.name}" ++ prog.globalEnv).lookup "{g0.name}" = some (b_{gid}, {g0.lean_cty}))',
                    ]
                    hyp_block = "\n" + "\n".join(ehyps + ghyps)
                    body_code = "\n".join([
                        f"{_hb_prefix(fn)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                        f"    {{n : Nat}}{hyp_block} :",
                        f'    PCMBodyValid prog cfg ext n "{fn.name}" {sym} ({spec_name} prog.tags b_{gid}) := by',
                        f"  pcm_auto_accessor",
                    ])
                    return GeneratedSpec(
                        fn_name=fn.name,
                        tier=fn.tier,
                        pattern="c1_global_set_pcm",
                        is_provable=True,
                        uses_tags=True,
                        spec_name=spec_name,
                        body_thm=body_thm,
                        fnvalid_thm=fnvalid_thm,
                        tactic_name="pcm_auto_accessor",
                        spec_code=spec_code,
                        body_code=body_code,
                        fnvalid_code="",
                        notes=[f"writes mutable global `{g0.name}` via `PointsToRW`"],
                    )

                # Read-only global getter (addr-only, array, or scalar `PointsTo`)
                if not written:
                    ghyps = []
                    scalar_globs: list[GlobalInfo] = []
                    ok = True
                    for g in g_infos:
                        gid = sanitize_ident(g.name)
                        addr_only = bool(re.search(rf"&\s*{re.escape(g.name)}\b", fn.body)) and not bool(
                            re.search(rf"(?<!&)\b{re.escape(g.name)}\b", re.sub(rf"&\s*{re.escape(g.name)}\b", "", fn.body))
                        )
                        if addr_only:
                            ghyps.append(f"    {{b_{gid} : BlockId}} {{ty_{gid} : CTy}}")
                            ghyps.append(
                                f'    (_hlook_{gid} : (prog.fnStatics "{fn.name}" ++ prog.globalEnv).lookup "{g.name}" = some (b_{gid}, ty_{gid}))'
                            )
                        elif g.is_array:
                            ghyps.append(f"    {{b_{gid} : BlockId}}")
                            ghyps.append(
                                f'    (_hlook_{gid} : (prog.fnStatics "{fn.name}" ++ prog.globalEnv).lookup "{g.name}" = some (b_{gid}, {g.lean_cty}))'
                            )
                        elif g.scalar_kind is not None:
                            ghyps.append(f"    {{b_{gid} : BlockId}}")
                            ghyps.append(
                                f'    (_hlook_{gid} : (prog.fnStatics "{fn.name}" ++ prog.globalEnv).lookup "{g.name}" = some (b_{gid}, {g.lean_cty}))'
                            )
                            scalar_globs.append(g)
                        else:
                            ok = False
                            break
                    if ok:
                        hyp_block = "\n" + "\n".join(ehyps + ghyps)
                        if not scalar_globs:
                            spec_code = "\n".join([
                                f"/-- Global-address PCM specification for `{fn.name}` (`CLASS_1_ACCESSOR`). -/",
                                f"def {spec_name} : PCMFnSpec where",
                                f"  paramTys := {sym}.params.map (·.ty)",
                                f"  retTy := {sym}.retTy",
                                f"  pre := fun _ _ => pemp",
                                f"  post := fun _ _ rv => ⌜PCMRetCanon {sym}.retTy rv⌝",
                            ])
                            spec_app = spec_name
                        else:
                            b_params = " ".join(f"(b_{sanitize_ident(g.name)} : BlockId)" for g in scalar_globs)
                            b_args = " ".join(f"b_{sanitize_ident(g.name)}" for g in scalar_globs)
                            gnames = []
                            gtys = []
                            pts = []
                            for i, g in enumerate(scalar_globs):
                                gnames.extend([f"q{i}", f"v{i}"])
                                gtys.extend(["Frac", "Val"])
                                pts.append(f"PointsTo tags b_{sanitize_ident(g.name)} 0 q{i} ({g.lean_cty}) v{i}")
                            pts_s = " ∗ ".join(pts)
                            spec_code = "\n".join([
                                f"/-- Read-only global PCM specification for `{fn.name}` (`CLASS_1_ACCESSOR`). -/",
                                f"def {spec_name} (tags : TypeEnv) {b_params} : PCMFnSpec where",
                                f"  paramTys := {sym}.params.map (·.ty)",
                                f"  retTy := {sym}.retTy",
                                f"  ghost := {' × '.join(gtys)}",
                                f"  pre := fun g _ => let ({', '.join(gnames)}) := g; {pts_s}",
                                f"  post := fun g _ rv => let ({', '.join(gnames)}) := g; ⌜PCMRetCanon {sym}.retTy rv⌝ ∗ {pts_s}",
                            ])
                            spec_app = f"({spec_name} prog.tags {b_args})"
                        body_code = "\n".join([
                            f"{_hb_prefix(fn)}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                            f"    {{n : Nat}}{hyp_block} :",
                            f'    PCMBodyValid prog cfg ext n "{fn.name}" {sym} {spec_app} := by',
                            f"  pcm_auto_accessor",
                        ])
                        return GeneratedSpec(
                            fn_name=fn.name,
                            tier=fn.tier,
                            pattern="c1_global_get_pcm",
                            is_provable=True,
                            uses_tags=bool(scalar_globs),
                            spec_name=spec_name,
                            body_thm=body_thm,
                            fnvalid_thm=fnvalid_thm,
                            tactic_name="pcm_auto_accessor",
                            spec_code=spec_code,
                            body_code=body_code,
                            fnvalid_code="",
                            notes=[f"reads/addresses global(s) via PCM: {', '.join(g.name for g in g_infos)}"],
                        )

        # Sub-pattern 1c: Arbitrary-offset partial-struct/union accessor (allows bitfields, arrays, ptr fields, multi-fields, 2-struct comparators!)
        if (
            not fn.internal_calls
            and not fn.external_calls
            and not fn.features.uses_globals
            and fn.features.has_ptr_deref
        ):
            res = _try_synth_pcm_struct_accessor(fn, meta, enum_refs)
            if res is not None:
                return res
            res = _try_synth_pcm_scalar_ptr_accessor(fn, meta, enum_refs)
            if res is not None:
                return res

    # Fallback: clean PCM template comment (zero `sorry`)
    return _make_template(fn, engine="pcm")


def render_unit_file(
    project: str,
    lean_module: str,
    namespace: str,
    unit_stem: str,
    generated: list[GeneratedSpec],
    *,
    generator_label: str = "scripts/gen_specs.py",
    engine: str = "seplogic",
) -> str:
    """Render a complete, self-contained Lean 4 verification file for one translation unit."""
    extra_imports: list[str] = []
    for g in generated:
        for imp in g.extra_imports:
            if imp and imp != lean_module and imp not in extra_imports:
                extra_imports.append(imp)

    logic_import = "import SepLogic.PCM" if engine == "pcm" else "import SepLogic"
    open_logic = "C99.Sem C99.Logic SepLogic.PCM" if engine == "pcm" else "C99.Sem C99.Logic"
    imports = [f"import {lean_module}"] + [f"import {imp}" for imp in extra_imports] + [logic_import]
    ns_open = f" {namespace}" if namespace else ""

    proved_counts: dict[str, int] = {}
    template_counts: dict[str, int] = {}
    for g in generated:
        if g.is_provable:
            proved_counts[g.tier] = proved_counts.get(g.tier, 0) + 1
        else:
            template_counts[g.tier] = template_counts.get(g.tier, 0) + 1

    header_stats = [
        f"- `{t}` auto-proved: {proved_counts.get(t, 0)} (templates: {template_counts.get(t, 0)})"
        for t in ("CLASS_0_TRIVIAL", "CLASS_1_ACCESSOR", "CLASS_2_WRAPPER", "CLASS_3_SIMPLE_LOOP")
        if proved_counts.get(t, 0) or template_counts.get(t, 0)
    ]

    out: list[str] = [
        *imports,
        "",
        "/-!",
        f"# Auto-Generated Step-Indexed Separation-Logic Proofs for `{unit_stem}.c` ({engine})",
        "",
        f"Synthesized by `{generator_label}` in bottom-up call-graph SCC order.",
        *header_stats,
        "-/",
        "",
        f"namespace {project}.Proof.Auto.{sanitize_ident(unit_stem)}",
        "",
        f"open C99 Machine {open_logic}{ns_open}",
        "",
    ]

    for g in generated:
        if g.is_provable:
            out.append(g.spec_code)
            out.append("")
            out.append(g.body_code)
            out.append("")
            if g.fnvalid_code:
                out.append(g.fnvalid_code)
                out.append("")
        else:
            out.append(g.spec_code)
            out.append("")

    out.append(f"end {project}.Proof.Auto.{sanitize_ident(unit_stem)}")
    out.append("")
    return "\n".join(out)
