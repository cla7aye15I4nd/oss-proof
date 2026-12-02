#!/usr/bin/env python3
"""Pragmatic Systems-C / ISO C2y (WG14 N3322) pre-proof UB audit scanner for oss-proof.

Scans either translated `.c.lean` files (`--project <Name>`) or raw `.c` / `.c.lean`
directories (`--dir <path>`) to identify genuine pre-proof memory-safety and undefined
behavior defect candidates (Categories A-F) that should be audited and patched in
`patches/<lib>.patch` BEFORE formal proof effort begins:

  - CAT_A_SIGNED_OVERFLOW    : unguarded signed `*=`, `+=`, `-=`, `++` on counters,
                               offsets, or capacities; unchecked `MAX - signed_var`;
                               signed left shifts `<<` of potentially negative/large values.
  - CAT_B_PTR_OOB_ARITH      : backward pointer loops forming one-before-start (`p >= base; p--`),
                               pointer addition `p + len` (non-zero/symbolic) preceding a
                               null check, pointer addition inside a bounds comparison, or
                               unguarded `p += step` before checking `step <= end - p`.
  - CAT_C_ALLOC_SIZE_OVERFLOW: `malloc`/`realloc`/`calloc` size expressions containing
                               unguarded `*=`, `*`, `+`, or `<<` wraparound.
  - CAT_D_FNPTR_CAST         : explicit function-pointer casts (C99 §6.3.2.3/8 incompatible
                               call UB, e.g., casting typed comparators for `qsort`).
  - CAT_E_BOUNDS_CHECK       : syscall/I/O error checks testing `== -1` instead of `< 0`
                               before arithmetic; unbounded loops with `continue` bypassing
                               equality bounds; unchecked index increments into fixed arrays.
  - CAT_F_ERROR_LEAK         : `goto <label>` or early error `return` paths after resource
                               allocations (`malloc`/`calloc`/`fopen`/`*_open`) without
                               matching cleanup.

Dialect Policy:
  - Default (`--dialect pragmatic-c2y`): explicitly follows Pragmatic Systems-C / ISO C2y
    (WG14 N3322) LP64 semantics. Benign patterns (`NULL + 0`, `p += 0`, `NULL - NULL`,
    zero-length `memcpy`/`memmove`/`memset`, untyped object-pointer casts under
    `-fno-strict-aliasing`, and two's-complement arithmetic right shifts `>>`) are NOT flagged.
  - Optional comparison mode (`--dialect strict-c17` or `--strict-c17`): additionally emits
    `CAT_STRICT_C17` (`LOW`) notices for those strict-C17 patterns to contrast policies.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass, field
import json
import os
from pathlib import Path
import re
import sys
import time
from typing import Iterable

SCRIPT_DIR = Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parent

C_KEYWORDS = {
    "auto", "break", "case", "char", "const", "continue", "default", "do",
    "double", "else", "enum", "extern", "float", "for", "goto", "if",
    "inline", "int", "long", "register", "restrict", "return", "short",
    "signed", "sizeof", "static", "struct", "switch", "typedef", "union",
    "unsigned", "void", "volatile", "while", "_Bool", "_Complex", "_Imaginary",
    "_Alignof", "_Alignas", "_Atomic", "_Generic", "_Noreturn", "_Static_assert",
    "typeof", "__typeof__", "__alignof__", "__extension__", "__attribute__",
    "NULL", "true", "false",
}

C_TYPE_WORDS = {
    "void", "char", "short", "int", "long", "float", "double", "signed",
    "unsigned", "const", "volatile", "restrict", "struct", "union", "enum",
    "static", "extern", "inline", "register", "_Bool", "_Atomic", "size_t",
    "ssize_t", "ptrdiff_t", "intptr_t", "uintptr_t", "int8_t", "uint8_t",
    "int16_t", "uint16_t", "int32_t", "uint32_t", "int64_t", "uint64_t",
    "bool", "va_list",
}

_STRIP_TOKEN_RE = re.compile(
    r"/-|/\*[\s\S]*?\*/|//[^\n]*|"
    r'(?<=[ \t\n\r])--(?=[ \t\n\r-])[^\n]*|'
    r'"(?:\\.|[^"\\\n])*"|'
    r"(?<![A-Za-z0-9_'])'(?:\\.|[^'\\\n]){1,8}'"
)


def strip_comments_and_strings(text: str, keep_strings: bool = False) -> str:
    """Fast regex-backed stripper for Lean (`/- -/`, `--`) and C (`/* */`, `//`) comments,
    and optionally string/char literals. Preserves newlines so line offsets remain valid.
    """
    if "/-" not in text:
        def _repl(m: re.Match[str]) -> str:
            s = m.group(0)
            if keep_strings and s[0] in ('"', "'"):
                return s
            if "\n" not in s:
                return " " * len(s)
            return "".join("\n" if c == "\n" else " " for c in s)
        return _STRIP_TOKEN_RE.sub(_repl, text)

    out: list[str] = []
    pos = 0
    n = len(text)
    while pos < n:
        m = _STRIP_TOKEN_RE.search(text, pos)
        if not m:
            out.append(text[pos:])
            break
        out.append(text[pos : m.start()])
        tok = m.group(0)
        if tok == "/-":
            depth = 1
            out.append("  ")
            i = m.end()
            while i < n and depth > 0:
                if text[i] == "/" and i + 1 < n and text[i + 1] == "-":
                    depth += 1
                    out.append("  ")
                    i += 2
                elif text[i] == "-" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    out.append("  ")
                    i += 2
                else:
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
            pos = i
        else:
            if keep_strings and tok[0] in ('"', "'"):
                out.append(tok)
            elif "\n" not in tok:
                out.append(" " * len(tok))
            else:
                out.append("".join("\n" if c == "\n" else " " for c in tok))
            pos = m.end()
    return "".join(out)


def find_matching_delim(text: str, open_idx: int, open_ch: str, close_ch: str) -> int:
    """Find the index of the matching closing delimiter on comment/string-stripped text."""
    depth = 0
    n = len(text)
    for i in range(open_idx, n):
        c = text[i]
        if c == open_ch:
            depth += 1
        elif c == close_ch:
            depth -= 1
            if depth == 0:
                return i
    return -1


def split_top_level_commas(text: str) -> list[str]:
    parts: list[str] = []
    cur: list[str] = []
    paren = bracket = brace = 0
    for c in text:
        if c == "(":
            paren += 1
        elif c == ")":
            paren = max(0, paren - 1)
        elif c == "[":
            bracket += 1
        elif c == "]":
            bracket = max(0, bracket - 1)
        elif c == "{":
            brace += 1
        elif c == "}":
            brace = max(0, brace - 1)
        elif c == "," and paren == 0 and bracket == 0 and brace == 0:
            parts.append("".join(cur).strip())
            cur = []
            continue
        cur.append(c)
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)
    return parts

SEVERITY_ORDER = {"HIGH": 0, "MEDIUM": 1, "LOW": 2}

CATEGORIES = [
    "CAT_A_SIGNED_OVERFLOW",
    "CAT_B_PTR_OOB_ARITH",
    "CAT_C_ALLOC_SIZE_OVERFLOW",
    "CAT_D_FNPTR_CAST",
    "CAT_E_BOUNDS_CHECK",
    "CAT_F_ERROR_LEAK",
]

STRICT_C17_CATEGORY = "CAT_STRICT_C17"

DEFAULT_UNSIGNED_TYPES = {
    "unsigned", "size_t", "uint8_t", "uint16_t", "uint32_t", "uint64_t",
    "uintptr_t", "uintmax_t", "uInt", "uLong", "uLongf", "Byte", "Bytef",
    "z_size_t", "z_crc_t", "bool", "_Bool", "U8", "U16", "U32", "U64",
    "BYTE", "u_char", "u_short", "u_int", "u_long", "uchar", "uint", "ulong",
    "__uint8_t", "__uint16_t", "__uint32_t", "__uint64_t", "uint_fast8_t",
    "uint_fast16_t", "uint_fast32_t", "uint_fast64_t", "uint_least8_t",
    "uint_least16_t", "uint_least32_t", "uint_least64_t",
}

DEFAULT_SIGNED_TYPES = {
    "signed", "int", "short", "long", "int8_t", "int16_t", "int32_t", "int64_t",
    "ssize_t", "ptrdiff_t", "intptr_t", "intmax_t", "off_t", "off64_t",
    "z_off_t", "z_off64_t", "S8", "S16", "S32", "S64",
    "__int8_t", "__int16_t", "__int32_t", "__int64_t", "__off_t", "__off64_t",
    "__ssize_t",
}

DEFAULT_PTR_TYPEDEFS = {
    "gzFile", "gz_statep", "z_streamp", "voidp", "voidpc", "voidpf", "Bytef",
}

SIGNED_MAX_TOKENS_RE = re.compile(
    r"\b(?:INT_MAX|LONG_MAX|LLONG_MAX|SHRT_MAX|SSIZE_MAX|PTRDIFF_MAX|"
    r"OFF_MAX|GZ_OFF_MAX|INT32_MAX|INT64_MAX|MAX_INT|MAX_OFF)\b|"
    r"\b(?:2147483647|9223372036854775807|0x7fffffff|0x7fffffffffffffff)[uUlL]*\b",
    re.IGNORECASE,
)

ALLOC_MAX_GUARD_RE = re.compile(
    r"\b(?:SIZE_MAX|INT_MAX|LONG_MAX|LLONG_MAX|SSIZE_MAX|UINT_MAX|ULONG_MAX|"
    r"2147483647|9223372036854775807|18446744073709551615|0x7fffffff|0xffffffff)\b|"
    r"\(\s*size_t\s*\)\s*-\s*1|~\s*\(\s*size_t\s*\)\s*0",
    re.IGNORECASE,
)

OFFSET_FIELD_NAMES = {
    "pos", "offset", "off", "len", "length", "size", "cap", "capacity",
    "max", "cur", "count", "num", "total", "nexceptions", "nwildcards",
    "nsuffixes", "nlabels", "avail", "skip", "used", "allocated",
}

IO_SYSCALL_FNS = {
    "lseek", "lseek64", "LSEEK", "read", "write", "pread", "pwrite",
    "ftell", "ftello", "ftello64",
}

ALLOC_CALL_FNS = {"malloc", "calloc", "realloc", "aligned_alloc", "zcalloc"}

OWNED_ACQUIRE_FNS = {"malloc", "calloc", "strdup", "strndup", "fopen", "fdopen"}

CLEANUP_FN_SUFFIXES = (
    "_free", "_close", "_destroy", "_release", "_cleanup", "_del", "_unref",
    "_safefree", "_free_all", "_dealloc", "_dispose", "_delete", "safefree",
)
CLEANUP_EXACT_FNS = {"free", "fclose", "close", "zcfree", "munmap", "safefree", "zfree", "cfree"}

CONTROL_KEYWORDS = {
    "if", "else", "for", "while", "do", "switch", "case", "default",
    "return", "break", "continue", "goto", "sizeof", "typeof", "__typeof__",
    "_Alignof", "_Static_assert", "struct", "union", "enum", "typedef", "extern",
}


@dataclass
class Finding:
    severity: str
    category: str
    rule: str
    file: str
    line: int
    function: str
    message: str
    snippet: str
    suggestion: str


@dataclass
class TypeContext:
    ptr_typedefs: set[str] = field(default_factory=set)
    signed_typedefs: set[str] = field(default_factory=lambda: set(DEFAULT_SIGNED_TYPES))
    unsigned_typedefs: set[str] = field(default_factory=lambda: set(DEFAULT_UNSIGNED_TYPES))
    fnptr_typedefs: set[str] = field(default_factory=set)
    # struct_name -> {field_name: kind ("signed"|"unsigned"|"ptr"|"fnptr"|"other")}
    struct_fields: dict[str, dict[str, str]] = field(default_factory=lambda: defaultdict(dict))
    # fallback field_name -> set of observed kinds across structs
    field_kinds: dict[str, set[str]] = field(default_factory=lambda: defaultdict(set))
    # typedef alias -> target struct name (e.g. "psl_vector_t" -> "psl_vector_t", "gz_statep" -> "gz_state")
    typedef_to_struct: dict[str, str] = field(default_factory=dict)
    macros: dict[str, str] = field(default_factory=dict)

    def classify_type(self, type_str: str) -> str:
        s = " ".join(type_str.split())
        if not s:
            return "unknown"
        if re.search(r"\(\s*\*", s):
            return "fnptr"
        if "*" in s:
            return "ptr"
        toks = re.findall(r"[A-Za-z_][A-Za-z0-9_]*", s)
        tok_set = set(toks)
        if tok_set & self.fnptr_typedefs:
            return "fnptr"
        if tok_set & self.ptr_typedefs:
            return "ptr"
        if "unsigned" in tok_set:
            return "unsigned"
        if "signed" in tok_set:
            return "signed"
        if "float" in tok_set or "double" in tok_set:
            return "other"
        if tok_set & self.unsigned_typedefs:
            return "unsigned"
        if tok_set & self.signed_typedefs:
            return "signed"
        if "char" in tok_set:
            # Plain `char` is signed on LP64 x86_64 Linux (default target).
            return "signed"
        return "unknown"

    def struct_of_type(self, type_str: str) -> str | None:
        m = re.search(r"\b(?:struct|union)\s+([A-Za-z_][A-Za-z0-9_]*)\b", type_str)
        if m:
            return m.group(1)
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", type_str):
            if tok in self.typedef_to_struct:
                return self.typedef_to_struct[tok]
            if tok in self.struct_fields:
                return tok
        return None

    def field_kind(self, base_struct: str | None, field_name: str) -> str:
        if base_struct and base_struct in self.struct_fields:
            k = self.struct_fields[base_struct].get(field_name)
            if k:
                return k
        ks = self.field_kinds.get(field_name, set())
        if len(ks) == 1:
            return next(iter(ks))
        return "unknown"


@dataclass
class AuditFunction:
    name: str
    file: str
    start_line: int
    body_start_line: int
    end_line: int
    ret_type: str
    params: list[tuple[str, str]]
    raw_body: str
    stripped_body: str
    source_kind: str


@dataclass
class VarEnv:
    kinds: dict[str, str] = field(default_factory=dict)
    structs: dict[str, str] = field(default_factory=dict)
    array_sizes: dict[str, int] = field(default_factory=dict)
    ptr_vars: set[str] = field(default_factory=set)
    signed_vars: set[str] = field(default_factory=set)
    unsigned_vars: set[str] = field(default_factory=set)


def _strip_c_preprocessor(stripped: str) -> str:
    """Blank out preprocessor directives (`#...`) while preserving line count."""
    lines = stripped.splitlines(keepends=True)
    out: list[str] = []
    in_pp = False
    for ln in lines:
        nl = "\n" if ln.endswith("\n") else ""
        body = ln[:-1] if nl else ln
        if in_pp or re.match(r"^[ \t]*#", body):
            out.append(" " * len(body) + nl)
            in_pp = body.rstrip().endswith("\\")
        else:
            out.append(ln)
    return "".join(out)


def _parse_struct_body_into_ctx(struct_name: str, body: str, ctx: TypeContext) -> None:
    """Extract field types from a struct body into `ctx`."""
    # Strip nested struct/union braces to keep top-level fields clean (also recurse on named nested structs).
    cleaned: list[str] = []
    i = 0
    n = len(body)
    while i < n:
        if body[i] == "{":
            j = find_matching_delim(body, i, "{", "}")
            if j < 0:
                break
            nested = body[i + 1 : j]
            # Parse nested anonymous struct fields into same struct_name
            _parse_struct_body_into_ctx(struct_name, nested, ctx)
            cleaned.append(" ")
            i = j + 1
        else:
            cleaned.append(body[i])
            i += 1
    flat = "".join(cleaned)
    for stmt in flat.split(";"):
        stmt = " ".join(stmt.split())
        if not stmt or stmt.startswith("#"):
            continue
        # Function pointer field: `int (*cmp)(...)`
        fn_m = re.search(r"\(\s*\*\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)\s*\(", stmt)
        if fn_m:
            fname = fn_m.group(1)
            ctx.struct_fields[struct_name][fname] = "fnptr"
            ctx.field_kinds[fname].add("fnptr")
            continue
        # Regular field declaration(s): `int a, b;` or `char *label;` or `int arr[16];`
        # Split declarators by top-level commas
        parts = split_top_level_commas(stmt)
        if not parts:
            continue
        first = parts[0]
        # Strip bit-field `: width` and array `[...]`
        first_clean = re.sub(r":\s*[^,]+$", "", first).strip()
        first_clean = re.sub(r"\[[^\]]*\]", "", first_clean).strip()
        m = re.match(r"^(.*?)([A-Za-z_][A-Za-z0-9_]*)$", first_clean)
        if not m or not m.group(1).strip():
            continue
        base_type = m.group(1).strip()
        base_no_star = base_type.rstrip("* ").strip()
        fname0 = m.group(2)
        kind0 = ctx.classify_type(base_type)
        if kind0 != "unknown":
            ctx.struct_fields[struct_name][fname0] = kind0
            ctx.field_kinds[fname0].add(kind0)
        for extra in parts[1:]:
            ec = re.sub(r":\s*[^,]+$", "", extra).strip()
            ec = re.sub(r"\[[^\]]*\]", "", ec).strip()
            em = re.match(r"^(\**)\s*([A-Za-z_][A-Za-z0-9_]*)$", ec)
            if em:
                stars, fname = em.group(1), em.group(2)
                ekind = ctx.classify_type(base_no_star + " " + stars)
                if ekind != "unknown":
                    ctx.struct_fields[struct_name][fname] = ekind
                    ctx.field_kinds[fname].add(ekind)


def populate_type_context(texts: Iterable[str], is_lean: bool) -> TypeContext:
    """Scan typedefs, structs, and macros across all files in a project or directory."""
    ctx = TypeContext()
    typedef_decls: list[tuple[str, str]] = []

    for stripped in texts:
        # 1. Macros (`c_stmt_macro` / `c_expr_macro` / `c_macro` / `#define`)
        if is_lean:
            for m in re.finditer(
                r"(?m)^\s*c_(?:stmt_macro|expr_macro|macro|define)\s+([A-Za-z_][A-Za-z0-9_]*)(?:\([^)]*\))?\s*:=\s*(.+)$",
                stripped,
            ):
                ctx.macros[m.group(1)] = m.group(2).strip()
        else:
            for m in re.finditer(
                r"(?m)^\s*#\s*define\s+([A-Za-z_][A-Za-z0-9_]*)(?:\([^)]*\))?\s+(.+)$",
                stripped,
            ):
                ctx.macros[m.group(1)] = m.group(2).strip()

        # 2. Struct definitions (`struct Foo { ... }` and `typedef struct ... { ... } Foo;`)
        for m in re.finditer(r"\b(?:c_typedef\s+|typedef\s+)?(?:c_struct\s+|struct\s+)([A-Za-z_][A-Za-z0-9_]*)?\s*\{", stripped):
            open_b = m.end() - 1
            close_b = find_matching_delim(stripped, open_b, "{", "}")
            if close_b < 0:
                continue
            tag_name = m.group(1) or ""
            tail = stripped[close_b + 1 : close_b + 120]
            alias_m = re.match(r"\s*([A-Za-z_][A-Za-z0-9_]*)\s*;", tail)
            alias_name = alias_m.group(1) if alias_m else ""
            sname = tag_name or alias_name
            if sname:
                _parse_struct_body_into_ctx(sname, stripped[open_b + 1 : close_b], ctx)
                if alias_name:
                    ctx.typedef_to_struct[alias_name] = sname
                    if alias_name != sname:
                        ctx.struct_fields[alias_name] = ctx.struct_fields[sname]

        # 2b. Enum typedefs (`typedef enum ... { ... } Foo;` -> integer type, not pointer/handle)
        for m in re.finditer(r"\b(?:c_typedef\s+|typedef\s+)enum(?:\s+[A-Za-z_][A-Za-z0-9_]*)?\s*\{", stripped):
            open_b = m.end() - 1
            close_b = find_matching_delim(stripped, open_b, "{", "}")
            if close_b < 0:
                continue
            tail = stripped[close_b + 1 : close_b + 120]
            alias_m = re.match(r"\s*([A-Za-z_][A-Za-z0-9_]*)\s*;", tail)
            if alias_m:
                ctx.signed_typedefs.add(alias_m.group(1))

        # 3. Typedefs (`c_typedef ...;` or `typedef ...;`)
        td_pat = r"(?m)^\s*c_typedef\s+([^;{]+);" if is_lean else r"(?m)^\s*typedef\s+([^;{]+);"
        for m in re.finditer(td_pat, stripped):
            decl = " ".join(m.group(1).split())
            fn_m = re.search(r"\(\s*\*\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)", decl)
            if fn_m:
                ctx.fnptr_typedefs.add(fn_m.group(1))
                ctx.ptr_typedefs.add(fn_m.group(1))
                continue
            name_m = re.search(r"([A-Za-z_][A-Za-z0-9_]*)\s*(?:\[[^\]]*\])?$", decl)
            if not name_m:
                continue
            tname = name_m.group(1)
            lhs = decl[: name_m.start()].strip()
            typedef_decls.append((tname, lhs))
            if "*" in lhs:
                ctx.ptr_typedefs.add(tname)
                sm = re.search(r"\bstruct\s+([A-Za-z_][A-Za-z0-9_]*)\b", lhs)
                if sm:
                    ctx.typedef_to_struct[tname] = sm.group(1)
                else:
                    lhs_toks = [t for t in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", lhs) if t not in ("const", "volatile", "restrict")]
                    if lhs_toks:
                        ctx.typedef_to_struct[tname] = lhs_toks[-1]

    # Transitive closure for pointer, signed, and unsigned typedefs
    changed = True
    while changed:
        changed = False
        for tname, lhs in typedef_decls:
            toks = set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", lhs))
            if tname not in ctx.ptr_typedefs and ("*" in lhs or (toks & ctx.ptr_typedefs)):
                ctx.ptr_typedefs.add(tname)
                changed = True
            if tname not in ctx.ptr_typedefs:
                if tname not in ctx.unsigned_typedefs and ("unsigned" in toks or (toks & ctx.unsigned_typedefs)):
                    ctx.unsigned_typedefs.add(tname)
                    changed = True
                elif tname not in ctx.signed_typedefs and tname not in ctx.unsigned_typedefs and (toks & ctx.signed_typedefs):
                    ctx.signed_typedefs.add(tname)
                    changed = True
            if tname not in ctx.typedef_to_struct:
                for tok in toks:
                    if tok in ctx.typedef_to_struct:
                        ctx.typedef_to_struct[tname] = ctx.typedef_to_struct[tok]
                        changed = True
                        break
                    if tok in ctx.struct_fields:
                        ctx.typedef_to_struct[tname] = tok
                        changed = True
                        break

    return ctx


def parse_c_lean_functions(file_path: Path, raw: str, stripped: str) -> list[AuditFunction]:
    """Parse every `c_fn` in a `.c.lean` file with exact body line offsets."""
    rel = str(file_path.relative_to(ROOT)) if file_path.is_relative_to(ROOT) else str(file_path)
    out: list[AuditFunction] = []
    for m in re.finditer(r"(?m)^[ \t]*c_fn\b", stripped):
        start_pos = m.end()
        start_line = raw.count("\n", 0, m.start()) + 1
        open_paren = stripped.find("(", start_pos)
        if open_paren < 0:
            continue
        close_paren = find_matching_delim(stripped, open_paren, "(", ")")
        if close_paren < 0:
            continue
        header = " ".join(stripped[start_pos:open_paren].split())
        name_m = re.search(r"([A-Za-z_][A-Za-z0-9_]*)\s*$", header)
        if not name_m:
            continue
        fn_name = name_m.group(1)
        ret_type = header[: name_m.start()].strip()
        open_brace = stripped.find("{", close_paren + 1)
        if open_brace < 0:
            continue
        close_brace = find_matching_delim(stripped, open_brace, "{", "}")
        if close_brace < 0:
            continue
        body_start_line = raw.count("\n", 0, open_brace) + 1
        end_line = raw.count("\n", 0, close_brace) + 1
        params_raw = stripped[open_paren + 1 : close_paren].strip()
        params = _parse_params_simple(params_raw)
        out.append(
            AuditFunction(
                name=fn_name,
                file=rel,
                start_line=start_line,
                body_start_line=body_start_line,
                end_line=end_line,
                ret_type=ret_type,
                params=params,
                raw_body=raw[open_brace + 1 : close_brace],
                stripped_body=stripped[open_brace + 1 : close_brace],
                source_kind="c.lean",
            )
        )
    return out


def _strip_extern_c_wrappers(code: str, raw: str) -> str:
    """Neutralize `extern "C" { ... }` linkage wrappers while preserving offsets and line numbers.

    Because `code` has comments and string literals blanked to spaces, `extern "C" {`
    appears in `code` as `extern     {`. Confirm the linkage string literal in `raw`,
    then neutralize `extern ... {` and its matching `}` so enclosed C functions sit at
    brace depth 0.
    """
    if "extern" not in code:
        return code
    chars = list(code)
    changed = False
    for m in re.finditer(r"\bextern\b([ \t\r\n]*)\{", code):
        raw_span = raw[m.start() : m.end()]
        if not re.match(
            r'^extern(?:\s|/\*[\s\S]*?\*/|//[^\n]*)*"[^"]*"(?:\s|/\*[\s\S]*?\*/|//[^\n]*)*\{$',
            raw_span,
        ):
            continue
        open_b = m.end() - 1
        close_b = find_matching_delim(code, open_b, "{", "}")
        for k in range(m.start(), open_b):
            if chars[k] != "\n":
                chars[k] = " "
        chars[open_b] = ";"
        if close_b >= 0:
            chars[close_b] = ";"
        changed = True
    return "".join(chars) if changed else code


def parse_raw_c_functions(file_path: Path, raw: str, stripped: str) -> list[AuditFunction]:
    """Parse top-level C function definitions in a raw `.c` file."""
    rel = str(file_path.relative_to(ROOT)) if file_path.is_relative_to(ROOT) else str(file_path)
    code = _strip_extern_c_wrappers(_strip_c_preprocessor(stripped), raw)
    out: list[AuditFunction] = []
    n = len(code)
    i = 0
    brace_depth = 0

    while i < n:
        ch = code[i]
        if ch == "{":
            brace_depth += 1
            i += 1
            continue
        if ch == "}":
            brace_depth = max(0, brace_depth - 1)
            i += 1
            continue
        if ch == "(" and brace_depth == 0:
            close_p = find_matching_delim(code, i, "(", ")")
            if close_p < 0:
                break
            # Check what follows `)`: skip whitespace and optional `__attribute__((...))` / `const`
            j = close_p + 1
            while j < n and code[j] in " \t\r\n":
                j += 1
            while j < n and code[j : j + 13] == "__attribute__":
                ap = code.find("(", j)
                if ap < 0:
                    break
                ac = find_matching_delim(code, ap, "(", ")")
                if ac < 0:
                    break
                j = ac + 1
                while j < n and code[j] in " \t\r\n":
                    j += 1
            if j < n and code[j] == "{":
                close_b = find_matching_delim(code, j, "{", "}")
                if close_b < 0:
                    break
                # Look backwards from `i` to the previous `;`, `}`, or start of file
                h_start = max(code.rfind(";", 0, i), code.rfind("}", 0, i)) + 1
                header = " ".join(code[h_start:i].split())
                # Exclude `= (...) {` compound literals or macro invocations without return type
                if "=" not in header and header:
                    name_m = re.search(r"([A-Za-z_][A-Za-z0-9_]*)\s*$", header)
                    if name_m:
                        fn_name = name_m.group(1)
                        ret_type = header[: name_m.start()].strip()
                        if fn_name not in CONTROL_KEYWORDS and ret_type and not ret_type.endswith("typedef"):
                            start_line = raw.count("\n", 0, h_start + (len(code[h_start:i]) - len(code[h_start:i].lstrip()))) + 1
                            body_start_line = raw.count("\n", 0, j) + 1
                            end_line = raw.count("\n", 0, close_b) + 1
                            params = _parse_params_simple(code[i + 1 : close_p].strip())
                            out.append(
                                AuditFunction(
                                    name=fn_name,
                                    file=rel,
                                    start_line=start_line,
                                    body_start_line=body_start_line,
                                    end_line=end_line,
                                    ret_type=ret_type,
                                    params=params,
                                    raw_body=raw[j + 1 : close_b],
                                    stripped_body=stripped[j + 1 : close_b],
                                    source_kind="c",
                                )
                            )
                i = close_b + 1
                continue
            i = close_p + 1
            continue
        i += 1
    return out


def _parse_params_simple(params_raw: str) -> list[tuple[str, str]]:
    if not params_raw or params_raw == "void":
        return []
    res: list[tuple[str, str]] = []
    for raw_p in split_top_level_commas(params_raw):
        s = " ".join(raw_p.split())
        if not s or s == "void" or s == "...":
            continue
        fn_m = re.search(r"\(\s*\*\s*([A-Za-z_][A-Za-z0-9_]*)?\s*\)\s*\(", s)
        if fn_m:
            res.append((s, fn_m.group(1) or ""))
            continue
        arr_m = re.match(r"^(.*?)([A-Za-z_][A-Za-z0-9_]*)\s*\[[^\]]*\]$", s)
        if arr_m:
            res.append((arr_m.group(1).strip() + " *", arr_m.group(2)))
            continue
        m = re.match(r"^(.*?)([A-Za-z_][A-Za-z0-9_]*)$", s)
        if m and m.group(1).strip():
            res.append((m.group(1).strip(), m.group(2)))
    return res


def build_var_env(fn: AuditFunction, ctx: TypeContext) -> VarEnv:
    """Build local variable type, signedness, struct, and array-size map for `fn`."""
    env = VarEnv()

    def register(type_str: str, name: str, array_len: int | None = None) -> None:
        if not name or name in CONTROL_KEYWORDS or name in C_KEYWORDS:
            return
        if array_len is not None:
            env.kinds[name] = "ptr"
            env.ptr_vars.add(name)
            env.array_sizes[name] = array_len
            return
        kind = ctx.classify_type(type_str)
        env.kinds[name] = kind
        if kind in ("ptr", "fnptr"):
            env.ptr_vars.add(name)
        elif kind == "signed":
            env.signed_vars.add(name)
        elif kind == "unsigned":
            env.unsigned_vars.add(name)
        sname = ctx.struct_of_type(type_str)
        if sname:
            env.structs[name] = sname

    for pty, pname in fn.params:
        register(pty, pname)

    # Scan local variable declarations at statement level
    decl_re = re.compile(
        r"(?m)^[ \t]*(?:(?:static|const|volatile|register|restrict|signed|unsigned|short|long|struct|union|enum)\s+)*"
        r"([A-Za-z_][A-Za-z0-9_]*)"
        r"((?:\s+(?:signed|unsigned|short|long|int|char|const|volatile|restrict|\*))*)"
        r"\s+([^;={}()]+);"
    )
    for m in decl_re.finditer(fn.stripped_body):
        full_prefix = fn.stripped_body[m.start() : m.start(3)].strip()
        first_word = full_prefix.split()[0]
        if first_word in (CONTROL_KEYWORDS - {"struct", "union", "enum"}) or first_word in ("return", "goto", "case"):
            continue
        # Only accept if prefix looks like a type (known C type, struct/union/enum, typedef, or pointer declarator `*name`)
        decl_body_lstrip = m.group(3).lstrip()
        if (
            "*" not in full_prefix
            and not re.match(r"^\*+[A-Za-z_]", decl_body_lstrip)
            and first_word not in C_TYPE_WORDS
            and first_word not in ctx.signed_typedefs
            and first_word not in ctx.unsigned_typedefs
            and first_word not in ctx.ptr_typedefs
            and first_word not in ctx.struct_fields
            and first_word not in ctx.typedef_to_struct
            and not first_word.endswith("_t")
        ):
            continue
        decls = split_top_level_commas(m.group(3))
        base_no_star = full_prefix.rstrip("* ").strip()
        for idx, d in enumerate(decls):
            d = d.strip()
            if not d:
                continue
            # Strip initializer `= ...`
            d = d.split("=", 1)[0].strip()
            arr_m = re.match(r"^(\**)\s*([A-Za-z_][A-Za-z0-9_]*)\s*\[\s*(0[xX][0-9a-fA-F]+|0[bB][01]+|\d+)[uUlL]*\s*\]$", d)
            if arr_m:
                arr_len = _parse_c_int_literal(arr_m.group(3))
                if arr_len is not None:
                    register(base_no_star + " " + arr_m.group(1), arr_m.group(2), array_len=arr_len)
                    continue
            var_m = re.match(r"^(\**)\s*([A-Za-z_][A-Za-z0-9_]*)$", d)
            if var_m:
                stars = var_m.group(1)
                if idx == 0:
                    ty = full_prefix + " " + stars
                else:
                    ty = base_no_star + " " + stars
                register(ty, var_m.group(2))

    # Also handle initialized declarations like `const char *end = graph + length;` or `const char * end = ...;`
    init_decl_re = re.compile(
        r"(?m)^[ \t]*((?:(?:static|const|volatile|register|restrict|signed|unsigned|short|long|struct|union|enum)\s+)*"
        r"[A-Za-z_][A-Za-z0-9_]*(?:\s+(?:signed|unsigned|short|long|int|char|const|volatile|restrict))*"
        r"(?:\s*\*+)?)(?:\s+|(?<=\*))([A-Za-z_][A-Za-z0-9_]*)\s*="
    )
    for m in init_decl_re.finditer(fn.stripped_body):
        ty = " ".join(m.group(1).split())
        vname = m.group(2)
        first_word = ty.split()[0]
        if first_word in (CONTROL_KEYWORDS - {"struct", "union", "enum"}):
            continue
        if (
            "*" in ty
            or first_word in C_TYPE_WORDS
            or first_word in ctx.signed_typedefs
            or first_word in ctx.unsigned_typedefs
            or first_word in ctx.ptr_typedefs
            or first_word in ctx.struct_fields
            or first_word in ctx.typedef_to_struct
            or first_word.endswith("_t")
        ):
            register(ty, vname)

    return env


def classify_lvalue(lval: str, env: VarEnv, ctx: TypeContext) -> str:
    """Classify an lvalue expression (`x`, `*p`, `v->max`, `state->x.pos`) as signed/unsigned/ptr/unknown."""
    s = " ".join(lval.split()).strip("()")
    if not s:
        return "unknown"
    # Pointer dereference `*p`
    if s.startswith("*"):
        inner = s[1:].strip("() ")
        if inner in env.ptr_vars:
            # Double pointer deref like `*offset` / `*pos` where param is `T **`
            return "ptr_deref"
        return "unknown"
    # Member access chain `a->b.c` or `a->b`
    if "->" in s or "." in s:
        parts = re.split(r"->|\.", s)
        base = parts[0].strip("*() ")
        field_name = parts[-1].strip()
        field_name = re.sub(r"\[.*\]$", "", field_name).strip()
        base_struct = env.structs.get(base)
        k = ctx.field_kind(base_struct, field_name)
        if k != "unknown":
            return k
        # Check intermediate struct if 3-part like `state->x.pos`
        if len(parts) >= 3:
            k2 = ctx.field_kind(None, field_name)
            if k2 != "unknown":
                return k2
        return "unknown"
    # Simple identifier
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", s):
        return env.kinds.get(s, "unknown")
    return "unknown"


def is_double_ptr_param(name: str, fn: AuditFunction) -> bool:
    for pty, pname in fn.params:
        if pname == name and pty.count("*") >= 2:
            return True
    return False


def _line_of_offset(fn: AuditFunction, offset: int) -> int:
    return fn.body_start_line + fn.stripped_body.count("\n", 0, offset)


def _snippet_at(fn: AuditFunction, offset: int) -> str:
    lines = fn.raw_body.splitlines()
    idx = fn.stripped_body.count("\n", 0, offset)
    if 0 <= idx < len(lines):
        return lines[idx].strip()[:140]
    return ""


def _preceding_window(body: str, pos: int, max_lines: int = 14) -> str:
    """Return up to `max_lines` preceding lines before `pos` inside the same function."""
    start = pos
    nl_count = 0
    while start > 0 and nl_count < max_lines:
        start -= 1
        if body[start] == "\n":
            nl_count += 1
    return body[start:pos]


def _inside_loop(body: str, pos: int) -> tuple[bool, str]:
    """Return `(in_loop, enclosing_loop_header)` if `pos` is inside a `for`/`while`/`do` block."""
    # Find enclosing braces around `pos`
    stack: list[int] = []
    for i in range(pos):
        ch = body[i]
        if ch == "{":
            stack.append(i)
        elif ch == "}" and stack:
            stack.pop()
    for open_b in reversed(stack):
        prefix = body[max(0, open_b - 220) : open_b]
        # Strip trailing whitespace
        pr = prefix.rstrip()
        if pr.endswith("do"):
            return True, "do"
        if pr.endswith(")"):
            # Find matching `(`
            close_p = len(prefix) - (len(prefix) - len(pr)) - 1
            depth = 0
            open_p = -1
            for k in range(close_p, -1, -1):
                if prefix[k] == ")":
                    depth += 1
                elif prefix[k] == "(":
                    depth -= 1
                    if depth == 0:
                        open_p = k
                        break
            if open_p >= 0:
                kw_m = re.search(r"\b(for|while)\s*$", prefix[:open_p])
                if kw_m:
                    return True, prefix[kw_m.start() : close_p + 1]
    return False, ""


def _is_zero_literal(expr: str) -> bool:
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        inner = s[1:-1].strip()
        if find_matching_delim(s, 0, "(", ")") == len(s) - 1:
            s = inner
        else:
            break
    return bool(re.fullmatch(r"0+[uUlL]*|0[xX]0+[uUlL]*", s))


def _parse_c_int_literal(tok: str) -> int | None:
    """Parse a C integer literal (hex `0x...`, binary `0b...`, octal `0...`, or decimal)."""
    s = re.sub(r"[uUlL]+$", "", tok.strip())
    if not s:
        return None
    try:
        if s.startswith(("0x", "0X")):
            return int(s, 16)
        if s.startswith(("0b", "0B")):
            return int(s, 2)
        if len(s) > 1 and s.startswith("0"):
            if all(ch in "01234567" for ch in s):
                return int(s, 8)
            return None
        if s.isdigit():
            return int(s, 10)
        return None
    except ValueError:
        return None


def _is_const_int(expr: str) -> int | None:
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        if find_matching_delim(s, 0, "(", ")") == len(s) - 1:
            s = s[1:-1].strip()
        else:
            break
    m = re.fullmatch(r"(-?)(0[xX][0-9a-fA-F]+|0[bB][01]+|\d+)[uUlL]*", s)
    if not m:
        return None
    val = _parse_c_int_literal(m.group(2))
    if val is None:
        return None
    return -val if m.group(1) == "-" else val


def _is_null_literal(expr: str) -> bool:
    s = " ".join(expr.split())
    return s in ("NULL", "0", "((void *)0)", "(void *)0", "((void*)0)", "(void*)0", "Z_NULL")


# ---------------------------------------------------------------------------
# Category A: Signed Integer Overflow & Signed Left-Shift UB
# ---------------------------------------------------------------------------

def _has_signed_guard(window: str, lval: str, rhs: str = "") -> bool:
    """Check whether `window` guards `lval` against signed overflow."""
    lval_esc = re.escape(lval.strip())
    if SIGNED_MAX_TOKENS_RE.search(window):
        # Verify the max constant guard mentions either the variable/field or a helper like `gz_room`
        short = lval.split("->")[-1].split(".")[-1].strip()
        if re.search(lval_esc, window) or (short and re.search(rf"\b{re.escape(short)}\b", window)):
            return True
        if rhs and re.search(rf"\b{re.escape(rhs.strip())}\b", window):
            return True
    # Helper function room/clamp check (e.g., `gz_room(state, n)`)
    if re.search(r"\b(?:gz_room|safe_add|ckd_add|__builtin_add_overflow|__builtin_mul_overflow|__builtin_sub_overflow)\b", window):
        return True
    # Explicit subtraction/overflow guard `MAX - x < rhs` or `x <= MAX - rhs` or `x < MAX`
    if re.search(rf"\b[A-Z][A-Z0-9_]*MAX\b\s*-\s*{lval_esc}", window):
        return True
    if re.search(rf"{lval_esc}\s*(?:<|<=|==|>=|>)\s*(?:[A-Z][A-Z0-9_]*MAX|2147483647|9223372036854775807)", window):
        return True
    return False


def check_cat_a_signed_overflow(fn: AuditFunction, env: VarEnv, ctx: TypeContext) -> list[Finding]:
    findings: list[Finding] = []
    body = fn.stripped_body

    # A1: Signed multiplicative growth (`x *= expr`, `x <<= expr`)
    for m in re.finditer(
        r"\b([A-Za-z_][A-Za-z0-9_]*(?:(?:->|\.)[A-Za-z_][A-Za-z0-9_]*)*)\s*(\*=|<<=)\s*([^;),]+)",
        body,
    ):
        lval, op, rhs = m.group(1), m.group(2), m.group(3).strip()
        kind = classify_lvalue(lval, env, ctx)
        if kind != "signed":
            continue
        cval = _is_const_int(rhs)
        if cval in (0, 1):
            continue
        win = _preceding_window(body, m.start(), max_lines=16)
        if _has_signed_guard(win, lval, rhs):
            continue
        # Also skip if rhs is bounded small constant and lval is known small local initialized < 100 outside loop
        in_loop, _ = _inside_loop(body, m.start())
        is_field = "->" in lval or "." in lval
        if not in_loop and not is_field and cval is not None and abs(cval) <= 16:
            # Check if lval is bounded in preceding lines (e.g. `if (x < 1000)`)
            if re.search(rf"\b{re.escape(lval)}\s*<=?\s*\d+", win):
                continue
        findings.append(
            Finding(
                severity="HIGH",
                category="CAT_A_SIGNED_OVERFLOW",
                rule="signed_mul_growth",
                file=fn.file,
                line=_line_of_offset(fn, m.start()),
                function=fn.name,
                message=f"Unguarded signed multiplicative growth `{lval} {op} {rhs}` may overflow signed integer type.",
                snippet=_snippet_at(fn, m.start()),
                suggestion=f"Guard before scaling, e.g., `if ({lval} > INT_MAX / {rhs}) return -1;` (or use unsigned `size_t`).",
            )
        )

    # A2: `MAX_CONST - signed_var` without non-negative guard on `signed_var` (catches `gzseek64`)
    for m in re.finditer(
        r"\b(INT_MAX|LONG_MAX|LLONG_MAX|SSIZE_MAX|PTRDIFF_MAX|OFF_MAX|GZ_OFF_MAX|INT32_MAX|INT64_MAX)\s*-\s*"
        r"([A-Za-z_][A-Za-z0-9_]*(?:(?:->|\.)[A-Za-z_][A-Za-z0-9_]*)*)\b",
        body,
    ):
        max_tok, var = m.group(1), m.group(2)
        kind = classify_lvalue(var, env, ctx)
        if kind != "signed":
            continue
        # Check same line before `MAX - var` and preceding window for `var > 0`, `var >= 0`, or `var < 0` rejection
        line_start = body.rfind("\n", 0, m.start()) + 1
        same_line_before = body[line_start : m.start()]
        win = _preceding_window(body, m.start(), max_lines=10)
        var_esc = re.escape(var)
        nonneg_guard = (
            re.search(rf"\b{var_esc}\s*(?:>|>=)\s*0\b", same_line_before)
            or re.search(rf"\b0\s*(?:<|<=)\s*{var_esc}\b", same_line_before)
            or re.search(rf"\bif\s*\([^)]*{var_esc}\s*(?:<|<=)\s*0[^)]*\)\s*(?:return|goto)", win)
            or re.search(rf"\bif\s*\([^)]*{var_esc}\s*(?:>|>=)\s*0", win)
        )
        if nonneg_guard:
            continue
        findings.append(
            Finding(
                severity="HIGH",
                category="CAT_A_SIGNED_OVERFLOW",
                rule="signed_max_minus_unchecked",
                file=fn.file,
                line=_line_of_offset(fn, m.start()),
                function=fn.name,
                message=f"`{max_tok} - {var}` overflows signed integer if `{var}` can be negative.",
                snippet=_snippet_at(fn, m.start()),
                suggestion=f"Guard non-negativity before subtracting from `{max_tok}`: `if ({var} > 0 && ... {max_tok} - {var})`.",
            )
        )

    # A3: Unguarded signed `+=` / `-=` on offsets, positions, capacities, or inside loops
    for m in re.finditer(
        r"\b([A-Za-z_][A-Za-z0-9_]*(?:(?:->|\.)[A-Za-z_][A-Za-z0-9_]*)*)\s*(\+=|-=)\s*([^;]+);",
        body,
    ):
        lval, op, rhs = m.group(1), m.group(2), " ".join(m.group(3).split())
        kind = classify_lvalue(lval, env, ctx)
        if kind != "signed":
            continue
        # Ignore decrementing a non-negative countdown or `for (i = ...; i < n; i += k)` bounded induction
        in_loop, loop_hdr = _inside_loop(body, m.start())
        cval = _is_const_int(rhs)
        if cval == 0:
            continue
        field_leaf = lval.split("->")[-1].split(".")[-1]
        is_offset_like = (
            field_leaf in OFFSET_FIELD_NAMES
            or lval in OFFSET_FIELD_NAMES
            or (any(t in fn.stripped_body for t in ("z_off64_t", "off_t", "off64_t"))
                and lval in ("pos", "offset", "off"))
        )
        # Skip simple local loop index `for (i = 0; i < n; i += ...)`
        if loop_hdr.startswith("for") and re.search(rf"\b{re.escape(lval)}\s*<\s*", loop_hdr) and cval is not None and cval <= 8:
            continue
        # Only flag if offset/position/size-like OR inside loop with non-constant RHS
        if not is_offset_like and not (in_loop and cval is None):
            continue
        win = _preceding_window(body, m.start(), max_lines=16)
        if _has_signed_guard(win, lval, rhs):
            continue
        # Also suppress if rhs is explicitly bounded by `lval` itself (e.g., `if (n > rem) n = rem; rem -= n;`)
        if op == "-=" and re.search(rf"\b{re.escape(rhs)}\s*(?:<=?|<)\s*{re.escape(lval)}\b|\b{re.escape(lval)}\s*(?:>=?|>)\s*{re.escape(rhs)}\b", win):
            continue
        # Suppress subtracting a 32-bit unsigned value from a non-negative 64-bit signed offset
        # (e.g. `if (offset < 0) return -1; offset -= state->strm.avail_in;` cannot underflow INT64_MIN)
        if op == "-=" and re.search(rf"\bif\s*\([^)]*\b{re.escape(lval)}\s*<\s*0", win):
            if classify_lvalue(rhs, env, ctx) == "unsigned" and re.search(r"\b(?:z_off64_t|off64_t|off_t|int64_t|long)\b", fn.stripped_body):
                continue
        # Suppress `pos += offset;` when preceded by `if (offset < -pos)` AND `MAX - pos`
        if op == "+=" and SIGNED_MAX_TOKENS_RE.search(win):
            continue
        sev = "HIGH" if ("->" in lval or "." in lval or is_offset_like) else "MEDIUM"
        findings.append(
            Finding(
                severity=sev,
                category="CAT_A_SIGNED_OVERFLOW",
                rule="signed_add_sub_overflow",
                file=fn.file,
                line=_line_of_offset(fn, m.start()),
                function=fn.name,
                message=f"Unguarded signed `{lval} {op} {rhs}` may overflow signed integer bounds.",
                snippet=_snippet_at(fn, m.start()),
                suggestion=f"Check remaining headroom before updating `{lval}` (e.g., `if (MAX - {lval} < {rhs}) return -1;`).",
            )
        )

    # A4: Unguarded signed `++` on struct/counter fields or unbounded-loop counters
    for m in re.finditer(
        r"(?:\+\+\s*([A-Za-z_][A-Za-z0-9_]*(?:(?:->|\.)[A-Za-z_][A-Za-z0-9_]*)*)|"
        r"([A-Za-z_][A-Za-z0-9_]*(?:(?:->|\.)[A-Za-z_][A-Za-z0-9_]*)*)\s*\+\+)",
        body,
    ):
        lval = m.group(1) or m.group(2)
        kind = classify_lvalue(lval, env, ctx)
        if kind != "signed":
            continue
        in_loop, loop_hdr = _inside_loop(body, m.start())
        field_leaf = lval.split("->")[-1].split(".")[-1]
        is_struct_counter = ("->" in lval or "." in lval) and (
            field_leaf in OFFSET_FIELD_NAMES or field_leaf.startswith("n")
        )
        # Skip if inside a `for` header itself (`for (i = 0; i < n; i++)`) where `i < ...` bounds `i`
        line_start = body.rfind("\n", 0, m.start()) + 1
        line_end = body.find("\n", m.end())
        line_str = body[line_start : line_end if line_end >= 0 else len(body)]
        if re.search(rf"\bfor\s*\([^;]*;[^;]*\b{re.escape(lval)}\s*<", line_str):
            continue
        if loop_hdr.startswith("for") and re.search(rf"\b{re.escape(lval)}\s*<", loop_hdr):
            continue
        # Only flag struct counters/offsets (e.g., `psl->nexceptions++`, `state->x.pos++`) OR counters in unbounded loops
        if not is_struct_counter:
            if not in_loop:
                continue
            # Check if loop has an explicit small upper bound on `lval` (e.g. `if (++nlabels > 8) break;`, `if (i == 7) return 0;`)
            if re.search(rf"(?:\+\+\s*{re.escape(lval)}|{re.escape(lval)}\s*\+\+)\s*(?:>|>=|==|<|<=)", line_str):
                continue
            if re.search(rf"\b{re.escape(lval)}\s*(?:<|<=|>|>=|==)\s*\d+", loop_hdr):
                continue
            # Only flag local counter if name suggests counter/offset and not bounded in loop body
            if field_leaf not in OFFSET_FIELD_NAMES and field_leaf not in ("count", "cnt", "num", "total", "entries", "lines"):
                continue
        win = _preceding_window(body, m.start(), max_lines=16)
        if _has_signed_guard(win, lval):
            continue
        # Check if bounded by a capacity check like `v->cur == v->max` (and `v->max` was already guarded)
        if field_leaf == "cur":
            wide_win = _preceding_window(body, m.start(), max_lines=24)
            if re.search(r"->cur\s*==\s*[A-Za-z_][A-Za-z0-9_]*->max|->max\s*==\s*[A-Za-z_][A-Za-z0-9_]*->cur", wide_win):
                if SIGNED_MAX_TOKENS_RE.search(wide_win):
                    continue
        # Check if bounded by `lval < some_bound` in preceding lines (e.g. `if (have < state->size)`)
        if re.search(rf"\b{re.escape(lval)}\s*<\s*[A-Za-z_0-9]", win):
            continue
        sev = "HIGH" if is_struct_counter else "MEDIUM"
        findings.append(
            Finding(
                severity=sev,
                category="CAT_A_SIGNED_OVERFLOW",
                rule="signed_inc_overflow",
                file=fn.file,
                line=_line_of_offset(fn, m.start()),
                function=fn.name,
                message=f"Unguarded signed increment on `{lval}` can overflow `INT_MAX`/`OFF_MAX` on unbounded input.",
                snippet=_snippet_at(fn, m.start()),
                suggestion=f"Check `{lval} == INT_MAX` (or `< GZ_OFF_MAX`) before incrementing.",
            )
        )

    # A5: Signed left shift `lhs << rhs` (never right shift `>>` in pragmatic-c2y!)
    for m in re.finditer(
        r"((?:\([^()\n]*\)|[A-Za-z_][A-Za-z0-9_]*(?:(?:->|\.)[A-Za-z_][A-Za-z0-9_]*)*|-?\d+[uUlL]*))\s*<<\s*"
        r"([A-Za-z_][A-Za-z0-9_]*(?:(?:->|\.)[A-Za-z_][A-Za-z0-9_]*)*|\d+)",
        body,
    ):
        lhs_raw, rhs_raw = m.group(1).strip(), m.group(2).strip()
        # Skip if part of `<<=`
        if m.end() < len(body) and body[m.end() : m.end() + 1] == "=":
            continue
        # Check if immediately preceded by an unsigned cast e.g. `(uLong)1 << 31` or `(size_t)1 << k`
        pre_cast = body[max(0, m.start() - 36) : m.start()].rstrip()
        if re.search(r"\(\s*(?:unsigned(?:\s+(?:char|short|int|long(?:\s+long)?))?|size_t|uint\d+_t|uLong|uInt|z_size_t|uintptr_t|U32|U64)\s*\)\s*$", pre_cast):
            continue
        # Check if lhs is unsigned literal (`1U`, `1UL`, `1ULL`) or unsigned cast
        if re.fullmatch(r"\d+[uU][lL]*", lhs_raw):
            continue
        if re.search(r"\(\s*(?:unsigned|size_t|uint\d+_t|uLong|uInt|z_size_t|uintptr_t|U32|U64)\b", lhs_raw):
            continue
        shift_const = _is_const_int(rhs_raw)
        lhs_const = _is_const_int(lhs_raw)
        if lhs_const is not None:
            if lhs_const < 0:
                findings.append(
                    Finding(
                        severity="HIGH",
                        category="CAT_A_SIGNED_OVERFLOW",
                        rule="signed_left_shift",
                        file=fn.file,
                        line=_line_of_offset(fn, m.start()),
                        function=fn.name,
                        message=f"Left shift of negative signed constant `{lhs_raw} << {rhs_raw}` is C99/C2y UB.",
                        snippet=_snippet_at(fn, m.start()),
                        suggestion=f"Cast LHS to unsigned before shifting: `(unsigned)({lhs_raw}) << {rhs_raw}`.",
                    )
                )
            elif shift_const is not None:
                # 64-bit `L`/`LL` constants on LP64 have 63 value bits; 32-bit `int` has 31.
                is_64 = bool(re.search(r"[lL]+$", lhs_raw))
                max_shift = 63 if is_64 else 31
                max_val = (1 << max_shift) - 1
                if shift_const < 0 or shift_const >= (max_shift + 1) or (lhs_const << shift_const) > max_val:
                    findings.append(
                        Finding(
                            severity="HIGH",
                            category="CAT_A_SIGNED_OVERFLOW",
                            rule="signed_left_shift",
                            file=fn.file,
                            line=_line_of_offset(fn, m.start()),
                            function=fn.name,
                            message=f"Signed left shift `{lhs_raw} << {rhs_raw}` overflows signed integer (sign bit / width >= {max_shift}).",
                            snippet=_snippet_at(fn, m.start()),
                            suggestion=f"Use unsigned constant `{lhs_raw}U << {rhs_raw}` (or `1ULL << {rhs_raw}`).",
                        )
                    )
            else:
                # `1 << var` with signed `1`: only flag if `var` is not obviously bounded `< 31`
                win = _preceding_window(body, m.start(), max_lines=8)
                if not re.search(rf"\b{re.escape(rhs_raw)}\s*<\s*(?:[12]?\d|30|31)\b|\b{re.escape(rhs_raw)}\s*<=\s*(?:[12]?\d|30)\b", win):
                    findings.append(
                        Finding(
                            severity="MEDIUM",
                            category="CAT_A_SIGNED_OVERFLOW",
                            rule="signed_left_shift",
                            file=fn.file,
                            line=_line_of_offset(fn, m.start()),
                            function=fn.name,
                            message=f"Signed constant left-shifted by variable `{lhs_raw} << {rhs_raw}` overflows if `{rhs_raw} >= 31`.",
                            snippet=_snippet_at(fn, m.start()),
                            suggestion=f"Use `{lhs_raw}U << {rhs_raw}` and ensure `0 <= {rhs_raw} < 32`.",
                        )
                    )
            continue

        # Check masked safe byte shifts like `(x & 0x1F) << 16`, `(x & 0377) << 8`
        mask_m = re.search(r"&\s*(0[xX][0-9a-fA-F]+|0[bB][01]+|\d+)[uUlL]*", lhs_raw)
        if mask_m and shift_const is not None:
            mask_val = _parse_c_int_literal(mask_m.group(1))
            if mask_val is not None and 0 <= shift_const < 31 and (mask_val << shift_const) <= 0x7FFFFFFF:
                continue
        # Check `(unsigned char)x << 8` / `(*pos)[1] << 8` (u8 promoted to int, max 255 << 22 <= INT_MAX)
        if shift_const is not None and 0 <= shift_const <= 22:
            if re.search(r"\[\s*\d+\s*\]", lhs_raw):
                continue
            if re.search(r"\(\s*(?:const\s+)?unsigned\s+char\s*\)", lhs_raw):
                continue

        lkind = classify_lvalue(lhs_raw, env, ctx)
        if lkind == "signed":
            sev = "HIGH" if (shift_const is None or shift_const >= 24) else "MEDIUM"
            findings.append(
                Finding(
                    severity=sev,
                    category="CAT_A_SIGNED_OVERFLOW",
                    rule="signed_left_shift",
                    file=fn.file,
                    line=_line_of_offset(fn, m.start()),
                    function=fn.name,
                    message=f"Signed left shift `{lhs_raw} << {rhs_raw}` is UB if `{lhs_raw} < 0` or overflows sign bit.",
                    snippet=_snippet_at(fn, m.start()),
                    suggestion=f"Cast to unsigned before shifting: `(unsigned)({lhs_raw}) << {rhs_raw}`.",
                )
            )

    return findings


# ---------------------------------------------------------------------------
# Category B: Genuine OOB / One-Before-Start / Pre-Null-Check Pointer Arith
# ---------------------------------------------------------------------------

def check_cat_b_ptr_oob_arith(fn: AuditFunction, env: VarEnv, ctx: TypeContext) -> list[Finding]:
    findings: list[Finding] = []
    body = fn.stripped_body

    # B1: Backward pointer loop forming one-before-start (`p = base + ... - 1; p >= base; p--`)
    for m in re.finditer(r"\bfor\s*\(", body):
        open_p = m.end() - 1
        close_p = find_matching_delim(body, open_p, "(", ")")
        if close_p < 0:
            continue
        hdr = body[open_p + 1 : close_p]
        parts = hdr.split(";")
        if len(parts) != 3:
            continue
        init_s, cond_s, step_s = (p.strip() for p in parts)
        # Look for `p >= base` or `base <= p` paired with `p--` or `--p` or `p -=`
        cond_m = re.search(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*>=\s*([A-Za-z_][A-Za-z0-9_]*)\b", cond_s)
        if not cond_m:
            cond_m2 = re.search(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*<=\s*([A-Za-z_][A-Za-z0-9_]*)\b", cond_s)
            if cond_m2:
                pvar, base = cond_m2.group(2), cond_m2.group(1)
            else:
                continue
        else:
            pvar, base = cond_m.group(1), cond_m.group(2)
        if pvar not in env.ptr_vars and base not in env.ptr_vars:
            continue
        has_dec = bool(re.search(rf"(?:--\s*{re.escape(pvar)}\b|\b{re.escape(pvar)}\s*(?:--|-=))", step_s))
        if not has_dec:
            continue
        findings.append(
            Finding(
                severity="HIGH",
                category="CAT_B_PTR_OOB_ARITH",
                rule="backward_ptr_loop",
                file=fn.file,
                line=_line_of_offset(fn, m.start()),
                function=fn.name,
                message=f"Backward pointer loop `{cond_s}; {step_s}` forms one-before-start pointer `{base} - 1` (UB).",
                snippet=_snippet_at(fn, m.start()),
                suggestion=f"Rewrite to iterate `{pvar} = {base} + len; {pvar} > {base}; {pvar}--` and access `{pvar}[-1]`.",
            )
        )

    # B2: Pointer addition `p + len` (non-zero / symbolic `len`) preceding a null check `if (!p)`
    # Find the earliest null check for each pointer variable in `fn`.
    null_check_pos: dict[str, int] = {}
    for pvar in env.ptr_vars:
        pesc = re.escape(pvar)
        nc_m = re.search(
            rf"\bif\s*\([^)]*(?:!\s*{pesc}\b|\b{pesc}\s*(?:==|!=)\s*(?:NULL|0|\(\s*void\s*\*\s*\)\s*0)|"
            rf"(?:NULL|0)\s*(?:==|!=)\s*{pesc}\b)",
            body,
        )
        if nc_m:
            null_check_pos[pvar] = nc_m.start()

    for pvar, nc_pos in null_check_pos.items():
        prefix = body[:nc_pos]
        pesc = re.escape(pvar)
        for am in re.finditer(rf"\b{pesc}\s*([+\-])\s*([A-Za-z_][A-Za-z0-9_]*|\d+[uUlL]*|\([^;)]+\))", prefix):
            op, rhs = am.group(1), am.group(2).strip()
            # Pragmatic C2y (WG14 N3322): `p + 0` / `NULL + 0` is benign!
            if _is_zero_literal(rhs):
                continue
            # Exclude pointer difference `p - q` where rhs is a pointer
            if op == "-" and rhs in env.ptr_vars:
                continue
            # Exclude `p` inside `sizeof(...)`
            before_match = prefix[max(0, am.start() - 12) : am.start()]
            if re.search(r"\bsizeof\s*\(\s*$", before_match):
                continue
            findings.append(
                Finding(
                    severity="HIGH",
                    category="CAT_B_PTR_OOB_ARITH",
                    rule="ptr_arith_before_null_check",
                    file=fn.file,
                    line=_line_of_offset(fn, am.start()),
                    function=fn.name,
                    message=f"Pointer arithmetic `{pvar} {op} {rhs}` (non-zero/symbolic offset) executes before null check on `{pvar}`.",
                    snippet=_snippet_at(fn, am.start()),
                    suggestion=f"Move `if (!{pvar}) return ...;` BEFORE computing `{pvar} {op} {rhs}`.",
                )
            )
            break  # Report once per pointer per function

    # B3: Pointer addition `p + k` (`k != 0`) directly inside bounds comparison against end/limit pointer
    # Handles both `if (p + n >= end)` and macro calls like `CHECK_LT(*pos + 2, end)`!
    # Pattern 1: `CHECK_LT(*pos + 2, end)` / `CHECK_LE(...)`
    for m in re.finditer(
        r"\b(CHECK_LT|CHECK_LE|CHECK_GT|CHECK_GE)\s*\(\s*(\*?\s*[A-Za-z_][A-Za-z0-9_]*)\s*\+\s*([^,)]+)\s*,\s*([^)]+)\)",
        body,
    ):
        macro, pexpr, offset_expr, end_expr = m.group(1), m.group(2).strip(), m.group(3).strip(), m.group(4).strip()
        if _is_zero_literal(offset_expr):
            continue
        pbase = pexpr.lstrip("* ").strip()
        ebase = end_expr.lstrip("* ").strip()
        if pbase in env.ptr_vars or ebase in env.ptr_vars:
            findings.append(
                Finding(
                    severity="HIGH",
                    category="CAT_B_PTR_OOB_ARITH",
                    rule="ptr_add_in_bounds_check",
                    file=fn.file,
                    line=_line_of_offset(fn, m.start()),
                    function=fn.name,
                    message=f"Bounds check `{macro}({pexpr} + {offset_expr}, {end_expr})` computes potentially OOB pointer `{pexpr} + {offset_expr}` before validating range.",
                    snippet=_snippet_at(fn, m.start()),
                    suggestion=f"Replace with pointer-difference check: `if ((size_t)({end_expr} - {pexpr}) < ...) return 0;`.",
                )
            )

    # Pattern 2: `p + expr <op> end` where both `p` and `end` are pointers
    for m in re.finditer(
        r"(\*?\s*[A-Za-z_][A-Za-z0-9_]*)\s*\+\s*([A-Za-z_0-9]+)\s*(<|<=|>|>=)\s*(\*?\s*[A-Za-z_][A-Za-z0-9_]*)\b",
        body,
    ):
        pexpr, off_e, cmp_op, end_e = m.group(1).strip(), m.group(2).strip(), m.group(3), m.group(4).strip()
        if _is_zero_literal(off_e):
            continue
        pbase = pexpr.lstrip("* ").strip()
        ebase = end_e.lstrip("* ").strip()
        if pbase in env.ptr_vars and ebase in env.ptr_vars:
            findings.append(
                Finding(
                    severity="HIGH",
                    category="CAT_B_PTR_OOB_ARITH",
                    rule="ptr_add_in_bounds_check",
                    file=fn.file,
                    line=_line_of_offset(fn, m.start()),
                    function=fn.name,
                    message=f"Pointer comparison `{pexpr} + {off_e} {cmp_op} {end_e}` forms potentially OOB pointer before checking remaining space.",
                    snippet=_snippet_at(fn, m.start()),
                    suggestion=f"Compare via subtraction: `(size_t)({end_e} - {pexpr}) ... {off_e}`.",
                )
            )

    # B4: Unguarded `p += step` / `*p += step` before checking `step <= end - p`
    for m in re.finditer(
        r"(\*?\s*[A-Za-z_][A-Za-z0-9_]*(?:(?:->|\.)[A-Za-z_][A-Za-z0-9_]*)*)\s*\+=\s*",
        body,
    ):
        pexpr = m.group(1).strip()
        # Extract balanced RHS up to `;`, `\n`, `{`, `}`, or unmatched `)` (e.g., `for (...; p += 32)`).
        rhs_start = m.end()
        pdepth = 0
        k = rhs_start
        while k < len(body):
            ch = body[k]
            if ch == "(":
                pdepth += 1
            elif ch == ")":
                if pdepth == 0:
                    break
                pdepth -= 1
            elif ch in ";{}\n" and pdepth == 0:
                break
            k += 1
        rhs = " ".join(body[rhs_start:k].split())
        if not rhs:
            continue
        if _is_zero_literal(rhs):
            # Pragmatic C2y: `p += 0` is benign!
            continue
        pbase = pexpr.lstrip("* ").strip()
        is_ptr = False
        if pexpr.startswith("*"):
            if is_double_ptr_param(pbase, fn):
                is_ptr = True
        else:
            if classify_lvalue(pexpr, env, ctx) == "ptr":
                is_ptr = True
        if not is_ptr:
            continue
        # Allow literal `p += 1` (standard single-step advance) or `p += strlen(p)`
        cval = _is_const_int(rhs)
        if cval == 1 or re.fullmatch(rf"strlen\s*\(\s*{re.escape(pexpr)}\s*\)", rhs):
            continue
        win = _preceding_window(body, m.start(), max_lines=16)
        wide_win = _preceding_window(body, m.start(), max_lines=32)
        # Check if `rhs` (or a computed `step`) was bounds-checked against `end - p`, `avail`, `have`, `left`, `len`, `size`, `rem`
        p_esc = re.escape(pexpr)
        rhs_tokens = [t for t in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", rhs) if t not in C_KEYWORDS and t not in C_TYPE_WORDS]
        has_end_diff_guard = bool(
            re.search(rf"-\s*{p_esc}\b", wide_win)
            and (
                any(re.search(rf"\b{re.escape(t)}\b", wide_win) for t in rhs_tokens)
                or (cval is not None)
            )
        )
        if has_end_diff_guard:
            continue
        # Suppress constant small pointer advance `p += k` when guarded by remaining-length check (`inleft >= k`, `len >= k`)
        if cval is not None and 2 <= cval <= 64:
            if re.search(rf"(?:>=|>)\s*{cval}\b|>\s*{cval - 1}\b|<\s*{cval}\b", win):
                continue
        # Suppress when `rhs` is bounded by remaining count (`have`, `avail`, `left`, `rem`, `len`, `n`, `size`, `inleft`)
        if rhs_tokens and any(
            re.search(
                rf"\b{re.escape(t)}\s*(?:<=?|<|>|>=)\s*[A-Za-z_][A-Za-z0-9_>.-]*|"
                rf"[A-Za-z_][A-Za-z0-9_>.-]*\s*(?:<=?|<|>|>=)\s*{re.escape(t)}\b|"
                rf"\b{re.escape(t)}\s*=\s*(?:[^;]*\?|min\b|gz_room\b|fread\b|read\b)",
                win,
            )
            for t in rhs_tokens
        ):
            continue
        # Suppress `s += j + 1` after `s[j]` was checked non-NUL (e.g. `if (s[j] != ':') return 0;`)
        if rhs_tokens and any(
            re.search(rf"\b{re.escape(pbase)}\s*\[\s*{re.escape(t)}\s*\]", win) for t in rhs_tokens
        ):
            continue
        # Suppress when `bytes_consumed` or small constant <= 4 is guarded by `end - *pos < 3`
        if re.search(rf"end\s*-\s*{p_esc}", wide_win):
            continue
        sev = "HIGH" if ("<<" in rhs or "&" in rhs or "|" in rhs or "[" in rhs) else "MEDIUM"
        findings.append(
            Finding(
                severity=sev,
                category="CAT_B_PTR_OOB_ARITH",
                rule="ptr_add_assign_unguarded",
                file=fn.file,
                line=_line_of_offset(fn, m.start()),
                function=fn.name,
                message=f"Pointer advance `{pexpr} += {rhs}` lacks a preceding bounds check against remaining buffer length (`end - {pexpr}`).",
                snippet=_snippet_at(fn, m.start()),
                suggestion=f"Compute `size_t step = {rhs}; if (step > (size_t)(end - {pexpr})) return ...; {pexpr} += step;`.",
            )
        )

    return findings


# ---------------------------------------------------------------------------
# Category C: Allocator Size Overflow / Wraparound
# ---------------------------------------------------------------------------

def check_cat_c_alloc_overflow(fn: AuditFunction, env: VarEnv, ctx: TypeContext) -> list[Finding]:
    findings: list[Finding] = []
    body = fn.stripped_body

    for m in re.finditer(r"\b(malloc|realloc|calloc|aligned_alloc|zcalloc)\s*\(", body):
        alloc_fn = m.group(1)
        open_p = m.end() - 1
        close_p = find_matching_delim(body, open_p, "(", ")")
        if close_p < 0:
            continue
        args = split_top_level_commas(body[open_p + 1 : close_p])
        size_args: list[str] = []
        if alloc_fn == "malloc" and len(args) >= 1:
            size_args = [args[0]]
        elif alloc_fn in ("realloc", "aligned_alloc") and len(args) >= 2:
            size_args = [args[1]]
        elif alloc_fn in ("calloc", "zcalloc") and len(args) >= 2:
            # `calloc(n, sizeof(T))` itself checks `n * sizeof(T)`; only inspect arithmetic inside each arg
            size_args = [args[0], args[1]]

        # Check preceding window + same statement before alloc call (e.g. `if (size > SIZE_MAX / 2 || !(m = realloc(..., size *= 2)))`)
        line_start = body.rfind("\n", 0, m.start()) + 1
        same_line_prefix = body[line_start : m.start()]
        win = _preceding_window(body, m.start(), max_lines=16) + "\n" + same_line_prefix

        for sarg in size_args:
            sarg_clean = " ".join(sarg.split())
            if not sarg_clean:
                continue
            # Strip `sizeof(...)` internals so `*` in `sizeof(psl_entry_t *)` isn't mistaken for multiplication!
            sarg_no_sizeof = re.sub(r"\bsizeof\s*\([^)]*\)", "SIZEOF_CONST", sarg_clean)

            # C1: In-place scaling inside alloc arg (`size *= 2`, `size <<= 1`)
            ip_m = re.search(r"\b([A-Za-z_][A-Za-z0-9_]*(?:(?:->|\.)[A-Za-z_][A-Za-z0-9_]*)*)\s*(\*=|<<=)\s*([^),]+)", sarg_no_sizeof)
            if ip_m:
                var = ip_m.group(1)
                if not (ALLOC_MAX_GUARD_RE.search(win) and re.search(rf"\b{re.escape(var)}\b", win)):
                    findings.append(
                        Finding(
                            severity="HIGH",
                            category="CAT_C_ALLOC_SIZE_OVERFLOW",
                            rule="alloc_inplace_mul",
                            file=fn.file,
                            line=_line_of_offset(fn, m.start()),
                            function=fn.name,
                            message=f"Allocator `{alloc_fn}` scales size in place (`{sarg_clean}`) without a `SIZE_MAX / 2` overflow guard.",
                            snippet=_snippet_at(fn, m.start()),
                            suggestion=f"Guard before resizing: `if ({var} > (size_t)-1 / 2) goto fail;`.",
                        )
                    )
                continue

            # C2: Multiplication `*` or left shift `<<` with variable operand
            if "*" in sarg_no_sizeof or "<<" in sarg_no_sizeof:
                # Ignore pure constant expressions like `8 * 1024` or `SIZEOF_CONST` alone
                non_const_vars = [
                    t
                    for t in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", sarg_no_sizeof)
                    if t not in ("SIZEOF_CONST",) and t not in C_TYPE_WORDS and not t.isupper()
                ]
                if non_const_vars:
                    guarded = bool(
                        ALLOC_MAX_GUARD_RE.search(win)
                        and any(re.search(rf"\b{re.escape(v)}\b", win) for v in non_const_vars)
                    )
                    if not guarded:
                        findings.append(
                            Finding(
                                severity="HIGH",
                                category="CAT_C_ALLOC_SIZE_OVERFLOW",
                                rule="alloc_mul_shift_overflow",
                                file=fn.file,
                                line=_line_of_offset(fn, m.start()),
                                function=fn.name,
                                message=f"Allocator `{alloc_fn}` size expression `{sarg_clean}` contains unguarded multiplication/shift that can wrap `size_t`.",
                                snippet=_snippet_at(fn, m.start()),
                                suggestion="Use `calloc(n, sizeof(T))` or guard `if (n > SIZE_MAX / sizeof(T)) return NULL;`.",
                            )
                        )
                    continue

            # C3: Variable + variable addition in alloc size (e.g., `malloc(a + b)` without overflow check)
            if "+" in sarg_no_sizeof:
                add_parts = [p.strip() for p in sarg_no_sizeof.split("+")]
                var_parts = [p for p in add_parts if _is_const_int(p) is None and p != "SIZEOF_CONST"]
                if len(var_parts) >= 2:
                    if not ALLOC_MAX_GUARD_RE.search(win) and not re.search(r"\b__builtin_add_overflow\b", win):
                        findings.append(
                            Finding(
                                severity="MEDIUM",
                                category="CAT_C_ALLOC_SIZE_OVERFLOW",
                                rule="alloc_add_overflow",
                                file=fn.file,
                                line=_line_of_offset(fn, m.start()),
                                function=fn.name,
                                message=f"Allocator `{alloc_fn}` size expression `{sarg_clean}` adds multiple non-constant lengths without an overflow guard.",
                                snippet=_snippet_at(fn, m.start()),
                                suggestion="Check `if (a > SIZE_MAX - b) return NULL;` before allocating.",
                            )
                        )

    return findings


# ---------------------------------------------------------------------------
# Category D: Incompatible Function-Pointer Casts (C99 §6.3.2.3/8)
# ---------------------------------------------------------------------------

def check_cat_d_fnptr_cast(fn: AuditFunction, env: VarEnv, ctx: TypeContext) -> list[Finding]:
    findings: list[Finding] = []
    body = fn.stripped_body

    # Explicit function-pointer cast: `(ret_type (*)(param_types)) expr`
    fnptr_cast_re = re.compile(
        r"\(\s*(?:const\s+|volatile\s+)*[A-Za-z_][A-Za-z0-9_\s\*]*\(\s*\*\s*\)\s*\([^)]*\)\s*\)\s*"
        r"([A-Za-z_0-9(][^,;)\n]*)"
    )
    for m in fnptr_cast_re.finditer(body):
        rhs = m.group(1).strip()
        # Allow null function-pointer constants like `(void (*)(void))0` or `(void (*)(void))NULL`
        first_atom = re.match(r"^(?:\(\s*void\s*\*\s*\)\s*0|NULL|0\b)", rhs)
        if first_atom:
            continue
        findings.append(
            Finding(
                severity="HIGH",
                category="CAT_D_FNPTR_CAST",
                rule="fnptr_cast",
                file=fn.file,
                line=_line_of_offset(fn, m.start()),
                function=fn.name,
                message=f"Explicit function-pointer cast on `{rhs[:50]}` violates C99 §6.3.2.3/8 if invoked through an incompatible type.",
                snippet=_snippet_at(fn, m.start()),
                suggestion="Give the callback/comparator the exact signature expected by the callee (e.g., `const void *` for `qsort`) and remove the cast.",
            )
        )

    return findings


# ---------------------------------------------------------------------------
# Category E: Bounds Checks & Error-Return Checks
# ---------------------------------------------------------------------------

def check_cat_e_bounds_check(fn: AuditFunction, env: VarEnv, ctx: TypeContext) -> list[Finding]:
    findings: list[Finding] = []
    body = fn.stripped_body

    # E1: Syscall/I/O return checked `== -1` instead of `< 0` (catches `gzoffset64`)
    io_vars: dict[str, tuple[str, int]] = {}
    for m in re.finditer(
        r"\b([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(lseek|lseek64|LSEEK|read|write|pread|pwrite|ftell|ftello|ftello64)\s*\(",
        body,
    ):
        io_vars[m.group(1)] = (m.group(2), m.end())

    for var, (callee, call_pos) in io_vars.items():
        after = body[call_pos:]
        vesc = re.escape(var)
        eq_m = re.search(rf"\bif\s*\([^)]*\b{vesc}\s*==\s*-\s*1\b", after)
        if not eq_m:
            continue
        # Only flag if NOT also checked `< 0`
        if re.search(rf"\b{vesc}\s*<\s*0\b", after[: eq_m.end() + 120]):
            continue
        # Check if `var` is subsequently used in arithmetic or returned as an offset/size!
        rest = after[eq_m.end() : eq_m.end() + 300]
        used_in_arith = bool(
            re.search(rf"\b{vesc}\s*(?:\+=|-=|\+|-)|\breturn\s+{vesc}\b", rest)
        )
        if not used_in_arith:
            # Avoid noisy warnings when `ret = LSEEK(...)` is discarded right after `if (ret == -1) return -1;`
            continue
        findings.append(
            Finding(
                severity="HIGH",
                category="CAT_E_BOUNDS_CHECK",
                rule="syscall_eq_neg1",
                file=fn.file,
                line=_line_of_offset(fn, call_pos + eq_m.start()),
                function=fn.name,
                message=f"`{callee}` result `{var}` checked with `== -1` instead of `< 0` before arithmetic/return.",
                snippet=_snippet_at(fn, call_pos + eq_m.start()),
                suggestion=f"Check `if ({var} < 0) return -1;` to reject all negative error/invalid offsets.",
            )
        )

    # E2: Unbounded `for (i = 0; ; i++)` with `continue;` bypassing `if (i == K)` exit (catches `is_ip6`)
    for m in re.finditer(r"\bfor\s*\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*=\s*0\s*;\s*;\s*(?:\+\+\s*\1|\1\s*\+\+)\s*\)\s*\{", body):
        ivar = m.group(1)
        open_b = m.end() - 1
        close_b = find_matching_delim(body, open_b, "{", "}")
        if close_b < 0:
            continue
        lbody = body[open_b + 1 : close_b]
        iesc = re.escape(ivar)
        # Look for an equality bound `if (i == K)` (not `>= K`)
        eq_bound = re.search(rf"\bif\s*\(\s*{iesc}\s*==\s*(\d+)\s*\)\s*(?:return|break)", lbody)
        if not eq_bound:
            continue
        bound_k = eq_bound.group(1)
        # Check if there is a `continue;` BEFORE that `if (i == K)` without an `i == K` or `i >= K` check preceding it
        for cm in re.finditer(r"\bcontinue\s*;", lbody[: eq_bound.start()]):
            before_cont = lbody[: cm.start()]
            if not re.search(rf"\b{iesc}\s*(?:==|>=)\s*{bound_k}\b", before_cont):
                findings.append(
                    Finding(
                        severity="HIGH",
                        category="CAT_E_BOUNDS_CHECK",
                        rule="unbounded_loop_continue_bypass",
                        file=fn.file,
                        line=_line_of_offset(fn, open_b + 1 + cm.start()),
                        function=fn.name,
                        message=f"`continue;` in unbounded `for ({ivar} = 0; ; {ivar}++)` can bypass equality exit `if ({ivar} == {bound_k})` when `{ivar} == {bound_k}`.",
                        snippet=_snippet_at(fn, open_b + 1 + cm.start()),
                        suggestion=f"Add `if ({ivar} == {bound_k}) return 0;` before `continue;` (or bound the loop condition `{ivar} <= {bound_k}`).",
                    )
                )

    # E3: Fixed-size local array indexed by incremented variable without bound check in loop
    for arr_name, arr_size in env.array_sizes.items():
        aesc = re.escape(arr_name)
        for im in re.finditer(rf"\b{aesc}\s*\[\s*([A-Za-z_][A-Za-z0-9_]*)\s*(\+\+)?\s*\]\s*=", body):
            idx_var, has_inline_inc = im.group(1), bool(im.group(2))
            in_loop, loop_hdr = _inside_loop(body, im.start())
            if not in_loop:
                continue
            iesc = re.escape(idx_var)
            win = _preceding_window(body, im.start(), max_lines=16) + "\n" + loop_hdr
            # Check if `idx_var` is incremented in loop
            if not has_inline_inc and not re.search(rf"(?:\+\+\s*{iesc}\b|\b{iesc}\s*(?:\+\+|\+=))", body[max(0, im.start() - 200) : min(len(body), im.end() + 200)]):
                continue
            # Check if bounded against `arr_size`, `sizeof(arr_name)`, or a constant `<= arr_size`
            bounded = bool(
                re.search(rf"\bsizeof\s*\(\s*\(?\s*{aesc}\s*\)?\s*\)", win)
                or re.search(rf"\b{iesc}\s*(?:<|<=|>=|>|==)\s*(?:{arr_size}|{arr_size - 1})\b", win)
                or any(
                    (cval := _parse_c_int_literal(cm.group(1))) is not None and cval <= arr_size
                    for cm in re.finditer(rf"\b{iesc}\s*<\s*(0[xX][0-9a-fA-F]+|0[bB][01]+|\d+)[uUlL]*\b", win)
                )
            )
            if bounded:
                continue
            findings.append(
                Finding(
                    severity="HIGH",
                    category="CAT_E_BOUNDS_CHECK",
                    rule="fixed_array_unchecked_inc",
                    file=fn.file,
                    line=_line_of_offset(fn, im.start()),
                    function=fn.name,
                    message=f"Write to fixed-size array `{arr_name}[{arr_size}]` using loop-incremented index `{idx_var}` without a visible `< {arr_size}` / `sizeof({arr_name})` bound check.",
                    snippet=_snippet_at(fn, im.start()),
                    suggestion=f"Guard index before writing: `if ({idx_var} >= {arr_size}) return -1;` (or check `< sizeof({arr_name})`).",
                )
            )
            break

    return findings


# ---------------------------------------------------------------------------
# Category F: Error-Path Memory / Handle Leaks (`NoHeapLeak`)
# ---------------------------------------------------------------------------

def _is_resource_acquire_fn(callee: str) -> bool:
    if callee in OWNED_ACQUIRE_FNS:
        return True
    return callee.endswith(("_open", "_alloc", "_new", "_create"))


def _is_cleanup_fn_name(fn: str) -> bool:
    fl = fn.lower()
    return fl in CLEANUP_EXACT_FNS or fl.endswith(CLEANUP_FN_SUFFIXES)


def _has_cleanup_of(text: str, var: str) -> bool:
    vesc = re.escape(var)
    var_re = re.compile(rf"\b{vesc}\b")
    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\(", text):
        fn = m.group(1)
        if not _is_cleanup_fn_name(fn):
            continue
        open_p = m.end() - 1
        close_p = find_matching_delim(text, open_p, "(", ")")
        if close_p < 0:
            continue
        if var_re.search(text[open_p + 1 : close_p]):
            return True
    return False


def _is_deref_lhs(body: str, match_start: int) -> bool:
    """Return True if LHS at `match_start` is a member (`p->f`, `p.f`) or dereference (`*out`),
    rather than a standalone local variable or declaration (`T *p = ...`)."""
    i = match_start - 1
    while i >= 0 and body[i] in " \t\r\n":
        i -= 1
    if i < 0:
        return False
    if body[i] == "." or (i >= 1 and body[i - 1 : i + 1] == "->"):
        return True
    if body[i] != "*":
        return False
    j = i
    while j >= 0 and body[j] in "* \t\r\n":
        j -= 1
    if j < 0:
        return True
    if body[j].isalnum() or body[j] == "_":
        k = j
        while k >= 0 and (body[k].isalnum() or body[k] == "_"):
            k -= 1
        prev_word = body[k + 1 : j + 1]
        return prev_word in ("else", "do", "return", "case")
    return True


def _cond_guards_var_null(cond: str, var: str) -> bool:
    """Return True if `cond` guarantees `var` is NULL (no `||` disjunction)."""
    if "||" in cond:
        return False
    vesc = re.escape(var)
    return bool(
        re.search(
            rf"(?:!\s*\(?\s*{vesc}\b|\b{vesc}\s*==\s*(?:NULL|0|\(\s*void\s*\*\s*\)\s*0)\b|"
            rf"\b(?:NULL|0)\s*==\s*{vesc}\b|!\s*\(\s*{vesc}\s*=|\(\s*{vesc}\s*=[^)]*\)\s*==\s*(?:NULL|0))",
            cond,
        )
    )


def _is_null_guard_for(body: str, pos: int, var: str) -> bool:
    """Return True if `pos` executes inside an `if (!var)` / `if (var == NULL)` failure branch
    (either unbraced single-statement `if (!var) goto/return` or braced `if (!var) { ... }`)."""
    stmt_start = max(body.rfind(";", 0, pos), body.rfind("{", 0, pos), body.rfind("}", 0, pos)) + 1
    stmt_before = body[stmt_start:pos]
    for im in re.finditer(r"\bif\s*\(", stmt_before):
        open_p = im.end() - 1
        close_p = find_matching_delim(stmt_before, open_p, "(", ")")
        if close_p >= 0 and _cond_guards_var_null(stmt_before[open_p + 1 : close_p], var):
            return True

    stack: list[int] = []
    for i in range(pos):
        ch = body[i]
        if ch == "{":
            stack.append(i)
        elif ch == "}" and stack:
            stack.pop()
    for open_b in reversed(stack):
        prefix = body[max(0, open_b - 240) : open_b]
        pr = prefix.rstrip()
        if not pr.endswith(")"):
            continue
        close_p = len(pr) - 1
        depth = 0
        open_p = -1
        for k in range(close_p, -1, -1):
            if prefix[k] == ")":
                depth += 1
            elif prefix[k] == "(":
                depth -= 1
                if depth == 0:
                    open_p = k
                    break
        if open_p >= 0 and re.search(r"\bif\s*$", prefix[:open_p]):
            if _cond_guards_var_null(prefix[open_p + 1 : close_p], var):
                return True
    return False


def _find_unconditional_cleanup(after: str, var: str) -> int | None:
    """Return earliest offset in `after` where `var` is freed unconditionally at or
    shallower than the acquisition's brace depth."""
    vesc = re.escape(var)
    var_re = re.compile(rf"\b{vesc}\b")
    nonnull_if_re = re.compile(rf"\bif\s*\(\s*(?:{vesc}\s*(?:!=\s*(?:NULL|0))?|(?:NULL|0)\s*!=\s*{vesc})\s*\)\s*$")
    depth = 0
    prev_idx = 0
    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\(", after):
        fn = m.group(1)
        if not _is_cleanup_fn_name(fn):
            continue
        open_p = m.end() - 1
        close_p = find_matching_delim(after, open_p, "(", ")")
        if close_p < 0 or not var_re.search(after[open_p + 1 : close_p]):
            continue
        chunk = after[prev_idx : m.start()]
        depth += chunk.count("{") - chunk.count("}")
        prev_idx = m.start()
        if depth > 0:
            continue
        stmt_start = max(after.rfind(";", 0, m.start()), after.rfind("{", 0, m.start()), after.rfind("}", 0, m.start())) + 1
        stmt_prefix = after[stmt_start : m.start()]
        if re.search(r"\b(?:if|else|while|for)\b", stmt_prefix) and not nonnull_if_re.search(stmt_prefix):
            continue
        return m.start()
    return None


def _has_same_block_cleanup(slice_before: str, var: str) -> bool:
    """Return True if `var` is cleaned up in the same enclosing block directly before the exit."""
    stack: list[int] = []
    for i, ch in enumerate(slice_before):
        if ch == "{":
            stack.append(i)
        elif ch == "}" and stack:
            stack.pop()
    block_start = stack[-1] + 1 if stack else 0
    block_text = slice_before[block_start:]
    vesc = re.escape(var)
    guard_re = re.compile(rf"\bif\s*\(\s*(?:{vesc}\s*(?:!=\s*(?:NULL|0))?|(?:NULL|0)\s*!=\s*{vesc})\s*\)\s*$")
    out: list[str] = []
    i = 0
    n = len(block_text)
    while i < n:
        if block_text[i] == "{":
            close_b = find_matching_delim(block_text, i, "{", "}")
            if close_b < 0:
                out.append(block_text[i])
                i += 1
                continue
            prefix = block_text[max(0, i - 80) : i]
            if guard_re.search(prefix):
                out.append(block_text[i + 1 : close_b])
            else:
                out.append(" ")
            i = close_b + 1
        else:
            out.append(block_text[i])
            i += 1
    return _has_cleanup_of("".join(out), var)


def check_cat_f_error_leak(fn: AuditFunction, env: VarEnv, ctx: TypeContext) -> list[Finding]:
    findings: list[Finding] = []
    body = fn.stripped_body
    ret_is_ptr = ctx.classify_type(fn.ret_type) in ("ptr", "fnptr")

    # Map every label `foo:` to its code slice (from `foo:` to end of function, modeling C fallthrough cleanup ladders!)
    label_positions: dict[str, int] = {}
    for lm in re.finditer(r"(?m)^[ \t]*([A-Za-z_][A-Za-z0-9_]*)\s*:(?!:)", body):
        lname = lm.group(1)
        if lname not in ("default", "case"):
            label_positions[lname] = lm.end()

    # Find local resource acquisitions: `var = acquire_fn(...)` (not `obj->field = ...` or `*out = ...`)
    acquired: list[tuple[str, str, int, int]] = []
    for m in re.finditer(
        r"(?<![>.])\b([A-Za-z_][A-Za-z0-9_]*)\s*=\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(",
        body,
    ):
        var, callee = m.group(1), m.group(2)
        if not _is_resource_acquire_fn(callee):
            continue
        # Ensure LHS is not a struct member (`psl->suffixes = ...`) or out-parameter deref (`*out = ...`)
        if _is_deref_lhs(body, m.start()):
            continue
        # For heuristic `*_open`/`*_alloc`/`*_new`/`*_create`, only track known pointer/handle locals
        # (skipping integer/enum status codes such as `int rv = foo_new(&out)` or `CURLcode result = Curl_cf_create(&cf)`).
        if callee not in OWNED_ACQUIRE_FNS and var not in env.ptr_vars:
            continue
        # Skip if `var` is already tracked
        if any(v == var for v, _, _, _ in acquired):
            continue
        acquired.append((var, callee, m.start(), m.end()))

    for var, callee, acq_start, acq_pos in acquired:
        vesc = re.escape(var)
        after = body[acq_pos:]

        # Check if ownership is transferred into a struct field, out-param (`*out = var`), or array slot
        cast_opt = r"(?:\(\s*[^;()=]+\s*\)\s*)*"
        transfer_m = re.search(
            rf"(?:(?:->|\.)[A-Za-z_][A-Za-z0-9_]*|"
            rf"(?:\(\s*)?\*\s*[A-Za-z_][A-Za-z0-9_]*(?:\s*\))?|"
            rf"[A-Za-z_][A-Za-z0-9_]*\s*\[[^;\]]+\])\s*=\s*{cast_opt}{vesc}\s*;",
            after,
        )
        # Also if reassigned into a vector/container via `add`/`push`/`insert`/`append`/`put`/`store`/`register`
        container_m = re.search(
            rf"\b[A-Za-z_][A-Za-z0-9_]*(?:add|push|insert|append|put|store|register)\s*\([^;)]*\b{vesc}\b",
            after,
            re.IGNORECASE,
        )
        live_end = len(after)
        if transfer_m:
            live_end = min(live_end, transfer_m.start())
        if container_m:
            live_end = min(live_end, container_m.start())
        # Stop live range at unconditional cleanup on the main path (e.g. `BIO_free(cert_bio); ... goto fail;`)
        uncond_clean = _find_unconditional_cleanup(after, var)
        if uncond_clean is not None:
            live_end = min(live_end, uncond_clean)
        # Stop live range before the first cleanup label (don't analyze inside `fail:` itself)
        first_label_after = min(
            (pos - acq_pos for pos in label_positions.values() if pos > acq_pos),
            default=live_end,
        )
        live_end = min(live_end, first_label_after)
        live_slice = after[:live_end]

        # Check `goto <label>;` in `live_slice`
        reported_for_var = False
        for gm in re.finditer(r"\bgoto\s+([A-Za-z_][A-Za-z0-9_]*)\s*;", live_slice):
            target = gm.group(1)
            if target not in label_positions:
                continue
            abs_goto = acq_pos + gm.start()
            # Skip if this `goto` is inside the null-check of `var` itself (`if (!var) { ... goto fail; }`)
            if _is_null_guard_for(body, abs_goto, var):
                continue
            # Check if `var` is cleaned up in the same enclosing block directly before `goto`
            if _has_same_block_cleanup(live_slice[: gm.start()], var):
                continue
            # Check if target label's cleanup block (down to end/return) cleans up `var`
            label_tail = body[label_positions[target] :]
            if _has_cleanup_of(label_tail, var):
                continue
            findings.append(
                Finding(
                    severity="HIGH",
                    category="CAT_F_ERROR_LEAK",
                    rule="goto_leak",
                    file=fn.file,
                    line=_line_of_offset(fn, abs_goto),
                    function=fn.name,
                    message=f"`goto {target};` leaks resource `{var}` (acquired via `{callee}`) — `{target}:` does not release `{var}`.",
                    snippet=_snippet_at(fn, abs_goto),
                    suggestion=f"Add a cleanup label releasing `{var}` before `{target}:` (e.g., `fail_{var}: ...;`) and jump there.",
                )
            )
            reported_for_var = True
            break

        if reported_for_var:
            continue

        # Check early error returns (`return NULL;`, `return -1;`, `return *_ERROR;`, plus `return 0;` only in ptr-returning fns)
        for rm in re.finditer(r"\breturn\s+([^;]+);", live_slice):
            ret_expr = " ".join(rm.group(1).split())
            # Normal success return of the allocated resource itself is NOT a leak
            if ret_expr == var:
                continue
            # Treat `return 0;` as a NULL-pointer error only when the function returns a pointer;
            # in integer-returning constructors (`int foo_new(foo_t **out)`), `return 0;` is success.
            is_err_ret = bool(
                ret_expr in ("NULL", "((void *)0)", "(void *)0", "((void*)0)", "(void*)0", "Z_NULL")
                or (ret_is_ptr and ret_expr == "0")
                or re.fullmatch(r"-\s*\d+|[A-Z_]+_ERR(?:OR)?", ret_expr)
            )
            if not is_err_ret:
                continue
            abs_ret = acq_pos + rm.start()
            # Skip if this return IS inside the allocation failure check (`if (!p) { ... return NULL; }`)
            if _is_null_guard_for(body, abs_ret, var):
                continue
            if _has_same_block_cleanup(live_slice[: rm.start()], var):
                continue
            sev = "HIGH" if callee in OWNED_ACQUIRE_FNS else "MEDIUM"
            findings.append(
                Finding(
                    severity=sev,
                    category="CAT_F_ERROR_LEAK",
                    rule="early_return_leak",
                    file=fn.file,
                    line=_line_of_offset(fn, abs_ret),
                    function=fn.name,
                    message=f"Early error `return {ret_expr};` leaks resource `{var}` acquired via `{callee}`.",
                    snippet=_snippet_at(fn, abs_ret),
                    suggestion=f"Release `{var}` before returning (or route through a unified cleanup label).",
                )
            )
            break

    return findings


# ---------------------------------------------------------------------------
# Strict-C17 Comparison Rules (ONLY enabled under `--dialect strict-c17`)
# ---------------------------------------------------------------------------

def check_strict_c17_patterns(fn: AuditFunction, env: VarEnv, ctx: TypeContext) -> list[Finding]:
    """Emit LOW comparison notices for patterns allowed by Pragmatic Systems-C / ISO C2y (WG14 N3322)."""
    findings: list[Finding] = []
    body = fn.stripped_body

    # 1. `NULL + 0` / `((void *)0) + 0` / `p += 0` / `NULL - NULL`
    for m in re.finditer(
        r"\b(?:NULL|\(\s*\(\s*void\s*\*\s*\)\s*0\s*\))\s*(?:[+\-]\s*0\b|-\s*(?:NULL|\(\s*\(\s*void\s*\*\s*\)\s*0\s*\)))|"
        r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\+=\s*0\b",
        body,
    ):
        if m.group(1) and m.group(1) not in env.ptr_vars:
            continue
        findings.append(
            Finding(
                severity="LOW",
                category=STRICT_C17_CATEGORY,
                rule="strict_c17_null_zero_arith",
                file=fn.file,
                line=_line_of_offset(fn, m.start()),
                function=fn.name,
                message="Zero-offset pointer arithmetic or `NULL - NULL` (UB in strict C17, explicitly allowed in ISO C2y N3322 / pragmatic-c2y).",
                snippet=_snippet_at(fn, m.start()),
                suggestion="No patch needed under `--dialect pragmatic-c2y` (WG14 N3322).",
            )
        )

    # 2. Zero-length `memcpy`/`memmove`/`memset`
    for m in re.finditer(r"\b(memcpy|memmove|memset)\s*\(", body):
        open_p = m.end() - 1
        close_p = find_matching_delim(body, open_p, "(", ")")
        if close_p < 0:
            continue
        args = split_top_level_commas(body[open_p + 1 : close_p])
        if len(args) == 3 and _is_zero_literal(args[2]):
            findings.append(
                Finding(
                    severity="LOW",
                    category=STRICT_C17_CATEGORY,
                    rule="strict_c17_zero_len_memop",
                    file=fn.file,
                    line=_line_of_offset(fn, m.start()),
                    function=fn.name,
                    message=f"Zero-length `{m.group(1)}(..., 0)` (UB on NULL in strict C17, explicitly allowed in ISO C2y N3322 / pragmatic-c2y).",
                    snippet=_snippet_at(fn, m.start()),
                    suggestion="No patch needed under `--dialect pragmatic-c2y` (WG14 N3322).",
                )
            )

    # 3. Arithmetic right shift `signed_var >> k`
    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*>>\s*([A-Za-z_0-9]+)", body):
        var = m.group(1)
        if var in env.signed_vars:
            findings.append(
                Finding(
                    severity="LOW",
                    category=STRICT_C17_CATEGORY,
                    rule="strict_c17_signed_rshift",
                    file=fn.file,
                    line=_line_of_offset(fn, m.start()),
                    function=fn.name,
                    message=f"Signed right shift `{var} >> {m.group(2)}` (implementation-defined in C17, defined two's-complement in pragmatic-c2y).",
                    snippet=_snippet_at(fn, m.start()),
                    suggestion="No patch needed under `--dialect pragmatic-c2y`.",
                )
            )

    # 4. Object-pointer type-punning casts like `(uint32_t *)buf` (non-void pointer cast)
    for m in re.finditer(r"\(\s*(?:const\s+)?(?:unsigned\s+)?(?:int|short|long|uint\d+_t|int\d+_t)\s*\*\s*\)\s*([A-Za-z_][A-Za-z0-9_]*)", body):
        findings.append(
            Finding(
                severity="LOW",
                category=STRICT_C17_CATEGORY,
                rule="strict_c17_ptr_type_pun",
                file=fn.file,
                line=_line_of_offset(fn, m.start()),
                function=fn.name,
                message=f"Object-pointer cast `{m.group(0)}` (strict-aliasing concern in strict C17, allowed under `-fno-strict-aliasing` / pragmatic-c2y).",
                snippet=_snippet_at(fn, m.start()),
                suggestion="No patch needed under `--dialect pragmatic-c2y` (`-fno-strict-aliasing`).",
            )
        )

    return findings


# ---------------------------------------------------------------------------
# Audit Driver
# ---------------------------------------------------------------------------

def audit_function(
    fn: AuditFunction,
    ctx: TypeContext,
    dialect: str = "pragmatic-c2y",
) -> list[Finding]:
    env = build_var_env(fn, ctx)
    findings: list[Finding] = []
    findings.extend(check_cat_a_signed_overflow(fn, env, ctx))
    findings.extend(check_cat_b_ptr_oob_arith(fn, env, ctx))
    findings.extend(check_cat_c_alloc_overflow(fn, env, ctx))
    findings.extend(check_cat_d_fnptr_cast(fn, env, ctx))
    findings.extend(check_cat_e_bounds_check(fn, env, ctx))
    findings.extend(check_cat_f_error_leak(fn, env, ctx))
    if dialect == "strict-c17":
        findings.extend(check_strict_c17_patterns(fn, env, ctx))
    return findings


def audit_source_snippet(
    code: str,
    *,
    filename: str = "snippet.c",
    is_lean: bool = False,
    dialect: str = "pragmatic-c2y",
) -> list[Finding]:
    """Audit an in-memory C or `.c.lean` source snippet (used by tests and `--verify-patch-corpus`)."""
    stripped = strip_comments_and_strings(code)
    ctx = populate_type_context([stripped], is_lean=is_lean)
    fpath = Path(filename)
    fns = parse_c_lean_functions(fpath, code, stripped) if is_lean else parse_raw_c_functions(fpath, code, stripped)
    findings: list[Finding] = []
    for fn in fns:
        findings.extend(audit_function(fn, ctx, dialect=dialect))
    findings.sort(key=lambda f: (SEVERITY_ORDER.get(f.severity, 9), f.file, f.line, f.category, f.rule))
    return findings


def _collect_source_files(scan_dir: Path) -> tuple[list[Path], list[Path], list[Path]]:
    """Collect `.lean`, `.c`, and `.h` files under `scan_dir`, following symlinked directories
    safely with an `(st_dev, st_ino)` cycle guard."""
    if not scan_dir.is_dir():
        lean_files = [scan_dir] if scan_dir.suffix == ".lean" else []
        c_files = [scan_dir] if scan_dir.suffix == ".c" else []
        h_files = [scan_dir] if scan_dir.suffix == ".h" else []
        return lean_files, c_files, h_files

    lean_files: list[Path] = []
    c_files: list[Path] = []
    h_files: list[Path] = []
    visited_dirs: set[tuple[int, int]] = set()

    try:
        root_st = os.stat(scan_dir)
        visited_dirs.add((root_st.st_dev, root_st.st_ino))
    except OSError:
        pass

    for dirpath, dirnames, filenames in os.walk(scan_dir, followlinks=True):
        kept_dirs: list[str] = []
        for dname in sorted(dirnames):
            dpath = Path(dirpath) / dname
            try:
                st = os.stat(dpath)
            except OSError:
                continue
            key = (st.st_dev, st.st_ino)
            if key in visited_dirs:
                continue
            visited_dirs.add(key)
            kept_dirs.append(dname)
        dirnames[:] = kept_dirs

        base = Path(dirpath)
        for fname in sorted(filenames):
            fpath = base / fname
            if not fpath.is_file():
                continue
            if fname.endswith(".lean"):
                lean_files.append(fpath)
            elif fname.endswith(".c"):
                c_files.append(fpath)
            elif fname.endswith(".h"):
                h_files.append(fpath)

    return sorted(lean_files), sorted(c_files), sorted(h_files)


def audit_target(
    project: str | None = None,
    directory: Path | None = None,
    dialect: str = "pragmatic-c2y",
    min_severity: str = "LOW",
) -> dict:
    t0 = time.perf_counter()
    if project is not None:
        code_dir = ROOT / "lean" / "projects" / project / "Code"
        if not code_dir.is_dir():
            raise SystemExit(f"Error: project code directory not found: {code_dir}")
        label = project
        scan_dir = code_dir
    else:
        assert directory is not None
        scan_dir = directory.resolve()
        if not scan_dir.exists():
            raise SystemExit(f"Error: directory not found: {scan_dir}")
        label = scan_dir.name

    lean_files, c_files, h_files = _collect_source_files(scan_dir)
    c_lean_files = [f for f in lean_files if f.name.endswith(".c.lean")]

    all_fns: list[AuditFunction] = []
    findings: list[Finding] = []
    files_scanned = 0

    if c_lean_files:
        lean_cache: dict[Path, tuple[str, str]] = {}
        for lf in lean_files:
            raw = lf.read_text(encoding="utf-8", errors="replace")
            lean_cache[lf] = (raw, strip_comments_and_strings(raw))
        ctx = populate_type_context((s for _, s in lean_cache.values()), is_lean=True)
        for cf in c_lean_files:
            raw, stripped = lean_cache[cf]
            fns = parse_c_lean_functions(cf, raw, stripped)
            all_fns.extend(fns)
            files_scanned += 1
            for fn in fns:
                findings.extend(audit_function(fn, ctx, dialect=dialect))

    if c_files:
        c_cache: dict[Path, tuple[str, str]] = {}
        for f in h_files + c_files:
            raw = f.read_text(encoding="utf-8", errors="replace")
            c_cache[f] = (raw, strip_comments_and_strings(raw))
        ctx_c = populate_type_context((s for _, s in c_cache.values()), is_lean=False)
        for cf in c_files:
            raw, stripped = c_cache[cf]
            fns = parse_raw_c_functions(cf, raw, stripped)
            all_fns.extend(fns)
            files_scanned += 1
            for fn in fns:
                findings.extend(audit_function(fn, ctx_c, dialect=dialect))

    min_rank = SEVERITY_ORDER[min_severity]
    findings = [f for f in findings if SEVERITY_ORDER.get(f.severity, 9) <= min_rank]
    findings.sort(key=lambda f: (SEVERITY_ORDER.get(f.severity, 9), f.file, f.line, f.category, f.rule))

    sev_counts = {s: 0 for s in ("HIGH", "MEDIUM", "LOW")}
    cat_counts: dict[str, int] = {c: 0 for c in CATEGORIES}
    if dialect == "strict-c17":
        cat_counts[STRICT_C17_CATEGORY] = 0
    for f in findings:
        sev_counts[f.severity] = sev_counts.get(f.severity, 0) + 1
        cat_counts[f.category] = cat_counts.get(f.category, 0) + 1

    elapsed = time.perf_counter() - t0
    return {
        "target": label,
        "dialect": dialect,
        "elapsed_sec": round(elapsed, 4),
        "files_scanned": files_scanned,
        "functions_scanned": len(all_fns),
        "total_findings": len(findings),
        "severity_counts": sev_counts,
        "category_counts": cat_counts,
        "findings": [asdict(f) for f in findings],
    }


def render_markdown(report: dict) -> str:
    lines: list[str] = [
        f"# Pre-Proof UB Audit Report — `{report['target']}`",
        "",
        f"- **Dialect:** `{report['dialect']}` (Pragmatic Systems-C / ISO C2y WG14 N3322)"
        if report["dialect"] == "pragmatic-c2y"
        else f"- **Dialect:** `{report['dialect']}` (Strict C17 comparison mode)",
        f"- **Files scanned:** {report['files_scanned']}",
        f"- **Functions scanned:** {report['functions_scanned']}",
        f"- **Findings:** {report['total_findings']} "
        f"(HIGH: {report['severity_counts']['HIGH']}, "
        f"MEDIUM: {report['severity_counts']['MEDIUM']}, "
        f"LOW: {report['severity_counts']['LOW']})",
        f"- **Analysis time:** {report['elapsed_sec'] * 1000:.1f} ms",
        "",
        "## Category Breakdown",
        "",
        "| Category | Count |",
        "|---|---:|",
    ]
    for cat, cnt in report["category_counts"].items():
        lines.append(f"| `{cat}` | {cnt} |")

    lines.extend(["", "## Ranked Findings", ""])
    if not report["findings"]:
        lines.append("_No actionable UB findings detected under the selected dialect._")
    else:
        lines.append("| Severity | Category | Location | Function | Issue | Suggested Patch |")
        lines.append("|---|---|---|---|---|---|")
        for f in report["findings"]:
            short = f"{Path(f['file']).name}:{f['line']}"
            msg = f["message"].replace("|", "\\|")
            sug = f["suggestion"].replace("|", "\\|")
            lines.append(f"| **{f['severity']}** | `{f['category']}` | `{short}` | `{f['function']}` | {msg} | {sug} |")

    return "\n".join(lines).rstrip() + "\n"


# ---------------------------------------------------------------------------
# Built-in Patch Corpus Verification (`--verify-patch-corpus`)
# Real pre-patch vs post-patch cases derived directly from `patches/zlib.patch`
# and `patches/libpsl.patch`.
# ---------------------------------------------------------------------------

PATCH_CORPUS: list[dict] = [
    {
        "id": "libpsl_GetNextOffset_ptr_add_and_step",
        "source": "patches/libpsl.patch (src/lookup_string_in_fixed_set.c:GetNextOffset)",
        "expected_category": "CAT_B_PTR_OOB_ARITH",
        "pre": """
typedef unsigned long size_t;
static int GetNextOffset(const unsigned char **pos, const unsigned char *end, const unsigned char **offset) {
    size_t bytes_consumed;
    if (*pos == end) return 0;
    CHECK_LT(*pos + 2, end);
    switch (**pos & 0x60) {
    case 0x60:
        *offset += (((*pos)[0] & 0x1F) << 16) | ((*pos)[1] << 8) | (*pos)[2];
        bytes_consumed = 3;
        break;
    default:
        *offset += (*pos)[0] & 0x3F;
        bytes_consumed = 1;
    }
    *pos += bytes_consumed;
    return 1;
}
""",
        "post": """
typedef unsigned long size_t;
static int GetNextOffset(const unsigned char **pos, const unsigned char *end, const unsigned char **offset) {
    size_t bytes_consumed;
    size_t step;
    if (*pos == end) return 0;
    if ((size_t)(end - *pos) < 3) return 0;
    switch (**pos & 0x60) {
    case 0x60:
        step = (size_t)((((*pos)[0] & 0x1F) << 16) | ((*pos)[1] << 8) | (*pos)[2]);
        bytes_consumed = 3;
        break;
    default:
        step = (size_t)((*pos)[0] & 0x3F);
        bytes_consumed = 1;
    }
    if (step > (size_t)(end - *offset)) return 0;
    *offset += step;
    *pos += bytes_consumed;
    return 1;
}
""",
    },
    {
        "id": "libpsl_LookupStringInFixedSet_null_arith",
        "source": "patches/libpsl.patch (src/lookup_string_in_fixed_set.c:LookupStringInFixedSet)",
        "expected_category": "CAT_B_PTR_OOB_ARITH",
        "pre": """
typedef unsigned long size_t;
int LookupStringInFixedSet(const unsigned char *graph, size_t length, const char *key, size_t key_length) {
    const unsigned char *pos = graph;
    const unsigned char *end = graph + length;
    const char *key_end = key + key_length;
    if (!graph || !key) return -1;
    return (int)(end - pos) + (int)(key_end - key);
}
""",
        "post": """
typedef unsigned long size_t;
int LookupStringInFixedSet(const unsigned char *graph, size_t length, const char *key, size_t key_length) {
    const unsigned char *pos = graph;
    const unsigned char *end;
    const char *key_end;
    if (!graph || !key) return -1;
    end = graph + length;
    key_end = key + key_length;
    return (int)(end - pos) + (int)(key_end - key);
}
""",
    },
    {
        "id": "libpsl_vector_add_signed_max_overflow",
        "source": "patches/libpsl.patch (src/psl.c:vector_add)",
        "expected_category": "CAT_A_SIGNED_OVERFLOW",
        "pre": """
typedef struct { int cur; int max; void **entry; } psl_vector_t;
static int vector_add(psl_vector_t *v, const void *elem) {
    if (v) {
        if (v->max == v->cur) {
            void *m = realloc(v->entry, v->max * 2 * sizeof(void *));
            if (m) {
                v->entry = m;
                v->max *= 2;
            } else {
                return -1;
            }
        }
        v->entry[v->cur++] = (void *)elem;
        return v->cur - 1;
    }
    return -1;
}
""",
        "post": """
typedef struct { int cur; int max; void **entry; } psl_vector_t;
static int vector_add(psl_vector_t *v, const void *elem) {
    if (v) {
        if (v->cur == v->max && v->max > INT_MAX / 2)
            return -1;
        if (v->max == v->cur) {
            void *m = realloc(v->entry, v->max * 2 * sizeof(void *));
            if (m) {
                v->entry = m;
                v->max *= 2;
            } else {
                return -1;
            }
        }
        v->entry[v->cur++] = (void *)elem;
        return v->cur - 1;
    }
    return -1;
}
""",
    },
    {
        "id": "libpsl_vector_sort_fnptr_cast",
        "source": "patches/libpsl.patch (src/psl.c:vector_sort)",
        "expected_category": "CAT_D_FNPTR_CAST",
        "pre": """
typedef struct { int (*cmp)(const char **, const char **); void **entry; int cur; } psl_vector_t;
static void vector_sort(psl_vector_t *v) {
    if (v && v->cmp)
        qsort(v->entry, v->cur, sizeof(void *), (int(*)(const void *, const void *))v->cmp);
}
""",
        "post": """
typedef struct { int (*cmp)(const void *, const void *); void **entry; int cur; } psl_vector_t;
static void vector_sort(psl_vector_t *v) {
    if (v && v->cmp)
        qsort(v->entry, v->cur, sizeof(*v->entry), v->cmp);
}
""",
    },
    {
        "id": "libpsl_backward_ptr_loop",
        "source": "patches/libpsl.patch (src/psl.c:psl_unregistrable_domain)",
        "expected_category": "CAT_B_PTR_OOB_ARITH",
        "pre": """
const char *psl_unregistrable_domain(const char *domain) {
    const char *p;
    int nlabels = 0;
    for (p = domain + strlen(domain) - 1; p >= domain; p--) {
        if (*p == '.' && ++nlabels > 8) {
            domain = p + 1;
            break;
        }
    }
    return domain;
}
""",
        "post": """
const char *psl_unregistrable_domain(const char *domain) {
    const char *p;
    int nlabels = 0;
    for (p = domain + strlen(domain); p > domain; p--) {
        if (p[-1] == '.' && ++nlabels > 8) {
            domain = p;
            break;
        }
    }
    return domain;
}
""",
    },
    {
        "id": "libpsl_load_fp_realloc_overflow",
        "source": "patches/libpsl.patch (src/psl.c:psl_load_fp)",
        "expected_category": "CAT_C_ALLOC_SIZE_OVERFLOW",
        "pre": """
typedef unsigned long size_t;
void *load_dafsa(void *dafsa, size_t len, size_t size) {
    void *m;
    if (len >= size) {
        if (!(m = realloc(dafsa, size *= 2)))
            return NULL;
        dafsa = m;
    }
    return dafsa;
}
""",
        "post": """
typedef unsigned long size_t;
void *load_dafsa(void *dafsa, size_t len, size_t size) {
    void *m;
    if (len >= size) {
        if (size > (size_t)-1 / 2 || !(m = realloc(dafsa, size *= 2)))
            return NULL;
        dafsa = m;
    }
    return dafsa;
}
""",
    },
    {
        "id": "libpsl_load_fp_counter_overflow_and_idna_leak",
        "source": "patches/libpsl.patch (src/psl.c:psl_load_fp)",
        "expected_category": "CAT_A_SIGNED_OVERFLOW",
        "pre": """
typedef struct { int nexceptions; int nsuffixes; } psl_ctx_t;
psl_ctx_t *load_rules(psl_ctx_t *psl, const char *p) {
    void *idna = psl_idna_open();
    if (!psl) goto fail;
    do {
        if (*p == '!') {
            psl->nexceptions++;
        } else {
            psl->nsuffixes++;
        }
    } while (*++p);
    psl_idna_close(idna);
    return psl;
fail:
    psl_free(psl);
    return NULL;
}
""",
        "post": """
typedef struct { int nexceptions; int nsuffixes; } psl_ctx_t;
psl_ctx_t *load_rules(psl_ctx_t *psl, const char *p) {
    void *idna = psl_idna_open();
    if (!psl) goto fail_idna;
    do {
        if (*p == '!') {
            if (psl->nexceptions == INT_MAX) goto fail_idna;
            psl->nexceptions++;
        } else {
            if (psl->nsuffixes == INT_MAX) goto fail_idna;
            psl->nsuffixes++;
        }
    } while (*++p);
    psl_idna_close(idna);
    return psl;
fail_idna:
    psl_idna_close(idna);
fail:
    psl_free(psl);
    return NULL;
}
""",
        "also_expected_pre": ["CAT_F_ERROR_LEAK"],
    },
    {
        "id": "libpsl_is_ip6_continue_bound_bypass",
        "source": "patches/libpsl.patch (src/psl.c:is_ip6)",
        "expected_category": "CAT_E_BOUNDS_CHECK",
        "pre": """
static int is_ip6(const char *s) {
    int i, j, brk = -1;
    for (i = 0; ; i++) {
        if (s[0] == ':' && brk < 0) {
            brk = i;
            if (!*++s) break;
            continue;
        }
        j = 1;
        if (i == 7) return 0;
        if (s[j] != ':') return 0;
        s += j + 1;
    }
    return 1;
}
""",
        "post": """
static int is_ip6(const char *s) {
    int i, j, brk = -1;
    for (i = 0; ; i++) {
        if (s[0] == ':' && brk < 0) {
            brk = i;
            if (!*++s) break;
            if (i == 7) return 0;
            continue;
        }
        j = 1;
        if (i == 7) return 0;
        if (s[j] != ':') return 0;
        s += j + 1;
    }
    return 1;
}
""",
    },
    {
        "id": "zlib_gzseek64_max_minus_neg_pos",
        "source": "patches/zlib.patch (gzlib.c:gzseek64)",
        "expected_category": "CAT_A_SIGNED_OVERFLOW",
        "pre": """
typedef long z_off64_t;
z_off64_t gzseek64_core(z_off64_t pos, z_off64_t offset) {
    if (offset > GZ_OFF_MAX - pos)
        return -1;
    if (offset < -pos)
        return -1;
    pos += offset;
    return pos;
}
""",
        "post": """
typedef long z_off64_t;
z_off64_t gzseek64_core(z_off64_t pos, z_off64_t offset) {
    if (pos > 0 && offset > GZ_OFF_MAX - pos)
        return -1;
    if (offset < -pos)
        return -1;
    pos += offset;
    return pos;
}
""",
    },
    {
        "id": "zlib_gzoffset64_lseek_eq_neg1",
        "source": "patches/zlib.patch (gzlib.c:gzoffset64)",
        "expected_category": "CAT_E_BOUNDS_CHECK",
        "pre": """
typedef long z_off64_t;
typedef struct { int fd; int mode; unsigned avail_in; } gz_state;
z_off64_t gzoffset64_core(gz_state *state) {
    z_off64_t offset;
    offset = LSEEK(state->fd, 0, 1);
    if (offset == -1)
        return -1;
    if (state->mode == 1)
        offset -= state->avail_in;
    return offset;
}
""",
        "post": """
typedef long z_off64_t;
typedef struct { int fd; int mode; unsigned avail_in; } gz_state;
z_off64_t gzoffset64_core(gz_state *state) {
    z_off64_t offset;
    offset = LSEEK(state->fd, 0, 1);
    if (offset < 0)
        return -1;
    if (state->mode == 1)
        offset -= state->avail_in;
    return offset;
}
""",
    },
    {
        "id": "zlib_gzwrite_pos_overflow",
        "source": "patches/zlib.patch (gzwrite.c:gzputc/gzvprintf)",
        "expected_category": "CAT_A_SIGNED_OVERFLOW",
        "pre": """
typedef long z_off64_t;
typedef struct { z_off64_t pos; } gz_x;
typedef struct { gz_x x; } gz_state;
int gzvprintf_core(gz_state *state, int len) {
    state->x.pos += len;
    return len;
}
""",
        "post": """
typedef long z_off64_t;
typedef struct { z_off64_t pos; } gz_x;
typedef struct { gz_x x; } gz_state;
int gzvprintf_core(gz_state *state, int len) {
    if (state->x.pos >= 0 && GZ_OFF_MAX - state->x.pos < len)
        return -1;
    state->x.pos += len;
    return len;
}
""",
    },
]


def verify_patch_corpus(dialect: str = "pragmatic-c2y") -> tuple[bool, list[dict]]:
    """Verify recall (pre-patch caught) and precision (post-patch clean) across PATCH_CORPUS."""
    results: list[dict] = []
    all_ok = True
    for case in PATCH_CORPUS:
        pre_findings = audit_source_snippet(case["pre"], filename=f"{case['id']}_pre.c", dialect=dialect)
        post_findings = audit_source_snippet(case["post"], filename=f"{case['id']}_post.c", dialect=dialect)
        pre_cats = {f.category for f in pre_findings}
        post_cats = {f.category for f in post_findings}

        expected_cats = {case["expected_category"], *case.get("also_expected_pre", [])}
        recall_ok = expected_cats.issubset(pre_cats)
        precision_ok = expected_cats.isdisjoint(post_cats)
        ok = recall_ok and precision_ok
        if not ok:
            all_ok = False
        results.append(
            {
                "id": case["id"],
                "source": case["source"],
                "expected_categories": sorted(expected_cats),
                "pre_categories": sorted(pre_cats),
                "post_categories": sorted(post_cats),
                "recall_ok": recall_ok,
                "precision_ok": precision_ok,
                "ok": ok,
            }
        )
    return all_ok, results


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Pragmatic Systems-C / ISO C2y (WG14 N3322) pre-proof UB audit scanner for oss-proof."
    )
    parser.add_argument(
        "--project",
        action="append",
        help="Project name under lean/projects/<Name> (may be repeated)",
    )
    parser.add_argument("--dir", type=Path, help="Directory of `.c` and/or `.c.lean` files to scan")
    parser.add_argument(
        "--dialect",
        choices=("pragmatic-c2y", "strict-c17"),
        default="pragmatic-c2y",
        help="C dialect policy (default: pragmatic-c2y per ISO C2y WG14 N3322)",
    )
    parser.add_argument(
        "--strict-c17",
        action="store_true",
        help="Shorthand for --dialect strict-c17 (comparison mode)",
    )
    parser.add_argument(
        "--min-severity",
        choices=("LOW", "MEDIUM", "HIGH"),
        default="LOW",
        help="Minimum finding severity to report",
    )
    parser.add_argument("--out", type=Path, help="Directory to write ub_audit.json and ub_audit.md")
    parser.add_argument("--json", action="store_true", help="Print JSON to stdout when --out is omitted")
    parser.add_argument(
        "--verify-patch-corpus",
        action="store_true",
        help="Verify scanner recall & precision against pre-patch vs post-patch snippets from zlib.patch & libpsl.patch",
    )

    args = parser.parse_args(argv)
    dialect = "strict-c17" if args.strict_c17 else args.dialect

    if args.verify_patch_corpus:
        ok, results = verify_patch_corpus(dialect=dialect)
        passed = sum(1 for r in results if r["ok"])
        if args.json:
            print(json.dumps({"ok": ok, "passed": passed, "total": len(results), "cases": results}, indent=2))
        else:
            print(f"Patch corpus verification ({dialect}): {passed}/{len(results)} passed")
            for r in results:
                tag = "PASS" if r["ok"] else "FAIL"
                print(
                    f"  [{tag}] {r['id']} ({r['source']}): "
                    f"expected={r['expected_categories']} pre={r['pre_categories']} post={r['post_categories']}"
                )
        return 0 if ok else 1

    if not args.project and not args.dir:
        parser.error("supply --project <Name>, --dir <path>, or --verify-patch-corpus")

    reports: list[dict] = []
    if args.project:
        for proj in args.project:
            reports.append(audit_target(project=proj, dialect=dialect, min_severity=args.min_severity))
    if args.dir:
        reports.append(audit_target(directory=args.dir, dialect=dialect, min_severity=args.min_severity))

    if len(reports) == 1:
        report = reports[0]
        md = render_markdown(report)
    else:
        # Combined multi-project report
        combined_findings = [f for r in reports for f in r["findings"]]
        combined_findings.sort(key=lambda f: (SEVERITY_ORDER.get(f["severity"], 9), f["file"], f["line"], f["category"]))
        sev_counts = {s: sum(r["severity_counts"][s] for r in reports) for s in ("HIGH", "MEDIUM", "LOW")}
        cat_keys = list(CATEGORIES) + ([STRICT_C17_CATEGORY] if dialect == "strict-c17" else [])
        cat_counts = {c: sum(r["category_counts"].get(c, 0) for r in reports) for c in cat_keys}
        report = {
            "target": ", ".join(r["target"] for r in reports),
            "dialect": dialect,
            "elapsed_sec": round(sum(r["elapsed_sec"] for r in reports), 4),
            "files_scanned": sum(r["files_scanned"] for r in reports),
            "functions_scanned": sum(r["functions_scanned"] for r in reports),
            "total_findings": len(combined_findings),
            "severity_counts": sev_counts,
            "category_counts": cat_counts,
            "per_target": [{k: v for k, v in r.items() if k != "findings"} for r in reports],
            "findings": combined_findings,
        }
        md_parts = [render_markdown(report)]
        md_parts.append("\n## Per-Project Summary\n")
        md_parts.append("| Project | Files | Functions | Total | HIGH | MEDIUM | LOW |")
        md_parts.append("|---|---:|---:|---:|---:|---:|---:|")
        for r in reports:
            sc = r["severity_counts"]
            md_parts.append(
                f"| `{r['target']}` | {r['files_scanned']} | {r['functions_scanned']} | "
                f"{r['total_findings']} | {sc['HIGH']} | {sc['MEDIUM']} | {sc['LOW']} |"
            )
        md = "\n".join(md_parts) + "\n"

    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / "ub_audit.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        (args.out / "ub_audit.md").write_text(md, encoding="utf-8")
        sc = report["severity_counts"]
        print(
            f"[{report['target']}] {report['files_scanned']} files, {report['functions_scanned']} functions, "
            f"{report['total_findings']} findings (HIGH={sc['HIGH']}, MEDIUM={sc['MEDIUM']}, LOW={sc['LOW']}) "
            f"in {report['elapsed_sec'] * 1000:.1f} ms -> {args.out}"
        )
    elif args.json:
        print(json.dumps(report, indent=2))
    else:
        print(md, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
