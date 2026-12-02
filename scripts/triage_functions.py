#!/usr/bin/env python3
"""Static AST triage, bottom-up call-graph classifier, and auto-proof scaffolder for oss-proof.

Scans `lean/projects/<Name>/Code/**/*.c.lean` (or a specified directory of `.c.lean` files),
parses every `c_fn` declaration, builds the intra-project call graph with Tarjan SCCs in
bottom-up topological order, classifies every function into 5 concrete tiers:

  - CLASS_0_TRIVIAL     : no loops, no pointer derefs/writes, no calls (pure constants,
                          arithmetic/bit helpers, switch/if-else lookup tables).
  - CLASS_1_ACCESSOR    : no loops, no calls (or only CLASS_0 pure helpers), reads/writes
                          fixed struct fields, single pointers, or static globals with
                          optional null guard.
  - CLASS_2_WRAPPER     : no loops, thin null-guard / forwarding wrapper calling only
                          CLASS_0..2, external safe libc, or already-proved callees.
  - CLASS_3_SIMPLE_LOOP : single non-nested counted/linear loop (`for`/`while`) without
                          dynamic allocation or complex pointer aliasing.
  - CLASS_4_HARD        : multi-loop / nested loops, data-dependent pointer arithmetic,
                          dynamic alloc/realloc/qsort/trees/hash tables, callbacks/function
                          pointers, variadic/stdio, concurrency, inline asm, recursion, goto.

Subcommands:
  report   --project <Name> [--out <dir>]
  scaffold --project <Name> --out <dir>
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass, field
import json
from pathlib import Path
import re
import sys
import time
from typing import Iterable


ROOT = Path(__file__).resolve().parents[1]

TIER_ORDER = [
    "CLASS_0_TRIVIAL",
    "CLASS_1_ACCESSOR",
    "CLASS_2_WRAPPER",
    "CLASS_3_SIMPLE_LOOP",
    "CLASS_4_HARD",
]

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

ALLOC_FNS = {
    "malloc", "calloc", "realloc", "reallocarray", "aligned_alloc",
    "posix_memalign", "valloc", "alloca", "__builtin_alloca",
    "strdup", "strndup", "zcalloc",
}

FREE_FNS = {"free", "zcfree"}

SAFE_EXT_LIBC = {
    "free", "memcpy", "memmove", "memset", "memcmp", "memchr",
    "strlen", "strnlen", "strcmp", "strncmp", "strchr", "strrchr",
    "strstr", "strcpy", "strncpy", "strcat", "strncat", "strcasecmp",
    "strncasecmp", "tolower", "toupper", "isalpha", "isdigit", "isxdigit",
    "isspace", "isalnum", "islower", "isupper", "isascii", "strerror",
    "abs", "labs", "llabs",
}

STDIO_IO_FNS = {
    "fopen", "fdopen", "freopen", "fclose", "fread", "fwrite", "fgets",
    "fputs", "fgetc", "fputc", "getc", "putc", "ungetc", "fflush",
    "fseek", "fseeko", "ftell", "ftello", "rewind", "feof", "ferror",
    "fileno", "printf", "fprintf", "sprintf", "snprintf", "vprintf",
    "vfprintf", "vsprintf", "vsnprintf", "scanf", "fscanf", "sscanf",
    "open", "open64", "close", "read", "write", "pread", "pwrite",
    "lseek", "lseek64", "fcntl", "ioctl", "stat", "fstat", "lstat",
    "mmap", "munmap", "perror",
}

CONCURRENCY_TOKENS = {
    "pthread_mutex_lock", "pthread_mutex_unlock", "pthread_mutex_trylock",
    "pthread_mutex_init", "pthread_mutex_destroy", "pthread_once",
    "pthread_rwlock_rdlock", "pthread_rwlock_wrlock", "pthread_rwlock_unlock",
    "pthread_create", "pthread_join", "mtx_lock", "mtx_unlock",
    "call_once", "_Atomic", "atomic_load", "atomic_store",
    "atomic_fetch_add", "atomic_compare_exchange_weak",
    "atomic_compare_exchange_strong", "__sync_synchronize",
    "__atomic_load_n", "__atomic_store_n", "__atomic_exchange_n",
}

COMPLEX_ALGO_FNS = {"qsort", "qsort_r", "bsearch", "setjmp", "longjmp", "_longjmp"}

ASM_TOKENS = {"asm", "__asm", "__asm__", "c_asm"}


@dataclass
class ParamInfo:
    raw: str
    type_str: str
    name: str
    is_ptr: bool
    is_fn_ptr: bool


@dataclass
class FnFeatures:
    loc: int = 0
    loop_count: int = 0
    max_loop_depth: int = 0
    has_goto: bool = False
    has_switch: bool = False
    switch_arms: int = 0
    has_asm: bool = False
    is_variadic: bool = False
    has_va_arg: bool = False
    has_fn_ptr_param: bool = False
    has_alloc: bool = False
    has_free: bool = False
    has_stdio_io: bool = False
    has_concurrency: bool = False
    has_complex_algo_call: bool = False
    has_ptr_deref: bool = False
    has_ptr_write: bool = False
    has_ptr_arith: bool = False
    has_complex_ptr_arith: bool = False
    has_double_ptr: bool = False
    has_null_guard: bool = False
    uses_globals: list[str] = field(default_factory=list)
    uses_mutable_globals: list[str] = field(default_factory=list)
    indirect_calls: list[str] = field(default_factory=list)
    macro_calls: list[str] = field(default_factory=list)


@dataclass
class FnRecord:
    name: str
    file: str
    lean_module: str
    namespace: str
    tu_name: str
    start_line: int
    end_line: int
    ret_type: str
    qualifiers: list[str]
    is_static: bool
    params: list[ParamInfo]
    requires: list[str]
    modifies: list[str]
    ensures: list[str]
    body: str
    internal_calls: list[str] = field(default_factory=list)
    external_calls: list[str] = field(default_factory=list)
    features: FnFeatures = field(default_factory=FnFeatures)
    proof_status: str = "unproved"
    proof_files: list[str] = field(default_factory=list)
    scc_id: int = -1
    is_recursive: bool = False
    call_depth: int = 0
    tier: str = "CLASS_4_HARD"
    reasons: list[str] = field(default_factory=list)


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
    # Fast path if no nested Lean block comments `/-`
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


def parse_param(raw: str, ptr_typedefs: set[str]) -> ParamInfo:
    s = " ".join(raw.split())
    if s == "...":
        return ParamInfo(raw=s, type_str="...", name="...", is_ptr=False, is_fn_ptr=False)
    # Function pointer parameter: `int (*cmp)(const void *, const void *)`
    fn_ptr_match = re.search(r"\(\s*\*\s*([A-Za-z_][A-Za-z0-9_]*)?\s*\)\s*\(", s)
    if fn_ptr_match:
        name = fn_ptr_match.group(1) or ""
        return ParamInfo(raw=s, type_str=s, name=name, is_ptr=True, is_fn_ptr=True)
    # Array parameter `T x[...]` decays to pointer
    arr_match = re.match(r"^(.*?)([A-Za-z_][A-Za-z0-9_]*)\s*\[.*\]$", s)
    if arr_match:
        return ParamInfo(
            raw=s,
            type_str=arr_match.group(1).strip() + " *",
            name=arr_match.group(2),
            is_ptr=True,
            is_fn_ptr=False,
        )
    # Regular parameter `<type> <name>`
    m = re.match(r"^(.*?)([A-Za-z_][A-Za-z0-9_]*)$", s)
    if m and m.group(1).strip():
        type_str = m.group(1).strip()
        name = m.group(2)
    else:
        type_str = s
        name = ""
    tokens = set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", type_str))
    is_ptr = ("*" in type_str) or bool(tokens & ptr_typedefs)
    return ParamInfo(raw=s, type_str=type_str, name=name, is_ptr=is_ptr, is_fn_ptr=False)


def lean_module_for_file(file_path: Path, project_root: Path | None) -> str:
    """Compute Lean module path for a `.c.lean` file, using guillemets for dotted stems."""
    if project_root is not None:
        try:
            rel = file_path.resolve().relative_to(project_root.resolve().parent)
        except ValueError:
            rel = file_path
    else:
        rel = file_path
    parts = list(rel.parts)
    if parts and parts[-1].endswith(".lean"):
        parts[-1] = parts[-1][:-5]
    formatted = []
    for p in parts:
        if "." in p or "-" in p:
            formatted.append(f"«{p}»")
        else:
            formatted.append(p)
    return ".".join(formatted)


def scan_project_metadata(
    code_dir: Path,
) -> tuple[set[str], set[str], dict[str, bool], dict[str, str], dict[Path, tuple[str, str]]]:
    """Scan all `.h.lean` and `.c.lean` files under `code_dir` once and return:
      - static_aliases: link aliases mapped to `static` (e.g. `local`)
      - ptr_typedefs: typedef names resolving to pointer types (e.g. `gzFile`, `z_streamp`, `voidp`)
      - globals_const: mapping global variable name -> is_const
      - macros: mapping macro/define name -> macro RHS body
      - file_cache: mapping Path -> (raw_text, stripped_text) to avoid re-reading/re-stripping
    """
    static_aliases: set[str] = {"static"}
    ptr_typedefs: set[str] = set()
    globals_const: dict[str, bool] = {}
    macros: dict[str, str] = {}
    file_cache: dict[Path, tuple[str, str]] = {}
    typedef_decls: list[tuple[str, str]] = []

    lean_files = sorted(code_dir.rglob("*.lean"))
    for f in lean_files:
        raw = f.read_text(encoding="utf-8", errors="replace")
        stripped = strip_comments_and_strings(raw)
        file_cache[f] = (raw, stripped)

        for m in re.finditer(r"(?m)^\s*c_link_alias\s+([A-Za-z_][A-Za-z0-9_]*)\s*:=\s*([A-Za-z_][A-Za-z0-9_]*)", stripped):
            alias, target = m.group(1), m.group(2)
            if target == "static":
                static_aliases.add(alias)

        for m in re.finditer(r"(?m)^\s*c_typedef\s+([^;]+);", stripped):
            decl = " ".join(m.group(1).split())
            fn_m = re.search(r"\(\s*\*\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)", decl)
            if fn_m:
                ptr_typedefs.add(fn_m.group(1))
                continue
            name_m = re.search(r"([A-Za-z_][A-Za-z0-9_]*)\s*(?:\[[^\]]*\])?$", decl)
            if name_m:
                tname = name_m.group(1)
                lhs = decl[: name_m.start()].strip()
                typedef_decls.append((tname, lhs))
                if "*" in lhs:
                    ptr_typedefs.add(tname)

        for m in re.finditer(r"(?m)^\s*c_global\s+([^=;{]+?)(?:=|;)", stripped):
            decl = " ".join(m.group(1).split())
            clean_decl = re.sub(r"\[[^\]]*\]", "", decl).strip()
            nm = re.search(r"([A-Za-z_][A-Za-z0-9_]*)\s*$", clean_decl)
            if nm:
                gname = nm.group(1)
                is_const = bool(re.search(r"\bconst\b", decl))
                globals_const[gname] = is_const

        for m in re.finditer(
            r"(?m)^\s*c_(?:stmt_macro|expr_macro|macro|define)\s+([A-Za-z_][A-Za-z0-9_]*)(?:\([^)]*\))?\s*:=\s*(.+)$",
            stripped,
        ):
            mname = m.group(1)
            rhs = m.group(2).strip()
            # If RHS opens a multi-line `{ ... }` block, capture up to matching `}`
            if rhs.startswith("{") and rhs.count("{") > rhs.count("}"):
                ob = stripped.find("{", m.start(2))
                if ob >= 0:
                    cb = find_matching_delim(stripped, ob, "{", "}")
                    if cb >= 0:
                        rhs = stripped[ob : cb + 1]
            macros[mname] = rhs

    # Transitive closure for pointer typedefs (e.g., typedef voidp gzFile)
    changed = True
    while changed:
        changed = False
        for tname, lhs in typedef_decls:
            if tname not in ptr_typedefs:
                if any(tok in ptr_typedefs for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", lhs)):
                    ptr_typedefs.add(tname)
                    changed = True

    return static_aliases, ptr_typedefs, globals_const, macros, file_cache


def parse_c_lean_file(
    file_path: Path,
    project_root: Path | None,
    static_aliases: set[str],
    ptr_typedefs: set[str],
    cached: tuple[str, str] | None = None,
) -> list[FnRecord]:
    """Parse every `c_fn` declaration in a `.c.lean` file."""
    if cached is not None:
        raw, stripped = cached
    else:
        raw = file_path.read_text(encoding="utf-8", errors="replace")
        stripped = strip_comments_and_strings(raw)

    ns_m = re.search(r"(?m)^\s*namespace\s+([A-Za-z0-9_.]+)", stripped)
    namespace = ns_m.group(1) if ns_m else ""

    tu_m = re.search(r'(?m)^\s*c_tu_begin\s+([A-Za-z_][A-Za-z0-9_]*)\s+"([^"]+)"', raw)
    tu_name = tu_m.group(1) if tu_m else file_path.stem.replace(".c", "") + "TU"

    lean_mod = lean_module_for_file(file_path, project_root)
    rel_file = str(file_path.relative_to(ROOT)) if file_path.is_relative_to(ROOT) else str(file_path)

    records: list[FnRecord] = []
    for m in re.finditer(r"(?m)^[ \t]*c_fn\b", stripped):
        start_pos = m.end()
        start_line = raw.count("\n", 0, m.start()) + 1

        # Find parameter list '(' (note: handle function-pointer return type if any)
        open_paren = stripped.find("(", start_pos)
        if open_paren < 0:
            continue
        close_paren = find_matching_delim(stripped, open_paren, "(", ")")
        if close_paren < 0:
            continue

        header_before_paren = " ".join(stripped[start_pos:open_paren].split())
        params_raw = stripped[open_paren + 1 : close_paren].strip()

        # Extract function name as the last identifier in header_before_paren
        name_m = re.search(r"([A-Za-z_][A-Za-z0-9_]*)\s*$", header_before_paren)
        if not name_m:
            continue
        fn_name = name_m.group(1)
        ret_and_quals = header_before_paren[: name_m.start()].strip()

        # Find opening '{' of body (skipping requires/modifies/ensures clauses)
        open_brace = stripped.find("{", close_paren + 1)
        if open_brace < 0:
            continue
        close_brace = find_matching_delim(stripped, open_brace, "{", "}")
        if close_brace < 0:
            continue
        end_line = raw.count("\n", 0, close_brace) + 1

        # Parse contract clauses between close_paren and open_brace (using raw text for readability)
        contract_chunk = strip_comments_and_strings(raw[close_paren + 1 : open_brace], keep_strings=True)
        requires: list[str] = []
        modifies: list[str] = []
        ensures: list[str] = []
        for cm in re.finditer(r"\b(requires|modifies|ensures)\b([^;]+);", contract_chunk, re.S):
            kind = cm.group(1)
            clause = " ".join(cm.group(2).split())
            if kind == "requires":
                requires.append(clause)
            elif kind == "modifies":
                modifies.append(clause)
            elif kind == "ensures":
                ensures.append(clause)

        # Parse qualifiers & return type
        tokens = ret_and_quals.split()
        qualifiers: list[str] = []
        ret_parts: list[str] = []
        known_quals = static_aliases | {
            "inline", "extern", "ZEXPORT", "ZEXPORTVA", "ZLIB_INTERNAL", "FAR",
            "__inline__", "__always_inline__", "C2L_EXTERN_HIDDEN",
        }
        for tok in tokens:
            if tok in known_quals:
                qualifiers.append(tok)
            else:
                ret_parts.append(tok)
        is_static = any(q in static_aliases for q in qualifiers)
        ret_type = " ".join(ret_parts) if ret_parts else ret_and_quals

        # Parse parameters
        params: list[ParamInfo] = []
        if params_raw and params_raw != "void":
            for p_str in split_top_level_commas(params_raw):
                if p_str and p_str != "void":
                    params.append(parse_param(p_str, ptr_typedefs))

        body = raw[open_brace + 1 : close_brace]
        records.append(
            FnRecord(
                name=fn_name,
                file=rel_file,
                lean_module=lean_mod,
                namespace=namespace,
                tu_name=tu_name,
                start_line=start_line,
                end_line=end_line,
                ret_type=ret_type,
                qualifiers=qualifiers,
                is_static=is_static,
                params=params,
                requires=requires,
                modifies=modifies,
                ensures=ensures,
                body=body,
            )
        )
    return records


def compute_loop_stats(code: str) -> tuple[int, int]:
    """Return `(loop_count, max_loop_depth)` from comment/string-stripped C code.

    Accurately tracks both braced loop bodies (`for (...) { ... }`) and single-statement
    loop bodies (`for (...) while (...) ...`) as well as `do { ... } while (...);`.
    """
    tokens = re.findall(r"\b(?:for|while|do)\b|[{}();]", code)
    loop_count = 0
    max_depth = 0
    # Stack entries: ("brace", is_loop_body) or ("single_loop", awaiting_stmt)
    brace_stack: list[bool] = []
    # Track pending loop headers waiting for either '{' or a single statement ending at ';'
    pending_loops = 0
    # Count of currently active nested loops
    active_loops = 0
    # Track single-statement loops bound to current brace depth: list of brace depths
    single_loop_depths: list[int] = []

    i = 0
    n = len(tokens)
    while i < n:
        tok = tokens[i]
        if tok == "do":
            loop_count += 1
            pending_loops += 1
            i += 1
            continue
        if tok in ("for", "while"):
            # Skip `while (...) ;` closing a `do { ... } while (...)`
            # Heuristic: if immediately after '}' and followed by '(...);'
            is_do_while_tail = False
            if tok == "while" and i + 1 < n and tokens[i + 1] == "(":
                # Find matching ')'
                d = 0
                j = i + 1
                while j < n:
                    if tokens[j] == "(":
                        d += 1
                    elif tokens[j] == ")":
                        d -= 1
                        if d == 0:
                            break
                    j += 1
                if j + 1 < n and tokens[j + 1] == ";" and i > 0 and tokens[i - 1] == "}":
                    is_do_while_tail = True
                if not is_do_while_tail:
                    loop_count += 1
                    pending_loops += 1
                i = j + 1
                continue
            loop_count += 1
            pending_loops += 1
            i += 1
            continue
        if tok == "{":
            if pending_loops > 0:
                active_loops += pending_loops
                max_depth = max(max_depth, active_loops)
                brace_stack.append(True)
                # Store how many loops this brace closes (usually 1, could be >1 for nested single-stmt + brace)
                # Encode by pushing extra markers if pending_loops > 1
                for _ in range(pending_loops - 1):
                    single_loop_depths.append(len(brace_stack) - 1)
                pending_loops = 0
            else:
                brace_stack.append(False)
            i += 1
            continue
        if tok == "}":
            if brace_stack:
                was_loop = brace_stack.pop()
                if was_loop:
                    active_loops = max(0, active_loops - 1)
                # Close any single-statement loops whose parent brace depth matches
                while single_loop_depths and single_loop_depths[-1] == len(brace_stack):
                    single_loop_depths.pop()
                    active_loops = max(0, active_loops - 1)
            i += 1
            continue
        if tok == ";":
            if pending_loops > 0:
                # Single-statement loop body finished at this ';'
                active_loops += pending_loops
                max_depth = max(max_depth, active_loops)
                active_loops -= pending_loops
                pending_loops = 0
            # Close single-statement loops at current brace depth
            while single_loop_depths and single_loop_depths[-1] == len(brace_stack):
                single_loop_depths.pop()
                active_loops = max(0, active_loops - 1)
            i += 1
            continue
        i += 1

    if pending_loops > 0:
        max_depth = max(max_depth, active_loops + pending_loops)
    return loop_count, max_depth


def extract_features_and_calls(
    fn: FnRecord,
    all_fn_names: set[str],
    ptr_typedefs: set[str],
    globals_const: dict[str, bool],
    macros: dict[str, str],
) -> None:
    """Populate `fn.features`, `fn.internal_calls`, and `fn.external_calls`."""
    stripped_body = strip_comments_and_strings(fn.body)
    feat = fn.features

    non_empty_lines = [ln for ln in stripped_body.splitlines() if ln.strip()]
    feat.loc = len(non_empty_lines)

    # Identify macro invocations and build expanded analysis view (1 level deep)
    body_for_analysis = stripped_body
    used_macros: list[str] = []
    if macros:
        for mname, mrhs in macros.items():
            if re.search(rf"\b{re.escape(mname)}\b", stripped_body):
                used_macros.append(mname)
                body_for_analysis += "\n" + mrhs
    feat.macro_calls = sorted(set(used_macros))

    # Loops
    feat.loop_count, feat.max_loop_depth = compute_loop_stats(body_for_analysis)

    # Control flow / low-level constructs
    feat.has_goto = bool(re.search(r"\bgoto\b", body_for_analysis))
    feat.has_switch = bool(re.search(r"\bswitch\b", body_for_analysis))
    feat.switch_arms = len(re.findall(r"\b(?:case|default)\b", body_for_analysis))
    feat.has_asm = any(re.search(rf"\b{tok}\b", body_for_analysis) for tok in ASM_TOKENS)
    feat.is_variadic = any(p.raw == "..." for p in fn.params)
    feat.has_va_arg = bool(re.search(r"\b(?:va_list|va_start|va_arg|va_end|va_copy)\b", body_for_analysis))
    feat.has_fn_ptr_param = any(p.is_fn_ptr for p in fn.params)
    feat.has_double_ptr = any(p.type_str.count("*") >= 2 for p in fn.params) or bool(
        re.search(r"\*\s*\*[A-Za-z_(]", body_for_analysis)
    )
    feat.has_concurrency = any(
        re.search(rf"\b{re.escape(tok)}\b", body_for_analysis) for tok in CONCURRENCY_TOKENS
    )

    # Pre-filter identifier sets to tokens appearing in `body_for_analysis` for O(|body|) speed
    body_tokens = set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", body_for_analysis))
    active_ptr_typedefs = ptr_typedefs & body_tokens
    active_globals = {g: globals_const[g] for g in (body_tokens & globals_const.keys())}

    # Identify pointer variable names (from params and local declarations)
    ptr_vars: set[str] = {p.name for p in fn.params if p.is_ptr and p.name}
    fn_ptr_vars: set[str] = {p.name for p in fn.params if p.is_fn_ptr and p.name}
    for m in re.finditer(r"(?m)^\s*(?:[A-Za-z_][A-Za-z0-9_]*\s+)*\*\s*([A-Za-z_][A-Za-z0-9_]*)\b", body_for_analysis):
        ptr_vars.add(m.group(1))
    for td in active_ptr_typedefs:
        for m in re.finditer(rf"\b{re.escape(td)}\s+([A-Za-z_][A-Za-z0-9_]*)\b", body_for_analysis):
            if m.group(1) not in C_KEYWORDS:
                ptr_vars.add(m.group(1))

    # Indirect calls: `obj->fn(...)`, `(*fn)(...)`, `fn_ptr_var(...)`
    indirect: set[str] = set()
    for m in re.finditer(r"(?:->|\.)\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(", body_for_analysis):
        indirect.add(m.group(1))
    for m in re.finditer(r"\(\s*\*\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)\s*\(", body_for_analysis):
        indirect.add(m.group(1))

    # Direct calls
    internal_calls: set[str] = set()
    external_calls: set[str] = set()
    macro_set = set(macros.keys())
    for m in re.finditer(r"(?<!->)(?<!\.)\b([A-Za-z_][A-Za-z0-9_]*)\s*\(", body_for_analysis):
        cname = m.group(1)
        if cname in C_KEYWORDS or cname in macro_set:
            continue
        # Check if preceded by '.' or '->' (handling spaces)
        prefix = body_for_analysis[max(0, m.start() - 4) : m.start()].rstrip()
        if prefix.endswith("->") or prefix.endswith("."):
            indirect.add(cname)
            continue
        if cname in fn_ptr_vars:
            indirect.add(cname)
            continue
        # Ignore type casts like `(size_t)(x)` or `sizeof(T)`
        if cname in ptr_typedefs or cname in C_TYPE_WORDS:
            continue
        if cname in all_fn_names:
            internal_calls.add(cname)
        else:
            external_calls.add(cname)

    fn.internal_calls = sorted(internal_calls)
    fn.external_calls = sorted(external_calls)
    feat.indirect_calls = sorted(indirect)

    all_calls = internal_calls | external_calls
    feat.has_alloc = bool(all_calls & ALLOC_FNS)
    feat.has_free = bool(all_calls & FREE_FNS)
    feat.has_stdio_io = bool(all_calls & STDIO_IO_FNS)
    feat.has_complex_algo_call = bool(all_calls & COMPLEX_ALGO_FNS)

    # Global variable usage
    local_names = {p.name for p in fn.params if p.name}
    used_globs: list[str] = []
    used_mut_globs: list[str] = []
    for gname, is_const in active_globals.items():
        if gname in local_names or gname == fn.name:
            continue
        if re.search(rf"(?<!->)(?<!\.)\b{re.escape(gname)}\b", body_for_analysis):
            used_globs.append(gname)
            if not is_const:
                used_mut_globs.append(gname)
    feat.uses_globals = sorted(used_globs)
    feat.uses_mutable_globals = sorted(used_mut_globs)

    # Pointer dereferences: `->`, `p[i]` (excluding local array decls), unary `*p` / `(*p)`
    has_arrow = "->" in body_for_analysis
    # Index on a pointer/global array (ignore declarations like `char buf[64];`)
    has_index = False
    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\[", body_for_analysis):
        ident = m.group(1)
        if ident in ptr_vars or ident in globals_const:
            has_index = True
            break
    # Unary pointer deref `*p` or `*(expr)`, carefully excluding binary multiplication `75 * (d < 26)`
    # and pointer variable declarations `const char *p`.
    def is_unary_star_at(code_str: str, star_idx: int) -> bool:
        j = star_idx - 1
        while j >= 0 and code_str[j] in " \t\r\n":
            j -= 1
        if j < 0:
            return True
        prev_ch = code_str[j]
        if prev_ch in "([{},;=!&|^~?:+-<>*/%":
            return True
        if prev_ch.isalnum() or prev_ch == "_":
            # Only unary if the preceding word is a statement keyword like `return` or `case`
            k = j
            while k >= 0 and (code_str[k].isalnum() or code_str[k] == "_"):
                k -= 1
            word = code_str[k + 1 : j + 1]
            return word in ("return", "case", "else", "do")
        return False

    has_star_deref = False
    for pvar in ptr_vars:
        for dm in re.finditer(rf"\*\s*{re.escape(pvar)}\b", body_for_analysis):
            if is_unary_star_at(body_for_analysis, dm.start()):
                has_star_deref = True
                break
        if has_star_deref:
            break
    if not has_star_deref:
        for dm in re.finditer(r"\*\s*\(", body_for_analysis):
            if is_unary_star_at(body_for_analysis, dm.start()):
                has_star_deref = True
                break

    feat.has_ptr_deref = has_arrow or has_index or has_star_deref

    # Pointer writes: `->field =`, `p[i] =`, `*p =`, `(*p) =`, `++*p`, `--*p`, `*p++ =`
    assign_op = r"(?:[+\-*/%&|^]|<<|>>)?=(?!=)"
    has_arrow_write = bool(
        re.search(rf"->\s*[A-Za-z_][A-Za-z0-9_.]*\s*(?:\[[^\]]*\]\s*)?{assign_op}", body_for_analysis)
        or re.search(r"(?:\+\+|--)\s*[A-Za-z_][A-Za-z0-9_]*->[A-Za-z_][A-Za-z0-9_]*", body_for_analysis)
        or re.search(r"->\s*[A-Za-z_][A-Za-z0-9_]*\s*(?:\+\+|--)", body_for_analysis)
    )
    has_idx_write = False
    for pvar in ptr_vars | set(active_globals.keys()):
        if re.search(rf"\b{re.escape(pvar)}\s*\[[^\]]+\]\s*(?:\.[A-Za-z_][A-Za-z0-9_]*\s*)?{assign_op}", body_for_analysis):
            has_idx_write = True
            break
    # Carefully guard unary `*p = ...` so pointer declarations like `const uint32_t * s_end = s + n;`
    # are NOT misclassified as pointer dereference writes!
    has_star_write = False
    for dm in re.finditer(
        rf"\*\s*(?:\([^)]+\)|[A-Za-z_][A-Za-z0-9_]*)\s*(?:\+\+|--)?\s*{assign_op}",
        body_for_analysis,
    ):
        if is_unary_star_at(body_for_analysis, dm.start()):
            has_star_write = True
            break
    if not has_star_write:
        for dm in re.finditer(r"(?:\+\+|--)\s*\*\s*[A-Za-z_(]", body_for_analysis):
            has_star_write = True
            break
    feat.has_ptr_write = has_arrow_write or has_idx_write or has_star_write

    # Pointer arithmetic
    has_ptr_arith = False
    has_complex_ptr_arith = False
    for pvar in ptr_vars:
        if re.search(rf"(?:\+\+|--)\s*{re.escape(pvar)}\b|\b{re.escape(pvar)}\s*(?:\+\+|--|[+\-]=)", body_for_analysis):
            has_ptr_arith = True
        if re.search(rf"\b{re.escape(pvar)}\s*[+\-]=\s*(?!1\b)[A-Za-z_(]", body_for_analysis):
            has_complex_ptr_arith = True
    if feat.has_double_ptr and feat.has_ptr_write:
        has_complex_ptr_arith = True
    feat.has_ptr_arith = has_ptr_arith
    feat.has_complex_ptr_arith = has_complex_ptr_arith

    # Null guard detection
    if ptr_vars:
        for pvar in ptr_vars:
            if re.search(
                rf"\bif\s*\([^)]*(?:!\s*{re.escape(pvar)}\b|\b{re.escape(pvar)}\s*[!=]=\s*(?:NULL|0|\(\s*void\s*\*\s*\)\s*0)|\b{re.escape(pvar)}\b\s*[)&|])",
                body_for_analysis,
            ):
                feat.has_null_guard = True
                break


def detect_existing_proofs(records: list[FnRecord], proof_dir: Path | None, proof_root_file: Path | None) -> None:
    """Scan `Proof/` once using an inverted token index to detect already-proved functions."""
    proof_files: list[Path] = []
    if proof_dir is not None and proof_dir.is_dir():
        proof_files.extend(sorted(proof_dir.rglob("*.lean")))
    if proof_root_file is not None and proof_root_file.is_file():
        proof_files.append(proof_root_file)

    if not proof_files:
        return

    token_to_files: dict[str, list[str]] = defaultdict(list)
    body_str_to_files: dict[str, list[str]] = defaultdict(list)
    relevant_tok_re = re.compile(
        r"\b(?:[A-Za-z_][A-Za-z0-9_]*_fn_[A-Za-z0-9_]+|"
        r"[A-Za-z_][A-Za-z0-9_]*_(?:contract|body|fnValid|vcFn|safe|spec|correct))\b"
    )
    quoted_fn_re = re.compile(r'\b(?:BodyValid|FnValid)\b[^\n]*"([A-Za-z_][A-Za-z0-9_]*)"')

    for pf in proof_files:
        rel = str(pf.relative_to(ROOT)) if pf.is_relative_to(ROOT) else str(pf)
        txt = pf.read_text(encoding="utf-8", errors="replace")
        for tok in set(relevant_tok_re.findall(txt)):
            token_to_files[tok].append(rel)
        for m in quoted_fn_re.finditer(txt):
            body_str_to_files[m.group(1)].append(rel)

    for fn in records:
        candidates = [
            f"{fn.tu_name}_fn_{fn.name}",
            f"{fn.name}_contract",
            f"{fn.name}_body",
            f"{fn.name}_fnValid",
            f"{fn.name}_vcFn",
            f"{fn.name}_safe",
            f"{fn.name}_spec",
            f"{fn.name}_correct",
        ]
        matched: set[str] = set()
        for c in candidates:
            matched.update(token_to_files.get(c, ()))
        matched.update(body_str_to_files.get(fn.name, ()))
        if matched:
            fn.proof_status = "proved"
            fn.proof_files = sorted(matched)


def compute_tarjan_sccs(records: list[FnRecord]) -> list[list[str]]:
    """Compute SCCs of the intra-project call graph in bottom-up topological order (callees first)."""
    by_name = {fn.name: fn for fn in records}
    index_counter = 0
    indices: dict[str, int] = {}
    lowlink: dict[str, int] = {}
    stack: list[str] = []
    on_stack: set[str] = set()
    sccs: list[list[str]] = []

    # Iterative Tarjan to avoid Python recursion limit on large call graphs
    for root in sorted(by_name.keys()):
        if root in indices:
            continue
        call_stack: list[tuple[str, int]] = [(root, 0)]
        indices[root] = lowlink[root] = index_counter
        index_counter += 1
        stack.append(root)
        on_stack.add(root)

        while call_stack:
            v, ci = call_stack[-1]
            callees = [c for c in by_name[v].internal_calls if c in by_name]
            if ci < len(callees):
                call_stack[-1] = (v, ci + 1)
                w = callees[ci]
                if w not in indices:
                    indices[w] = lowlink[w] = index_counter
                    index_counter += 1
                    stack.append(w)
                    on_stack.add(w)
                    call_stack.append((w, 0))
                elif w in on_stack:
                    lowlink[v] = min(lowlink[v], indices[w])
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    lowlink[parent] = min(lowlink[parent], lowlink[v])
                if lowlink[v] == indices[v]:
                    comp: list[str] = []
                    while True:
                        w = stack.pop()
                        on_stack.remove(w)
                        comp.append(w)
                        if w == v:
                            break
                    comp.sort()
                    sccs.append(comp)

    # Tarjan naturally emits SCCs in reverse topological order (callees BEFORE callers = bottom-up!)
    scc_index_of: dict[str, int] = {}
    for sid, comp in enumerate(sccs):
        is_rec = len(comp) > 1 or any(name in by_name[name].internal_calls for name in comp)
        for name in comp:
            scc_index_of[name] = sid
            by_name[name].scc_id = sid
            by_name[name].is_recursive = is_rec

    # Compute call_depth bottom-up
    for comp in sccs:
        depth = 0
        for name in comp:
            for callee in by_name[name].internal_calls:
                if callee in by_name and by_name[callee].scc_id != by_name[name].scc_id:
                    depth = max(depth, by_name[callee].call_depth + 1)
        for name in comp:
            by_name[name].call_depth = depth

    return sccs


def classify_all(records: list[FnRecord], sccs: list[list[str]]) -> None:
    """Classify all functions bottom-up into the 5 tiers."""
    by_name = {fn.name: fn for fn in records}

    for comp in sccs:
        for name in comp:
            fn = by_name[name]
            f = fn.features
            reasons: list[str] = []

            # Hard feature checks
            hard_reasons: list[str] = []
            if fn.is_recursive:
                hard_reasons.append("recursive SCC")
            if f.has_asm:
                hard_reasons.append("inline asm")
            if f.has_concurrency:
                hard_reasons.append("concurrency/atomics")
            if f.is_variadic or f.has_va_arg:
                hard_reasons.append("variadic/va_list")
            if f.has_fn_ptr_param or f.indirect_calls:
                hard_reasons.append(f"function pointers/callbacks ({', '.join(f.indirect_calls) or 'param'})")
            if f.has_complex_algo_call:
                hard_reasons.append("qsort/bsearch/longjmp")
            is_thin_malloc_wrapper = (
                f.has_alloc
                and fn.external_calls == ["malloc"]
                and not fn.internal_calls
                and f.loop_count == 0
                and not f.has_ptr_deref
                and not f.has_ptr_write
                and not f.uses_globals
                and f.loc <= 8
            )
            if f.has_alloc and not is_thin_malloc_wrapper:
                hard_reasons.append("dynamic allocation")
            if f.has_stdio_io:
                hard_reasons.append("stdio/file I/O")
            if f.has_goto:
                hard_reasons.append("goto control flow")
            if f.loop_count >= 2:
                hard_reasons.append(f"multi-loop ({f.loop_count} loops)")
            if f.max_loop_depth >= 2:
                hard_reasons.append(f"nested loops (depth {f.max_loop_depth})")

            callee_tiers = {c: by_name[c].tier for c in fn.internal_calls if c in by_name}
            has_hard_callee = any(t == "CLASS_4_HARD" for t in callee_tiers.values())
            has_loop_callee = any(t == "CLASS_3_SIMPLE_LOOP" for t in callee_tiers.values())
            unsafe_ext_calls = [c for c in fn.external_calls if c not in SAFE_EXT_LIBC]

            if hard_reasons:
                fn.tier = "CLASS_4_HARD"
                fn.reasons = hard_reasons
                continue

            if is_thin_malloc_wrapper:
                fn.tier = "CLASS_2_WRAPPER"
                fn.reasons = ["thin allocator wrapper around malloc"]
                continue

            # Single-loop functions -> CLASS_3_SIMPLE_LOOP vs CLASS_4_HARD
            if f.loop_count == 1:
                loop_hard: list[str] = []
                if has_hard_callee:
                    hard_cs = [c for c, t in callee_tiers.items() if t == "CLASS_4_HARD"]
                    loop_hard.append(f"loop calls hard callee(s): {', '.join(hard_cs)}")
                if unsafe_ext_calls:
                    loop_hard.append(f"loop calls external: {', '.join(unsafe_ext_calls)}")
                if f.has_complex_ptr_arith:
                    loop_hard.append("complex/data-dependent pointer arithmetic in loop")
                if f.loc > 55 and f.has_ptr_write:
                    loop_hard.append(f"large mutating loop ({f.loc} LOC)")
                if loop_hard:
                    fn.tier = "CLASS_4_HARD"
                    fn.reasons = loop_hard
                else:
                    fn.tier = "CLASS_3_SIMPLE_LOOP"
                    fn.reasons = ["single non-nested loop without dynamic alloc or complex aliasing"]
                continue

            # No loops below this point!
            has_any_calls = bool(fn.internal_calls or fn.external_calls)

            # CLASS_0_TRIVIAL: pure leaf (no calls, no ptr deref/writes, no globals)
            if (
                not has_any_calls
                and not f.has_ptr_deref
                and not f.has_ptr_write
                and not f.uses_globals
            ):
                fn.tier = "CLASS_0_TRIVIAL"
                if f.has_switch:
                    reasons.append(f"pure switch table ({f.switch_arms} arms)")
                elif f.loc <= 5:
                    reasons.append("pure constant/expression leaf")
                else:
                    reasons.append("pure scalar/arithmetic/branch leaf")
                fn.reasons = reasons
                continue

            # CLASS_1_ACCESSOR: no calls (or only CLASS_0 pure helpers), reads/writes fixed struct
            # fields, single pointers, or static globals with optional null guard
            only_trivial_callees = (
                not fn.external_calls
                and all(t == "CLASS_0_TRIVIAL" for t in callee_tiers.values())
            )
            if only_trivial_callees and not f.has_complex_ptr_arith and f.loc <= 45:
                fn.tier = "CLASS_1_ACCESSOR"
                if f.uses_globals:
                    reasons.append(f"global access ({', '.join(f.uses_globals[:3])})")
                if f.has_ptr_write:
                    reasons.append("fixed field/pointer write")
                elif f.has_ptr_deref:
                    reasons.append("fixed field/pointer read")
                if f.has_null_guard:
                    reasons.append("null-guarded")
                if fn.internal_calls:
                    reasons.append(f"calls pure helper(s): {', '.join(fn.internal_calls)}")
                fn.reasons = reasons or ["simple accessor"]
                continue

            # CLASS_2_WRAPPER: thin null-guard / forwarding wrapper
            all_callees_small = (
                not unsafe_ext_calls
                and all(
                    callee_tiers[c] in ("CLASS_0_TRIVIAL", "CLASS_1_ACCESSOR", "CLASS_2_WRAPPER")
                    for c in callee_tiers
                )
            )
            is_thin_delegator = (
                f.loc <= 18
                and not f.has_ptr_write
                and not f.has_complex_ptr_arith
                and not unsafe_ext_calls
                and len(fn.internal_calls) + len(fn.external_calls) <= 2
            )

            if (all_callees_small and f.loc <= 30 and not f.has_complex_ptr_arith) or is_thin_delegator:
                fn.tier = "CLASS_2_WRAPPER"
                if f.has_null_guard:
                    reasons.append("null-guarded wrapper")
                if fn.internal_calls:
                    reasons.append(f"forwards to {', '.join(fn.internal_calls)}")
                if fn.external_calls:
                    reasons.append(f"wraps external {', '.join(fn.external_calls)}")
                if has_hard_callee or has_loop_callee:
                    reasons.append("thin delegator (discharges once callee spec exists)")
                fn.reasons = reasons or ["thin wrapper"]
                continue

            # Otherwise CLASS_4_HARD
            fn.tier = "CLASS_4_HARD"
            if has_hard_callee:
                hard_cs = [c for c, t in callee_tiers.items() if t == "CLASS_4_HARD"]
                reasons.append(f"orchestrates hard callee(s): {', '.join(hard_cs)}")
            if unsafe_ext_calls:
                reasons.append(f"calls external: {', '.join(unsafe_ext_calls)}")
            if f.has_complex_ptr_arith:
                reasons.append("complex/double-pointer arithmetic")
            if f.loc > 35:
                reasons.append(f"large non-trivial body ({f.loc} LOC)")
            fn.reasons = reasons or ["complex non-loop logic"]


def resolve_project_paths(project: str | None, directory: Path | None) -> tuple[str, Path, Path | None, Path | None, Path | None]:
    if directory is not None:
        code_dir = directory.resolve()
        label = project or code_dir.name
        return label, code_dir, None, None, None
    assert project is not None
    proj_root = ROOT / "lean" / "projects" / project
    code_dir = proj_root / "Code"
    if not code_dir.is_dir():
        raise SystemExit(f"Error: project code directory not found: {code_dir}")
    proof_dir = proj_root / "Proof"
    proof_root = proj_root / "Proof.lean"
    return project, code_dir, proj_root, proof_dir if proof_dir.is_dir() else None, proof_root if proof_root.is_file() else None


def analyze_project(
    project: str | None,
    directory: Path | None,
    explicit_files: list[Path] | None = None,
) -> tuple[str, list[FnRecord], list[list[str]], float]:
    t0 = time.perf_counter()
    if explicit_files:
        c_files = sorted(f.resolve() for f in explicit_files)
        if not c_files:
            raise SystemExit("Error: empty file list provided")
        # Infer common project root when files reside under `lean/projects/<Name>/Code`
        proj_root: Path | None = None
        proof_dir: Path | None = None
        proof_root: Path | None = None
        label = project or c_files[0].stem
        for parent in c_files[0].parents:
            if parent.name == "Code" and (parent.parent / "Code").is_dir():
                proj_root = parent.parent
                label = project or proj_root.name
                pdir = proj_root / "Proof"
                proot = proj_root / "Proof.lean"
                proof_dir = pdir if pdir.is_dir() else None
                proof_root = proot if proot.is_file() else None
                break
        code_dir = (proj_root / "Code") if proj_root is not None else c_files[0].parent
    else:
        label, code_dir, proj_root, proof_dir, proof_root = resolve_project_paths(project, directory)
        c_files = sorted(code_dir.rglob("*.c.lean"))
        if not c_files:
            raise SystemExit(f"Error: no *.c.lean files found under {code_dir}")

    static_aliases, ptr_typedefs, globals_const, macros, file_cache = scan_project_metadata(code_dir)

    records: list[FnRecord] = []
    for cf in c_files:
        records.extend(parse_c_lean_file(cf, proj_root, static_aliases, ptr_typedefs, cached=file_cache.get(cf)))

    all_fn_names = {fn.name for fn in records}
    for fn in records:
        extract_features_and_calls(fn, all_fn_names, ptr_typedefs, globals_const, macros)

    detect_existing_proofs(records, proof_dir, proof_root)
    sccs = compute_tarjan_sccs(records)
    classify_all(records, sccs)

    elapsed = time.perf_counter() - t0
    return label, records, sccs, elapsed


def build_report_dict(label: str, records: list[FnRecord], sccs: list[list[str]], elapsed_sec: float) -> dict:
    by_name = {fn.name: fn for fn in records}
    tier_counts = {t: 0 for t in TIER_ORDER}
    proved_by_tier = {t: 0 for t in TIER_ORDER}
    for fn in records:
        tier_counts[fn.tier] += 1
        if fn.proof_status == "proved":
            proved_by_tier[fn.tier] += 1

    bottom_up_order = [name for comp in sccs for name in comp]
    small_count = tier_counts["CLASS_0_TRIVIAL"] + tier_counts["CLASS_1_ACCESSOR"] + tier_counts["CLASS_2_WRAPPER"]

    return {
        "project": label,
        "elapsed_sec": round(elapsed_sec, 4),
        "total_functions": len(records),
        "proved_functions": sum(proved_by_tier.values()),
        "unproved_functions": len(records) - sum(proved_by_tier.values()),
        "small_functions_0_to_2": small_count,
        "tier_counts": tier_counts,
        "proved_by_tier": proved_by_tier,
        "scc_count": len(sccs),
        "recursive_sccs": [comp for comp in sccs if len(comp) > 1 or any(n in by_name[n].internal_calls for n in comp)],
        "bottom_up_order": bottom_up_order,
        "hard_functions": [
            {
                "name": fn.name,
                "file": fn.file,
                "line": fn.start_line,
                "loc": fn.features.loc,
                "static": fn.is_static,
                "proof_status": fn.proof_status,
                "reasons": fn.reasons,
                "internal_calls": fn.internal_calls,
                "external_calls": fn.external_calls,
            }
            for fn in sorted(
                (r for r in records if r.tier == "CLASS_4_HARD"),
                key=lambda r: (r.scc_id, -r.features.loc, r.name),
            )
        ],
        "functions": [
            {
                **{k: v for k, v in asdict(fn).items() if k != "body"},
                "has_contract": bool(fn.requires or fn.modifies or fn.ensures),
            }
            for fn in sorted(records, key=lambda r: (r.scc_id, r.name))
        ],
    }


def render_markdown(report: dict) -> str:
    total = report["total_functions"]
    lines: list[str] = [
        f"# Function Triage Report — `{report['project']}`",
        "",
        f"- **Total functions:** {total} "
        f"(proved: {report['proved_functions']}, unproved: {report['unproved_functions']})",
        f"- **Fast-path small functions (Class 0–2):** {report['small_functions_0_to_2']}/{total} "
        f"({(100.0 * report['small_functions_0_to_2'] / total) if total else 0.0:.1f}%)",
        f"- **Call-graph SCCs:** {report['scc_count']} "
        f"(recursive SCCs: {len(report['recursive_sccs'])})",
        f"- **Analysis time:** {report['elapsed_sec'] * 1000:.1f} ms",
        "",
        "## Tier Breakdown",
        "",
        "| Tier | Total | % | Proved | Unproved |",
        "|------|------:|--:|-------:|---------:|",
    ]
    for tier in TIER_ORDER:
        cnt = report["tier_counts"][tier]
        prv = report["proved_by_tier"][tier]
        unp = cnt - prv
        pct = (100.0 * cnt / total) if total else 0.0
        lines.append(f"| `{tier}` | {cnt} | {pct:.1f}% | {prv} | {unp} |")

    lines.extend(["", "## `CLASS_4_HARD` Focus List (Bottom-Up SCC Order)", ""])
    hard = report["hard_functions"]
    if not hard:
        lines.append("_No `CLASS_4_HARD` functions — the entire library is amenable to small-function / simple-loop proofs!_")
    else:
        lines.append("| Function | File | LOC | Status | Reasons |")
        lines.append("|----------|------|----:|--------|---------|")
        for hf in hard:
            short_file = Path(hf["file"]).name
            reasons = "; ".join(hf["reasons"])
            lines.append(
                f"| `{hf['name']}` | `{short_file}:{hf['line']}` | {hf['loc']} | {hf['proof_status']} | {reasons} |"
            )

    lines.extend(["", "## Bottom-Up Proof Schedule (Non-Hard Tiers)", ""])
    by_tier: dict[str, list[dict]] = defaultdict(list)
    for fn in report["functions"]:
        if fn["tier"] != "CLASS_4_HARD":
            by_tier[fn["tier"]].append(fn)

    for tier in TIER_ORDER[:-1]:
        items = by_tier.get(tier, [])
        if not items:
            continue
        lines.append(f"### `{tier}` ({len(items)})")
        lines.append("")
        for fn in items:
            tag = "static" if fn["is_static"] else "public"
            reasons = "; ".join(fn["reasons"])
            lines.append(
                f"- `{fn['name']}` ({tag}, {fn['proof_status']}, depth={fn['call_depth']}, "
                f"{Path(fn['file']).name}:{fn['start_line']}): {reasons}"
            )
        lines.append("")

    return "\n".join(lines).rstrip() + "\n"


def sanitize_ident(name: str) -> str:
    s = re.sub(r"[^A-Za-z0-9_]", "_", name)
    if not s or s[0].isdigit():
        s = "u_" + s
    return s


def render_scaffold_unit(
    project: str,
    lean_module: str,
    namespace: str,
    tu_name: str,
    unit_stem: str,
    fns: list[FnRecord],
) -> str:
    """Render a ready-to-compile `Auto_<Unit>.lean` file for one translation unit."""
    c0 = [f for f in fns if f.tier == "CLASS_0_TRIVIAL"]
    c1 = [f for f in fns if f.tier == "CLASS_1_ACCESSOR"]
    c2 = [f for f in fns if f.tier == "CLASS_2_WRAPPER"]

    ns_open = f" {namespace}" if namespace else ""
    out: list[str] = [
        f"import {lean_module}",
        "import SepLogic",
        "",
        f"/-!",
        f"# Auto-Generated Small-Function Proofs for `{unit_stem}.c`",
        f"",
        f"Generated by `scripts/triage_functions.py scaffold`.",
        f"- `CLASS_0_TRIVIAL` auto-proved: {len(c0)}",
        f"- `CLASS_1_ACCESSOR` templates: {len(c1)}",
        f"- `CLASS_2_WRAPPER` templates: {len(c2)}",
        f"-/",
        "",
        f"namespace {project}.Proof.Auto.{sanitize_ident(unit_stem)}",
        "",
        f"open C99 Machine C99.Sem C99.Logic{ns_open}",
        "",
    ]

    if c0:
        out.append("/-! ## CLASS_0_TRIVIAL — Automatic Zero-Boilerplate Proofs -/")
        out.append("")
        for fn in c0:
            sym = f"{tu_name}_fn_{fn.name}"
            spec_name = f"{sanitize_ident(fn.name)}AutoSpec"
            body_thm = f"{sanitize_ident(fn.name)}_auto_body"
            fnvalid_thm = f"{sanitize_ident(fn.name)}_auto_fnValid"
            tactic = "c_switch_leaf" if fn.features.has_switch else "c_auto_small"
            needs_hb = fn.features.loc >= 6 or fn.features.switch_arms >= 10 or ">>" in fn.body or "<<" in fn.body
            hb_line = "set_option maxHeartbeats 1000000 in\n" if needs_hb else ""
            out.extend([
                f"/-- Auto-generated safety specification for `{fn.name}` (`CLASS_0_TRIVIAL`). -/",
                f"def {spec_name} : FnSpec where",
                f"  paramTys := {sym}.params.map (·.ty)",
                f"  retTy := {sym}.retTy",
                f"  pre := fun _ _ => emp",
                f"  post := fun _ _ _ => emp",
                "",
                f"{hb_line}theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                f"    {{G : PMem}} {{n : Nat}} :",
                f'    BodyValid prog cfg ext G n "{fn.name}" {sym} {spec_name} := by',
                f"  {tactic}",
                "",
                f"theorem {fnvalid_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                f"    {{G : PMem}} {{n : Nat}}",
                f'    (hfn : prog.fns "{fn.name}" = some {sym}) :',
                f'    FnValid prog cfg ext G n "{fn.name}" {spec_name} :=',
                f"  FnValid.ofBody hfn ⟨rfl, rfl, rfl⟩ (fun i => {body_thm} (n := i)) n",
                "",
            ])

    if c1:
        out.append("/-! ## CLASS_1_ACCESSOR — Proof Templates (Uncomment & Fill Heap/Global Invariants) -/")
        out.append("")
        for fn in c1:
            sym = f"{tu_name}_fn_{fn.name}"
            spec_name = f"{sanitize_ident(fn.name)}Spec"
            body_thm = f"{sanitize_ident(fn.name)}_body"
            guard_line = "  c_null_guard\n" if fn.features.has_null_guard else ""
            globs = ", ".join(fn.features.uses_globals) or "none"
            out.extend([
                f"/- TEMPLATE (`CLASS_1_ACCESSOR`: {'; '.join(fn.reasons)}; globals: {globs})",
                f"def {spec_name} : FnSpec where",
                f"  paramTys := {sym}.params.map (·.ty)",
                f"  retTy := {sym}.retTy",
                f"  pre := fun _ _ => emp -- TODO: add owned/frame struct or global precondition",
                f"  post := fun _ _ _ => emp",
                "",
                f"theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                f"    {{G : PMem}} {{n : Nat}} :",
                f'    BodyValid prog cfg ext G n "{fn.name}" {sym} {spec_name} := by',
                f"  c_enter_leaf",
                f"{guard_line}  -- TODO: apply struct/global read/write rule, then:",
                f"  c_small_steps",
                f"  all_goals c_auto_exit",
                "-/",
                "",
            ])

    if c2:
        out.append("/-! ## CLASS_2_WRAPPER — Proof Templates (Uncomment & Supply Callee Specs via `c_imports`) -/")
        out.append("")
        for fn in c2:
            sym = f"{tu_name}_fn_{fn.name}"
            spec_name = f"{sanitize_ident(fn.name)}Spec"
            body_thm = f"{sanitize_ident(fn.name)}_body"
            callees = fn.internal_calls + fn.external_calls
            guard_line = "  c_null_guard\n" if fn.features.has_null_guard else ""
            out.extend([
                f"/- TEMPLATE (`CLASS_2_WRAPPER`: {'; '.join(fn.reasons)}; callees: {', '.join(callees) or 'none'})",
                f"def {spec_name} : FnSpec where",
                f"  paramTys := {sym}.params.map (·.ty)",
                f"  retTy := {sym}.retTy",
                f"  pre := fun _ _ => emp -- TODO: match callee preconditions",
                f"  post := fun _ _ _ => emp",
                "",
                f"theorem {body_thm} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}",
                f"    {{G : PMem}} {{n : Nat}}",
                f"    -- TODO: add callee `FnValid` hypotheses for: {', '.join(callees)}",
                f"    :",
                f'    BodyValid prog cfg ext G n "{fn.name}" {sym} {spec_name} := by',
                f"  c_enter_leaf",
                f"{guard_line}  -- TODO: discharge call via `SafeN.call` / `SafeN.call_emp`, then:",
                f"  c_small_steps",
                f"  all_goals c_auto_exit",
                "-/",
                "",
            ])

    out.append(f"end {project}.Proof.Auto.{sanitize_ident(unit_stem)}")
    out.append("")
    return "\n".join(out)


def cmd_report(args: argparse.Namespace) -> int:
    label, records, sccs, elapsed = analyze_project(args.project, args.dir)
    report = build_report_dict(label, records, sccs, elapsed)
    md = render_markdown(report)

    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / "triage.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        (args.out / "triage.md").write_text(md, encoding="utf-8")
        print(
            f"[{label}] {report['total_functions']} functions triaged in {elapsed * 1000:.1f} ms "
            f"(C0={report['tier_counts']['CLASS_0_TRIVIAL']}, "
            f"C1={report['tier_counts']['CLASS_1_ACCESSOR']}, "
            f"C2={report['tier_counts']['CLASS_2_WRAPPER']}, "
            f"C3={report['tier_counts']['CLASS_3_SIMPLE_LOOP']}, "
            f"C4={report['tier_counts']['CLASS_4_HARD']}) -> {args.out}"
        )
    elif args.json:
        print(json.dumps(report, indent=2))
    else:
        print(md, end="")
    return 0


def cmd_scaffold(args: argparse.Namespace) -> int:
    import gen_specs as gs

    label, records, sccs, elapsed = analyze_project(args.project, args.dir)
    _, code_dir, _, _, _ = resolve_project_paths(args.project, args.dir)
    meta = gs.scan_project_decls(code_dir)
    args.out.mkdir(parents=True, exist_ok=True)

    engine = getattr(args, "engine", "seplogic")
    all_fns = {r.name: r for r in records}
    # Synthesize candidate specifications in bottom-up Tarjan SCC order so callers see callee specs
    known_specs: dict[str, gs.GeneratedSpec] = {}
    for comp in sccs:
        for name in comp:
            fn = all_fns[name]
            if fn.tier in ("CLASS_0_TRIVIAL", "CLASS_1_ACCESSOR", "CLASS_2_WRAPPER", "CLASS_3_SIMPLE_LOOP"):
                known_specs[name] = gs.synthesize_fn_spec(
                    fn,
                    meta,
                    known_specs,
                    all_fns,
                    prefer_ret_canon=True,
                    engine=engine,
                )

    by_file: dict[str, list[FnRecord]] = defaultdict(list)
    for fn in sorted(records, key=lambda r: (r.file, r.scc_id, r.start_line)):
        if not args.include_proved and fn.proof_status == "proved":
            continue
        if fn.tier in ("CLASS_0_TRIVIAL", "CLASS_1_ACCESSOR", "CLASS_2_WRAPPER", "CLASS_3_SIMPLE_LOOP"):
            by_file[fn.file].append(fn)

    generated_files: list[str] = []
    proved_by_tier = Counter()
    template_by_tier = Counter()
    for fpath, fns in sorted(by_file.items()):
        unit_stem = Path(fpath).name
        if unit_stem.endswith(".c.lean"):
            unit_stem = unit_stem[:-7]
        elif unit_stem.endswith(".lean"):
            unit_stem = unit_stem[:-5]
        out_name = f"Auto_{sanitize_ident(unit_stem)}.lean"
        # Preserve bottom-up SCC order within each generated unit file
        fns_ordered = sorted(fns, key=lambda r: (r.scc_id, r.start_line))
        gen_list = [known_specs[f.name] for f in fns_ordered if f.name in known_specs]
        content = gs.render_unit_file(
            project=label,
            lean_module=fns[0].lean_module,
            namespace=fns[0].namespace,
            unit_stem=unit_stem,
            generated=gen_list,
            generator_label=f"scripts/triage_functions.py scaffold ({engine})",
            engine=engine,
        )
        (args.out / out_name).write_text(content, encoding="utf-8")
        generated_files.append(out_name)
        for g in gen_list:
            if g.is_provable:
                proved_by_tier[g.tier] += 1
            else:
                template_by_tier[g.tier] += 1

    # Write manifest
    manifest = {
        "project": label,
        "elapsed_sec": round(elapsed, 4),
        "include_proved": args.include_proved,
        "generated_files": generated_files,
        "counts": {
            "CLASS_0_TRIVIAL_proved": proved_by_tier["CLASS_0_TRIVIAL"],
            "CLASS_1_ACCESSOR_proved": proved_by_tier["CLASS_1_ACCESSOR"],
            "CLASS_1_ACCESSOR_templates": template_by_tier["CLASS_1_ACCESSOR"],
            "CLASS_2_WRAPPER_proved": proved_by_tier["CLASS_2_WRAPPER"],
            "CLASS_2_WRAPPER_templates": template_by_tier["CLASS_2_WRAPPER"],
            "CLASS_3_SIMPLE_LOOP_proved": proved_by_tier["CLASS_3_SIMPLE_LOOP"],
            "CLASS_3_SIMPLE_LOOP_templates": template_by_tier["CLASS_3_SIMPLE_LOOP"],
        },
    }
    (args.out / "scaffold_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(
        f"[{label}] scaffolded {len(generated_files)} files in {args.out} "
        f"(auto-specs: C0={proved_by_tier['CLASS_0_TRIVIAL']}, C1={proved_by_tier['CLASS_1_ACCESSOR']}, "
        f"C2={proved_by_tier['CLASS_2_WRAPPER']}, C3={proved_by_tier['CLASS_3_SIMPLE_LOOP']}; "
        f"templates: C1={template_by_tier['CLASS_1_ACCESSOR']}, C2={template_by_tier['CLASS_2_WRAPPER']}, "
        f"C3={template_by_tier['CLASS_3_SIMPLE_LOOP']}) in {elapsed * 1000:.1f} ms"
    )
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Static AST triage and auto-proof scaffolder for oss-proof")
    sub = parser.add_subparsers(dest="command", required=True)

    p_rep = sub.add_parser("report", help="Analyze functions and emit Markdown + triage.json")
    p_rep.add_argument("--project", help="Project name under lean/projects/<Name>")
    p_rep.add_argument("--dir", type=Path, help="Explicit directory of *.c.lean files to scan")
    p_rep.add_argument("--out", type=Path, help="Directory to write triage.md and triage.json")
    p_rep.add_argument("--json", action="store_true", help="Print JSON to stdout when --out is omitted")

    p_scaf = sub.add_parser("scaffold", help="Generate ready-to-compile Lean proof stubs/proofs")
    p_scaf.add_argument("--project", help="Project name under lean/projects/<Name>")
    p_scaf.add_argument("--dir", type=Path, help="Explicit directory of *.c.lean files to scan")
    p_scaf.add_argument("--out", type=Path, required=True, help="Output directory for Auto_<Unit>.lean files")
    p_scaf.add_argument(
        "--include-proved",
        action="store_true",
        help="Also generate Auto_<Unit>.lean proofs/templates for already-proved small functions",
    )
    p_scaf.add_argument(
        "--engine",
        choices=("seplogic", "pcm"),
        default="seplogic",
        help="Verification backend engine to emit (default: seplogic)",
    )

    args = parser.parse_args(argv)
    if not args.project and not args.dir:
        parser.error("supply either --project <Name> or --dir <path>")

    if args.command == "report":
        return cmd_report(args)
    if args.command == "scaffold":
        return cmd_scaffold(args)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
