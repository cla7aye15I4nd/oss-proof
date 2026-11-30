#!/usr/bin/env python3
"""
Mechanical Clang JSON AST -> Lean 4 C99.DSL translator for oss-proof.

Usage:
  scripts/c2lean.py <input.c> --namespace <Lean.Ns> --tu <tuName> [--c-name <file.c>] [--clang <path>] [-- <extra clang flags>]
"""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import List, Optional, Tuple


# Split C type string into (specifier, pointer/array suffixes on declarator)
def parse_type_parts(qtype: str) -> Tuple[str, str]:
    q = " ".join(qtype.strip().split())
    # Strip trailing array sizes if present outside parens
    return q, ""


def split_ptr_type(qtype: str) -> Tuple[str, str, str]:
    """Return (base_spec, ptr_stars, arr_suffix) from a Clang qualType like 'const unsigned char **'."""
    q = " ".join(qtype.strip().split())
    arr = ""
    while q.endswith("]"):
        idx = q.rfind("[")
        if idx < 0:
            break
        arr = q[idx:] + arr
        q = q[:idx].strip()
    # Collect trailing pointer stars and qualifiers attached to pointers (e.g. '* const', '* restrict')
    ptrs = []
    while True:
        m = re.search(r"\*\s*(?:(?:const|volatile|restrict)\s*)*$", q)
        if not m:
            break
        ptrs.append(m.group(0).strip())
        q = q[: m.start()].strip()
    ptr_str = " ".join(reversed(ptrs))
    # Replace restrict/unused qualifiers not in C99.DSL if needed
    return q, ptr_str, arr


# typedef of a function type -> the name given to the pointer to it (the DSL declares pointers to
# functions, not function types)
_FN_PTR_ALIAS = {}
# set by the translator: names the unnamed struct types that occur inside type names (casts)
_ANON_HOOK = [None]
# typedef names of unnamed structs / unions: for a second declarator of the same typedef
# (`typedef struct {...} A, *P;`) Clang prints the type as `struct A`
_ANON_TYPEDEF_NAMES = set()


def fn_type_parts(qtype: str):
    """`RET (PARAMS)` -- a function type, not a pointer to one -- as (ret, params text), else None."""
    q = qtype.strip()
    if not q.endswith(")") or q.startswith("_Atomic("):
        return None
    depth = 0
    for i in range(len(q) - 1, -1, -1):
        if q[i] == ")":
            depth += 1
        elif q[i] == "(":
            depth -= 1
            if depth == 0:
                head = q[:i].strip()
                if head and "(" not in head and ")" not in head:
                    return head, q[i + 1:-1]
                return None
    return None


def _clean_qual(qtype: str) -> str:
    """Drop qualifiers the DSL does not model and that do not change code generation of a use."""
    q = re.sub(r"\b(__restrict|restrict|_Nullable|_Nonnull)\b", " ", qtype)
    q = re.sub(r"\bbool\b", "_Bool", q)
    q = re.sub(r"\b__uint128_t\b", "unsigned __int128", re.sub(r"\b__int128_t\b", "__int128", q))
    # a pointer to a typedef of an array type is printed with redundant parentheses: `T (*)`
    q = re.sub(r"\((\*+)\)$", r"\1", q.strip())
    if _ANON_TYPEDEF_NAMES:
        q = re.sub(r"\b(?:struct|union)\s+(\w+)", lambda m: m.group(1) if m.group(1) in _ANON_TYPEDEF_NAMES else m.group(0), q)
    if _ANON_HOOK[0] is not None and ("(unnamed struct at" in q or "(unnamed union at" in q):
        q = _ANON_HOOK[0](q)
    q = re.sub(r"\bstruct __va_list_tag \*", "va_list ", q)  # a `va_list` parameter, as Clang prints it
    for n, alias in _FN_PTR_ALIAS.items():
        q = re.sub(r"\b" + re.escape(n) + r"\s*\*", alias + " ", q)
    # an enumeration without a name is written as the integer type it is compatible with; its
    # constants are declared separately (see `hoist_enums`)
    q = re.sub(r"\benum \((?:unnamed|anonymous) enum at [^)]*\)", "unsigned int", q)
    return " ".join(q.split())


def _split_top_commas(s: str) -> List[str]:
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


def split_fn_ptr(qtype: str):
    """`RET (*)(PARAMS)` (optionally an array of them) -> (ret, stars, array suffix, [param types]); else None."""
    q = _clean_qual(qtype)
    # Clang keeps redundant parentheses of the declarator: `void (*(*)(int))` is `void *(*)(int)`
    while True:
        m = re.match(r"^(.*?)\(\s*(\**)\s*(\(\*+(?:\s*const)?\)(?:\[\d*\])*\(.*\))\)$", q)
        if not m:
            break
        q = f"{m.group(1).rstrip()} {m.group(2)}{m.group(3)}"
    # `R (*)(P)`, `R (**)(P)`, an array of them as Clang prints it `R (*[5])(P)`
    m = re.match(r"^(.*?)\((\*+)(?:\s*const)?((?:\[\d*\])*)\)((?:\[\d*\])*)\((.*)\)$", q)
    if not m:
        return None
    return m.group(1).strip(), m.group(2), m.group(3) + m.group(4), _split_top_commas(m.group(5))


# The DSL declares `R (*name)(P)` and writes the type `R (*)(P)`; every other shape built from a
# function pointer or from a pointer to an array (pointer to function pointer, array of function
# pointers, function pointer among the parameters of one, `T (*)[N]`) is written with a generated
# typedef. The typedef lines wait in `_NEW_TYPEDEFS` until the translator places them.
_FP_ALIASES = {}
_NEW_TYPEDEFS = []


def _fp_alias(ret: str, params) -> str:
    text = f"{fmt_type(ret)} (*)({', '.join(_nested(x) for x in params) or 'void'})"
    if text not in _FP_ALIASES:
        name = f"__c2l_fp_{len(_FP_ALIASES) + 1}"
        _FP_ALIASES[text] = name
        _NEW_TYPEDEFS.extend([f"c_typedef {text.replace('(*)', '(*' + name + ')', 1)};", ""])
    return _FP_ALIASES[text]


def _ptr_to_array(q: str):
    """`T (*)[N]...` -> generated array typedef plus the stars, else None."""
    m = re.match(r"^(.*?)\((\*+)\)((?:\[\d+\])+)$", q)
    if not m:
        return None
    text = f"{fmt_type(m.group(1))} {m.group(3)}"
    if text not in _FP_ALIASES:
        name = f"__c2l_arr_{len(_FP_ALIASES) + 1}"
        _FP_ALIASES[text] = name
        _NEW_TYPEDEFS.extend([f"c_typedef {fmt_type(m.group(1))} {name}{m.group(3)};", ""])
    return f"{_FP_ALIASES[text]} {m.group(2)}"


def _nested(qtype: str) -> str:
    """A type in a nested position: function pointers go through a typedef."""
    fp = split_fn_ptr(qtype)
    if fp:
        ret, stars, arr, params = fp
        return (_fp_alias(ret, params) + " " + "*" * (len(stars) - 1) + (" " + arr if arr else "")).strip()
    return fmt_type(qtype)


def fmt_param_type(qtype: str) -> str:
    fp = split_fn_ptr(qtype)
    if fp:
        ret, stars, arr, params = fp
        if stars != "*" or arr:
            return _nested(qtype)
        return f"{fmt_type(ret)} (*)({', '.join(_nested(x) for x in params) or 'void'})"
    return fmt_type(qtype)


def fmt_type(qtype: str) -> str:
    qtype = _clean_qual(qtype)
    fp = split_fn_ptr(qtype)
    if fp and (fp[1] != "*" or fp[2] or any(split_fn_ptr(x) for x in fp[3])):
        return _nested(qtype)
    pa = _ptr_to_array(qtype)
    if pa:
        return pa
    base, ptrs, arr = split_ptr_type(qtype)
    out = base
    if ptrs:
        out += " " + ptrs
    if arr:
        out += " " + arr
    return out


def fmt_decl(qtype: str, name: str) -> str:
    qtype = _clean_qual(qtype)
    fp = split_fn_ptr(qtype)
    if fp:
        ret, stars, arr, params = fp
        if stars != "*" or arr:
            return f"{_fp_alias(ret, params)} {'*' * (len(stars) - 1)}{name}{arr}"
        return f"{fmt_type(ret)} (*{name})({', '.join(_nested(x) for x in params) or 'void'})"
    pa = _ptr_to_array(qtype)
    if pa:
        return f"{pa}{name}"
    base, ptrs, arr = split_ptr_type(qtype)
    # Attach pointers right before identifier
    if ptrs:
        return f"{base} {ptrs} {name}{arr}"
    return f"{base} {name}{arr}"


def fmt_decl_r(qtype: str, name: str) -> str:
    """`fmt_decl` for an object, a member or a parameter of a definition: there a top-level
    `restrict` constrains the program (C17 6.7.3.1) and is kept. Elsewhere it means nothing."""
    m = re.search(r"\*\s*((?:const\s+|volatile\s+)*)(?:__restrict|restrict)((?:\s+const|\s+volatile)*)\s*$", qtype)
    if not m:
        return fmt_decl(qtype, name)
    return fmt_decl(f"{qtype[:m.start()]}*{m.group(1)}{m.group(2)}", "restrict " + name)


def track_files(node, state):
    """Clang prints a location's file only when it differs from the previous location printed
    anywhere in the dump. Replay the dump order to know the file of every location."""
    if isinstance(node, list):
        for c in node:
            track_files(c, state)
        return
    if not isinstance(node, dict):
        return
    for k, v in node.items():
        if k in ("spellingLoc", "expansionLoc", "begin", "end", "loc", "range"):
            track_files(v, state)
        elif k == "file":
            state[0] = v
        elif k == "includedFrom":
            continue  # names the including file; not a location
        elif isinstance(v, (dict, list)):
            track_files(v, state)


def declarations_with_sources(ast):
    """Pair top-level declarations with the file at their declaration location."""
    state = [None]
    for decl in ast.get("inner", []):
        track_files(decl.get("loc", {}), state)
        source = state[0]
        track_files({k: v for k, v in decl.items() if k != "loc"}, state)
        yield decl, source


class C2Lean:
    def __init__(
        self,
        source_name: str,
        namespace: str,
        tu_name: str,
        c_name: str,
        extra_imports: Optional[List[str]] = None,
        extra_includes: Optional[List[str]] = None,
        local_includes: Optional[List[str]] = None,
        emit_decls: bool = True,
        self_contained: bool = False,
        compiler_headers=(),
    ):
        self.source_path = os.path.realpath(source_name)
        self.namespace = namespace
        self.tu_name = tu_name
        self.c_name = c_name
        self.extra_imports = extra_imports or []
        self.extra_includes = extra_includes or []
        self.local_includes = local_includes or []
        self.emit_decls = emit_decls
        self.self_contained = self_contained
        self.compiler_headers = set(compiler_headers)
        self.owned_anon = {}
        self.visibility = {}
        self.uses_hidden = False
        self.uses_extern_hidden = False
        self.uses_dll_import = False
        self.attr_args = {}
        self.offsetofs = {}
        self.atomic_ops = {}
        self.asm_texts = {}
        self.enums_done = set()
        self.anon_record = None
        self.anon_names = {}
        self.pending_top = []
        self.may_alias = set()
        self.ret_aliases = {}
        self.fn_typedefs = {}
        _FN_PTR_ALIAS.clear()
        _FP_ALIASES.clear()
        del _NEW_TYPEDEFS[:]
        _ANON_HOOK[0] = self.name_cast_structs
        self.cast_structs = {}
        self.cast_struct_tags = {}
        self._cast_defs = None
        self.pre_cmd = None
        self.attrs_emitted = set()
        self.attrs_ignored = set()
        self.by_id = {}
        self.declared_tags = set()
        self.used_size_t = False
        self.lines: List[str] = []
        self.protos_emitted = set()
        self.fns_defined = set()
        self.label_map = {}

    def scan_labels(self, node):
        if isinstance(node, dict):
            if node.get("kind") == "LabelStmt" and "name" in node:
                for key in ("id", "declId"):
                    if key in node:
                        self.label_map[node[key]] = node["name"]
            for c in node.get("inner", []):
                self.scan_labels(c)
        elif isinstance(node, list):
            for c in node:
                self.scan_labels(c)

    def scan_size_t(self, node):
        if isinstance(node, dict):
            qt = node.get("type", {}).get("qualType", "")
            if "size_t" in qt:
                self.used_size_t = True
            for k in ("inner", "array_filler"):
                for c in node.get(k, []):
                    self.scan_size_t(c)
        elif isinstance(node, list):
            for c in node:
                self.scan_size_t(c)

    def unwrap_expr(self, node: dict) -> dict:
        while node.get("kind") in ("ImplicitCastExpr", "ConstantExpr", "ExprWithCleanups",
                                   "MaterializeTemporaryExpr"):
            inner = node.get("inner", [])
            if not inner:
                break
            node = inner[0]
        return node

    def emit_expr(self, node: dict) -> str:
        node = self.unwrap_expr(node)
        k = node.get("kind", "")
        inner = node.get("inner", [])

        if k == "IntegerLiteral":
            val = node.get("value", "0")
            qt = node.get("type", {}).get("qualType", "int")
            if "unsigned long long" in qt or "long long" in qt:
                suf = "ULL" if "unsigned" in qt else "LL"
            elif "unsigned long" in qt or "size_t" in qt:
                suf = "UL"
            elif "long" in qt:
                suf = "L"
            elif "unsigned" in qt:
                suf = "U"
            else:
                suf = ""
            return f"{val}{suf}"

        if k == "CharacterLiteral":
            v = int(node.get("value", 0))
            if 32 <= v <= 126 and chr(v) not in ("'", "\\"):
                return f"'{chr(v)}'"
            return f"'\\x{v:02x}'"

        if k == "StringLiteral":
            return self.lean_string(node.get("value", '""'))

        if k == "DeclRefExpr":
            ref = node.get("referencedDecl", {})
            return ref.get("name", node.get("name", ""))

        if k == "ParenExpr":
            return f"({self.emit_expr(inner[0])})"

        if k == "CStyleCastExpr":
            qt = node.get("type", {}).get("qualType", "int")
            sub = self.emit_expr(inner[0])
            # Wrap postfix/complex subexprs only if needed; Clang already puts ParenExpr if written
            return f"({fmt_type(qt)}){sub}"

        if k == "CompoundLiteralExpr":
            qt = node.get("type", {}).get("qualType", "int")
            init = self.emit_init(inner[0], 0)
            if not init.lstrip().startswith("{"):
                init = "{ " + init + " }"
            return f"({fmt_type(qt)}){init}"

        if k == "ArraySubscriptExpr":
            base = self.emit_expr(inner[0])
            idx = self.emit_expr(inner[1])
            return f"{base}[{idx}]"

        if k == "MemberExpr":
            op = "->" if node.get("isArrow", False) else "."
            b = self.unwrap_expr(inner[0])
            bq = inner[0].get("type", {}).get("qualType", "")
            if "(unnamed struct at" in bq:
                self.register_cast_struct(bq, node.get("name", ""), node.get("type", {}).get("qualType", ""))
            while b.get("kind") == "MemberExpr" and not b.get("name") and b.get("inner"):
                # a member of a C11 anonymous struct/union: written as a member of the enclosing one
                op = "->" if b.get("isArrow", False) else "."
                b = self.unwrap_expr(b["inner"][0])
            return f"{self.emit_expr(b)}{op}{node.get('name', '')}"

        if k == "TypeTraitExpr":
            # `__builtin_types_compatible_p(T1, T2)`; a `typeof(e)` operand is written as the type of e
            if len(inner) != 2:
                raise ValueError("Unsupported expr kind: TypeTraitExpr")
            tys = []
            for t in inner:
                q = re.sub(r"\s*__attribute__\(\(.*?\)\)", "", self.trait_type(t))
                fn = fn_type_parts(q)
                if fn:
                    # a function type: named through the pointer to it
                    tys.append(f"__c_fn_type({fmt_param_type(f'{fn[0]} (*)({fn[1]})')})")
                else:
                    tys.append(fmt_param_type(q))
            return f"__builtin_types_compatible_p({tys[0]}, {tys[1]})"

        if k == "StmtExpr":
            # `({ ... })`: a block of declarations, `if` statements and expressions; its last
            # statement is the value
            if not inner or inner[0].get("kind") != "CompoundStmt":
                raise ValueError("Unsupported expr kind: StmtExpr without a block")
            return f"__c_stmt_expr({self.emit_se_stmt(inner[0])})"

        if k == "AtomicExpr":
            # a C11 atomic builtin, written as the call it is in the source. Clang stores the
            # operands as (object, order, value, failure order, second value).
            op = self.atomic_ops.get(node.get("id"))
            a = [self.emit_expr(x) for x in inner]
            order = {"__c11_atomic_init": [0, 1], "__c11_atomic_load": [0, 1], "__c11_atomic_store": [0, 2, 1],
                     "__c11_atomic_exchange": [0, 2, 1],
                     "__c11_atomic_compare_exchange_strong": [0, 2, 4, 1, 3],
                     "__c11_atomic_compare_exchange_weak": [0, 2, 4, 1, 3]}
            order.update({"__atomic_load_n": [0, 1], "__atomic_load": [0, 2, 1], "__atomic_store_n": [0, 2, 1],
                          "__atomic_store": [0, 2, 1], "__atomic_exchange_n": [0, 2, 1],
                          "__atomic_exchange": [0, 2, 3, 1],
                          "__atomic_compare_exchange_n": [0, 2, 4, 5, 1, 3],
                          "__atomic_compare_exchange": [0, 2, 4, 5, 1, 3]})
            if op and re.match(r"__c11_atomic_fetch_|__atomic_fetch_|__atomic_(add|sub|and|or|xor|nand)_fetch$", op):
                idx = [0, 2, 1]
            else:
                idx = order.get(op or "")
            if idx is None or len(a) != len(idx):
                raise ValueError("Unsupported expr kind: AtomicExpr " + str(op))
            return f"{op}({', '.join(a[i] for i in idx)})"

        if k == "ShuffleVectorExpr":
            # `__builtin_shufflevector(a, b, i0, i1, ...)`: written as the call it is
            return f"__builtin_shufflevector({', '.join(self.emit_expr(x) for x in inner)})"

        if k == "VAArgExpr":
            ap = self.unwrap_expr(inner[0])
            if ap.get("kind") != "DeclRefExpr":
                raise ValueError("Unsupported expr kind: VAArgExpr on something other than a variable")
            return f"va_arg({self.emit_expr(ap)}, {fmt_type(node.get('type', {}).get('qualType', 'int'))})"

        if k == "FloatingLiteral":
            v = node.get("value", "0")
            if not re.search(r"[.eEnN]", v):
                v += ".0"
            qt = node.get("type", {}).get("qualType", "double")
            return f'__c_flt "{v}{"f" if qt == "float" else "L" if qt == "long double" else ""}"'

        if k == "GenericSelectionExpr":
            # resolved at compile time: the program contains the selected alternative
            for c in inner:
                if c.get("selected") and c.get("inner"):
                    return self.emit_expr(c["inner"][-1])
            raise ValueError("Unsupported expr kind: GenericSelectionExpr")

        if k == "PredefinedExpr":
            if node.get("name") in ("__func__", "__FUNCTION__", "__PRETTY_FUNCTION__"):
                return node["name"]
            raise ValueError("Unsupported expr kind: PredefinedExpr " + str(node.get("name")))

        if k == "OffsetOfExpr":
            ty_member = self.offsetofs.get(node.get("id"))
            if ty_member is None:
                raise ValueError("Unsupported expr kind: OffsetOfExpr")
            return f"__builtin_offsetof({fmt_type(ty_member[0])}, {ty_member[1]})"

        if k == "CallExpr":
            fn = self.emit_expr(inner[0])
            args = ", ".join(self.emit_expr(a) for a in inner[1:])
            return f"{fn}({args})"

        if k == "UnaryOperator":
            op = node.get("opcode", "")
            if op == "__extension__":
                return self.emit_expr(inner[0])  # only silences diagnostics
            dsl_op = ".-" if op == "--" else op
            sub = self.emit_expr(inner[0])
            if node.get("isPostfix", False):
                return f"{sub}{dsl_op}"
            # Avoid '--' ambiguity when UnaryOperator '-' precedes unary '-' or similar
            if dsl_op == "-" and sub.startswith("-"):
                return f"-({sub})"
            return f"{dsl_op}{sub}"

        if k in ("BinaryOperator", "CompoundAssignOperator"):
            op = node.get("opcode", "")
            lhs = self.emit_expr(inner[0])
            rhs = self.emit_expr(inner[1])
            if op == ",":
                return f"{lhs}, {rhs}"
            return f"{lhs} {op} {rhs}"

        if k == "ConditionalOperator":
            c = self.emit_expr(inner[0])
            t = self.emit_expr(inner[1])
            e = self.emit_expr(inner[2])
            return f"{c} ? {t} : {e}"

        if k == "UnaryExprOrTypeTraitExpr":
            name = node.get("name", "sizeof")
            # parenthesised as a whole: `sizeof(T) * 8` must not be read as `sizeof((T)*8)`
            if inner:
                return f"({name}({self.emit_expr(inner[0])}))"
            arg_qt = node.get("argType", {}).get("qualType", "int")
            return f"({name}({fmt_type(arg_qt)}))"

        raise ValueError(f"Unsupported expr kind: {k} ({json.dumps(node)[:160]})")

    def trait_type(self, t: dict) -> str:
        """The type an operand of a type query names, with every `typeof(e)` resolved."""
        q = t.get("type", {}).get("qualType", "int")
        inner = t.get("inner", [])
        if "typeof" not in q:
            return q
        k = t.get("kind")
        if k == "TypeOfExprType" and inner:
            return inner[0].get("type", {}).get("qualType", "int")
        if k == "PointerType" and inner:
            base = re.sub(r"\s*__attribute__\(\(.*?\)\)", "", self.trait_type(inner[0]))
            fn = fn_type_parts(base)
            arr = re.match(r"^(.*?)((?:\[\d+\])+)$", base)
            if arr:
                return f"{arr.group(1).strip()} (*){arr.group(2)}"
            return f"{fn[0]} (*)({fn[1]})" if fn else base + " *"
        if k in ("ElaboratedType", "ParenType", "TypeOfType") and inner:
            return self.trait_type(inner[0])
        raise ValueError("Unsupported expr kind: TypeTraitExpr on such a typeof")

    @staticmethod
    def lean_string(lit: str) -> str:
        """Re-escape a C string literal with escapes that Lean also accepts (`\\xHH` for
        anything that is not plain printable ASCII)."""
        if len(lit) < 2 or not lit.endswith('"') or not lit.startswith('"'):
            return lit
        body, out, i = lit[1:-1], [], 0
        simple = {"n": 10, "t": 9, "r": 13, "a": 7, "b": 8, "f": 12, "v": 11, "\\": 92, '"': 34, "'": 39, "?": 63}
        while i < len(body):
            ch = body[i]
            if ch != "\\":
                out.extend(ch.encode("utf-8"))
                i += 1
                continue
            nx = body[i + 1]
            if nx in simple:
                out.append(simple[nx])
                i += 2
            elif nx == "x":
                j = i + 2
                while j < len(body) and body[j] in "0123456789abcdefABCDEF":
                    j += 1
                out.append(int(body[i + 2:j], 16) & 0xFF)
                i = j
            elif nx in "01234567":
                j = i + 1
                while j < len(body) and j < i + 4 and body[j] in "01234567":
                    j += 1
                out.append(int(body[i + 1:j], 8) & 0xFF)
                i = j
            else:
                out.append(ord(nx))
                i += 2
        # A Lean string is Unicode text and the C literal is its UTF-8 encoding, so bytes above
        # 0x7f are written as the characters they encode.
        try:
            text = bytes(out).decode("utf-8")
        except UnicodeDecodeError:
            # not text: written as its bytes
            return '__c_bytes "' + bytes(out).hex() + '"'
        res = []
        for ch in text:
            b = ord(ch)
            if b == 34:
                res.append('\\"')
            elif b == 92:
                res.append("\\\\")
            elif 32 <= b < 127:
                res.append(ch)
            elif b < 128:
                res.append("\\x%02x" % b)
            elif b < 0x10000:
                res.append("\\u%04x" % b)
            else:
                res.append(ch)
        return '"' + "".join(res) + '"'

    def cast_struct_defs(self):
        """The struct definitions written inside casts, `(struct { T x; } [packed] *)`, from the
        preprocessed text: neither AST dump shows them."""
        if self._cast_defs is None:
            pre = subprocess.run(self.pre_cmd, capture_output=True, text=True).stdout if self.pre_cmd else ""
            defs = set()
            for m in re.finditer(r"struct\s*\{([^{}]*)\}\s*(__attribute__\s*\(\(\s*_*packed_*\s*\)\))?\s*\*\s*\)", pre):
                fields = []
                for f in m.group(1).split(";"):
                    fm = re.match(r"^([\w ]+?)\s*(\w+)$", " ".join(f.split()))
                    if fm:
                        fields.append((fm.group(1), fm.group(2)))
                defs.add((tuple(fields), bool(m.group(2))))
            self._cast_defs = defs
        return self._cast_defs

    def register_cast_struct(self, qt: str, member: str, member_qt: str = "") -> None:
        """Called for `E->member` where E has an unnamed struct type: find its definition."""
        m = re.search(r"struct \(unnamed struct at ([^)]*)\)", qt)
        if not m or m.group(1) in self.cast_structs:
            return
        cands = [d for d in self.cast_struct_defs() if len(d[0]) == 1 and d[0][0][1] == member]
        if len(cands) > 1:
            # several such structs: the type of the member decides
            want = re.sub(r"\b(const|volatile)\b", "", member_qt).split()
            cands = [d for d in cands if d[0][0][0].split() == want]
        if len({d[0] for d in cands}) != 1 or len(cands) != 1:
            return
        (fields, packed) = cands[0]
        key = (fields, packed)
        if key not in self.cast_struct_tags:
            tag = f"__c2l_cast_{len(self.cast_struct_tags) + 1}"
            self.cast_struct_tags[key] = tag
            self.pending_top += [f"c_struct {tag} {{"] + [f"  {t} {n};" for t, n in fields] + \
                                ["}" + (" c_packed" if packed else "") + ";", ""]
        self.cast_structs[m.group(1)] = self.cast_struct_tags[key]

    def name_cast_structs(self, q: str) -> str:
        def one(m):
            tag, key = m.group(1), m.group(2)
            if key not in self.cast_structs:
                # `typedef struct {...} *P;`, `typedef struct {...} A[1];`: the unnamed struct is
                # the record declared just before; it gets a generated tag
                rec = self.anon_record
                col = (rec or {}).get("loc", {}).get("col")
                if rec is None or rec.get("tagUsed", "struct") != tag or \
                        (col is not None and not key.endswith(f":{col}")):
                    raise ValueError("Unsupported expr kind: unnamed struct in a type name")
                if rec["id"] not in self.anon_names:
                    self.anon_names[rec["id"]] = f"__c2l_anon_{len(self.anon_names) + 1}"
                    self.pending_top += [f"c_{tag} {self.anon_names[rec['id']]} {{"] + \
                        self.emit_fields(rec, 2) + ["};", ""]
                self.cast_structs[key] = self.anon_names[rec["id"]]
            return tag + " " + self.cast_structs[key]
        return re.sub(r"(struct|union) \(unnamed (?:struct|union) at ([^)]*)\)", one, q)

    def emit_se_stmt(self, node: dict) -> str:
        """A statement inside a statement expression, in the form the DSL accepts there."""
        k = node.get("kind", "")
        inner = node.get("inner", [])
        if k == "NullStmt":
            return "{ }"
        if k == "CompoundStmt":
            decls, stmts = [], []
            for st in inner:
                if st.get("kind") == "DeclStmt":
                    if stmts:
                        raise ValueError("Unsupported expr kind: StmtExpr with a declaration after a statement")
                    for v in st.get("inner", []):
                        q = v.get("type", {}).get("qualType", "")
                        if v.get("kind") != "VarDecl" or "[" in q or "(*" in q or \
                                v.get("storageClass", "register") != "register":
                            raise ValueError("Unsupported expr kind: StmtExpr with such a declaration")
                        init = [c for c in v.get("inner", []) if not c.get("kind", "").endswith("Attr")]
                        decls.append(f"{fmt_type(q)} {v['name']}" + (f" = {self.emit_expr(init[0])}" if init else "") + "; ")
                else:
                    stmts.append(self.emit_se_stmt(st) + " ")
            return "{ " + "".join(decls) + "".join(stmts) + "}"
        if k == "IfStmt":
            if node.get("hasInit") or node.get("hasVar"):
                raise ValueError("Unsupported expr kind: StmtExpr with such an if")
            text = f"if ({self.emit_expr(inner[0])}) {self.emit_se_stmt(inner[1])}"
            return text + (f" else {self.emit_se_stmt(inner[2])}" if len(inner) > 2 else "")
        if k == "GCCAsmStmt":
            return self.emit_stmt_lines(node, 0)[0]
        if k.endswith("Stmt") and k != "StmtExpr":
            raise ValueError(f"Unsupported expr kind: StmtExpr containing {k}")
        return self.emit_expr(node) + ";"

    def emit_init(self, node: dict, indent: int) -> str:
        node = self.unwrap_expr(node)
        k = node.get("kind", "")
        if k == "InitListExpr":
            if node.get("field", {}).get("name") and len(node.get("inner", [])) == 1:
                # a union: say which member is initialised
                return "{ ." + node["field"]["name"] + " = " + self.emit_init(node["inner"][0], indent + 2) + " }"
            # with a filler, the list is the filler itself followed by the elements
            items = node["array_filler"][1:] if node.get("array_filler") else node.get("inner", [])
            # Clang lists every member in order and marks the ones the source left out; those
            # are zero. Trailing ones are dropped, the others are written out.
            while items and items[-1].get("kind") == "ImplicitValueInitExpr":
                items = items[:-1]
            rendered = []
            for it in items:
                if it.get("kind") == "ImplicitValueInitExpr":
                    t = it.get("type", {})
                    dq = t.get("desugaredQualType", t.get("qualType", ""))
                    agg = dq.endswith("]") or dq.startswith(("struct ", "union ")) or " struct " in dq
                    rendered.append("{ 0 }" if agg else "0")
                    continue
                rendered.append(self.emit_init(it, indent + 2))
            if len(rendered) <= 8:
                return "{ " + ", ".join(rendered) + " }"
            pad = " " * (indent + 2)
            rows = []
            for i in range(0, len(rendered), 8):
                rows.append(pad + ", ".join(rendered[i : i + 8]))
            return "{\n" + ",\n".join(rows) + "\n" + (" " * indent) + "}"
        return self.emit_expr(node)

    def emit_stmt_lines(self, node: dict, indent: int) -> List[str]:
        pad = " " * indent
        k = node.get("kind", "")
        inner = node.get("inner", [])

        if k == "NullStmt":
            return [f"{pad};"]

        if k == "AttributedStmt":
            # `__attribute__((fallthrough));` and the like: the statement itself is what matters
            out = []
            for st in inner:
                if not st.get("kind", "").endswith("Attr"):
                    out.extend(self.emit_stmt_lines(st, indent))
            return out

        if k == "GCCAsmStmt":
            text = self.asm_texts.get(node.get("id"))
            m = re.match(r"\s*(?:__asm__|__asm|asm)\s*(?:volatile|__volatile__)?\s*\((.*)\)\s*$", text or "", re.S)
            if not m:
                raise ValueError("Unsupported stmt kind: GCCAsmStmt")
            secs = [x.strip() for x in split_top(re.sub(r"/\*.*?\*/", " ", m.group(1), flags=re.S), ":")]
            lits = re.findall(r'"(?:[^"\\]|\\.)*"', secs[0])
            template = self.lean_string('"' + "".join(l[1:-1] for l in lits) + '"')
            ops, exprs = [], [self.emit_expr(e) for e in inner]
            for sec in secs[1:3]:
                cs = [re.match(r'\s*("(?:[^"\\]|\\.)*")', o) for o in split_top(sec, ",") if o.strip()]
                if any(c is None for c in cs):
                    raise ValueError("Unsupported stmt kind: GCCAsmStmt")
                ops.append([c.group(1) for c in cs])
            ops += [[]] * (2 - len(ops))
            if len(ops[0]) + len(ops[1]) != len(exprs) or len(secs) > 4:
                raise ValueError("Unsupported stmt kind: GCCAsmStmt")
            outs = ", ".join(f"{c}({e})" for c, e in zip(ops[0], exprs))
            ins = ", ".join(f"{c}({e})" for c, e in zip(ops[1], exprs[len(ops[0]):]))
            clob = (" : " + ", ".join(x.strip() for x in split_top(secs[3], ","))) if len(secs) > 3 else ""
            return [f"{pad}__asm__({template} : {outs} : {ins}{clob});"]

        if k == "CompoundStmt":
            out = [f"{pad}{{"]
            for st in inner:
                out.extend(self.emit_stmt_lines(st, indent + 2))
            out.append(f"{pad}}}")
            return out

        if k == "DeclStmt":
            out = []
            for d in inner:
                if d.get("kind") == "RecordDecl" and not d.get("name"):
                    self.anon_record = d
                elif d.get("kind") == "VarDecl" and d.get("storageClass") == "extern":
                    pass  # declared at file level (see `hoist_enums`)
                elif d.get("kind") == "VarDecl":
                    out.extend(self.emit_var_decl(d, indent, is_global=False))
                elif d.get("kind") not in ("FunctionDecl", "TypedefDecl", "EnumDecl", "RecordDecl",
                                           "StaticAssertDecl", "EmptyDecl"):
                    raise ValueError(f"Unsupported expr kind: {d.get('kind')} in a block")
            return out

        if k == "IfStmt":
            has_else = node.get("hasElse", False)
            if node.get("hasInit", False) or node.get("hasVar", False):
                raise ValueError("IfStmt init/var not supported")
            cond = self.emit_expr(inner[0])
            then_n = inner[1]
            lines = []
            if then_n.get("kind") == "CompoundStmt":
                lines.append(f"{pad}if ({cond}) {{")
                for st in then_n.get("inner", []):
                    lines.extend(self.emit_stmt_lines(st, indent + 2))
                if has_else and len(inner) > 2:
                    else_n = inner[2]
                    if else_n.get("kind") == "CompoundStmt":
                        lines.append(f"{pad}}} else {{")
                        for st in else_n.get("inner", []):
                            lines.extend(self.emit_stmt_lines(st, indent + 2))
                        lines.append(f"{pad}}}")
                    else:
                        lines.append(f"{pad}}} else")
                        lines.extend(self.emit_stmt_lines(else_n, indent + 2))
                else:
                    lines.append(f"{pad}}}")
            else:
                lines.append(f"{pad}if ({cond})")
                lines.extend(self.emit_stmt_lines(then_n, indent + 2))
                if has_else and len(inner) > 2:
                    else_n = inner[2]
                    if else_n.get("kind") == "CompoundStmt":
                        lines.append(f"{pad}else {{")
                        for st in else_n.get("inner", []):
                            lines.extend(self.emit_stmt_lines(st, indent + 2))
                        lines.append(f"{pad}}}")
                    else:
                        lines.append(f"{pad}else")
                        lines.extend(self.emit_stmt_lines(else_n, indent + 2))
            return lines

        if k == "WhileStmt":
            cond = self.emit_expr(inner[0])
            body = inner[1]
            if body.get("kind") == "CompoundStmt":
                lines = [f"{pad}while ({cond}) {{"]
                for st in body.get("inner", []):
                    lines.extend(self.emit_stmt_lines(st, indent + 2))
                lines.append(f"{pad}}}")
                return lines
            lines = [f"{pad}while ({cond})"]
            lines.extend(self.emit_stmt_lines(body, indent + 2))
            return lines

        if k == "DoStmt":
            body = inner[0]
            cond = self.emit_expr(inner[1])
            if body.get("kind") == "CompoundStmt":
                lines = [f"{pad}do {{"]
                for st in body.get("inner", []):
                    lines.extend(self.emit_stmt_lines(st, indent + 2))
                lines.append(f"{pad}}} while ({cond});")
                return lines
            lines = [f"{pad}do"]
            lines.extend(self.emit_stmt_lines(body, indent + 2))
            lines.append(f"{pad}while ({cond});")
            return lines

        if k == "ForStmt":
            init_n, cond_n, inc_n, body = inner[0], inner[2], inner[3], inner[4]
            if init_n and init_n.get("kind") == "DeclStmt":
                # `for (T i = e; c; s) body` is `{ T i = e; for (; c; s) body }`
                rest = dict(node, inner=[{}] + inner[1:])
                return ([f"{pad}{{"] + self.emit_stmt_lines(init_n, indent + 2)
                        + self.emit_stmt_lines(rest, indent + 2) + [f"{pad}}}"])
            init_s = self.emit_expr(init_n) if init_n else ""
            cond_s = self.emit_expr(cond_n) if cond_n else ""
            inc_s = self.emit_expr(inc_n) if inc_n else ""
            if body.get("kind") == "CompoundStmt":
                lines = [f"{pad}for ({init_s}; {cond_s}; {inc_s}) {{"]
                for st in body.get("inner", []):
                    lines.extend(self.emit_stmt_lines(st, indent + 2))
                lines.append(f"{pad}}}")
                return lines
            lines = [f"{pad}for ({init_s}; {cond_s}; {inc_s})"]
            lines.extend(self.emit_stmt_lines(body, indent + 2))
            return lines

        if k == "SwitchStmt":
            scrut = self.emit_expr(inner[0])
            body = inner[1]
            if body.get("kind") == "CompoundStmt":
                lines = [f"{pad}switch ({scrut}) {{"]
                for st in body.get("inner", []):
                    lines.extend(self.emit_stmt_lines(st, indent))
                lines.append(f"{pad}}}")
                return lines
            lines = [f"{pad}switch ({scrut})"]
            lines.extend(self.emit_stmt_lines(body, indent))
            return lines

        if k == "CaseStmt":
            val = self.emit_expr(inner[0])
            lines = [f"{pad}case {val}:"]
            if len(inner) > 1:
                sub = inner[1]
                sub_indent = indent if sub.get("kind") in ("CaseStmt", "DefaultStmt") else indent + 2
                lines.extend(self.emit_stmt_lines(sub, sub_indent))
            return lines

        if k == "DefaultStmt":
            lines = [f"{pad}default:"]
            if inner:
                sub = inner[0]
                sub_indent = indent if sub.get("kind") in ("CaseStmt", "DefaultStmt") else indent + 2
                lines.extend(self.emit_stmt_lines(sub, sub_indent))
            return lines

        if k == "BreakStmt":
            return [f"{pad}break;"]
        if k == "ContinueStmt":
            return [f"{pad}continue;"]
        if k == "GotoStmt":
            tid = node.get("targetLabelDeclId", "")
            lbl = self.label_map.get(tid, node.get("label", tid))
            return [f"{pad}goto {lbl};"]
        if k == "LabelStmt":
            lbl = node.get("name", "")
            lines = [f"{pad}{lbl}:"]
            for sub in inner:
                lines.extend(self.emit_stmt_lines(sub, indent))
            return lines
        if k == "ReturnStmt":
            if inner:
                return [f"{pad}return {self.emit_expr(inner[0])};"]
            return [f"{pad}return;"]

        # Expression statement
        return [f"{pad}{self.emit_expr(node)};"]

    def emit_fields(self, record: dict, indent: int) -> List[str]:
        """The fields of a record; a field whose type is an anonymous struct/union declared just
        before it inside the record is emitted with that type written inline."""
        lines: List[str] = []
        pending = None
        last_anon = None

        def qt_key(q):
            return re.sub(r"(?:\[\d*\])+$", "", q).strip()
        for c in record.get("inner", []):
            k = c.get("kind")
            if k == "RecordDecl" and not c.get("name"):
                pending = c
            elif k == "FieldDecl":
                qt = c["type"]["qualType"]
                if ("unnamed" in qt or "anonymous" in qt) and not re.search(r"\benum\b", qt) and \
                        (pending is not None or (last_anon is not None and last_anon[0] == qt_key(qt))):
                    # written inline below: nothing but array brackets may surround the type, and
                    # no layout attribute may sit on it or on the member
                    self.layout_attrs(c)
                    if pending is not None:
                        self.layout_attrs(pending)
                    bare = re.sub(r"(\w+::)*\((?:unnamed|anonymous)[^)]*\)", "", qt).strip("[]0123456789 ")
                    if bare not in ("struct", "union"):
                        raise ValueError("Unsupported expr kind: member declared with an unnamed struct in its type: " + qt)
                if pending is not None and ("unnamed" in qt or "anonymous" in qt):
                    pad = " " * indent
                    m = re.search(r"((?:\[\d*\])+)$", qt)
                    arr = m.group(1) if m else ""
                    lines.append(f"{pad}{pending.get('tagUsed', 'struct')} {{")
                    lines.extend(self.emit_fields(pending, indent + 2))
                    lines.append(f"{pad}}} {c.get('name', '')}{arr};")
                    last_anon = (qt_key(qt), pending)
                elif last_anon is not None and last_anon[0] == qt_key(qt):
                    # `union { ... } a, b;`: the second member has the same unnamed type
                    pad = " " * indent
                    m = re.search(r"((?:\[\d*\])+)$", qt)
                    lines.append(f"{pad}{last_anon[1].get('tagUsed', 'struct')} {{")
                    lines.extend(self.emit_fields(last_anon[1], indent + 2))
                    lines.append(f"{pad}}} {c.get('name', '')}{m.group(1) if m else ''};")
                else:
                    lines.extend(self.emit_field_decl(c, indent))
                pending = None
        return lines

    def emit_field_decl(self, f: dict, indent: int) -> List[str]:
        pad = " " * indent
        name = f.get("name", "")
        qt = self.qt(f)
        self.layout_attrs(f)
        if f.get("isBitfield"):
            width = None
            for c in f.get("inner", []):
                c = self.unwrap_expr(c) if c.get("kind") != "ConstantExpr" else c
                if "value" in c:
                    width = c["value"]
                    break
            if width is None:
                raise ValueError("Unsupported expr kind: bit-field width")
            return [f"{pad}{fmt_type(qt)} {name} : {width};".replace("  :", " :")]
        if name:
            return [f"{pad}{fmt_decl_r(qt, name)};"]
        return []

    # Attributes that change the layout or the code generated for accesses. A record, member or
    # typedef that carries one the DSL cannot express is refused rather than translated wrongly.
    _LAYOUT_ATTRS = frozenset("AlignedAttr PackedAttr TransparentUnionAttr MSStructAttr "
                              "ModeAttr VecTypeHintAttr".split())

    def layout_attrs(self, d: dict, allow=()) -> dict:
        """{attribute kind: node} of the layout attributes on `d`; raises on one not in `allow`."""
        found = {c["kind"]: c for c in d.get("inner", []) if c.get("kind") in self._LAYOUT_ATTRS}
        if any(c.get("kind") == "MayAliasAttr" for c in d.get("inner", [])) and \
                not (d.get("kind") == "RecordDecl" and d.get("name")):
            # relaxes the aliasing rules only; the memory model has no effective types, so it
            # means nothing there. It is not restated in the emitted C: reported, and the object
            # comparison shows whether it mattered.
            self.attrs_ignored.add("MayAliasAttr")
        for kind in found:
            if kind not in allow:
                raise ValueError(f"Unsupported expr kind: {kind} on {d.get('kind')}")
        return found

    def emit_record_decl(self, d: dict) -> List[str]:
        tag = d.get("tagUsed", "struct")
        name = d.get("name", "")
        if not name:
            self.layout_attrs(d)
            return []
        pre = []
        if any(c.get("kind") == "MayAliasAttr" for c in d.get("inner", [])) and (tag, name) not in self.may_alias:
            # accesses through this type may alias anything. The memory model has no effective
            # types, so there it says nothing; the compiler is told on a declaration of the tag,
            # which the definition inherits
            self.may_alias.add((tag, name))
            pre = [f'c_pp "{tag} __attribute__((may_alias)) {name};"']
        if not d.get("completeDefinition", False):
            return pre + [f"c_fwd {tag} {name};"]
        aligned = ""
        la = self.layout_attrs(d, allow=("AlignedAttr", "PackedAttr"))
        al = la.get("AlignedAttr")
        if al is not None:
            vals = [c.get("value") for c in al.get("inner", []) if "value" in c]
            if not vals:
                raise ValueError("Unsupported expr kind: AlignedAttr without a constant")
            aligned = f" c_aligned({vals[0]})"
        if "PackedAttr" in la:
            aligned += " c_packed"
        cmd = "c_struct" if tag == "struct" else "c_union"
        lines = pre + [f"{cmd} {name} {{"]
        lines.extend(self.emit_fields(d, 2))
        lines.append("}" + aligned + ";")
        return lines

    def enum_items(self, d: dict) -> List[str]:
        items = []
        for c in d.get("inner", []):
            if c.get("kind") == "EnumConstantDecl":
                cname = c.get("name", "")
                cinner = [x for x in c.get("inner", []) if x.get("kind") not in ("FullComment", "Attr")]
                if cinner:
                    refs = set()
                    self.refs_of(cinner[0], refs, set(), set())
                    if refs and "value" in cinner[0]:
                        # defined by other constants: the DSL evaluates an enumerator before the
                        # enumeration is complete, so the value is written out
                        items.append(f"{cname} = {cinner[0]['value']}")
                    else:
                        items.append(f"{cname} = {self.emit_expr(cinner[0])}")
                else:
                    items.append(cname)
        return items

    def hoist_enums(self, node) -> List[str]:
        """Declarations of what is declared inside a record or a function body and that the DSL
        declares at file level only: unnamed enumerations and named structs / unions."""
        out: List[str] = []
        if isinstance(node, list):
            for c in node:
                out.extend(self.hoist_enums(c))
        elif isinstance(node, dict):
            if node.get("kind") == "RecordDecl" and node.get("name") and node.get("completeDefinition") \
                    and node.get("id") not in self.enums_done:
                # a struct or union defined inside another one (or inside a function): in C its tag
                # is visible from there on, so it is declared just before the enclosing declaration
                self.enums_done.add(node.get("id"))
                out.extend(self.hoist_enums(node.get("inner", [])))
                out.extend(self.emit_record_decl(node))
                out.append("")
                self.declared_tags.add((node.get("tagUsed", "struct"), node["name"]))
            elif node.get("kind") == "TypedefDecl" and node.get("id") not in self.enums_done:
                self.enums_done.add(node.get("id"))
                out.extend(self.emit_typedef_decl(node))
                out.append("")
            elif node.get("kind") == "FunctionDecl" or \
                    (node.get("kind") == "VarDecl" and node.get("storageClass") == "extern"):
                # declared inside a function body: the same entity as at file level
                if node.get("id") not in self.enums_done:
                    self.enums_done.add(node.get("id"))
                    out.extend(self.emit_fn_decl(node) if node["kind"] == "FunctionDecl"
                               else self.emit_var_decl(node, 0, is_global=True))
                    out.append("")
            elif node.get("kind") == "EnumDecl" and node.get("id") not in self.enums_done:
                self.enums_done.add(node.get("id"))
                items = self.enum_items(node)
                if not node.get("name") and any(re.search(r"=\s*\(?-", it) for it in items):
                    raise ValueError("Unsupported expr kind: unnamed enum with a negative constant")
                out.extend(self.emit_enum_decl(node))
                out.append("")
            else:
                out.extend(self.hoist_enums(node.get("inner", [])))
        return out

    def emit_enum_decl(self, d: dict) -> List[str]:
        name = d.get("name", "")
        items = self.enum_items(d)
        header = f"c_enum {name} {{" if name else "c_enum {"
        if len(items) <= 4:
            return [f"{header} {', '.join(items)} }};"]
        lines = [header]
        for idx, it in enumerate(items):
            sep = "," if idx + 1 < len(items) else ""
            lines.append(f"  {it}{sep}")
        lines.append("};")
        return lines

    def qt(self, node: dict) -> str:
        """The type of a declaration as written, except that a typedef of a *function type*
        (which the DSL cannot declare) is replaced by what it stands for."""
        t = node.get("type", {})
        q = t.get("qualType", "")
        # a pointer to a typedef of a function type is written with the generated name of that
        # pointer type (`_FN_PTR_ALIAS`, applied when the type is formatted)
        return q
        return q

    def find_owned_tag(self, node):
        """The id of the tag declaration a typedef's type owns (`typedef struct {...} T;`), if any."""
        # Only the typedef's own type counts: `typedef T *P;` does not own what `T` owns.
        for c in node.get("inner", []) if isinstance(node, dict) else []:
            o = c.get("ownedTagDecl") if isinstance(c, dict) else None
            if isinstance(o, dict) and "id" in o:
                return o["id"]
        return None

    _ELEM_BYTES = {"char": 1, "char unsigned": 1, "short": 2, "short unsigned": 2, "int": 4, "int unsigned": 4,
                   "unsigned": 4, "long": 8, "long unsigned": 8, "long long": 8, "long long unsigned": 8,
                   "float": 4, "double": 8, "__int128": 16, "__int128 unsigned": 16}

    def emit_typedef_decl(self, d: dict) -> List[str]:
        name = d.get("name", "")
        qt = d.get("type", {}).get("qualType", "")
        builtin = ("__builtin_va_list", "__NSConstantString", "__va_list_tag", "__int128_t", "__uint128_t",
                   "__builtin_ms_va_list")
        if not name or not qt or name in builtin or d.get("isImplicit", False):
            return []
        al = self.layout_attrs(d, allow=("AlignedAttr",)).get("AlignedAttr")
        vec = next((c for c in d.get("inner", []) if c.get("kind") == "VectorType"), None)
        if vec is not None:
            # `typedef T name __attribute__((vector_size(n)))`, possibly with an alignment
            elem = vec.get("inner", [{}])[0].get("type", {}).get("qualType", "")
            size = self._ELEM_BYTES.get(" ".join(sorted(re.sub(r"\bsigned\b", "", elem).split())))
            vals = [c.get("value") for c in (al or {}).get("inner", []) if "value" in c]
            if size is None or "numElements" not in vec or (al is not None and not vals):
                raise ValueError("Unsupported expr kind: VectorType of " + elem)
            pre = f"__c_aligned({vals[0]}) " if al is not None else ""
            return [f"c_typedef {pre}__c_vector({vec['numElements'] * size}) {fmt_type(elem)} {name};"]
        if al is not None:
            # `typedef T name __attribute__((aligned(n)))`: T with the alignment n
            vals = [c.get("value") for c in al.get("inner", []) if "value" in c]
            if not vals or "(" in qt or "[" in qt or "*" in qt:
                raise ValueError("Unsupported expr kind: AlignedAttr on this typedef")
            owned = self.by_id.get(self.find_owned_tag(d) or "")
            if owned is not None and owned.get("kind") == "RecordDecl" and not owned.get("name"):
                # `typedef struct {...} name __attribute__((aligned(n)))`: the struct gets a tag
                tag = owned.get("tagUsed", "struct")
                self.anon_names[owned["id"]] = f"__c2l_anon_{len(self.anon_names) + 1}"
                gen = self.anon_names[owned["id"]]
                lines = [f"c_{tag} {gen} {{"] + self.emit_fields(owned, 2) + ["};", ""]
                return lines + [f"c_typedef __c_aligned({vals[0]}) {tag} {gen} {name};"]
            return [f"c_typedef __c_aligned({vals[0]}) {fmt_decl(qt, name)};"]
        if "__builtin_va_list" in qt or qt in ("__gnuc_va_list", "va_list") or name == "va_list":
            # `va_list` is a base type of the DSL
            return []
        fnt = fn_type_parts(qt)
        if fnt:
            # a typedef of a function type; `name *` is then a pointer to function
            self.fn_typedefs[name] = qt
            ret, params = fnt
            ps = ", ".join(_nested(x) for x in _split_top_commas(params)) or "void"
            return [f"c_typedef_fn {fmt_type(ret)} {name}({ps});"]
        if not self.self_contained:
            if name == "size_t" or name.startswith("__"):
                return []
        owned = self.by_id.get(self.find_owned_tag(d) or "")
        if owned is not None and not owned.get("name"):
            if owned.get("kind") == "RecordDecl":
                tag = owned.get("tagUsed", "struct")
                # `transparent_union` changes how arguments convert to the union; Clang's AST
                # already shows that conversion as a compound literal, so nothing is lost
                o_la = self.layout_attrs(owned, allow=("AlignedAttr", "TransparentUnionAttr"))
                if "TransparentUnionAttr" in o_la:
                    self.attrs_ignored.add("TransparentUnionAttr")
                o_al = o_la.get("AlignedAttr")
                if o_al is not None:
                    # `typedef struct __attribute__((aligned(n))) {...} name;`: the struct gets a tag
                    vals = [c.get("value") for c in o_al.get("inner", []) if "value" in c]
                    if not vals:
                        raise ValueError("Unsupported expr kind: AlignedAttr without a constant")
                    self.anon_names[owned["id"]] = gen = f"__c2l_anon_{len(self.anon_names) + 1}"
                    return [f"c_{tag} {gen} {{"] + self.emit_fields(owned, 2) + \
                        [f"}} c_aligned({vals[0]});", "", f"c_typedef {tag} {gen} {name};"]
                lines = [f"c_typedef {tag} {{"]
                lines.extend(self.emit_fields(owned, 2))
                lines.append(f"}} {name};")
                return lines
            if owned.get("kind") == "EnumDecl":
                return [f"c_typedef enum {{ {', '.join(self.enum_items(owned))} }} {name};"]
        return [f"c_typedef {fmt_decl(qt, name)};"]

    def emit_var_decl(self, d: dict, indent: int, is_global: bool) -> List[str]:
        pad = " " * indent
        name = d["name"]
        qt = d["type"]["qualType"]
        sc = d.get("storageClass", "")
        al = self.layout_attrs(d, allow=("AlignedAttr",)).get("AlignedAttr")
        al_vals = [c.get("value") for c in (al or {}).get("inner", []) if "value" in c]
        anon_text = None
        m_anon = re.search(r"\b(struct|union) \((?:unnamed|anonymous) (?:struct|union) at [^)]*\)", qt)
        if m_anon:
            rec = self.anon_record
            if rec is None or rec.get("tagUsed", "struct") != m_anon.group(1):
                raise ValueError("Unsupported expr kind: object of an unnamed struct type")
            # several objects may share one unnamed type (`struct {..} a, b;`), and they must stay
            # compatible: the type gets a generated tag, declared before the enclosing declaration
            if rec["id"] not in self.anon_names:
                tagname = f"__c2l_anon_{len(self.anon_names) + 1}"
                self.anon_names[rec["id"]] = tagname
                cmd = "c_struct" if m_anon.group(1) == "struct" else "c_union"
                self.pending_top += [f"{cmd} {tagname} {{"] + self.emit_fields(rec, 2) + ["};", ""]
            anon_text = m_anon.group(1) + " " + self.anon_names[rec["id"]]
            qt = qt.replace(m_anon.group(0), "__c2l_anon_t")
        if al is not None and (not al_vals or "*" in qt or "(" in qt):
            raise ValueError("Unsupported expr kind: AlignedAttr on this variable")
        prefix = "c_global " if is_global else pad
        if sc == "static":
            prefix += "static "
        elif is_global and any(c.get("kind") == "DLLImportAttr" for c in d.get("inner", [])):
            self.uses_dll_import = True
            prefix += "C2L_DLL_IMPORT "
        elif is_global and sc == "extern":
            if self.is_hidden(d):
                self.uses_extern_hidden = True
                prefix += "C2L_EXTERN_HIDDEN "
            else:
                prefix += "extern "
        elif is_global and self.is_hidden(d):
            prefix += "C2L_HIDDEN "
        decl_s = fmt_decl_r(qt, name)
        if anon_text is not None:
            decl_s = decl_s.replace("__c2l_anon_t", anon_text)
        if al is not None:
            # `T x[n] __attribute__((aligned(a)))`: written on the type of the object
            m_q = re.match(r"((?:(?:const|volatile)\s+)*)(.*)$", decl_s)
            decl_s = f"{m_q.group(1)}__c_aligned({al_vals[0]}) {m_q.group(2)}"
        inner = d.get("inner", [])
        init_nodes = [c for c in inner
                      if not c.get("kind", "").endswith("Attr") and c.get("kind") != "FullComment"]
        if init_nodes:
            init_s = self.emit_init(init_nodes[0], indent)
            return [f"{prefix}{decl_s} = {init_s};"]
        return [f"{prefix}{decl_s};"]

    # Attributes that change the object code of a caller or of the function itself, and how to
    # write them back. The DSL does not model them: they are restated on a raw redeclaration.
    _SIMPLE_ATTRS = {
        "ConstAttr": "const", "PureAttr": "pure", "NoThrowAttr": "nothrow", "ColdAttr": "cold",
        "HotAttr": "hot", "ReturnsTwiceAttr": "returns_twice", "ReturnsNonNullAttr": "returns_nonnull",
        "NoReturnAttr": "noreturn", "C11NoReturnAttr": "noreturn", "AlwaysInlineAttr": "always_inline",
        "NoInlineAttr": "noinline", "LeafAttr": "leaf", "UsedAttr": "used", "WeakAttr": "weak",
        "FlattenAttr": "flatten", "MinSizeAttr": "minsize", "ArtificialAttr": "artificial",
        "GNUInlineAttr": "gnu_inline",
    }
    _SILENT_ATTRS = frozenset(
        "FormatAttr WarnUnusedResultAttr DeprecatedAttr UnusedAttr BuiltinAttr ModeAttr VisibilityAttr "
        "NoSanitizeAttr FormatArgAttr SentinelAttr NoDebugAttr AvailabilityAttr NoInstrumentFunctionAttr "
        "FullComment AccessAttr DLLImportAttr".split())

    def fn_attr_decl(self, d: dict, sc: str, inline: str) -> List[str]:
        """A raw redeclaration that restates the code-relevant attributes of a function, if any."""
        name = d["name"]
        attrs, asm = [], ""
        for c in d.get("inner", []):
            kind = c.get("kind", "")
            if not kind.endswith("Attr"):
                continue
            toks = self.attr_args.get(c.get("id"), "").split()
            if "Implicit" in toks and kind != "WeakAttr":  # `#pragma weak f` is an implicit one
                continue
            toks = [t for t in toks if t not in ("Inherited", "Implicit")]
            if kind in self._SIMPLE_ATTRS:
                attrs.append(self._SIMPLE_ATTRS[kind])
            elif kind in ("ConstructorAttr", "DestructorAttr"):
                # run before `main` / at exit, in the order of the priority
                prio = f"({toks[0]})" if toks and toks[0] != "65535" else ""
                attrs.append(kind[:-4].lower() + prio)
            elif kind == "NonNullAttr":
                attrs.append("nonnull" + (f"({', '.join(toks)})" if toks else ""))
            elif kind == "RestrictAttr":
                attrs.append("malloc")
            elif kind == "AllocSizeAttr" and toks:
                attrs.append(f"alloc_size({', '.join(toks)})")
            elif kind == "AllocAlignAttr" and toks:
                attrs.append(f"alloc_align({toks[0]})")
            elif kind == "TargetAttr" and toks:
                attrs.append(f"target({toks[0]})")
            elif kind == "SectionAttr" and toks:
                attrs.append(f"section({toks[0]})")
            elif kind == "AsmLabelAttr" and toks:
                asm = f" __asm__({toks[0]})"
            elif kind not in self._SILENT_ATTRS:
                self.attrs_ignored.add(kind)
        # written after the declarator, `noreturn` is part of the function type
        if "__attribute__((noreturn))" in d["type"]["qualType"] and "noreturn" not in attrs:
            attrs.append("noreturn")
        key = (name, tuple(attrs), asm)
        if (not attrs and not asm) or key in self.attrs_emitted:
            return []
        full_qt = d["type"]["qualType"].replace(" __attribute__((noreturn))", "")
        ret = full_qt.split("(")[0].strip()
        if re.match(r"^[^(]*\(\*", full_qt):
            self.attrs_ignored.add("attributes on a function returning a function pointer")
            return []
        self.attrs_emitted.add(key)
        params = [c["type"]["qualType"] for c in d.get("inner", []) if c.get("kind") == "ParmVarDecl"]
        if d.get("variadic", False):
            params.append("...")
        pre = (sc + " " if sc else "") + ("inline " if inline else "")
        text = f"{pre}{ret} {name}({', '.join(params) or 'void'}){asm}"
        if attrs:
            text += f" __attribute__(({', '.join(attrs)}))"
        text = re.sub(r"\bbool\b", "_Bool", text)  # Clang prints `_Bool` as `bool`
        text = re.sub(r"\bstruct __va_list_tag \*", "__builtin_va_list ", text)  # ... and a `va_list` parameter so
        text = (text + ";").replace("\\", "\\\\").replace('"', '\\"')
        return [f'c_pp "{text}"']

    def is_hidden(self, d: dict) -> bool:
        for c in d.get("inner", []):
            if c.get("kind") == "VisibilityAttr" and self.visibility.get(c.get("id")) == "Hidden":
                self.uses_hidden = True
                return True
        return False

    def emit_fn_decl(self, d: dict) -> List[str]:
        name = d["name"]
        full_qt = d["type"]["qualType"]
        m = re.match(r"^(.*?)\(\*\(", full_qt)
        if m:
            # `R (*(PARAMS))(FPARAMS)`: a function returning a pointer to a function. The DSL has
            # no declarator for that, so the returned type gets a name of its own.
            i, depth = m.end(), 1
            while i < len(full_qt) and depth:
                depth += {"(": 1, ")": -1}.get(full_qt[i], 0)
                i += 1
            params, rest = full_qt[m.end():i - 1], full_qt[i:]
            if rest.startswith(")(") and rest.endswith(")"):
                fptr = f"{m.group(1).strip()} (*)({rest[2:-1]})"
                if fptr not in self.ret_aliases:
                    self.ret_aliases[fptr] = f"__c2l_fnret_{len(self.ret_aliases) + 1}"
                    self.pending_top += [f"c_typedef {fmt_decl(fptr, self.ret_aliases[fptr])};", ""]
                full_qt = f"{self.ret_aliases[fptr]} ({params})"
                d = dict(d)
                d["type"] = dict(d["type"], qualType=full_qt)
        if "(" not in full_qt and "desugaredQualType" in d["type"]:
            # declared through a typedef of a function type (`static Curl_recv f;`)
            full_qt = d["type"]["desugaredQualType"]
            d = dict(d)
            d["type"] = dict(d["type"], qualType=full_qt)
        # Clang keeps redundant parentheses of the declarator: `void (*(int))` is `void *(int)`
        m = re.match(r"^(.*?)\(\s*(\*+)\s*(\(.*\))\)((?: __attribute__\(\(\w+\)\))*)$", full_qt)
        if m:
            full_qt = f"{m.group(1).rstrip()} {m.group(2)}{m.group(3)}{m.group(4)}"
            d = dict(d)
            d["type"] = dict(d["type"], qualType=full_qt)
        # Extract return type before '(' of function signature
        ret_qt = full_qt.split("(")[0].strip()
        sc = d.get("storageClass", "")
        is_inline = d.get("inline", False)
        # `static inline void f(void);` ... `void f(void) { }`: the definition is static too
        prev, hops = d.get("previousDecl"), 0
        while prev and hops < 64:
            pd = self.by_id.get(prev) or {}
            if pd.get("storageClass") == "static" and not sc:
                sc = "static"
            is_inline = is_inline or (pd.get("storageClass") == "static" and pd.get("inline", False))
            prev, hops = pd.get("previousDecl"), hops + 1
        inline = " inline" if is_inline else ""
        sc_prefix = f"{sc}{inline} " if sc else ""
        inner = d.get("inner", [])
        hidden = self.is_hidden(d) and not sc
        params = [c for c in inner if c.get("kind") == "ParmVarDecl"]
        body = next((c for c in inner if c.get("kind") == "CompoundStmt"), None)
        if not params:
            # `T f()` says nothing about the parameters (and a call sets up for a variable
            # argument list): written `T f(...)`, which the DSL prints back as `T f()`
            param_s = "..." if re.search(r"\(\)(?: __attribute__\(\(.*\)\))?$", full_qt) else "void"
        else:
            p_strs = []
            for i, p in enumerate(params):
                pname = p.get("name") or f"arg{i}"
                p_strs.append((fmt_decl_r if body is not None else fmt_decl)(self.qt(p), pname))
            if d.get("variadic", False):
                p_strs.append("...")
            param_s = ", ".join(p_strs)

        mid = "C2L_HIDDEN " if hidden else ""
        if body is None and any(c.get("kind") == "DLLImportAttr" for c in inner):
            self.uses_dll_import = True
            sc_prefix = "C2L_DLL_IMPORT "

        sig = f"{sc_prefix}{fmt_type(ret_qt)} {mid}{name}({param_s})"
        attr_lines = self.fn_attr_decl(d, sc, inline) if self.self_contained else []
        if body is not None and sc == "extern" and inline and self.self_contained:
            # A GNU `extern inline` definition (glibc's atoi, ...): an inlining hint for a function
            # that lives in the C library. Lean sees the library function; the C gets the same
            # definition back as raw text, so that callers are optimised as upstream.
            raw_params = [re.sub(r"\bbool\b", "_Bool", f"{p['type']['qualType']} {p.get('name') or 'arg%d' % i}")
                          for i, p in enumerate(params)]
            head = f"extern inline __attribute__((gnu_inline)) {ret_qt} {name}({', '.join(raw_params) or 'void'}) {{"
            raw = [head]
            for st in body.get("inner", []):
                raw.extend(l.replace(".-", "--") for l in self.emit_stmt_lines(st, 2))
            raw.append("}")
            pp = ['c_pp "' + l.replace("\\", "\\\\").replace('"', '\\"') + '"' for l in raw]
            if name in self.protos_emitted or name in self.fns_defined:
                return attr_lines + pp
            self.protos_emitted.add(name)
            return attr_lines + [f"c_proto extern {fmt_type(ret_qt)} {name}({param_s});"] + pp
        if body is None:
            if not self.emit_decls or name in self.protos_emitted or name in self.fns_defined:
                return attr_lines
            self.protos_emitted.add(name)
            return attr_lines + [f"c_proto {sig};"]
        self.fns_defined.add(name)
        lines = attr_lines + ["#[unproved]", f"c_fn {sig} {{"]
        for st in body.get("inner", []):
            lines.extend(self.emit_stmt_lines(st, 2))
        lines.append("}")
        return lines

    _TY_KEYWORDS = frozenset(
        "const volatile restrict unsigned signed char short int long float double void _Bool static inline "
        "extern struct union enum __restrict __int128 _Complex register auto".split())

    def refs_of(self, node, out_ids, out_names, out_tags):
        """Everything a declaration mentions: declaration ids, typedef names, and struct/union/enum tags."""
        if isinstance(node, list):
            for c in node:
                self.refs_of(c, out_ids, out_names, out_tags)
            return
        if not isinstance(node, dict):
            return
        for key in ("referencedDecl", "decl", "ownedTagDecl"):
            v = node.get(key)
            if isinstance(v, dict) and "id" in v:
                out_ids.add(v["id"])
        for key in ("type", "argType"):
            v = node.get(key)
            if isinstance(v, dict):
                for qk in ("qualType", "desugaredQualType"):
                    q = v.get(qk)
                    if not q:
                        continue
                    # `union S::(unnamed at ...)` names a member type of S, not a `union S`
                    q = re.sub(r"\b(struct|union|enum)\s+\w+::\((?:unnamed|anonymous)[^)]*\)", " ", q)
                    q = re.sub(r"\((?:unnamed|anonymous)[^)]*\)", " ", q)
                    if _ANON_TYPEDEF_NAMES:
                        q = re.sub(r"\b(?:struct|union)\s+(\w+)",
                                   lambda m: m.group(1) if m.group(1) in _ANON_TYPEDEF_NAMES else m.group(0), q)
                    for m in re.finditer(r"\b(struct|union|enum)\s+(\w+)", q):
                        out_tags.add((m.group(1), m.group(2)))
                    if qk == "qualType":
                        for m in re.finditer(r"[A-Za-z_]\w*", re.sub(r"\b(struct|union|enum)\s+\w+", " ", q)):
                            if m.group(0) not in self._TY_KEYWORDS:
                                out_names.add(m.group(0))
        for k, v in node.items():
            if isinstance(v, (dict, list)) and k not in ("loc", "range"):
                self.refs_of(v, out_ids, out_names, out_tags)

    def compute_needed(self, decls) -> set:
        """Header declarations the main file depends on, transitively."""
        typedefs, records, enums, funcs, gvars, enum_of_const = {}, {}, {}, {}, {}, {}
        for d, _f, _m in decls:
            k, name = d.get("kind"), d.get("name")
            if k == "TypedefDecl" and name:
                typedefs.setdefault(name, d)  # C11 allows repeating a typedef; uses refer to the first
            elif k == "RecordDecl" and name:
                key = (d.get("tagUsed", "struct"), name)
                if d.get("completeDefinition", False) or key not in records:
                    records[key] = d
            elif k == "EnumDecl":
                if name:
                    enums[name] = d
                for c in d.get("inner", []):
                    if c.get("kind") == "EnumConstantDecl":
                        enum_of_const[c["id"]] = d
            elif k == "FunctionDecl" and name:
                funcs.setdefault(name, []).append(d)
            elif k == "VarDecl" and name:
                gvars.setdefault(name, []).append(d)
        needed = set()
        work = [d for d, _f, is_main in decls if is_main]
        for d in work:
            needed.add(d["id"])

        def want(d):
            if d is not None and d["id"] not in needed:
                needed.add(d["id"])
                work.append(d)

        while work:
            d = work.pop()
            ids, names, tags = set(), set(), set()
            self.refs_of(d, ids, names, tags)
            for i in ids:
                t = self.by_id.get(i)
                if t is not None:
                    want(t)
                    if t.get("kind") == "FunctionDecl":
                        for o in funcs.get(t.get("name"), []):
                            want(o)
                    elif t.get("kind") == "VarDecl":
                        for o in gvars.get(t.get("name"), []):
                            want(o)
                elif i in enum_of_const:
                    want(enum_of_const[i])
            for nme in names:
                want(typedefs.get(nme))
            for tag, nme in tags:
                want(records.get((tag, nme)) if tag != "enum" else enums.get(nme))
        return needed

    def translate(self, ast: dict) -> str:
        all_decls = []
        target_decls = []
        for d, cur_file in declarations_with_sources(ast):
            is_main = bool(cur_file) and os.path.realpath(cur_file) == self.source_path
            if not is_main and self.self_contained and cur_file and not cur_file.startswith("/usr/"):
                # a definition that an included file contributes to this object (a table kept in
                # its own file, a library whose implementation lives in a header)
                sc = d.get("storageClass", "")
                if d.get("kind") == "VarDecl":
                    is_main = sc not in ("static", "extern")
                elif d.get("kind") == "FunctionDecl":
                    is_main = sc != "static" and not d.get("inline", False) and \
                        any(c.get("kind") == "CompoundStmt" for c in d.get("inner", []))
            if "id" in d:
                self.by_id[d["id"]] = d
            all_decls.append((d, cur_file, is_main))
            if is_main:
                target_decls.append(d)
        _ANON_TYPEDEF_NAMES.clear()
        tag_names = {d.get("name") for d, _f, _m in all_decls if d.get("kind") == "RecordDecl"}
        for d, _f, _m in all_decls:
            if d.get("kind") == "TypedefDecl" and d.get("name") not in tag_names:
                o = self.by_id.get(self.find_owned_tag(d) or "")
                if o is not None and o.get("kind") == "RecordDecl" and not o.get("name"):
                    _ANON_TYPEDEF_NAMES.add(d["name"])
        if self.self_contained:
            needed = self.compute_needed(all_decls)
            target_decls = [d for d, path, main in all_decls if d.get("id") in needed and
                            (main or not self.compiler_headers or not path or
                             Path(path).resolve() not in self.compiler_headers)]
            for d in target_decls:
                if d.get("kind") == "TypedefDecl":
                    o = self.by_id.get(self.find_owned_tag(d) or "")
                    if o is not None and not o.get("name"):
                        self.owned_anon[o["id"]] = d

        for d in target_decls:
            self.scan_size_t(d)
            self.scan_labels(d)

        out: List[str] = ["import C99.DSL"]
        for imp in self.extra_imports:
            out.append(f"import {imp}")
        if self.self_contained:
            # long initialiser lists recurse once per element in the DSL elaborator
            out.extend(["", "set_option maxRecDepth 2000000", "set_option maxHeartbeats 0"])
        out.extend([
            "",
            f"namespace {self.namespace}",
            "",
            "open C99",
            "",
        ])
        if self.used_size_t and not self.extra_imports and not self.self_contained:
            out.append("c_typedef unsigned long size_t;")
            out.append("")
        out.append(f'c_tu_begin {self.tu_name} "{self.c_name}"')
        out.append("")
        if self.used_size_t and not self.extra_includes and not self.self_contained:
            out.append('c_include "stddef.h"')
        for inc in self.extra_includes:
            out.append(f'c_include "{inc}"')
        for linc in self.local_includes:
            out.append(f'c_include_local "{linc}"')
        if (self.used_size_t and not self.extra_includes) or self.extra_includes or self.local_includes:
            out.append("")

        for d in target_decls:
            k = d.get("kind")
            if d.get("isImplicit", False) or d.get("id") in self.owned_anon:
                continue
            if self.self_contained and k in ("TypedefDecl", "RecordDecl", "VarDecl", "FunctionDecl"):
                # a tag mentioned before any declaration of it needs a forward declaration
                ids, names, tags = set(), set(), set()
                self.refs_of(d, ids, names, tags)
                me = (d.get("tagUsed", "struct"), d.get("name")) if k == "RecordDecl" else None
                for tag, nme in sorted(tags):
                    if tag != "enum" and (tag, nme) not in self.declared_tags and (tag, nme) != me:
                        self.declared_tags.add((tag, nme))
                        out.append(f"c_fwd {tag} {nme};")
                        out.append("")
                if me and me[1]:
                    self.declared_tags.add(me)
            mark = len(out)  # generated typedefs for this declaration go here
            if k in ("RecordDecl", "FunctionDecl", "TypedefDecl"):
                out.extend(self.hoist_enums(d.get("inner", [])))
            if k == "TypedefDecl":
                owned = self.by_id.get(self.find_owned_tag(d) or "")
                if owned is not None and owned.get("kind") == "RecordDecl":
                    out.extend(self.hoist_enums(owned.get("inner", [])))
            if k == "RecordDecl" and not d.get("name"):
                self.anon_record = d
            if k == "TypedefDecl":
                t_lines = self.emit_typedef_decl(d)
                if t_lines:
                    out.extend(t_lines)
                    out.append("")
            elif k == "RecordDecl":
                r_lines = self.emit_record_decl(d)
                if r_lines:
                    out.extend(r_lines)
                    out.append("")
            elif k == "EnumDecl":
                e_lines = self.emit_enum_decl(d)
                if e_lines:
                    out.extend(e_lines)
                    out.append("")
            elif k == "VarDecl":
                v_lines = self.emit_var_decl(d, 0, is_global=True)
                out.extend(self.pending_top)
                self.pending_top = []
                out.extend(v_lines)
                out.append("")
            elif k == "FunctionDecl":
                fn_lines = self.emit_fn_decl(d)
                out.extend(self.pending_top)
                self.pending_top = []
                if fn_lines:
                    out.extend(fn_lines)
                    out.append("")
            if _NEW_TYPEDEFS or self.pending_top:
                out[mark:mark] = self.pending_top + _NEW_TYPEDEFS
                self.pending_top = []
                del _NEW_TYPEDEFS[:]

        if self.self_contained and any("va_list" in l for l in out):
            i = out.index(f'c_tu_begin {self.tu_name} "{self.c_name}"')
            out[i + 1:i + 1] = ["", 'c_include "stdarg.h"']
        if self.uses_hidden:
            i = out.index(f'c_tu_begin {self.tu_name} "{self.c_name}"')
            out[i:i] = ["c_link_alias C2L_HIDDEN := hidden", ""]
        if self.uses_dll_import:
            i = out.index(f'c_tu_begin {self.tu_name} "{self.c_name}"')
            out[i:i] = ["c_link_alias C2L_DLL_IMPORT := dllImport", ""]
        if self.uses_extern_hidden:
            i = out.index(f'c_tu_begin {self.tu_name} "{self.c_name}"')
            out[i:i] = ["c_link_alias C2L_EXTERN_HIDDEN := externHidden", ""]
        out.append(f"c_tu_end {self.tu_name}")
        out.append("")
        out.append(f"end {self.namespace}")
        out.append("")
        return "\n".join(out)


_INT_TYPES = {"char": (8, True), "signed char": (8, True), "unsigned char": (8, False), "short": (16, True),
              "unsigned short": (16, False), "int": (32, True), "unsigned int": (32, False), "long": (64, True),
              "unsigned long": (64, False), "long long": (64, True), "unsigned long long": (64, False)}


def _int_type(node):
    t = node.get("type", {})
    q = t.get("desugaredQualType") or t.get("qualType") or ""
    return _INT_TYPES.get(" ".join(w for w in q.split() if w not in ("const", "volatile")))


def const_int(node):
    """The value of an integer constant expression in which Clang made every conversion explicit,
    or None when it uses something outside plain integer arithmetic."""
    ty = _int_type(node)
    if ty is None:
        return None
    bits, signed = ty

    def wrap(v):
        v &= (1 << bits) - 1
        return v - (1 << bits) if signed and v >> (bits - 1) else v
    k, inner = node.get("kind"), node.get("inner", [])
    if k in ("IntegerLiteral", "CharacterLiteral") or (k == "ConstantExpr" and "value" in node):
        return wrap(int(node["value"]))
    if k in ("ParenExpr", "ConstantExpr") and len(inner) == 1:
        return const_int(inner[0])
    if k in ("ImplicitCastExpr", "CStyleCastExpr") and len(inner) == 1 and \
            node.get("castKind") in ("IntegralCast", "NoOp"):
        v = const_int(inner[0])
        return None if v is None else wrap(v)
    if k == "UnaryOperator" and len(inner) == 1 and node.get("opcode") in ("-", "~", "+", "!"):
        v = const_int(inner[0])
        if v is None:
            return None
        return wrap({"-": -v, "~": ~v, "+": v, "!": int(not v)}[node["opcode"]])
    if k == "BinaryOperator" and len(inner) == 2:
        x, y, op = const_int(inner[0]), const_int(inner[1]), node.get("opcode")
        if x is None or y is None:
            return None
        if op in ("/", "%"):
            if y == 0:
                return None
            q = abs(x) // abs(y) * (1 if (x < 0) == (y < 0) else -1)  # C truncates towards zero
            return wrap(q if op == "/" else x - q * y)
        if op in ("<<", ">>") and not 0 <= y < bits:
            return None
        f = {"+": lambda: x + y, "-": lambda: x - y, "*": lambda: x * y, "&": lambda: x & y,
             "|": lambda: x | y, "^": lambda: x ^ y, "<<": lambda: x << y, ">>": lambda: x >> y,
             "==": lambda: int(x == y), "!=": lambda: int(x != y), "<": lambda: int(x < y),
             ">": lambda: int(x > y), "<=": lambda: int(x <= y), ">=": lambda: int(x >= y),
             "&&": lambda: int(bool(x) and bool(y)), "||": lambda: int(bool(x) or bool(y))}.get(op)
        return None if f is None else wrap(f())
    if k == "ConditionalOperator" and len(inner) == 3:
        c, t, e = (const_int(i) for i in inner)
        return None if None in (c, t, e) else wrap(t if c else e)
    return None


def _node_count(node, cap: int) -> int:
    """Number of AST nodes under `node`, counted up to `cap`."""
    n = 1
    for c in node.get("inner", []):
        if n >= cap:
            break
        n += _node_count(c, cap - n)
    return n


def fold_initialisers(node, notes):
    """In an object too large to translate as written, replace every scalar initialiser that is a
    long integer constant expression by its value. Short ones stay as written."""
    if isinstance(node, list):
        for c in node:
            fold_initialisers(c, notes)
    elif isinstance(node, dict):
        if node.get("kind") == "InitListExpr":
            for key in ("inner", "array_filler"):
                items = node.get(key, [])
                for i, c in enumerate(items):
                    if c.get("kind") not in ("InitListExpr", "ImplicitValueInitExpr") and _node_count(c, 17) > 16:
                        v = const_int(c)
                        if v is not None:
                            t = c.get("type", {})
                            items[i] = {"id": c.get("id"), "kind": "IntegerLiteral", "valueCategory": "prvalue",
                                        "type": {"qualType": t.get("desugaredQualType") or t.get("qualType")},
                                        "value": str(v)}
                            notes[0] += 1
        for v in node.values():
            if isinstance(v, (dict, list)):
                fold_initialisers(v, notes)


# An object whose JSON is larger than this is read without its source locations and has its long
# constant initialisers folded (tables written with macros that expand each entry to hundreds of
# operations: gigabytes of AST for a few kilobytes of data).
_BIG_DECL = 32 * 1024 * 1024


def load_ast(cmd):
    """Clang's JSON AST, read one top-level declaration at a time."""
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE)
    head, decls, cur, size, in_inner = [], [], None, 0, False
    skip_indent, skip_file, folded, is_var = None, None, [0], False
    for line in proc.stdout:
        body = line.rstrip(b"\n")
        if cur is None:
            if not in_inner:
                head.append(line)
                in_inner = body == b'  "inner": ['
            elif body == b"    {":
                cur, size = [line], len(line)
            continue
        if skip_indent is not None:
            # inside a dropped location: only the file it names matters (Clang prints a file
            # name when it differs from the one of the previous location)
            st = body.lstrip()
            if st.startswith(b'"file": '):
                skip_file = st[8:].rstrip(b",")
            if len(body) - len(st) == skip_indent and st in (b"}", b"},"):
                keep = b'{"begin": {"file": ' + skip_file + b"}}" if skip_file else b"{}"
                cur.append(b" " * skip_indent + b'"range": ' + keep + st[1:] + b"\n")
                skip_indent = None
            continue
        size += len(line)
        if len(cur) == 2:
            is_var = body.strip() == b'"kind": "VarDecl",'
        if size > _BIG_DECL and is_var:
            st = body.lstrip()
            if st in (b'"range": {', b'"loc": {'):
                skip_indent, skip_file = len(body) - len(st), None
                continue
        cur.append(line)
        if body in (b"    }", b"    },"):
            d = json.loads(b"".join(cur).rstrip().rstrip(b","))
            if size > _BIG_DECL and is_var:
                fold_initialisers(d, folded)
            decls.append(d)
            cur = None
    if proc.wait() != 0:
        raise subprocess.CalledProcessError(proc.returncode, cmd)
    ast = json.loads(b"".join(head) + b"]}")
    ast["inner"] = decls
    if folded[0]:
        sys.stderr.write(f"note: {folded[0]} constant initialisers written as their values\n")
    return ast


def asm_texts(ast) -> dict:
    """{node id: source text} of every inline-assembly statement. The dumps do not print the
    template or the constraints, so they are read from the source file."""
    out, cur, cache = {}, [None], {}

    def loc(d):
        # a location names its file only when it differs from the previous one in the dump; for a
        # token that comes from a macro, the place where it is spelled is the one to read
        spelled = None
        for key in ("spellingLoc", "expansionLoc"):
            if key in d:
                r = loc(d[key])
                if key == "spellingLoc":
                    spelled = r
        if "file" in d:
            cur[0] = d["file"]
        return spelled or (cur[0], d.get("offset"), d.get("tokLen", 0))

    def walk(n):
        if isinstance(n, list):
            for c in n:
                walk(c)
            return
        if not isinstance(n, dict):
            return
        if "loc" in n:
            loc(n["loc"])
        if "range" in n:
            b, e = loc(n["range"].get("begin", {})), loc(n["range"].get("end", {}))
            if n.get("kind") == "GCCAsmStmt" and b[0] and b[0] == e[0] and b[1] is not None and e[1] is not None:
                if b[0] not in cache:
                    cache[b[0]] = open(b[0], "rb").read()
                out[n.get("id")] = cache[b[0]][b[1]:e[1] + e[2]].decode("utf-8", "replace")
        for k, v in n.items():
            if k not in ("loc", "range", "includedFrom") and isinstance(v, (dict, list)):
                walk(v)
    walk(ast)
    return out


def split_top(text: str, sep: str):
    """Split at `sep` outside string literals and brackets."""
    parts, depth, i, start = [], 0, 0, 0
    while i < len(text):
        ch = text[i]
        if ch == '"':
            i += 1
            while i < len(text) and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
        elif ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == sep and depth == 0:
            parts.append(text[start:i])
            start = i + 1
        i += 1
    parts.append(text[start:])
    return parts


def offsetof_args(args, ast) -> dict:
    """{node id: (type text, member)} for every `offsetof`. Neither AST dump prints the operands,
    so they are read from the preprocessed text and matched with the nodes by order."""
    ids = []

    def collect(node):
        if isinstance(node, dict):
            if node.get("kind") == "OffsetOfExpr":
                ids.append(node.get("id"))
            for key in ("inner", "array_filler"):
                for c in node.get(key, []):
                    collect(c)
    collect(ast)
    if not ids:
        return {}
    pre = subprocess.run([args.clang, "-E", "-P"] + args.extra + [args.c_file], capture_output=True, text=True).stdout
    found = []
    for m in re.finditer(r"__builtin_offsetof\s*\(", pre):
        i, depth, comma = m.end(), 1, None
        while i < len(pre) and depth:
            ch = pre[i]
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth -= 1
            elif ch == "," and depth == 1 and comma is None:
                comma = i
            i += 1
        if comma is None:
            return {}
        ty, member = " ".join(pre[m.end():comma].split()), "".join(pre[comma + 1:i - 1].split())
        found.append((ty, member) if re.fullmatch(r"\w+(\.\w+)*", member) else None)
    if len(found) != len(ids):
        return {}
    return {i: f for i, f in zip(ids, found) if f is not None}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("c_file")
    ap.add_argument("--namespace", required=True)
    ap.add_argument("--tu", required=True)
    ap.add_argument("--c-name", default=None)
    ap.add_argument("--clang", default="/usr/bin/clang")
    ap.add_argument("--out", default=None)
    ap.add_argument("--import-mod", action="append", default=[], help="Extra Lean module import")
    ap.add_argument("--include", action="append", default=[], help="System c_include \"...\"")
    ap.add_argument("--compiler-header", action="append", default=[],
                    help="use a Clang resource header for target intrinsics in the emitted C")
    ap.add_argument("--include-local", action="append", default=[], help="Local c_include_local \"...\"")
    ap.add_argument("--no-protos", action="store_true", help="Skip forward function prototypes")
    ap.add_argument("--self-contained", action="store_true",
                    help="Also emit the header declarations (types, prototypes, globals) the file uses")
    ap.add_argument("extra", nargs="*")
    args = ap.parse_args()

    c_name = args.c_name or os.path.basename(args.c_file)
    cmd = [args.clang, "-Xclang", "-ast-dump=json", "-fsyntax-only"] + args.extra + [args.c_file]
    ast = load_ast(cmd)
    # The JSON dump omits attribute arguments; the text dump has them, keyed by the same node id.
    vis = {}
    txt = subprocess.run([args.clang, "-Xclang", "-ast-dump", "-fsyntax-only"] + args.extra + [args.c_file],
                         capture_output=True, text=True).stdout
    # Node ids are addresses and differ between the two runs; the dump order is the same.
    vals = re.findall(r"\bVisibilityAttr 0x[0-9a-f]+ .*?(Hidden|Default|Protected)\b", txt)
    ids = []

    def collect(node):
        if isinstance(node, dict):
            if node.get("kind") == "VisibilityAttr":
                ids.append(node.get("id"))
            for c in node.get("inner", []):
                collect(c)
    collect(ast)
    if len(ids) != len(vals):
        raise ValueError(f"visibility attributes: {len(ids)} in the JSON dump, {len(vals)} in the text dump")
    vis = dict(zip(ids, vals))
    # Same for the arguments of every other attribute, matched per kind.
    txt_attrs, json_attrs = {}, {}
    for m in re.finditer(r"(\w+Attr) 0x[0-9a-f]+ <.*>(.*)$", txt, re.M):
        txt_attrs.setdefault(m.group(1), []).append(m.group(2).strip())

    def collect_attrs(node):
        if isinstance(node, dict):
            k = node.get("kind", "")
            if k.endswith("Attr"):
                json_attrs.setdefault(k, []).append(node.get("id"))
            for c in node.get("inner", []):
                collect_attrs(c)
    collect_attrs(ast)
    attr_args = {}
    for k, idl in json_attrs.items():
        tl = txt_attrs.get(k, [])
        if len(tl) == len(idl):
            attr_args.update(zip(idl, tl))
    compiler_headers = []
    if args.compiler_header:
        resource = subprocess.check_output([args.clang, *args.extra, "-print-resource-dir"], text=True).strip()
        include = (Path(resource) / "include").resolve()
        for header in args.compiler_header:
            path = (include / header).resolve()
            if not path.is_relative_to(include) or not path.is_file() or Path(header).is_absolute():
                ap.error(f"expected a header from the selected Clang resource directory: {header}")
            compiler_headers.append(path)
    tr = C2Lean(
        args.c_file,
        args.namespace,
        args.tu,
        c_name,
        extra_imports=args.import_mod,
        extra_includes=args.include + args.compiler_header,
        compiler_headers=compiler_headers,
        local_includes=args.include_local,
        emit_decls=not args.no_protos,
        self_contained=args.self_contained,
    )
    tr.visibility = vis
    tr.attr_args = attr_args
    tr.offsetofs = offsetof_args(args, ast)
    tr.pre_cmd = [args.clang, "-E", "-P"] + args.extra + [args.c_file]
    # the name of an atomic builtin is printed only by the text dump; same order in both dumps
    a_names = re.findall(r"AtomicExpr 0x[0-9a-f]+ <[^>]*> '[^']*'(?::'[^']*')? (\w+)", txt)
    a_ids = []

    def collect_atomic(node):
        if isinstance(node, dict):
            if node.get("kind") == "AtomicExpr":
                a_ids.append(node.get("id"))
            for key in ("inner", "array_filler"):
                for c in node.get(key, []):
                    collect_atomic(c)
    collect_atomic(ast)
    if len(a_ids) == len(a_names):
        tr.atomic_ops = dict(zip(a_ids, a_names))
    tr.asm_texts = asm_texts(ast)
    text = tr.translate(ast)
    if tr.attrs_ignored:
        sys.stderr.write("note: attributes not carried over: " + ", ".join(sorted(tr.attrs_ignored)) + "\n")
    if args.out:
        os.makedirs(os.path.dirname(args.out), exist_ok=True)
        with open(args.out, "w", encoding="utf-8") as f:
            f.write(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
