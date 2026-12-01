"""Inventory the reference archive and compare its actual C inputs with Lean emission."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys


def output(*cmd):
    return subprocess.check_output(cmd, text=True).splitlines()


def public_api(header):
    text = re.sub(r"/\*.*?\*/|//[^\n]*", " ", header.read_text(), flags=re.S)
    declarations = re.findall(r"^\s*NGHTTP3_EXTERN\s+([^;]+);", text, re.M)
    names = []
    for decl in declarations:
        match = re.search(r"\b(nghttp3_\w+)\s*\(", decl)
        if not match:
            raise ValueError(f"unrecognized public declaration {decl!r}")
        names.append(match[1])
    if not names or len(set(names)) != len(names):
        raise ValueError("expected distinct public function declarations")
    return set(names)


def public_wrappers(build, public):
    entry = json.loads((build / "compile_commands.json").read_text())[0]
    command = list(entry.get("arguments") or shlex.split(entry["command"]))
    index = command.index("-o")
    del command[index:index + 2]
    command.remove("-c")
    command.remove(entry["file"])

    def preprocess(flags, lines):
        return subprocess.check_output([*command, *flags, "-E", "-x", "c", "-"],
                                       cwd=entry["directory"], text=True, input="\n".join(lines) + "\n")

    header = ['#include <nghttp3/nghttp3.h>']
    macros = re.findall(r"^#define (nghttp3_\w+)\(([^)]*)\)", preprocess(["-dM"], header), re.M)
    calls = {}
    for name, params in sorted(macros):
        args = params.replace(" ", "").split(",")
        calls[name] = args
    probes = [f"oss_proof_{name} {name}({','.join(args)})" for name, args in calls.items()]
    expanded = preprocess(["-P"], header + probes)
    wrappers = []
    for line in expanded.splitlines():
        if not line.startswith("oss_proof_nghttp3_"):
            continue
        name, call = line.removeprefix("oss_proof_").split(maxsplit=1)
        target = re.fullmatch(r"(nghttp3_\w+)\((.*)\)", call)
        if not target or target[1] != name + "_versioned" or target[1] not in public:
            raise ValueError(f"unrecognized public macro expansion: {line}")
        args = [arg.strip().strip("()") for arg in target[2].split(",")]
        if [arg for arg in args if not arg.isdecimal()] != calls[name]:
            raise ValueError(f"public macro changes the forwarded arguments: {line}")
        wrappers.append((name, target[1], ",".join(args)))
    if len(wrappers) != len(calls):
        raise ValueError("incomplete public macro expansion")
    return wrappers


def inventory(src, build, archive):
    commands = json.loads((build / "compile_commands.json").read_text())
    units = [Path(entry["file"]).relative_to(src) for entry in commands]
    members = [s for s in output("ar", "t", archive) if not s.startswith("__.SYMDEF")]
    if Counter(p.name + ".o" for p in units) != Counter(members):
        raise ValueError("static archive members and CMake compile commands disagree")
    if len(set(members)) != len(members):
        raise ValueError("ambiguous archive member names")
    public = public_api(src / "lib/includes/nghttp3/nghttp3.h")
    # Query the actual objects. Internal externally linked functions also belong to the
    # Lean program, although only public functions require a public API contract.
    symbols = {}
    for unit in sorted(units):
        obj = build / "lib/CMakeFiles/nghttp3_static.dir" / (str(unit.relative_to("lib")) + ".o")
        functions = set()
        for line in output("nm", "-g", "-P", obj):
            fields = line.split()
            if len(fields) >= 2 and fields[1] == "T":
                name = fields[0]
                functions.add(name.removeprefix("_") if sys.platform == "darwin" else name)
        symbols[unit] = functions
    owners = Counter(fn for functions in symbols.values() for fn in functions)
    missing = sorted(fn for fn in public if owners[fn] != 1)
    if missing:
        raise ValueError(f"public functions without a unique defining object: {missing}")
    return public, symbols


def check_pool_expression(build, expression):
    """Compare Clang's typed operands for the upstream call and the expression used in Lean."""
    entries = json.loads((build / "compile_commands.json").read_text())
    entry, = [row for row in entries if Path(row["file"]).name == "nghttp3_balloc.c"]
    source = Path(entry["file"])
    command = list(entry.get("arguments") or shlex.split(entry["command"]))
    compile_command = command.copy()
    out = command.index("-o")
    del command[out:out + 2]
    command.remove("-c")
    command.remove(str(source))
    command.extend(["-iquote", str(source.parent), "-Xclang", "-ast-dump=json", "-fsyntax-only", "-x", "c", "-"])

    def walk(node):
        yield node
        for child in node.get("inner", []):
            yield from walk(child)

    def operand(text):
        ast = json.loads(subprocess.check_output(command, cwd=entry["directory"], input=text))
        body, = [child for fn in ast["inner"] if fn.get("name") == "nghttp3_balloc_get"
                 for child in fn.get("inner", []) if child["kind"] == "CompoundStmt"]
        calls = [n for n in walk(body) if n["kind"] == "CallExpr"
                 and any(x.get("referencedDecl", {}).get("name") == "nghttp3_buf_wrap_init"
                         for x in walk(n["inner"][0]))]
        call, = calls
        return call["inner"][2]

    def shape(node):
        kind = node["kind"]
        children = node.get("inner", [])
        if kind == "ParenExpr":
            child, = children
            return shape(child)
        if kind not in {"CStyleCastExpr", "ImplicitCastExpr", "BinaryOperator", "UnaryOperator",
                        "UnaryExprOrTypeTraitExpr", "IntegerLiteral", "DeclRefExpr"}:
            raise ValueError(f"unsupported pool operand {kind}")
        # Keep all conversions, C types (including signedness), operators, values and bindings.
        # Cross-process AST node and typedef identifiers are allocation addresses in Clang.
        def ty(t):
            return t.get("qualType"), t.get("desugaredQualType", t.get("qualType"))
        ref = node.get("referencedDecl", {})
        return (kind, ty(node["type"]), node.get("opcode"), node.get("castKind"), node.get("value"),
                node.get("name"), ty(node.get("argType", {})), ref.get("kind"), ref.get("name"),
                ty(ref.get("type", {})), tuple(map(shape, children)))

    original = source.read_bytes()
    actual = operand(original)
    begin, end = (actual["range"][key] for key in ("begin", "end"))
    start, stop = begin["offset"], end["offset"] + end["tokLen"]
    # Keep the line numbers reported by later assert() calls in the object file.
    operand_text = b" ".join(expression.read_bytes().splitlines())
    replaced = original[:start] + operand_text + b"\n" * original[start:stop].count(b"\n") + original[stop:]
    replaced += b'\n_Static_assert(sizeof(nghttp3_memblock_hd) == 8, "pool header size");\n'
    if shape(actual) != shape(operand(replaced)):
        raise ValueError("the Lean pool expression differs from the typed upstream operand")
    # Use the scratch source's original filename so compiler file symbols also compare.
    reference = Path(entry["directory"]) / compile_command[out + 1]
    emitted = expression.with_suffix(".o").resolve()
    compile_command[out + 1] = str(emitted)
    try:
        source.write_bytes(replaced)
        subprocess.run(compile_command, cwd=entry["directory"], check=True)
    finally:
        source.write_bytes(original)
    if emitted.read_bytes() != reference.read_bytes():
        raise ValueError("substituting the emitted pool operand changes nghttp3_balloc.c.o")
    print("[nghttp3] pool expression matches the upstream Clang AST and 8-byte header layout; "
          "nghttp3_balloc.c.o byte-identical after substitution")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("src", "build", "archive", "lean", "selected", "out"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    public, symbols = inventory(args.src.resolve(), args.build, args.archive)
    check_pool_expression(args.build, args.out / "pool-expression.cfrag")
    wrappers = public_wrappers(args.build, public)
    (args.out / "wrappers.tsv").write_text(
        "macro\tpublic_function\texpanded_arguments\n" + "".join("\t".join(row) + "\n" for row in wrappers))
    print(f"[nghttp3] {len(wrappers)} public macro wrappers expanded")
    selected = [Path(s) for s in args.selected.read_text().splitlines()]
    covered = set(selected)
    emitted = {p.relative_to(args.lean) for p in args.lean.rglob("*.c")}
    if len(covered) != len(selected) or not covered or emitted != covered or covered - symbols.keys():
        raise ValueError(f"manifest, Lean emission and CMake input mismatch: manifest={selected}, emitted={emitted}")
    included = symbols.keys() if args.full else covered
    exports = set.union(*(symbols[p] for p in included))
    for name, lines in (("public.txt", public & exports), ("exports.txt", exports)):
        (args.out / name).write_text("".join(s + "\n" for s in sorted(lines)))
    (args.out / "scope.tsv").write_text(
        "source\temitted\tpublic_functions\n" + "".join(
            f"{p}\t{int(p in emitted)}\t{','.join(sorted(functions & public))}\n"
            for p, functions in symbols.items()))
    print(f"[nghttp3] {len(covered)}/{len(symbols)} static-library files emitted; "
          f"{sum(len(symbols[p] & public) for p in covered)}/{len(public)} public functions in those files")
    print(f"[nghttp3] complete file and API inventory: {args.out / 'scope.tsv'}")
    if args.full and covered != symbols.keys():
        print("[nghttp3] missing Lean files: " + ", ".join(str(p) for p in sorted(symbols.keys() - covered)),
              file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
