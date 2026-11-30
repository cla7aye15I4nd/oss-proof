#!/usr/bin/env python3
"""Compare every C and assembly unit of a pinned project with its committed Lean translation."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import runpy
import shlex
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
LIB = runpy.run_path(str(ROOT / "scripts/project-unit.py"))
SWEEP = LIB["SWEEP"]
C2LEAN = runpy.run_path(str(ROOT / "scripts/c2lean.py"))
LEAN_NAME = r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*"


def checked_files(upstream, pin):
    entries = subprocess.check_output(["git", "-C", upstream, "ls-tree", "-rz", pin]).split(b"\0")
    sources, headers = set(), set()
    for entry in filter(None, entries):
        meta, name = entry.split(b"\t", 1)
        path = Path(os.fsdecode(name))
        if meta.split()[1] == b"commit":
            raise ValueError(f"submodule {path} needs its own source inventory")
        if path.suffix in {".c", ".s", ".S", ".asm"}:
            sources.add(path.as_posix())
        elif path.suffix == ".h":
            headers.add(path.as_posix())
    return sources, headers


def configured_units(upstream):
    for group, (repo, globs, default_flags) in sorted(SWEEP["LIBS"].items()):
        if repo != upstream.name:
            continue
        for source in SWEEP["lib_files"](str(upstream), globs):
            path = os.path.relpath(source, upstream)
            yield group, path, SWEEP["FILE_FLAGS"].get((group, path), default_flags)


def emit(project, headers, work, lean=None, env=None):
    header_expr = headers or "([] : List C99.TU)"
    driver = work / "EmitSources.lean"
    driver.write_text(f"""import {project}.Code
import C99.EmitC
import Lean.Data.Json

def main : IO Unit := do
  for h in {header_expr} do
    IO.println (Lean.Json.arr #["header", "", Lean.toJson h.fileName, Lean.toJson (C99.EmitC.emitTU h), Lean.Json.arr #[]]).compress
  for u in {project}.codeUnits do
    IO.println (Lean.Json.arr #["unit", Lean.toJson u.group, Lean.toJson u.source, Lean.toJson (C99.EmitC.emitTU u.tu), Lean.toJson u.functions]).compress
""")
    if lean is None:
        lake = LIB["LAKE"]
        subprocess.run([lake, "build", "--wfail", "+" + project + ".Code"], cwd=ROOT, check=True)
        lean = [lake, "env", "lean"]
    data = subprocess.check_output([*lean, "--run", driver], cwd=ROOT, text=True, env=env)
    return [json.loads(line) for line in data.splitlines()]


def active_functions(compiler, flags, upstream, source):
    ast = json.loads(subprocess.check_output(
        [compiler, *flags, "-w", "-Xclang", "-ast-dump=json", "-fsyntax-only", source], cwd=upstream))
    definitions = set()
    for decl, origin in C2LEAN["declarations_with_sources"](ast):
        if not origin or decl.get("kind") != "FunctionDecl":
            continue
        path = (upstream / origin).resolve()
        if path.is_relative_to(upstream) and any(c.get("kind") == "CompoundStmt" for c in decl.get("inner", [])):
            definitions.add((path.relative_to(upstream).as_posix(), decl["name"]))
    return definitions


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("project", help="Lean project name under lean/projects")
    p.add_argument("--check-header", action="append", default=[], metavar="HEADER=SOURCE",
                   help="check a standalone public header against its implementing source")
    p.add_argument("--headers", help="Lean declaration of any additional emitted ABI headers")
    args = p.parse_args()
    if not re.fullmatch(r"[A-Za-z_]\w*", args.project) or (args.headers and not re.fullmatch(LEAN_NAME, args.headers)):
        p.error("invalid Lean project or header declaration")
    project = ROOT / "lean/projects" / args.project
    name = args.project.lower()
    upstream = ROOT / "upstream" / name
    entry = tomllib.loads((ROOT / "projects/sources.toml").read_text())["projects"][name]
    if not (upstream / ".git").exists():
        subprocess.run(["make", "fetch", "REPO=" + name], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        LIB["pinned_tree"](upstream, entry["commit"], [entry.get(k, "-") for k in ("patch", "strict_patch")], work)
        subprocess.run([sys.executable, "-IB", ROOT / "scripts/project-code.py", "--check", args.project], check=True)
        sources, headers = checked_files(upstream, "HEAD")
        rows = emit(args.project, args.headers, work)
        verify(project, upstream, sources, headers, rows, args.check_header, work)


def verify(project, upstream, sources, headers, rows, header_checks, work):
    units = {}
    for kind, group, path, contents, functions in rows:
        if kind == "header" and path == Path(path).name:
            dest = work / "include" / path
        elif kind == "unit" and path in sources and SWEEP["LIBS"][group][0] == project.name.lower() and (group, path) not in units:
            dest = work / "generated" / group / path
            units[group, path] = dest, functions
        else:
            raise ValueError(f"invalid or duplicate emitted entry: {kind} {group} {path}")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(contents)
    asm = {}
    for module in (project / "Code").rglob("*.lean"):
        with module.open() as f:
            line = f.readline().rstrip()
        if line.startswith("-- upstream-asm: "):
            path = line.removeprefix("-- upstream-asm: ")
            if path in asm or Path(path).suffix not in {".s", ".S", ".asm"}:
                raise ValueError(f"invalid assembly registration: {path}")
            asm[path] = module
    registered = {path for _, path in units} | asm.keys()
    if registered != sources:
        raise ValueError(f"source coverage differs: missing={sorted(sources - registered)}, extra={sorted(registered - sources)}")
    expected_units = {(group, path) for group, path, _ in configured_units(upstream)}
    if units.keys() != expected_units:
        raise ValueError(f"build configurations differ: missing={sorted(expected_units - units.keys())}, "
                         f"extra={sorted(units.keys() - expected_units)}")
    included_headers = set()
    counts = Counter()
    bodies = set()
    included_bodies = set()
    cc = os.environ.get("CLANG", "/usr/bin/clang")
    for (group, path), (generated, functions) in sorted(units.items()):
        flags = SWEEP["FILE_FLAGS"].get((group, path), SWEEP["LIBS"][group][2])
        for flag in flags:
            if flag.startswith("--sysroot=") and not Path(flag.split("=", 1)[1]).is_dir():
                raise ValueError(f"{group} needs its target development headers at {flag}")
        compiler_flags = ["--target=x86_64-unknown-linux-gnu", *SWEEP["BASE"], *flags]
        expected = active_functions(cc, compiler_flags, upstream, upstream / path)
        missing = {definition for definition in expected if definition[1] not in functions}
        if missing:
            raise ValueError(f"{group}/{path}: missing active function bodies {sorted(missing)}")
        bodies.update(definition for definition in expected if definition[0] == path)
        included_bodies.update(definition for definition in expected if definition[0] != path)
        cmd = [cc, *compiler_flags, "-w", "-c"]
        reference = work / "reference.o"
        actual = work / "generated.o"
        deps = work / "reference.d"
        subprocess.run([*cmd, "-MMD", "-MF", deps, "-MT", "unit", upstream / path, "-o", reference],
                       cwd=upstream, check=True)
        names = shlex.split(deps.read_text().replace("\\\n", " ").split(":", 1)[1])
        for item in names:
            resolved = (upstream / item).resolve()
            if resolved.is_relative_to(upstream):
                included_headers.add(resolved.relative_to(upstream).as_posix())
        subprocess.run([*cmd, "-iquote", work / "include", generated, "-o", actual], cwd=upstream, check=True)
        if reference.read_bytes() != actual.read_bytes():
            raise ValueError(f"{group}/{path}: object differs")
        counts[group] += 1
    interface_headers = set()
    for binding in header_checks:
        header, sep, source = binding.partition("=")
        if not sep or header not in headers:
            raise ValueError(f"invalid pinned header check: {binding}")
        groups = [group for group, path in units if path == source]
        if not groups:
            raise ValueError(f"no implementing translation for {binding}")
        for group in groups:
            flags = SWEEP["FILE_FLAGS"].get((group, source), SWEEP["LIBS"][group][2])
            subprocess.run([cc, *SWEEP["BASE"], *flags, "-include", upstream / header, "-fsyntax-only",
                            upstream / source], cwd=upstream, check=True)
        interface_headers.add(header)
    for path, module in sorted(asm.items()):
        ns = LIB["CODE"]["module_name"](module, project.parent)
        subprocess.run([sys.executable, "-IB", ROOT / "scripts/asm2lean.py", upstream / path,
                        "--namespace", ns, "--target", SWEEP["ASM_TARGETS"][project.name.lower()][path],
                        "--out", module, "--check"], cwd=ROOT, check=True)
    for group, count in sorted(counts.items()):
        print(f"{group}: {count} byte-identical C objects")
    print(f"{len(headers & included_headers)} pinned headers included, {len(interface_headers - included_headers)} checked separately")
    print("Other .h files: " + ", ".join(sorted(headers - included_headers - interface_headers)))
    print(f"{project.name}: {len(registered)}/{len(sources)} pinned C and assembly sources checked; {len(bodies)} C source and {len(included_bodies)} included function definitions represented")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
