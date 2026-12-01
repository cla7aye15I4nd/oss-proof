"""Check the x86-64 Linux example, test and contrib models against the pinned and patched zlib tree."""

import argparse
import csv
from collections import defaultdict
import json
from pathlib import Path
import shlex
import subprocess


def location_files(node):
    """Clang elides repeated filenames throughout the AST, including nested ranges."""
    if isinstance(node, dict):
        for key, value in node.items():
            if key == "file":
                yield value
            elif key != "includedFrom":
                yield from location_files(value)
    elif isinstance(node, list):
        for child in node:
            yield from location_files(child)


def reference_bodies(compiler, flags, path, directory):
    ast = json.loads(subprocess.check_output([
        *compiler, *flags, "-fsyntax-only", "-Xclang", "-ast-dump=json", path,
    ]))
    names = []
    current = None
    for decl in ast["inner"]:
        for filename in location_files(decl.get("loc", {})):
            current = filename
        if (current and decl.get("kind") == "FunctionDecl"
                and Path(current).resolve().is_relative_to(directory)
                and any(child["kind"] == "CompoundStmt" for child in decl.get("inner", []))):
            names.append(decl["name"])
        for key, value in decl.items():
            if key != "loc":
                for filename in location_files(value):
                    current = filename
    return names


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("reference", "emitted", "bodies", "objects"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--cc", required=True)
    parser.add_argument("--std", required=True)
    args = parser.parse_args()
    reference = args.reference.resolve()
    compiler = shlex.split(args.cc)
    flags = ["-O3", "-g0", "-DNDEBUG", "-ffunction-sections", "-fno-ident",
             "-Werror", "-std=" + args.std, "-I" + str(reference)]
    # The first two are Win32-only. crc32_vx.c targets the s390 vector facility.
    other_targets = {"contrib/minizip/iowin32.c", "contrib/testzlib/testzlib.c",
                     "contrib/crc32vx/crc32_vx.c"}
    directories = ("contrib", "examples", "test")
    def sources(root):
        return {p.relative_to(root).as_posix() for d in directories for p in (root / d).rglob("*.c")}
    expected = sources(reference) - other_targets
    emitted = sources(args.emitted)
    bodies = defaultdict(list)
    with args.bodies.open() as f:
        for unit, name in csv.reader(f, delimiter="\t"):
            if Path(unit).parts[0] in directories:
                bodies[unit].append(name)
    for label, actual in (("files", emitted), ("units with Lean bodies", set(bodies))):
        if actual != expected or not expected:
            raise SystemExit(f"{label}: missing {sorted(expected - actual)}, unexpected {sorted(actual - expected)}")

    mismatches = []
    for unit in sorted(expected):
        upstream = reference / unit
        expected_names = reference_bodies(compiler, flags, upstream, upstream.parent)
        if bodies[unit] != expected_names:
            raise SystemExit(f"{unit}: Lean function definitions differ from Clang\n"
                             f"  reference: {expected_names}\n  Lean: {bodies[unit]}")
        obj = args.objects / unit
        obj.parent.mkdir(parents=True, exist_ok=True)
        objects = []
        for source, suffix in ((upstream, ".upstream.o"), (args.emitted / unit, ".lean.o")):
            dest = obj.with_suffix(suffix)
            subprocess.run([*compiler, *flags, "-c", source, "-o", dest], check=True)
            objects.append(dest.read_bytes())
        if objects[0] != objects[1]:
            mismatches.append(unit)
            print(f"{unit}: object mismatch", flush=True)
            continue
        print(f"{unit}: {len(expected_names)} function bodies, byte-identical object", flush=True)
    if mismatches:
        raise SystemExit("Object mismatch for " + ", ".join(mismatches))
    print(f"{len(expected)} client objects, {sum(map(len, bodies.values()))} function definitions")


if __name__ == "__main__":
    main()
