"""Compare maintained Lean translations with the members of upstream CMake archives."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import shlex
import subprocess


def run(*args, cwd=None):
    subprocess.run(args, cwd=cwd, check=True)


def targets(project, scope):
    if project == "brotli":
        names = ["brotlicommon", "brotlidec"]
        if scope != "decoder":
            names.append("brotlienc")
        return ".", ["-DBUILD_SHARED_LIBS=OFF"], names
    options = ["-DZSTD_BUILD_SHARED=OFF", "-DZSTD_BUILD_STATIC=ON",
               "-DZSTD_BUILD_PROGRAMS=OFF", "-DZSTD_BUILD_TESTS=OFF",
               "-DZSTD_MULTITHREAD_SUPPORT=OFF", "-DZSTD_LEGACY_SUPPORT=OFF"]
    if scope == "decoder":
        options += ["-DZSTD_BUILD_COMPRESSION=OFF", "-DZSTD_BUILD_DICTBUILDER=OFF"]
    return "build/cmake", options, ["libzstd_static"]


def archive_units(build, source, names, database):
    units = {}
    for name in names:
        archive_name = "libzstd.a" if name == "libzstd_static" else f"lib{name}.a"
        archive, = build.rglob(archive_name)
        members = subprocess.check_output(["ar", "t", archive], text=True).splitlines()
        members = [member for member in members if not member.startswith("__.SYMDEF")]
        entries = []
        for entry in database:
            command = entry.get("arguments") or shlex.split(entry["command"])
            obj = Path(entry["directory"]) / command[command.index("-o") + 1]
            if f"{name}.dir" in obj.parts:
                entries.append((entry, obj, command))
        if not entries or Counter(obj.name for _, obj, _ in entries) != Counter(members):
            raise ValueError(f"compile database disagrees with {archive}")
        if len(members) != len(set(members)):
            raise ValueError(f"ambiguous archive member names in {archive}")
        for entry, obj, command in entries:
            path = Path(entry["file"]).relative_to(source)
            if path in units:
                raise ValueError(f"multiple compile commands for {path}")
            units[path] = (archive, obj, entry["directory"], command)
    return units


def defined_functions(paths, prefix):
    symbols = set()
    for path in paths:
        for line in subprocess.check_output(["nm", "-g", path], text=True).splitlines():
            fields = line.split()
            if len(fields) == 3 and fields[1] in {"T", "W"}:
                name = fields[2].removeprefix("_")
                if name.startswith(prefix):
                    symbols.add(name)
    return symbols


def decoder_api(project, source, work, compiler, target, archives, objects):
    if project == "brotli":
        headers = ["c/include/brotli/decode.h", "c/include/brotli/shared_dictionary.h"]
        prefix, includes = "Brotli", ["-I", source / "c/include"]
    else:
        headers = ["lib/zstd.h", "lib/zstd_errors.h"]
        prefix, includes = "ZSTD_", []
    flags = [f"--target={target}"] if target else []
    declared = set()
    for header in headers:
        ast = subprocess.check_output([compiler, *flags, *includes, "-x", "c", "-fsyntax-only",
                                       "-Xclang", "-ast-dump=json", source / header])
        declared.update(node["name"] for node in json.loads(ast)["inner"]
                        if node["kind"] == "FunctionDecl" and node.get("storageClass") != "static"
                        and node.get("name", "").startswith(prefix))
    api = declared & defined_functions(archives, prefix)
    translated = api & defined_functions(objects, prefix)
    if not api:
        raise ValueError("no declared decoder functions found in the reference archives")
    (work / "decoder-api.tsv").write_text("function\tbyte_identical_object\n" + "".join(
        f"{name}\t{int(name in translated)}\n" for name in sorted(api)))
    print(f"{len(translated)}/{len(api)} default-header functions in matched decoder objects", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", choices=["brotli", "zstd"])
    parser.add_argument("scope", choices=["covered", "decoder", "full"])
    parser.add_argument("source", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("cc")
    parser.add_argument("files", nargs="+", type=Path)
    parser.add_argument("--target", help="target triple for Clang and the assembler driver")
    opt = parser.parse_args()
    src, work = opt.source.resolve(), opt.work.resolve()
    build = work / "cmake"
    subdir, flags, names = targets(opt.project, opt.scope)
    if opt.target:
        flags.append(f"-DCMAKE_C_COMPILER_TARGET={opt.target}")
        if opt.project == "zstd":
            flags.extend([f"-DCMAKE_ASM_COMPILER={opt.cc}", f"-DCMAKE_ASM_COMPILER_TARGET={opt.target}"])
    run("cmake", "-S", src / subdir, "-B", build, "-DCMAKE_BUILD_TYPE=Release",
        "-DCMAKE_EXPORT_COMPILE_COMMANDS=ON", f"-DCMAKE_C_COMPILER={opt.cc}", *flags)
    run("cmake", "--build", build, "--parallel", os.getenv("CMAKE_BUILD_PARALLEL_LEVEL", "3"),
        "--target", *names)
    db = json.loads((build / "compile_commands.json").read_text())
    units = archive_units(build, src, names, db)
    lean = work / "lean"
    emitted = {p.relative_to(lean) for p in lean.rglob("*.c")}
    if not emitted or emitted != set(opt.files) or len(opt.files) != len(emitted):
        raise ValueError("emitted C files differ from the pinned coverage list")
    if opt.scope != "decoder" and not emitted <= units.keys():
        raise ValueError(f"registered files missing from reference build: {emitted - units.keys()}")
    checked = set()
    for path in sorted(units.keys() & emitted):
        archive, obj, directory, command = units[path]
        out = work / "objects" / path.with_suffix(".o")
        out.parent.mkdir(parents=True, exist_ok=True)
        args = command.copy()
        args[args.index(str(src / path))] = str(lean / path)
        args[args.index("-o") + 1] = str(out)
        run(*args, "-Werror", cwd=directory)
        reference = subprocess.check_output(["ar", "p", archive, obj.name])
        if reference != obj.read_bytes() or reference != out.read_bytes():
            raise ValueError(f"{path} differs from archive member {archive.name}({obj.name})")
        checked.add(path)
    print(f"{opt.project}: {len(checked)}/{len(units)} archive members have byte-identical Lean output", flush=True)
    missing = sorted(units.keys() - checked)
    manifest = work / "coverage.tsv"
    manifest.write_text("archive\tsource\tbyte_identical\n" + "".join(
        f"{units[p][0].name}\t{p}\t{int(p in checked)}\n" for p in sorted(units)))
    print(manifest, flush=True)
    if opt.scope == "decoder":
        decoder_api(opt.project, src, work, opt.cc, opt.target,
                    {archive for archive, _, _, _ in units.values()},
                    [work / "objects" / path.with_suffix(".o") for path in checked])
    if not checked:
        raise SystemExit("no registered translation occurs in this build")
    if opt.scope != "covered" and missing:
        raise SystemExit("missing translations:\n" + "\n".join(str(p) for p in missing))


if __name__ == "__main__":
    main()
