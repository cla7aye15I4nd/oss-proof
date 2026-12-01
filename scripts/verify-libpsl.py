"""Compare the emitted objects and archive using the pinned source's Meson build."""
import json
import os
import re
from pathlib import Path
import shlex
import subprocess
import sys


def output(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def compare(native, emitted):
    if native.read_bytes() != emitted.read_bytes():
        raise SystemExit(f"{native.name} differs from {emitted}")
    print(f"{native.name}: {native.stat().st_size} bytes identical", flush=True)


# Unresolved functions across both archive members on x86-64 glibc.
LIBC_IMPORTS = {
    "calloc", "fclose", "feof", "fgets", "fopen64", "fread", "free", "malloc",
    "memchr", "memcpy", "qsort", "realloc", "stat64", "strchr", "strcmp", "strcpy",
    "strlen", "strncmp", "strstr", "strtol",
}


def check_symbols(build, archive):
    header = (build / "include/libpsl.h").read_text()
    public = set(re.findall(r"^PSL_API\s+[^;{]+?\b(psl_\w+)\s*\(", header, flags=re.M))
    rows = output(["readelf", "--wide", "--syms", archive], build)
    exports = set(re.findall(r"\bFUNC\s+GLOBAL\s+DEFAULT\s+\d+\s+(\S+)\s*$", rows, flags=re.M))
    symbols = re.findall(r"^\s*\d+:\s+\S+\s+\d+\s+\S+\s+(?:GLOBAL|WEAK)\s+"
                         r"\S+\s+(\S+)\s+(\S+)\s*$", rows, flags=re.M)
    defined = {name for index, name in symbols if index != "UND"}
    imported = {name for index, name in symbols if index == "UND"} - defined
    if not public or exports != public:
        raise SystemExit(f"Public header and archive differ: {sorted(public ^ exports)}")
    if imported != LIBC_IMPORTS:
        raise SystemExit(f"External contract boundary differs: {sorted(imported ^ LIBC_IMPORTS)}")
    print(f"{len(exports)} public entries, {len(imported)} external libc symbols", flush=True)


def verify(source, work, files):
    # The builtin table generator embeds the suffix list's contents and mtime.
    list_pin = output(["git", "rev-parse", "HEAD:list"], source)
    subprocess.run(["git", "submodule", "update", "--init", "--force", "--depth", "1", "list"],
                   cwd=source, check=True)
    listing = source / "list"
    if output(["git", "rev-parse", "HEAD"], listing) != list_pin:
        raise SystemExit("The suffix list does not match the source pin")
    stamp = int(output(["git", "show", "-s", "--format=%ct", list_pin], listing))
    os.utime(listing / "public_suffix_list.dat", (stamp, stamp))

    build = work / "native"
    subprocess.run(["meson", "setup", build, source, "--buildtype=release",
                    "--default-library=static", "-Druntime=no", "-Dtests=false"], check=True)
    archive = "src/libpsl.a"
    subprocess.run(["ninja", "-C", build, archive], check=True)
    check_symbols(build, archive)
    result = work / "objects"
    result.mkdir()
    objects = {}
    covered = set()
    for unit in json.loads((build / "compile_commands.json").read_text()):
        obj = Path(unit["output"])
        if obj.parent != Path(archive + ".p"):
            continue
        cwd = Path(unit["directory"])
        path = (cwd / unit["file"]).resolve().relative_to(source).as_posix()
        if path not in files or path in covered:
            raise SystemExit(f"Unexpected translation unit: {path}")
        covered.add(path)
        args = unit.get("arguments") or shlex.split(unit["command"])
        dst = result / obj.name
        for flag, value in [("-c", work / "lean" / path), ("-o", dst), ("-MQ", dst),
                            ("-MF", dst.with_suffix(".d"))]:
            if flag in args:
                args[args.index(flag) + 1] = str(value)
        subprocess.run(args, cwd=cwd, check=True)
        compare(build / obj, dst)
        objects[str(obj)] = str(dst)
    if covered != set(files):
        raise SystemExit(f"Archive coverage differs from source pin: {sorted(covered)}")

    # Use the same archiver, options and member order as Ninja.
    recipe = output(["ninja", "-t", "commands", archive], build).splitlines()[-1]
    args = shlex.split(recipe.rsplit("&&", 1)[-1])
    if archive not in args or set(objects).difference(args):
        raise SystemExit(f"Unrecognized archive recipe: {recipe}")
    args = [str(result / "libpsl.a") if arg == archive else objects.get(arg, arg) for arg in args]
    subprocess.run(args, cwd=build, check=True)
    compare(build / archive, result / "libpsl.a")


if __name__ == "__main__":
    verify(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), sys.argv[3:])
