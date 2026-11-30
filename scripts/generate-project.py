#!/usr/bin/env python3
"""Generate and verify a fresh Code tree using only upstream sources and the shared framework."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import fcntl
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/check-source-tree.py"))
LIB = CHECK["LIB"]
CODE = LIB["CODE"]
SWEEP = LIB["SWEEP"]


def plan(upstream, sources):
    repo = upstream.name
    units = list(CHECK["configured_units"](upstream))
    assembly = SWEEP["ASM_TARGETS"].get(repo, {})
    configured = {rel for _, rel, _ in units} | assembly.keys()
    if configured != sources:
        raise ValueError(f"incomplete source configuration for {repo}: missing={sorted(sources - configured)}, "
                         f"extra={sorted(configured - sources)}")
    return units, assembly


def generate(project, upstream, units, assembly):
    jobs = []
    for group, rel, flags in units:
        source = upstream / rel
        identity = f"-- upstream-unit: {group} {rel}\n"
        directory = CODE["code_directory"](project, rel)
        directory.mkdir(parents=True, exist_ok=True)
        module = directory / (LIB["unit_stem"](source, identity, directory) + ".lean")
        module.touch(exist_ok=False)
        ns = CODE["module_name"](module, project.parent)
        jobs.append((source, group, flags, identity, module, ns))

    def translate(job):
        source, group, flags, identity, module, ns = job
        subprocess.run([sys.executable, "-IB", ROOT / "scripts/c2lean.py", source,
                        "--clang", os.environ.get("CLANG", "/usr/bin/clang"), "--namespace", ns,
                        "--tu", "sourceTU", "--c-name", source.name, "--out", module, "--self-contained",
                        *SWEEP["GENERATOR_FLAGS"].get(group, []), "--", *SWEEP["BASE"], *flags],
                       cwd=upstream, check=True)
        module.write_text(LIB["canonical"](identity, module.read_text(), ns, "sourceTU", None))

    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(translate, jobs))
    for rel, target in sorted(assembly.items()):
        directory = CODE["code_directory"](project, rel)
        stem = LIB["unit_stem"](upstream / rel, f"-- upstream-asm: {rel}\n", directory)
        module = directory / (stem + ".lean")
        subprocess.run([sys.executable, "-IB", ROOT / "scripts/asm2lean.py", upstream / rel,
                        "--target", target, "--namespace", CODE["module_name"](module, project.parent),
                        "--out", module], cwd=ROOT, check=True)
    CODE["refresh"](project)


def compile_code(project, work):
    lake = LIB["LAKE"]
    subprocess.run([lake, "build", "--wfail", "+C99.DSL", "+C99.DSL.Code", "+C99.EmitC", "+X86_64.Gas"],
                   cwd=ROOT, check=True)
    prefix = subprocess.check_output([lake, "env", "lean", "--print-prefix"], cwd=ROOT, text=True).strip()
    lean = str(Path(prefix) / "bin/lean")
    # Only C99 and X86_64 are visible here. An installed project's oleans cannot satisfy these imports.
    search = work / "olean"
    search.mkdir()
    for name in ("C99", "X86_64"):
        artifacts = ROOT / ".lake/build/lib/lean"
        for item in (artifacts / name, artifacts / (name + ".olean")):
            if item.exists():
                (search / item.name).symlink_to(item)
    env = dict(os.environ, LEAN_PATH=str(search))
    def compile_one(module):
        dest = search / module.relative_to(project.parent).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([lean, "-R", project.parent, "-DwarningAsError=true", "-o", dest, module],
                       cwd=ROOT, env=env, check=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(compile_one, sorted((project / "Code").rglob("*.lean"))))
    compile_one(project / "Code.lean")
    return [lean], env


def identical(first, second):
    def files(directory):
        return {p.relative_to(directory): p for p in directory.rglob("*") if p.is_file()}
    a, b = files(first), files(second)
    return a.keys() == b.keys() and all(a[path].read_bytes() == b[path].read_bytes() for path in a)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("project", help="Lean project name for a configured upstream")
    p.add_argument("--out", type=Path, help="parent of the generated project directory")
    p.add_argument("--check-header", action="append", default=[], metavar="HEADER=SOURCE",
                   help="check a standalone public header against its implementing source")
    args = p.parse_args()
    if not re.fullmatch(r"[A-Z][A-Za-z0-9_]*", args.project):
        p.error("invalid project name")
    repo = args.project.lower()
    entry = tomllib.loads((ROOT / "projects/sources.toml").read_text())["projects"][repo]
    output = (args.out or ROOT / "build/translation" / repo).resolve()
    if output.is_relative_to(ROOT / "lean") or output.is_relative_to(ROOT / "examples"):
        p.error("choose a build directory outside the maintained source and proof trees")
    upstream = ROOT / "upstream" / repo
    if not (upstream / ".git").exists():
        subprocess.run(["make", "fetch", "REPO=" + repo], cwd=ROOT, check=True)
    output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output) as tmp:
        work = Path(tmp)
        project = work / "src" / args.project
        LIB["pinned_tree"](upstream, entry["commit"], [entry.get(k, "-") for k in ("patch", "strict_patch")], work)
        sources, headers = CHECK["checked_files"](upstream, "HEAD")
        units, asm = plan(upstream, sources)
        generate(project, upstream, units, asm)
        lean, env = compile_code(project, work)
        rows = CHECK["emit"](args.project, None, work, lean, env)
        CHECK["verify"](project, upstream, sources, headers, rows, args.check_header, work)
        notices = ROOT / "projects/notices" / (repo + ".txt")
        if notices.exists():
            shutil.copyfile(notices, project / "UPSTREAM-NOTICES")
        dest = output / args.project
        # Concurrent publishers may share an output directory. Never overwrite an edited tree.
        with (output / ".publish.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            if not dest.exists():
                project.rename(dest)
            elif not identical(project, dest):
                raise ValueError(f"{dest} has different contents; use --out with a new directory")
        print(f"Verified Code tree: {dest}")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
