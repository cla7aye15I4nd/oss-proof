"""Prepare the pinned translation frontend or a real reference build for a batch."""
import argparse
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import tomllib

import shard_translation as st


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

ROOT = Path(__file__).resolve().parents[1]
RUST_TOOLS_DIR = ROOT / "tools"
RUST_OSS_PROOF_BIN = RUST_TOOLS_DIR / "target/release/oss-proof"


def run(*args, **kwargs):
    subprocess.run(args, check=True, **kwargs)


def find_cargo():
    cargo = os.getenv("CARGO") or shutil.which("cargo")
    if cargo:
        return cargo
    home_cargo = Path.home() / ".cargo/bin/cargo"
    if home_cargo.is_file():
        return str(home_cargo)
    raise ValueError("cargo executable missing; required to build tools/Cargo.toml")


def resolve_c2lean_binary(frontend):
    """Locate the compiled Rust `oss-proof` binary from a file path, frontend dir, or default build."""
    if frontend is None:
        return RUST_OSS_PROOF_BIN
    path = Path(frontend)
    if path.is_file():
        return path
    for candidate in (path / "oss-proof", path / "target/release/oss-proof"):
        if candidate.is_file():
            return candidate
    return path / "oss-proof"


def build_frontend(dest):
    """Build the pure-std Rust `tools/` (`oss-proof`) binary and stage it into `dest`."""
    cargo = find_cargo()
    run(cargo, "build", "--release", "--manifest-path", str(RUST_TOOLS_DIR / "Cargo.toml"), cwd=ROOT)
    digest = st.compute_c2lean_hash(ROOT)
    dest = Path(dest)
    dest.mkdir(parents=True, exist_ok=True)
    staged = dest / "oss-proof"
    if staged.resolve() != RUST_OSS_PROOF_BIN.resolve():
        shutil.copy2(RUST_OSS_PROOF_BIN, staged)
    (dest / "c2lean.sha256").write_text(digest + "\n", encoding="utf-8")
    return digest


def checkout(dest, url, commit, cache, patch, mirrors=()):
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise ValueError("an upstream checkout needs a full commit ID")
    dest.mkdir(parents=True)
    run("git", "init", "-q", dest)
    local = subprocess.run(["git", "-C", cache, "cat-file", "-e", f"{commit}^{{commit}}"],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    sources = ([str(cache)] if local.returncode == 0 else []) + [url, *mirrors]
    for index, source in enumerate(sources):
        try:
            run("git", "-C", dest, "fetch", "-q", "--depth=1", source, commit)
            break
        except subprocess.CalledProcessError:
            if index == len(sources) - 1:
                raise
    run("git", "-C", dest, "-c", "advice.detachedHead=false", "checkout", "-q", "--detach", commit)
    if patch:
        run("git", "-C", dest, "apply", ROOT / patch)


def verify_frontend(dest, pins=None):
    """Verify the staged Rust `oss-proof` binary matches the current `tools/src/c2lean/` sources."""
    _ = pins
    digest = st.compute_c2lean_hash(ROOT)
    binary = resolve_c2lean_binary(dest)
    if not binary.is_file():
        raise ValueError("oss-proof binary missing; run scripts/translation_build.py frontend")
    if dest is not None:
        stamp = Path(dest) / "c2lean.sha256"
        if stamp.is_file() and stamp.read_text(encoding="utf-8").strip() != digest:
            raise ValueError("frontend sources changed; rebuild the frontend directory")
    return digest


def configured_make(source, build, recipe, cc, jobs, pins):
    work = source / recipe.get("directory", ".")
    build.mkdir()
    fragments = build / "fragments"
    fragments.mkdir()
    cflags = " ".join(recipe.get("cflags", []))
    cflags = cflags.replace("{standard}", pins["clang-standard"])
    env = {**os.environ, **recipe.get("environment", {}), "TRANSLATION_CLANG": cc,
           "CC": str(ROOT / "scripts/translation_cc.py"), "CFLAGS": cflags,
           "TRANSLATION_TARGET": pins["clang-target"], "TRANSLATION_SOURCE": str(source),
           "SOURCE_DATE_EPOCH": "0"}
    for helper in recipe.get("bootstrap-checkouts", []):
        name = helper["directory"]
        if Path(name).name != name or name in {"", ".", ".."}:
            raise ValueError("bootstrap checkout must be a single directory name")
        checkout(work / name, helper["url"], helper["commit"], ROOT / "build/upstream" / name,
                 None, helper.get("mirrors", []))
        if variable := helper.get("environment-variable"):
            env[variable] = str(work / name)
    for cmd in recipe.get("bootstrap", []):
        run(*cmd, cwd=work, env=env)
    run(*recipe["configure"], cwd=work, env=env)
    env["TRANSLATION_FRAGMENTS"] = str(fragments)
    for args in recipe["make"]:
        run("make", f"-j{jobs}", *args, cwd=work, env=env)
    entries = [json.loads(f.read_text().rstrip().removesuffix(",")) for f in sorted(fragments.glob("*.json"))
               if f.stat().st_size]
    if not entries:
        raise ValueError("the configured build produced no Clang compilation records")
    (build / "compile_commands.json").write_text(json.dumps(entries))
    archives = []
    for pattern in recipe["archives"]:
        found = sorted(work.glob(pattern))
        if not found:
            raise ValueError(f"no built archive matches {pattern}")
        archives.extend(found)
    return archives


def prepare(project, out, cc, jobs, cfg):
    pins = cfg["pins"]
    cc = shutil.which(cc)
    if not cc:
        raise ValueError("Clang executable missing")
    triple = pins["clang-target"]
    version = subprocess.check_output([cc, "--version"], text=True).splitlines()[0]
    if version != pins["clang-version"]:
        raise ValueError(f"expected {pins['clang-version']}, found {version}")
    upstream = cfg["upstream"][project]
    source = out / "source"
    build = out / "reference"
    checkout(source, upstream["url"], upstream["commit"], ROOT / "build/upstream" / project,
             upstream.get("patch"), upstream.get("mirrors", []))
    flags = f'--target={triple} "-ffile-prefix-map={source}=/src"'
    recipe = cfg["translation"][project]
    system = recipe["build-system"]
    if recipe.get("submodules"):
        run("git", "-C", source, "submodule", "update", "--init", "--depth=1", "--", *recipe["submodules"])
    if system == "configure":
        archives = configured_make(source, build, recipe, cc, jobs, pins)
    elif system == "meson":
        run("meson", "setup", build, source, "--default-library=static", "--buildtype=release",
            *recipe.get("options", []), env={**os.environ, "CC": cc, "CFLAGS": flags})
        run("meson", "compile", "-C", build, "-j", str(jobs), *recipe["targets"])
        archives = [build / path for path in recipe["archives"]]
    elif system == "make":
        # Clang writes one database fragment per object in the Make recipe's directory.
        work = source / recipe.get("directory", ".")
        run("make", "-C", work, f"-j{jobs}", *recipe["targets"], *recipe.get("options", []),
            f"CC={cc}", f"{recipe['compile-flags-variable']}={flags} -MJ $@.json")
        build.mkdir()
        entries = [json.loads(f.read_text().rstrip().removesuffix(","))
                   for f in sorted(work.rglob("*.o.json"))]
        (build / "compile_commands.json").write_text(json.dumps(entries, indent=2))
        archives = [work / path for path in recipe["archives"]]
    elif system in {"cmake", "compression"}:
        if system == "compression":
            subdir, options, names = targets(project, "full")
        else:
            subdir, options, names = recipe.get("directory", "."), recipe.get("options", []), recipe["targets"]
        run("cmake", "-S", source / subdir, "-B", build, "-DCMAKE_BUILD_TYPE=Release",
            "-DCMAKE_EXPORT_COMPILE_COMMANDS=ON", f"-DCMAKE_C_COMPILER={cc}",
            f"-DCMAKE_C_FLAGS={flags}", f"-DCMAKE_ASM_COMPILER={cc}",
            f"-DCMAKE_ASM_COMPILER_TARGET={triple}", *options)
        run("cmake", "--build", build, "--parallel", str(jobs), "--target", *names)
        if system == "compression":
            archives = []
            for name in names:
                filename = "libzstd.a" if name == "libzstd_static" else f"lib{name}.a"
                archive, = build.rglob(filename)
                archives.append(archive)
        else:
            archives = [build / path for path in recipe["archives"]]
    else:
        raise ValueError(f"unknown build system {system}")
    if not archives or not all(p.is_file() for p in archives):
        raise ValueError("configured archive missing from the completed build")
    manifest = dict(project=project, commit=upstream["commit"], compiler=version, target=triple,
                    source=str(source), database=str(build / "compile_commands.json"),
                    archives=[str(p) for p in archives])
    if recipe.get("bootstrap-checkouts"):
        manifest["bootstrap_commits"] = {h["directory"]: h["commit"] for h in recipe["bootstrap-checkouts"]}
    (out / "build.json").write_text(json.dumps(manifest, indent=2) + "\n")


def main():
    cfg = tomllib.loads((ROOT / "lakefile.toml").read_text())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", choices=["frontend", *sorted(cfg["translation"])])
    parser.add_argument("out", type=Path)
    parser.add_argument("--cc", default=os.getenv("CC", "clang-18"))
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    out = args.out.resolve()
    if (out.exists() and args.project != "frontend") or args.jobs < 1:
        parser.error("use a new output directory and a positive job count")
    if args.project == "frontend":
        build_frontend(out)
        verify_frontend(out)
    else:
        prepare(args.project, out, args.cc, args.jobs, cfg)


if __name__ == "__main__":
    main()
