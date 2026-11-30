#!/usr/bin/env python3
"""
Translation coverage sweep: run scripts/c2lean.py over whole libraries and report,
per file, how far the automatic translation gets and what stops it.

  scripts/translate-sweep.py [--out build/translate] [lib ...]

Stage 1 (this script): Clang AST -> C99.DSL text. A file passes when the translator
emits it without meeting a construct it does not support. The DSL text is written to
<out>/<lib>/<file>.lean; a summary goes to <out>/report.tsv.

Each translator and Lean run is bounded (address space and wall clock); `--jobs` files are
processed at a time. Run the whole script under scripts/limited.sh.
"""

import argparse
import collections
import os
import re
import resource
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
UP = os.path.join(ROOT, "upstream")
OBJ = os.path.join(ROOT, "build", "sanitize", "obj")
PREFIX_INC = os.path.join(ROOT, "build", "sanitize", "prefix", "include")
SRC = os.path.join(ROOT, "build", "sanitize", "src")

# Flags every reference object is compiled with; the AST is dumped under the same flags, so
# that macros which depend on them (NDEBUG, __OPTIMIZE__, ...) expand identically.
BASE = ["-O3", "-std=gnu17", "-g0", "-DNDEBUG", "-fPIC"]

# library -> (repo, list of source globs relative to upstream/<repo>, extra clang flags)
LIBS = {
    "zlib": ("zlib", ["*.c"], ["-ffunction-sections", "-D_LARGEFILE64_SOURCE=1", "-DHAVE_HIDDEN"]),
    "zlib-tools": ("zlib", ["examples/*.c", "test/*.c", "contrib/blast/*.c", "contrib/infback9/*.c",
                            "contrib/minizip/*.c", "!contrib/minizip/iowin32.c", "contrib/puff/*.c"],
                   ["-I.", "-D_LARGEFILE64_SOURCE=1", "-UNDEBUG",
                    "-fmacro-prefix-map=" + os.path.join(UP, "zlib") + "/="]),
    "zlib-win64": ("zlib", ["contrib/minizip/iowin32.c", "contrib/testzlib/testzlib.c"],
                   ["--target=x86_64-w64-windows-gnu", "-fno-pic", "-fms-extensions",
                    "--sysroot=" + os.environ.get("MINGW64_SYSROOT", "/usr/x86_64-w64-mingw32"),
                    "-D_WIN32_WINNT=0x0601", "-I.", "-UNDEBUG"]),
    "zlib-s390x": ("zlib", ["contrib/crc32vx/crc32_vx.c"],
                   ["--target=s390x-linux-gnu", "-march=z13", "-mzvector",
                    "--sysroot=" + os.environ.get("S390X_SYSROOT", "/usr/s390x-linux-gnu"),
                    "-D_LARGEFILE64_SOURCE=1", "-I."]),
    "libpsl": ("libpsl", ["src/*.c"],
               ["-DHAVE_CONFIG_H", "-I" + os.path.join(OBJ, "libpsl"),
                "-I" + os.path.join(OBJ, "libpsl", "include"), "-I" + os.path.join(OBJ, "libpsl", "src"),
                "-Iinclude", "-Isrc"]),
    "brotli": ("brotli", ["c/common/*.c", "c/dec/*.c"], ["-Ic/include", "-Ic"]),
    "zstd": ("zstd", ["lib/common/*.c", "lib/decompress/*.c"], ["-Ilib", "-Ilib/common"]),
    "nghttp2": ("nghttp2", ["lib/*.c"],
                ["-DHAVE_CONFIG_H", "-I" + os.path.join(OBJ, "nghttp2"),
                 "-I" + os.path.join(OBJ, "nghttp2", "lib", "includes"), "-Ilib/includes", "-Ilib"]),
    "nghttp3": ("nghttp3", ["lib/*.c", "lib/sfparse/sfparse.c"],
                ["-DBUILDING_NGHTTP3", "-DHAVE_CONFIG_H", "-Dnghttp3_EXPORTS", "-I" + os.path.join(OBJ, "nghttp3"),
                 "-Ilib/includes", "-I" + os.path.join(OBJ, "nghttp3", "lib", "includes")]),
    "ngtcp2": ("ngtcp2", ["lib/*.c"],
               ["-DBUILDING_NGTCP2", "-DHAVE_CONFIG_H", "-Dngtcp2_EXPORTS", "-I" + os.path.join(OBJ, "ngtcp2"),
                "-Ilib/includes", "-I" + os.path.join(OBJ, "ngtcp2", "lib", "includes")]),
    "ngtcp2-crypto": ("ngtcp2", ["crypto/shared.c", "crypto/ossl/*.c"],
                      ["-DBUILDING_NGTCP2", "-DHAVE_CONFIG_H", "-I" + os.path.join(OBJ, "ngtcp2"), "-Ilib",
                       "-Icrypto/includes", "-I" + os.path.join(OBJ, "ngtcp2", "crypto", "includes"), "-Icrypto",
                       "-I" + os.path.join(OBJ, "ngtcp2", "crypto"), "-Ilib/includes",
                       "-I" + os.path.join(OBJ, "ngtcp2", "lib", "includes"), "-isystem", PREFIX_INC]),
    # the 12 files of lib/ kept in the repository; `data.c` is generated at build time and the
    # gnulib / unistring sources come from the bootstrap: both are still to be added
    "libidn2": ("libidn2", ["lib/*.c", "!lib/gendata.c", "!lib/gentr46map.c"],
                ["-DHAVE_CONFIG_H", "-DIDN2_BUILDING", "-I" + os.path.join(OBJ, "libidn2"),
                 "-I" + os.path.join(OBJ, "libidn2", "lib"), "-Ilib",
                 "-I" + os.path.join(OBJ, "libidn2", "gl"), "-I" + os.path.join(SRC, "libidn2", "gl"),
                 "-I" + os.path.join(OBJ, "libidn2", "unistring"), "-I" + os.path.join(SRC, "libidn2", "unistring")]),
    "libssh2": ("libssh2", ["src/*.c", "!src/blowfish.c"],
                ["-DHAVE_CONFIG_H", "-DLIBSSH2_HAVE_ZLIB", "-DLIBSSH2_OPENSSL",
                 "-I" + os.path.join(OBJ, "libssh2", "src"), "-Iinclude", "-isystem", PREFIX_INC]),
}


# Calls into a compiler intrinsic header use the implementation for that target.
ASM_TARGETS = {"zlib": {"contrib/gcc_gvmat64/gvmat64.S": "x86_64-unknown-linux-gnu"}}
GENERATOR_FLAGS = {"zlib-s390x": ["--compiler-header", "vecintrin.h"]}


def built_sources(obj_dir, subdirs, prefix):
    """Source globs for the objects a configured build tree contains: `<sub>/<prefix>NAME.o` in the
    build tree stands for `<sub>/NAME.c` in the sources."""
    import glob
    out = []
    for sub in subdirs:
        for o in sorted(glob.glob(os.path.join(obj_dir, sub, prefix + "*.o"))):
            out.append(os.path.join(sub, os.path.basename(o)[len(prefix):-2] + ".c"))
    return out


CURL_FLAGS = ["-DHAVE_CONFIG_H", "-DBUILDING_LIBCURL", "-DCURL_HIDDEN_SYMBOLS", "-D_GNU_SOURCE", "-Iinclude",
              "-I" + os.path.join(OBJ, "curl", "lib"), "-Ilib", "-isystem", PREFIX_INC,
              "-isystem", "/usr/include/mit-krb5"]
LIBS["curl"] = ("curl", built_sources(os.path.join(OBJ, "curl"),
                                      ["lib", "lib/curlx", "lib/vauth", "lib/vdns", "lib/vquic", "lib/vssh", "lib/vtls"],
                                      "libcurl_la-"), CURL_FLAGS)


# Libraries whose file lists and flags were derived from their configured build trees
# (scripts/translate-libs.json): each has groups of files compiled with the same flags.
FILE_FLAGS = {}
_manifest = os.path.join(ROOT, "scripts", "translate-libs.json")
if os.path.exists(_manifest):
    import json
    for _name, _lib in json.loads(open(_manifest).read().replace("${ROOT}", ROOT)).items():
        _files = []
        for _g in _lib["groups"]:
            for _f in _g["files"]:
                _files.append(_f)
                FILE_FLAGS[(_name, _f)] = _g["flags"]
        # C files that the library's build generates (error tables, DER tables, the manual of
        # the tool): they exist in the configured build tree only
        for _g in _lib.get("generated", []):
            if os.path.exists(_g["file"]):
                _files.append(_g["file"])
                FILE_FLAGS[(_name, os.path.relpath(_g["file"], os.path.join(UP, _lib["repo"])))] = _g["flags"]
        LIBS[_name] = (_lib["repo"], _files, [])


def lib_files(src, globs):
    """The source files of a library: the globs, minus the ones written with a leading `!`."""
    import glob
    keep = sorted({f for g in globs if not g.startswith("!") for f in glob.glob(os.path.join(src, g))})
    drop = {f for g in globs if g.startswith("!") for f in glob.glob(os.path.join(src, g[1:]))}
    return [f for f in keep if f not in drop]

MEM_LIMIT = 6 * 1024 ** 3
TIMEOUT = 1500


def limit():
    resource.setrlimit(resource.RLIMIT_AS, (MEM_LIMIT, MEM_LIMIT))


def classify(err: str) -> str:
    m = re.search(r"Unsupported (\w+) kind: (\w+)", err)
    if m:
        return f"unsupported {m.group(1)}: {m.group(2)}"
    if "MemoryError" in err:
        return "translator out of memory"
    m = re.search(r"(\w+Error): (.*)", err)
    if m:
        return f"{m.group(1)}: {m.group(2)[:60]}"
    if "error:" in err:
        return "clang: " + err.split("error:", 1)[1].strip().split("\n")[0][:60]
    return (err.strip().split("\n") or ["unknown"])[-1][:80]


def lean_check(path, ns, tu, c_out):
    """Elaborate one emitted file and have it write its C rendering to `c_out`.
    Returns (ok, first error)."""
    lake = os.path.expanduser("~/.elan/bin/lake")
    text = open(path, errors="replace").read()
    drv = path[:-5] + ".emit.lean"
    with open(drv, "w") as fh:
        fh.write(text.replace("import C99.DSL\n", "import C99.DSL\nimport C99.EmitC\n", 1))
        fh.write(f'\n#eval IO.FS.writeFile "{c_out}" (C99.EmitC.emitTU {ns}.{tu})\n')
    if os.path.exists(c_out):
        os.remove(c_out)
    try:
        p = subprocess.run([lake, "env", "lean", "-M", "4000", drv], cwd=ROOT, capture_output=True,
                           text=True, timeout=600)
    except subprocess.TimeoutExpired:
        return False, "timeout"
    errs = [l for l in (p.stdout + p.stderr).split("\n") if "error" in l]
    if p.returncode == 0 and not errs:
        return True, ""
    first = errs[0] if errs else "exit %d" % p.returncode
    m = re.match(r"[^:]*:(\d+):\d+: error(?:\([^)]*\))?: (.*)", first)
    if m:
        line = open(drv, errors="replace").read().split("\n")[int(m.group(1)) - 1].strip()[:70]
        return False, f"{len(errs)} errors; first: {m.group(2)[:70]} | {line}"
    return False, first[:120]


def obj_check(c_out, ref_c, src, flags):
    """Compile the emitted C and the upstream file with the same flags; compare the objects."""
    cc = os.environ.get("CLANG", "/usr/bin/clang")
    tgt = "--target=x86_64-unknown-linux-gnu"
    gen_o, ref_o = c_out[:-2] + ".gen.o", c_out[:-2] + ".ref.o"
    if os.path.basename(c_out) != os.path.basename(ref_c):
        # the object records the name of its source file: compile under the upstream name
        d = c_out[:-2] + ".d"
        os.makedirs(d, exist_ok=True)
        named = os.path.join(d, os.path.basename(ref_c))
        with open(named, "w") as fh:
            fh.write(open(c_out).read())
        c_out = named
    try:
        g = subprocess.run([cc, tgt] + BASE + flags + ["-DHAVE_HIDDEN", "-w", "-c", c_out, "-o", gen_o], cwd=src,
                           capture_output=True, text=True, timeout=300)
        if g.returncode != 0:
            err = [l for l in g.stderr.split("\n") if "error" in l]
            return False, "emitted C does not compile: " + (err[0].split("error:")[-1].strip()[:70] if err else "?")
        r = subprocess.run([cc, tgt] + BASE + flags + ["-w", "-c", ref_c, "-o", ref_o], cwd=src,
                           capture_output=True, text=True, timeout=300)
        if r.returncode != 0:
            return False, "reference does not compile"
    except subprocess.TimeoutExpired:
        return False, "timeout"
    same = open(gen_o, "rb").read() == open(ref_o, "rb").read()
    return same, "" if same else "objects differ"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=os.path.join(ROOT, "build", "translate"))
    ap.add_argument("--lean", action="store_true",
                    help="stage 2: elaborate each emitted file in Lean (memory-capped, one at a time)")
    ap.add_argument("--obj", action="store_true",
                    help="stage 3 (implies --lean): compile the emitted C and compare the object file "
                         "with upstream's, byte for byte")
    ap.add_argument("--jobs", type=int, default=3, help="files processed at the same time")
    ap.add_argument("--report", action="store_true", help="only print the table of the last results")
    ap.add_argument("--failed", action="store_true",
                    help="process only the files that were not byte-identical in the last report")
    ap.add_argument("--only", action="append", default=[],
                    help="process only the files whose path contains this text (may be repeated); "
                         "the other files keep their last result")
    ap.add_argument("libs", nargs="*")
    args = ap.parse_args()
    libs = args.libs or list(LIBS)
    if args.obj:
        args.lean = True
    os.makedirs(args.out, exist_ok=True)
    def one(lib, f):
        repo, _globs, flags = LIBS[lib]
        src = os.path.join(UP, repo)
        rel = os.path.relpath(f, src)
        flags = FILE_FLAGS.get((lib, rel), flags)
        # files of one library may share a base name: the directory is part of the name
        stem = os.path.splitext(rel)[0]
        base = stem.replace("/", "__") if os.path.basename(f) in dup[lib] else os.path.basename(stem)
        ident = re.sub(r"\W", "_", base)
        out = os.path.join(args.out, lib, base + ".lean")
        os.makedirs(os.path.dirname(out), exist_ok=True)
        ns, tu = f"{re.sub(r'[^A-Za-z0-9]', '', lib).capitalize()}.{ident.capitalize()}", ident + "TU"
        c_out = os.path.join(args.out, lib, base + ".c")
        cmd = [sys.executable, "-IB", os.path.join(ROOT, "scripts", "c2lean.py"), f,
               "--clang", os.environ.get("CLANG", "/usr/bin/clang"),
               "--namespace", ns, "--tu", tu, "--c-name", base + ".c", "--out", out,
               "--self-contained", *GENERATOR_FLAGS.get(lib, []), "--"] + BASE + flags
        try:
            p = subprocess.run(cmd, cwd=src, capture_output=True, text=True,
                               timeout=TIMEOUT, preexec_fn=limit)
            ok = p.returncode == 0
            why = "" if ok else classify(p.stderr)
            if not ok:
                # the full message, for whoever looks into the failure
                with open(out[:-5] + ".err", "w") as fh:
                    fh.write(p.stderr[-4000:])
        except subprocess.TimeoutExpired:
            ok, why = False, "timeout"
        loc = sum(1 for _ in open(f, errors="replace"))
        lean_ok, lean_why = None, ""
        obj_ok, obj_why = None, ""
        if ok and args.lean:
            lean_ok, lean_why = lean_check(out, ns, tu, c_out)
        if lean_ok and args.obj:
            obj_ok, obj_why = obj_check(c_out, f, src, flags)
        msg = "ok" if ok else "FAIL " + why
        if lean_ok is not None:
            msg += "   lean: " + ("ok" if lean_ok else "FAIL " + lean_why)
        if obj_ok is not None:
            msg += "   object: " + ("identical" if obj_ok else "FAIL " + obj_why)
        print(f"{lib:8} {rel:40} {loc:6} {msg}", flush=True)
        return (lib, rel, loc, "ok" if ok else "fail", why,
                "" if lean_ok is None else ("ok" if lean_ok else "fail"), lean_why,
                "" if obj_ok is None else ("ok" if obj_ok else "fail"), obj_why)

    import concurrent.futures
    files = {lib: lib_files(os.path.join(UP, LIBS[lib][0]), LIBS[lib][1]) for lib in libs}
    dup = {lib: {b for b, n in collections.Counter(os.path.basename(f) for f in fs).items() if n > 1}
           for lib, fs in files.items()}
    report = os.path.join(args.out, "report.tsv")
    passed = set()
    if args.failed and os.path.exists(report):
        for l in open(report):
            r = l.rstrip("\n").split("\t")
            if len(r) == 9 and r[7] == "ok":
                passed.add((r[0], r[1]))
    work = [] if args.report else [(lib, f) for lib in libs for f in files[lib]
                                   if (not args.only or any(o in f for o in args.only))
                                   and (lib, os.path.relpath(f, os.path.join(UP, LIBS[lib][0]))) not in passed]
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = list(pool.map(lambda w: one(*w), work))
    # the report keeps the last result of every library, also of those not run this time
    old = []
    if os.path.exists(report):
        for l in open(report):
            r = l.rstrip("\n").split("\t")
            redone = {(w[0], os.path.relpath(w[1], os.path.join(UP, LIBS[w[0]][0]))) for w in work}
            if len(r) == 9 and (args.report or r[0] not in libs
                                or ((args.only or args.failed) and (r[0], r[1]) not in redone)):
                old.append(tuple([r[0], r[1], int(r[2])] + r[3:]))
    rows = old + rows
    with open(report, "w") as fh:
        for r in rows:
            fh.write("\t".join(str(x) for x in r) + "\n")
    print()
    libs = [l for l in LIBS if any(r[0] == l for r in rows)]
    args.lean = args.lean or any(r[5] for r in rows)
    args.obj = args.obj or any(r[7] for r in rows)
    for lib in libs:
        rs = [r for r in rows if r[0] == lib]
        ok = [r for r in rs if r[3] == "ok"]
        line = f"{lib:8} files {len(ok)}/{len(rs)}   lines {sum(r[2] for r in ok)}/{sum(r[2] for r in rs)}"
        if args.lean:
            lk = [r for r in rs if r[5] == "ok"]
            line += f"   elaborate in Lean: files {len(lk)}/{len(rs)}  lines {sum(r[2] for r in lk)}"
        if args.obj:
            ob = [r for r in rs if r[7] == "ok"]
            line += f"   byte-identical: files {len(ob)}/{len(rs)}  lines {sum(r[2] for r in ob)}"
        print(line)
    tot = [len(rows), sum(r[3] == "ok" for r in rows), sum(r[5] == "ok" for r in rows), sum(r[7] == "ok" for r in rows)]
    print(f"\ntotal    files {tot[0]}   translated {tot[1]}   elaborate in Lean {tot[2]}   byte-identical {tot[3]}")
    reasons = collections.Counter()
    for r in rows:
        if r[3] != "ok":
            reasons[("translate", re.sub(r"\d+", "N", r[4])[:70])] += 1
        elif r[5] == "fail":
            m = re.search(r"first: (.*?) \|", r[6])
            reasons[("lean", (m.group(1) if m else r[6])[:70])] += 1
        elif r[7] == "fail":
            reasons[("object", r[8][:70])] += 1
    if reasons:
        print("\nwhat stops files, by stage:")
        for (stage, why), n in reasons.most_common():
            print(f"  {n:4}  {stage:9} {why}")


if __name__ == "__main__":
    main()
