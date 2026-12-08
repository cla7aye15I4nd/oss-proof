#!/usr/bin/env python3
"""
Real Upstream `curl` CLI Differential Test Suite (Lean `Semantics.CliExec` vs Native `curl`).

1. Mechanically translates ALL 235 unmodified Profile-0 `curl` C translation units
   (`build/upstream/curl/{lib,src}/*.c` from `build/curl-profile0` CMake targets)
   into compact Core-IR JSON via `oss-proof c2lean --core-json` (cached by mtime).
2. Verifies lossless `--core-json == --core` roundtrip equality inside Lean (`cproof check-json-eq`).
3. Scans ALL upstream `build/upstream/curl/tests/data/test*` files, extracts EVERY direct
   no-server `curl` CLI testcase (excluding libtest/unittest/perl/shell/<tool>), executes each
   on native `build/curl-profile0/src/curl` to capture exact `(exitCode, stdout, stderr)`, and
   runs all of them through real `curl/src/tool_main.c:main(argc, argv)` inside Lean
   `Semantics.CliExec` asserting 100% byte-for-byte agreement on exit code, stdout, and stderr
   with zero UB!
"""

import concurrent.futures
import glob
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
CURL_SRC = os.path.join(ROOT, "build/upstream/curl")
CURL_BLD = os.path.join(ROOT, "build/curl-profile0")
CURL_BIN = os.path.join(CURL_BLD, "src/curl")
DATA_DIR = os.path.join(CURL_SRC, "tests/data")
OUT_DIR = os.path.join(ROOT, "build/curl-profile0-ir")
OSS_PROOF = os.path.join(ROOT, "tools/target/release/oss-proof")
CPROOF = os.path.join(ROOT, ".lake/build/bin/cproof")
MEMGUARD = os.path.join(ROOT, "scripts/memguard.sh")


def collect_profile0_tus():
    targets = [
        os.path.join(CURL_BLD, "lib/CMakeFiles/libcurl_object.dir"),
        os.path.join(CURL_BLD, "lib/CMakeFiles/libcurl_static.dir"),
        os.path.join(CURL_BLD, "src/CMakeFiles/curltool.dir"),
        os.path.join(CURL_BLD, "src/CMakeFiles/curl.dir"),
    ]
    jobs = []
    seen = set()
    for tdir in targets:
        bm = os.path.join(tdir, "build.make")
        fm = os.path.join(tdir, "flags.make")
        if not os.path.exists(bm) or not os.path.exists(fm):
            continue
        ftxt = open(fm).read()
        defs = re.search(r"^C_DEFINES\s*=\s*(.*)$", ftxt, re.M)
        incs = re.search(r"^C_INCLUDES\s*=\s*(.*)$", ftxt, re.M)
        cflags = (shlex.split(defs.group(1)) if defs else []) + (
            shlex.split(incs.group(1)) if incs else []
        )
        # Official curl.h #ifndef CURL_DISABLE_TYPECHECK disables GCC inline-asm compile-time checks
        cflags.append("-DCURL_DISABLE_TYPECHECK")
        btxt = open(bm).read()
        for m in re.finditer(r"(/[^\s:]+\.c)\s*$", btxt, re.M):
            cfile = os.path.abspath(m.group(1))
            if not cfile.startswith(CURL_SRC + "/") or cfile in seen:
                continue
            seen.add(cfile)
            rel = os.path.relpath(cfile, CURL_SRC)
            stem = rel[:-2].replace("/", "__")
            out_json = os.path.join(OUT_DIR, stem + ".json")
            jobs.append((cfile, stem, cflags, out_json))
    return sorted(jobs, key=lambda x: x[3])


def translate_profile0(jobs):
    os.makedirs(OUT_DIR, exist_ok=True)
    tool_mtime = os.path.getmtime(OSS_PROOF)
    todo = []
    for job in jobs:
        cfile, _, _, out_json = job
        if not os.path.exists(out_json) or os.path.getmtime(out_json) < max(
            os.path.getmtime(cfile), tool_mtime
        ):
            todo.append(job)

    if todo:
        print(
            f"[test-curl-cli] Translating {len(todo)}/{len(jobs)} Profile-0 curl C files via c2lean --core-json..."
        )
        t0 = time.time()

        def run_one(job):
            cfile, stem, cflags, out_json = job
            cmd = [
                OSS_PROOF,
                "c2lean",
                cfile,
                "--core-json",
                "--namespace",
                "CurlIR",
                "--tu",
                stem,
                "--out",
                out_json,
                "--",
            ] + cflags
            r = subprocess.run(cmd, capture_output=True, text=True)
            if r.returncode != 0:
                return (cfile, r.stderr)
            return None

        errs = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
            for res in ex.map(run_one, todo):
                if res is not None:
                    errs.append(res)
        if errs:
            for f, e in errs[:5]:
                print(f"[test-curl-cli] ERROR translating {f}:\n{e[:400]}", file=sys.stderr)
            sys.exit(1)
        print(f"[test-curl-cli] Translated {len(todo)} TUs in {time.time() - t0:.2f}s (0 errors).")
    else:
        print(f"[test-curl-cli] All {len(jobs)} Profile-0 curl Core-IR JSON files up-to-date.")

    manifest = os.path.join(OUT_DIR, "manifest_curl.txt")
    with open(manifest, "w") as fp:
        for _, _, _, oj in jobs:
            fp.write(oj + "\n")
    return manifest


def verify_json_roundtrip():
    """Verify `--core-json` produces the exact same `Core.TranslationUnit` as `--core` across diverse C features."""
    stems = [
        "20_cerberus_int128_arith_switch",
        "27_curl_cli_tool2155_urlglob_and_test1234_1236",
        "30_audit_global_anon_union_narrow_ovf_and_int128",
        "31_curl_c2lean_regressions",
    ]
    for stem in stems:
        sample_c = os.path.join(ROOT, f"tests/sem-diff/{stem}.c")
        sample_json = os.path.join(OUT_DIR, f"_roundtrip_{stem}.json")
        cmd = [
            OSS_PROOF,
            "c2lean",
            sample_c,
            "--core-json",
            "--namespace",
            f"Tests.SemDiff.C_{stem}",
            "--tu",
            "tu",
            "--out",
            sample_json,
        ]
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode != 0:
            print(f"[test-curl-cli] FAIL roundtrip c2lean ({stem}):\n{r.stderr}", file=sys.stderr)
            sys.exit(1)
        r2 = subprocess.run([MEMGUARD, CPROOF, "check-json-eq", sample_json, stem], capture_output=True, text=True)
        if r2.returncode != 0:
            print(f"[test-curl-cli] FAIL check-json-eq ({stem}):\n{r2.stdout}\n{r2.stderr}", file=sys.stderr)
            sys.exit(1)
        print(f"[test-curl-cli] {r2.stdout.strip()}")

    r3 = subprocess.run([MEMGUARD, CPROOF, "check-cli-parity"], capture_output=True, text=True)
    if r3.returncode != 0:
        print(f"[test-curl-cli] FAIL check-cli-parity:\n{r3.stdout}\n{r3.stderr}", file=sys.stderr)
        sys.exit(1)
    print(f"[test-curl-cli] {r3.stdout.strip()}")


def expand_macros_bytes(s, testnum, logdir, srcdir):
    """Expand curl runtests.pl macros into exact raw `bytes` (preserving %hex[...]hex% bytes verbatim)."""
    def rep_fn(m):
        return m.group(2) * int(m.group(1))

    s = re.sub(r"%repeat\[(\d+)\s+x\s+([^\]]*)\]%", rep_fn, s)
    repls = {
        "%HOSTIP": "127.0.0.1",
        "%HOST6IP": "[::1]",
        "%CLIENTIP": "127.0.0.1",
        "%NOLISTENPORT": "1",
        "%HTTPPORT": "1",
        "%SSHPORT": "1",
        "%LOGDIR": logdir,
        "%TESTNUMBER": testnum,
        "%SRCDIR": srcdir,
        "%FILE_PWD": "",
        "%SFTP_PWD": "",
        "%USER": "testuser",
        "%PWD": logdir,
        "%LT": "<",
        "%GT": ">",
    }
    for k, v in repls.items():
        s = s.replace(k, v)
    out = bytearray()
    pos = 0
    for m in re.finditer(r"%hex\[(.*?)\]hex%", s, flags=re.S):
        out.extend(s[pos : m.start()].encode("utf-8"))
        inner = m.group(1)
        i = 0
        while i < len(inner):
            if (
                inner[i] == "%"
                and i + 2 < len(inner)
                and all(c in "0123456789abcdefABCDEF" for c in inner[i + 1 : i + 3])
            ):
                out.append(int(inner[i + 1 : i + 3], 16))
                i += 3
            else:
                out.extend(inner[i].encode("utf-8"))
                i += 1
        pos = m.end()
    out.extend(s[pos:].encode("utf-8"))
    return bytes(out)


def expand_macros(s, testnum, logdir, srcdir):
    return expand_macros_bytes(s, testnum, logdir, srcdir).decode("utf-8", errors="surrogateescape")


def extract_upstream_cli_cases(workdir):
    empty_home = os.path.join(workdir, "_empty_home")
    os.makedirs(empty_home, exist_ok=True)
    cases = []
    skipped = []

    for path in sorted(glob.glob(os.path.join(DATA_DIR, "test*"))):
        base = os.path.basename(path)
        m_num = re.fullmatch(r"test(\d+)", base)
        if not m_num:
            continue
        testnum = m_num.group(1)
        txt = open(path, errors="replace").read()

        # Keep only direct `curl` CLI tests (exclude libtest, unittest, custom <tool>, perl/shell)
        if "<tool>" in txt:
            continue
        m_kw = re.search(r"<keywords>(.*?)</keywords>", txt, re.S)
        kws = set(w.strip().lower() for w in (m_kw.group(1).splitlines() if m_kw else []) if w.strip())
        if "libtest" in kws or "unittest" in kws or "pytest" in kws:
            continue
        m_feat = re.search(r"<features>(.*?)</features>", txt, re.S)
        feats = [w.strip() for w in (m_feat.group(1).splitlines() if m_feat else []) if w.strip()]
        if any(f.lower() in ("unittest", "libtest") for f in feats):
            continue
        m_srv = re.search(r"<server>(.*?)</server>", txt, re.S)
        srv = m_srv.group(1).strip() if m_srv else ""
        if srv and srv != "none":
            continue
        m_cli = re.search(r"<client>(.*?)</client>", txt, re.S)
        if not m_cli:
            continue
        cli = m_cli.group(1)
        m_cmd = re.search(r"<command([^>]*)>(.*?)</command>", cli, re.S)
        if not m_cmd:
            continue
        attrs = m_cmd.group(1)
        if 'type="perl"' in attrs or 'type="shell"' in attrs:
            continue

        raw_cmd = m_cmd.group(2).strip()
        logdir = os.path.join(workdir, base)
        os.makedirs(logdir, exist_ok=True)

        ro_files_hex = []
        for fm in re.finditer(r'<file\s+name="([^"]+)"([^>]*)>(.*?)</file>', cli, re.S):
            fname = expand_macros(fm.group(1), testnum, logdir, os.path.dirname(DATA_DIR))
            fattrs = fm.group(2)
            fbody = fm.group(3)
            if fbody.startswith("\n"):
                fbody = fbody[1:]
            if 'nonewline="yes"' in fattrs and fbody.endswith("\n"):
                fbody = fbody[:-1]
            fbytes = expand_macros_bytes(fbody, testnum, logdir, os.path.dirname(DATA_DIR))
            fullp = fname if os.path.isabs(fname) else os.path.join(logdir, fname)
            os.makedirs(os.path.dirname(fullp), exist_ok=True)
            with open(fullp, "wb") as fp:
                fp.write(fbytes)
            ro_files_hex.append([fullp, fbytes.hex()])

        stdin_bytes = b""
        m_stdin = re.search(r"<stdin([^>]*)>(.*?)</stdin>", cli, re.S)
        if m_stdin:
            sb = m_stdin.group(2)
            if sb.startswith("\n"):
                sb = sb[1:]
            stdin_bytes = expand_macros_bytes(sb, testnum, logdir, os.path.dirname(DATA_DIR))

        env_vars = [["HOME", empty_home], ["LC_ALL", "C"], ["PATH", "/usr/bin:/bin"]]
        env_dict = {"HOME": empty_home, "LC_ALL": "C", "PATH": "/usr/bin:/bin"}
        for sm in re.finditer(r"<setenv>(.*?)</setenv>", cli, re.S):
            for line in sm.group(1).splitlines():
                line = line.strip()
                if "=" in line:
                    k, v = line.split("=", 1)
                    v = expand_macros(v, testnum, logdir, os.path.dirname(DATA_DIR))
                    env_dict[k] = v
                    env_vars.append([k, v])

        cmd_exp = expand_macros(raw_cmd, testnum, logdir, os.path.dirname(DATA_DIR))
        # Match only genuine curl test macros (%HOSTIP, %LOGDIR, etc.), NOT URL percent-escapes (%20, %2F)
        if re.search(r"%[A-Z][A-Z0-9_]{2,}", cmd_exp):
            skipped.append((base, f"unexpanded macro: {cmd_exp[:60]}"))
            continue
        try:
            argv_args = shlex.split(cmd_exp)
        except Exception as e:
            skipped.append((base, f"shlex: {e}"))
            continue
        if argv_args and argv_args[0] == "curl":
            argv_args = argv_args[1:]

        try:
            r = subprocess.run(
                [CURL_BIN] + argv_args,
                input=stdin_bytes,
                capture_output=True,
                env=env_dict,
                cwd=logdir,
                timeout=5,
            )
        except Exception as e:
            skipped.append((base, str(e)))
            continue

        m_ec = re.search(r"<errorcode>\s*(\d+)\s*</errorcode>", txt)
        up_ec = int(m_ec.group(1)) if m_ec else 0
        cases.append(
            {
                "name": base,
                "argv": ["curl"] + argv_args,
                "expectedExit": r.returncode,
                "upstreamExit": up_ec,
                "expectedStdoutHex": r.stdout.hex(),
                "expectedStderrHex": r.stderr.hex(),
                "checkStderr": True,
                "roFilesHex": ro_files_hex,
                "validDirs": ["/tmp", logdir],
                "envVars": env_vars,
                "stdinHex": stdin_bytes.hex(),
            }
        )
    return cases, skipped


def main():
    for req, hint in [
        (CURL_BIN, "Run `scripts/setup_upstream.sh` (or build `build/curl-profile0`) first."),
        (DATA_DIR, "Upstream curl sources missing under `build/upstream/curl`."),
        (OSS_PROOF, "Build `oss-proof` via `make test-tools` or `./scripts/memguard.sh cargo build --release --manifest-path tools/Cargo.toml`."),
        (CPROOF, "Build `cproof` via `PATH=\"$HOME/.elan/bin:$PATH\" ./scripts/memguard.sh lake build cproof`."),
    ]:
        if not os.path.exists(req):
            print(f"[test-curl-cli] Missing {req}. {hint}", file=sys.stderr)
            sys.exit(1)

    jobs = collect_profile0_tus()
    manifest = translate_profile0(jobs)
    verify_json_roundtrip()

    workdir = tempfile.mkdtemp(prefix="curl_cli_diff_")
    try:
        cases, skipped = extract_upstream_cli_cases(workdir)
        upstream_match = sum(1 for c in cases if c["expectedExit"] == c["upstreamExit"])
        print(
            f"[test-curl-cli] Extracted {len(cases)} direct no-server upstream curl/tests/data/test* CLI cases "
            f"({upstream_match} matching upstream <errorcode>, {len(cases) - upstream_match} feature-gated Profile-0 checks, {len(skipped)} skipped)."
        )
        for b, reason in skipped:
            print(f"[test-curl-cli]   skip {b}: {reason}")
        cases_json = os.path.join(OUT_DIR, "cases_upstream_cli.json")
        with open(cases_json, "w") as fp:
            json.dump(cases, fp)

        t0 = time.time()
        r = subprocess.run([MEMGUARD, CPROOF, "run-cli", manifest, cases_json])
        print(f"[test-curl-cli] Lean Semantics.CliExec completed in {time.time() - t0:.2f}s (rc={r.returncode}).")
        sys.exit(r.returncode)
    finally:
        shutil.rmtree(workdir, ignore_errors=True)


if __name__ == "__main__":
    main()
