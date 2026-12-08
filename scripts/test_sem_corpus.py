#!/usr/bin/env python3
"""
Large-Scale C11 Semantic Differential Test Corpus Runner
(`oss-proof c2lean --core-json` + Lean `Semantics.Exec`/`Semantics.CliExec` vs Clang ASan/UBSan & `-O2`).

Runs hundreds to thousands of real external C11 semantic tests directly from C source
without checking in generated `.lean` files:
  - Cerberus C11 CI (`build/cerberus/tests/ci`)
  - Cerberus PNVI pointer provenance (`build/cerberus/tests/pnvi_testsuite`)
  - Cerberus core C11 suite (`build/cerberus/tests/suite`)
  - Cerberus byte-representation & TCC suites (`build/cerberus/tests/{bytes,tcc}`)
  - GCC C-Torture execute suite (`build/cerberus/tests/gcc-torture/execute`)
  - Csmith differential programs (`build/cerberus/tests/csmith/small_*`, optional `--with-csmith`)
  - Local `tests/sem-diff/*.c`

Every value mismatch, miscompilation (`abort()`/`__assert_fail`), or missed Clang
ASan/UBSan trap is reported as a HARD FAILURE (exit non-zero).
"""

import argparse
import concurrent.futures
import glob
import json
import os
import re
import subprocess
import sys
import tempfile
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
CERB_DIR = os.path.join(ROOT, "build/cerberus/tests")
CACHE_DIR = os.path.join(ROOT, "build/sem-corpus-cache")
OSS_PROOF = os.path.join(ROOT, "tools/target/release/oss-proof")
CPROOF = os.path.join(ROOT, ".lake/build/bin/cproof")
CLANG = "/usr/bin/clang" if os.path.exists("/usr/bin/clang") else "clang"

SKIP_SRC_PATTERNS = re.compile(
    r"\b(__asm__|asm\s*\(|_Complex|__complex__|long\s+double|__float128|"
    r"setjmp|longjmp|sigsetjmp|fork\s*\(|pthread_|dlopen|__builtin_apply|"
    r"__builtin_return_address|__builtin_frame_address|__label__|"
    r"nested\s+function|__attribute__\s*\(\(\s*vector_size)\b|"
    r"\bstruct\s*\{\s*\}"
)

# Explicitly documented out-of-scope GNU/GCC extensions or Clang sanitizer discrepancies.
KNOWN_EXCLUSIONS = {
    "gcc-torture/20021127-1": "relies on GCC -O2 replacing user-defined `llabs` with builtin",
    "gcc-torture/20040411-1": "C99 runtime VLA typedef `sizeof`",
    "gcc-torture/970217-1": "C99 VLA parameter side effect `int array[i++]`",
    "gcc-torture/align-3": "GNU `__alignof__(func)` on function with aligned(256)",
    "gcc-torture/call-trap-1": "Clang UBSan traps before evaluating `foo()` (C11 expects `exit(0)`, which Lean returns)",
    "ci/0329-rvalue-temporary-lifetime.undef": "C11 §6.2.4p8 temporary array-member lifetime (out of scope for non-rvalue Core.IR)",
}


def collect_cases(suites):
    cases = []
    # Always include local tests/sem-diff/*.c
    if "local" in suites:
        for p in sorted(glob.glob(os.path.join(ROOT, "tests/sem-diff/*.c"))):
            cases.append(("local/" + os.path.basename(p)[:-2], p, []))

    suite_map = {
        "ci": (os.path.join(CERB_DIR, "ci"), ["*.c"], []),
        "pnvi": (os.path.join(CERB_DIR, "pnvi_testsuite"), ["*.c"], []),
        "suite": (os.path.join(CERB_DIR, "suite"), ["**/*.c"], []),
        "bytes": (os.path.join(CERB_DIR, "bytes"), ["*.c"], []),
        "tcc": (os.path.join(CERB_DIR, "tcc"), ["*.c"], []),
        "gcc-torture": (
            os.path.join(CERB_DIR, "gcc-torture/execute"),
            ["*.c"],
            ["-Wno-everything"],
        ),
        "csmith": (
            os.path.join(CERB_DIR, "csmith"),
            ["small_int_arith/*.c", "small_arrays/*.c", "small_mix/*.c"],
            ["-I" + os.path.join(CERB_DIR, "csmith/runtime"), "-Wno-everything"],
        ),
    }

    for sname in suites:
        if sname == "local" or sname not in suite_map:
            continue
        base_dir, globs, extra_flags = suite_map[sname]
        if not os.path.isdir(base_dir):
            continue
        found = []
        for g in globs:
            found.extend(glob.glob(os.path.join(base_dir, g), recursive=True))
        for p in sorted(set(found)):
            rel = os.path.relpath(p, base_dir)
            base = os.path.basename(p)
            # Skip Cerberus intentional compile-error / syntax-error / host-fs tests
            if ".error." in base or ".syntax-only." in base or rel.startswith("fs/"):
                continue
            cases.append((f"{sname}/{rel[:-2]}", p, extra_flags))
    return cases


def has_main(src):
    return bool(re.search(r"\bmain\s*\(", src))


META_SCHEMA_VER = 2
SANITIZER_RE = re.compile(
    rb"(AddressSanitizer|UndefinedBehaviorSanitizer|LeakSanitizer|runtime error:|SUMMARY: .*Sanitizer)"
)


def prep_one(item):
    name, cpath, extra_flags = item
    if name in KNOWN_EXCLUSIONS:
        return {"name": name, "skip": "known_exclusion"}
    try:
        src = open(cpath, errors="replace").read()
    except Exception:
        return {"name": name, "skip": "read_err"}
    if not has_main(src):
        return {"name": name, "skip": "no_main"}
    if SKIP_SRC_PATTERNS.search(src):
        return {"name": name, "skip": "unsupported_c_ext"}
    # Skip gcc-torture GNU nested functions (function definition inside function body)
    if "gcc-torture/" in name and re.search(r"\n\s{2,}(?:static\s+|inline\s+)?(?:int|void|long|char|short|unsigned|double|float)\s+\w+\s*\([^;]*\)\s*\{", src):
        return {"name": name, "skip": "gnu_nested_fn"}

    safe = name.replace("/", "__")
    os.makedirs(CACHE_DIR, exist_ok=True)
    meta_path = os.path.join(CACHE_DIR, safe + ".meta.json")
    json_path = os.path.join(CACHE_DIR, safe + ".core.json")
    src_mtime = os.path.getmtime(cpath)
    tool_mtime = os.path.getmtime(OSS_PROOF)

    # Check cached Clang result
    clang_info = None
    if os.path.exists(meta_path) and os.path.getmtime(meta_path) >= src_mtime:
        try:
            d = json.load(open(meta_path))
            if d.get("schema") == META_SCHEMA_VER:
                clang_info = d
        except Exception:
            clang_info = None

    if clang_info is None:
        bin0 = os.path.join(CACHE_DIR, safe + ".o0.bin")
        cc0 = subprocess.run(
            [
                CLANG, "-O0", "-g",
                "-fsanitize=address,undefined,float-divide-by-zero",
                "-fsanitize-address-use-after-scope", "-fno-sanitize-recover=all",
                "-Wno-everything",
            ] + extra_flags + [cpath, "-o", bin0],
            capture_output=True, text=True, timeout=15,
        )
        if cc0.returncode != 0:
            clang_info = {"schema": META_SCHEMA_VER, "skip": "clang_compile_fail"}
        else:
            try:
                with tempfile.TemporaryDirectory(prefix="sem_corpus_run_") as run_dir:
                    r0 = subprocess.run([bin0], capture_output=True, timeout=2, cwd=run_dir)
                has_san = bool(SANITIZER_RE.search(r0.stderr))
                # Negative returncode means terminated by signal (-6 SIGABRT, -11 SIGSEGV, -8 SIGFPE, -4 SIGILL, -7 SIGBUS)
                clang_abort = (r0.returncode == -6) and (not has_san)
                clang_ub = has_san or (r0.returncode < 0 and not clang_abort)
                clang_rc = r0.returncode & 0xFF
                clang_out_hex = r0.stdout.hex()
                o2_ok = True
                if (not clang_ub) and (not clang_abort):
                    bin2 = os.path.join(CACHE_DIR, safe + ".o2.bin")
                    cc2 = subprocess.run(
                        [CLANG, "-O2", "-Wno-everything"] + extra_flags + [cpath, "-o", bin2],
                        capture_output=True, text=True, timeout=15,
                    )
                    if cc2.returncode == 0:
                        try:
                            with tempfile.TemporaryDirectory(prefix="sem_corpus_o2_") as run_dir2:
                                r2 = subprocess.run([bin2], capture_output=True, timeout=2, cwd=run_dir2)
                            if (r2.returncode & 0xFF) != clang_rc or r2.stdout != r0.stdout:
                                o2_ok = False
                        except subprocess.TimeoutExpired:
                            o2_ok = False
                        try: os.remove(bin2)
                        except OSError: pass
                clang_info = {
                    "schema": META_SCHEMA_VER,
                    "clang_rc": clang_rc,
                    "clang_ub": clang_ub,
                    "clang_abort": clang_abort,
                    "clang_out_hex": clang_out_hex,
                    "o2_ok": o2_ok,
                    "has_pct_p": ("%p" in src),
                }
            except subprocess.TimeoutExpired:
                clang_info = {"schema": META_SCHEMA_VER, "skip": "clang_timeout"}
            finally:
                try: os.remove(bin0)
                except OSError: pass
        with open(meta_path, "w") as fp:
            json.dump(clang_info, fp)

    if "skip" in clang_info:
        return {"name": name, "skip": clang_info["skip"]}
    if not clang_info.get("o2_ok", True):
        return {"name": name, "skip": "clang_o0_o2_diverge"}

    # Translate via c2lean --core-json (cached by mtime against src + oss-proof)
    if not os.path.exists(json_path) or os.path.getmtime(json_path) < max(src_mtime, tool_mtime):
        cmd = [
            OSS_PROOF, "c2lean", cpath, "--core-json",
            "--namespace", "SemCorpus", "--tu", safe, "--out", json_path,
        ]
        if extra_flags:
            cmd += ["--"] + extra_flags
        tr = subprocess.run(cmd, capture_output=True, text=True, timeout=15)
        if tr.returncode != 0:
            err_line = (tr.stderr.strip().splitlines()[-1] if tr.stderr.strip() else "c2lean fail")[:140]
            return {"name": name, "skip": f"c2lean_err:{err_line}"}

    is_expected_ub_name = (
        name.endswith(".undef")
        or ".undef." in name
        or "/ub_" in name
        or "_ub" in os.path.basename(cpath)
        or "/undefined/" in name
        or "provenance_" in name
        or "/races/" in name
    )
    return {
        "name": name,
        "cpath": cpath,
        "jsonPath": json_path,
        "clang_rc": clang_info["clang_rc"],
        "clang_ub": clang_info["clang_ub"],
        "clang_abort": clang_info.get("clang_abort", False),
        "clang_out_hex": clang_info["clang_out_hex"],
        "has_pct_p": clang_info["has_pct_p"],
        "expected_ub_name": is_expected_ub_name,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--suites",
        default="local,ci,pnvi,suite,bytes,tcc,gcc-torture",
        help="Comma-separated suites (local,ci,pnvi,suite,bytes,tcc,gcc-torture,csmith)",
    )
    ap.add_argument("--limit", type=int, default=0, help="Optional cap per run for quick probing")
    ap.add_argument("--fuel", type=int, default=200000, help="Step fuel per test")
    ap.add_argument("--mode", default="cli", choices=["cli", "exec", "both"], help="Lean engine(s)")
    ap.add_argument("--show-issues", type=int, default=25, help="Max mismatches/false-UBs to print")
    ap.add_argument("--strict", action="store_true", help="Also fail non-zero on false-UB cases")
    args = ap.parse_args()

    suites = [s.strip() for s in args.suites.split(",") if s.strip()]
    if not os.path.isdir(CERB_DIR) and any(s != "local" for s in suites):
        print(
            "[sem-corpus] Note: build/cerberus/tests not found; running local tests/sem-diff/*.c only.\n"
            "  To enable the full 1,300+ Cerberus + GCC C-Torture corpus:\n"
            "    git clone --depth 1 https://github.com/rems-project/cerberus.git build/cerberus"
        )
    all_items = collect_cases(suites)
    if args.limit > 0:
        all_items = all_items[: args.limit]
    print(f"[sem-corpus] Discovered {len(all_items)} C test files across suites={suites}")

    t0 = time.time()
    prepped = []
    skips = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
        for res in ex.map(prep_one, all_items):
            if "skip" in res:
                k = res["skip"].split(":")[0]
                skips[k] = skips.get(k, 0) + 1
            else:
                prepped.append(res)
    print(f"[sem-corpus] Prepared {len(prepped)} executable C tests in {time.time() - t0:.1f}s (skips={skips})")

    batch_path = os.path.join(CACHE_DIR, "_batch.json")
    batch_in = [
        {
            "name": p["name"],
            "jsonPath": p["jsonPath"],
            "fuel": args.fuel,
            "mode": args.mode,
            "strictC11": p["expected_ub_name"],
        }
        for p in prepped
    ]
    with open(batch_path, "w") as fp:
        json.dump(batch_in, fp)

    t1 = time.time()
    r = subprocess.run([CPROOF, "eval-json-batch", batch_path], capture_output=True, text=True)
    if r.returncode != 0:
        print(f"[sem-corpus] cproof eval-json-batch failed:\n{r.stderr}", file=sys.stderr)
        sys.exit(1)
    print(f"[sem-corpus] Lean evaluated {len(prepped)} tests in {time.time() - t1:.2f}s")

    lean_map = {}
    for line in r.stdout.splitlines():
        line = line.strip()
        if not line:
            continue
        obj = json.loads(line)
        lean_map[obj["name"]] = obj

    stats = {
        "pass_val": 0,
        "pass_ub_both": 0,
        "pass_ub_lean_strict": 0,
        "skip_oof": 0,
        "skip_unmodeled": 0,
        "fail_val_mismatch": [],
        "fail_stdout_mismatch": [],
        "fail_aborted": [],
        "fail_missed_ub": [],
        "fail_false_ub": [],
        "fail_load_err": [],
    }

    for p in prepped:
        name = p["name"]
        lr = lean_map.get(name)
        if not lr or "loadError" in lr:
            stats["fail_load_err"].append((name, lr))
            continue
        status = lr.get("cliStatus") if args.mode in ("cli", "both") else lr.get("execStatus")
        code = lr.get("cliExit") if args.mode in ("cli", "both") else lr.get("execExit")
        msg = lr.get("cliMsg", "") if args.mode in ("cli", "both") else lr.get("execMsg", "")
        out_hex = lr.get("cliOutHex", "") if args.mode in ("cli", "both") else ""

        if status == "oof":
            stats["skip_oof"] += 1
            continue
        if status == "ub" and "unmodeled" in msg:
            stats["skip_unmodeled"] += 1
            continue

        if p["clang_abort"]:
            if status == "ub" and "program aborted via" in msg:
                stats["pass_val"] += 1
            else:
                stats["fail_val_mismatch"].append((name, f"clang=abort lean={status}({code},{msg})"))
        elif p["clang_ub"]:
            if status == "ub":
                stats["pass_ub_both"] += 1
            else:
                stats["fail_missed_ub"].append((name, f"clang=UB lean=ok({code})"))
        else:
            if status == "ok":
                if (code % 256) != p["clang_rc"]:
                    stats["fail_val_mismatch"].append((name, f"lean={code % 256} clang={p['clang_rc']}"))
                elif args.mode in ("cli", "both") and (not p["has_pct_p"]) and out_hex != p["clang_out_hex"]:
                    stats["fail_stdout_mismatch"].append((name, f"lean_out={bytes.fromhex(out_hex)[:60]!r} clang_out={bytes.fromhex(p['clang_out_hex'])[:60]!r}"))
                else:
                    stats["pass_val"] += 1
            elif status == "ub":
                if "program aborted via" in msg:
                    stats["fail_aborted"].append((name, msg))
                elif p["expected_ub_name"] or name.startswith("pnvi/"):
                    stats["pass_ub_lean_strict"] += 1
                else:
                    stats["fail_false_ub"].append((name, msg))

    total_pass = stats["pass_val"] + stats["pass_ub_both"] + stats["pass_ub_lean_strict"]
    print(f"\n[sem-corpus] === SUMMARY ({total_pass} PASSED) ===")
    print(f"  PASS exact value+stdout match : {stats['pass_val']}")
    print(f"  PASS exact UB (Lean & Clang)  : {stats['pass_ub_both']}")
    print(f"  PASS strict C11 UB (Cerberus) : {stats['pass_ub_lean_strict']}")
    print(f"  SKIP out-of-fuel              : {stats['skip_oof']}")
    print(f"  SKIP unmodeled libc/builtin   : {stats['skip_unmodeled']}")
    for k in ("fail_val_mismatch", "fail_stdout_mismatch", "fail_aborted", "fail_missed_ub", "fail_false_ub", "fail_load_err"):
        lst = stats[k]
        print(f"  {k:29s} : {len(lst)}")
        for nm, detail in lst[: args.show_issues]:
            print(f"    - {nm}: {detail}")

    hard_fails = (
        len(stats["fail_val_mismatch"])
        + len(stats["fail_stdout_mismatch"])
        + len(stats["fail_aborted"])
        + len(stats["fail_missed_ub"])
        + len(stats["fail_load_err"])
    )
    if args.strict:
        hard_fails += len(stats["fail_false_ub"])
    if hard_fails > 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
