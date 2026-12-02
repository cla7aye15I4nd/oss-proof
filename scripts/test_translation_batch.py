#!/usr/bin/env python3
"""Comprehensive unit tests for sharding, duplicate-member disambiguation,
content-addressed caching, and CI workflow wiring in `scripts/translation_batch.py`."""

from __future__ import annotations

import csv
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest import mock

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parent))
import shard_translation as st  # noqa: E402
from test_shard_translation import build_ar_bytes  # noqa: E402
import translation_batch as tb  # noqa: E402
import translation_report as tr  # noqa: E402


def _find_cc() -> str | None:
    return shutil.which("clang-18") or shutil.which("clang") or shutil.which("gcc") or shutil.which("cc")


def _compile_c(cc: str, src: Path, obj: Path, cwd: Path, extra_flags: list[str] | None = None) -> list[str]:
    flags = list(extra_flags or ["-O2"])
    rel_src = str(src.relative_to(cwd)) if src.is_relative_to(cwd) else str(src)
    rel_obj = str(obj.relative_to(cwd)) if obj.is_relative_to(cwd) else str(obj)
    argv = [cc, "-c", *flags, rel_src, "-o", rel_obj]
    subprocess.run(argv, cwd=cwd, check=True)
    return argv


class _MockPipeline:
    """Lightweight deterministic mock for Rust `c2lean` and `lake env lean` that still
    compiles real emitted C with the real C compiler in `compare()`."""

    def __init__(
        self,
        *,
        fail_gen_units: set[str] | None = None,
        fail_emit_units: set[str] | None = None,
        mismatch_units: set[str] | None = None,
        emit_companion_header: bool = False,
    ) -> None:
        self.fail_gen_units = set(fail_gen_units or ())
        self.fail_emit_units = set(fail_emit_units or ())
        self.mismatch_units = set(mismatch_units or ())
        self.emit_companion_header = emit_companion_header
        self.gen_calls: list[str] = []
        self.emit_calls: list[str] = []
        self.lean_build_calls = 0

    def fake_invoke(self, cmd, cwd, log, timeout):
        cmd_strs = [str(c) for c in cmd]
        log.parent.mkdir(parents=True, exist_ok=True)
        # 1. Mock Rust `oss-proof c2lean` invocation
        if len(cmd_strs) >= 2 and Path(cmd_strs[0]).name == "oss-proof" and cmd_strs[1] == "c2lean":
            out_path = Path(cmd_strs[cmd_strs.index("--out") + 1])
            idx_path = Path(cmd_strs[cmd_strs.index("--function-index") + 1])
            ns = cmd_strs[cmd_strs.index("--namespace") + 1]
            c_name = cmd_strs[cmd_strs.index("--c-name") + 1]
            sep = cmd_strs.index("--")
            input_arg = cmd_strs[sep - 1]
            self.gen_calls.append(c_name)
            if c_name in self.fail_gen_units:
                log.write_text("ValueError: simulated generate failure\n", encoding="utf-8")
                return "simulated generate failure"
            src_text = (Path(cwd) / input_arg).read_text(encoding="utf-8")
            # Encode original C text inside a deterministic mock Lean module
            lean_body = (
                f"namespace {ns}\n"
                f'c_tu_begin "{c_name}"\n'
                f"-- C_SOURCE_JSON:{json.dumps(src_text)}\n"
                f"end {ns}\n"
            )
            out_path.write_text(lean_body, encoding="utf-8")
            idx_path.write_text(json.dumps([[c_name, "fn_mock", 1, 1]]), encoding="utf-8")
            log.write_text("ok\n", encoding="utf-8")
            return None

        # 2. Mock `lake env lean ... Emit.lean` invocation
        if len(cmd_strs) >= 3 and cmd_strs[0] == "lake" and cmd_strs[1] == "env" and cmd_strs[2] == "lean":
            runner = Path(cmd_strs[-1])
            work = runner.parent
            runner_text = runner.read_text(encoding="utf-8")
            unit_name = ""
            src_text = ""
            for line in runner_text.splitlines():
                if line.startswith('c_tu_begin "') and line.endswith('"'):
                    unit_name = line[len('c_tu_begin "') : -1]
                elif line.startswith("-- C_SOURCE_JSON:"):
                    src_text = json.loads(line[len("-- C_SOURCE_JSON:") :])
            self.emit_calls.append(unit_name)
            if unit_name in self.fail_emit_units:
                log.write_text("Emit.lean:1:0: error: simulated elaboration failure\n", encoding="utf-8")
                return "simulated elaboration failure"
            # Determine destination .c filename from the runner script
            dest_line = next(l for l in runner_text.splitlines() if "let dest : System.FilePath :=" in l)
            dest = Path(json.loads(dest_line.split(":=", 1)[1].strip()))
            if unit_name in self.mismatch_units:
                src_text = src_text + "\nint extra_mismatch_symbol_for_test(void) { return 999; }\n"
            if self.emit_companion_header:
                hdr_name = "mock_inline_helper.h"
                (work / hdr_name).write_text("/* companion header */\nstatic inline int mock_id(int v) { return v; }\n", encoding="utf-8")
                src_text = f'#include "{hdr_name}"\n' + src_text
            dest.write_text(src_text, encoding="utf-8")
            (work / "names.txt").write_text("fn_mock\n", encoding="utf-8")
            log.write_text("ok\n", encoding="utf-8")
            return None

        # 3. Real compiler invocation during `compare()`
        return tb._real_invoke_for_test(cmd, cwd, log, timeout)

    def fake_lean_builder(self, project):
        def ensure():
            self.lean_build_calls += 1

        return ensure


tb._real_invoke_for_test = tb.invoke


def _make_fake_frontend(path: Path) -> Path:
    path.mkdir(parents=True, exist_ok=True)
    binary = path / "oss-proof"
    binary.write_text("#!/bin/sh\n# mock oss-proof\n", encoding="utf-8")
    binary.chmod(0o755)
    return path


class TestDuplicateArchiveMemberDisambiguation(unittest.TestCase):
    def test_krb5_cmac_and_openldap_version_duplicates_end_to_end(self) -> None:
        cc = _find_cc()
        if not cc:
            self.skipTest("no C compiler available")

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            src = root / "src"
            bld = root / "build"
            (src / "builtin").mkdir(parents=True)
            (src / "openssl").mkdir(parents=True)
            (src / "liblber").mkdir(parents=True)
            (src / "libldap").mkdir(parents=True)
            bld.mkdir(parents=True)

            files = [
                (src / "builtin" / "cmac.c", bld / "builtin_dir", "cmac.o", "int krb5_cmac_builtin(int x) { return x + 1; }\n"),
                (src / "openssl" / "cmac.c", bld / "openssl_dir", "cmac.o", "int krb5_cmac_openssl(int x) { return x * 3 + 7; }\n"),
                (src / "liblber" / "version.c", bld / "liblber_dir", "version.o", "int lber_ver(void) { return 101; }\n"),
                (src / "libldap" / "version.c", bld / "libldap_dir", "version.o", "int ldap_ver(void) { return 202; }\n"),
            ]
            db_entries = []
            objs: list[Path] = []
            for c_path, obj_dir, obj_name, code in files:
                c_path.write_text(code, encoding="utf-8")
                obj_dir.mkdir(parents=True)
                o_path = obj_dir / obj_name
                argv = _compile_c(cc, c_path, o_path, obj_dir)
                db_entries.append({"directory": str(obj_dir), "file": str(c_path), "arguments": argv})
                objs.append(o_path)

            # Archive 1 contains TWO `cmac.o` members (like krb5 libk5crypto.a)
            # Archive 2 contains TWO `version.o` members (like openldap duplicate version.o) + another `cmac.o`
            a1 = bld / "libk5crypto.a"
            a2 = bld / "libldap.a"
            a1.write_bytes(build_ar_bytes([("cmac.o", objs[0].read_bytes()), ("cmac.o", objs[1].read_bytes())]))
            a2.write_bytes(
                build_ar_bytes(
                    [
                        ("version.o", objs[2].read_bytes()),
                        ("version.o", objs[3].read_bytes()),
                        ("cmac.o", objs[1].read_bytes()),
                    ]
                )
            )
            db = bld / "compile_commands.json"
            db.write_text(json.dumps(db_entries), encoding="utf-8")
            build_json = bld / "build.json"
            build_json.write_text(
                json.dumps(
                    {
                        "project": "dup_test",
                        "source": str(src),
                        "database": str(db),
                        "archives": [str(a1), str(a2)],
                    }
                ),
                encoding="utf-8",
            )

            frontend = _make_fake_frontend(root / "frontend")
            out = root / "results"
            pipeline = _MockPipeline()

            with mock.patch.object(tb, "verify_frontend", return_value="tree_dup_test"), \
                 mock.patch.object(tb, "invoke", side_effect=pipeline.fake_invoke), \
                 mock.patch.object(tb, "_make_lean_builder", side_effect=pipeline.fake_lean_builder), \
                 mock.patch.object(shutil, "which", return_value="/usr/bin/lake"):
                tb.main(["run", "--build", str(build_json), "--frontend", str(frontend), "--out", str(out), "--jobs", "2"])

            inv = json.loads((out / "inventory.json").read_text(encoding="utf-8"))
            self.assertEqual(len(inv["units"]), 5)
            for u in inv["units"]:
                self.assertNotIn("issue", u)
            self.assertEqual(
                [u["canonical_key"] for u in inv["units"]],
                [
                    "build/libk5crypto.a::cmac.o#0",
                    "build/libk5crypto.a::cmac.o#1",
                    "build/libldap.a::version.o#0",
                    "build/libldap.a::version.o#1",
                    "build/libldap.a::cmac.o",
                ],
            )
            # Distinct Lean namespaces for every duplicate member
            namespaces = [tb.namespace(inv, u) for u in inv["units"]]
            self.assertEqual(len(set(namespaces)), 5)

            summary = json.loads((out / "frontend" / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(summary["total"], 5)
            self.assertEqual(summary["generated"], 5)
            self.assertEqual(summary["elaborated"], 5)
            self.assertEqual(summary["matched"], 5)

            # Verify translation_report.stable_members handles duplicate basenames cleanly (no identity_ambiguous!)
            with (out / "frontend" / "coverage.tsv").open(encoding="utf-8") as f:
                rows = list(csv.DictReader(f, delimiter="\t"))
            members, err = tr.stable_members(rows)
            self.assertIsNone(err)
            self.assertEqual(len(members), 5)

            # Verify translation_report.summarize() with --previous cleanly compares duplicate-member projects
            metrics_cur = root / "metrics_cur" / "translation-metrics-dup_test" / "frontend"
            metrics_prev = root / "metrics_prev" / "translation-metrics-dup_test" / "frontend"
            metrics_cur.mkdir(parents=True)
            metrics_prev.mkdir(parents=True)
            for name in ("coverage.tsv", "summary.json"):
                shutil.copy2(out / "frontend" / name, metrics_cur / name)
                shutil.copy2(out / "frontend" / name, metrics_prev / name)
            cov_out = root / "coverage_report"
            tr.summarize(root / "metrics_cur", cov_out, ["dup_test"], previous=root / "metrics_prev")
            cov_json = json.loads((cov_out / "coverage.json").read_text(encoding="utf-8"))
            self.assertEqual(cov_json["comparison"]["frontend"]["dup_test"]["status"], "compared")
            self.assertEqual(cov_json["comparison"]["frontend"]["dup_test"]["shared_members"], 5)


class TestShardingAndMergeRoundTrip(unittest.TestCase):
    def _build_synthetic_project(self, root: Path, cc: str, unit_count: int = 20, real_ar: bool = False) -> Path:
        src = root / "src"
        bld = root / "build"
        bld.mkdir(parents=True)
        dirs = ["crypto/aes", "crypto/sha", "crypto/bn", "ssl/record"]
        db_entries = []
        arch1_objs: list[tuple[str, Path]] = []
        arch2_objs: list[tuple[str, Path]] = []

        for i in range(unit_count):
            sub = dirs[i % len(dirs)]
            (src / sub).mkdir(parents=True, exist_ok=True)
            obj_dir = bld / f"obj_{i:02d}"
            obj_dir.mkdir(parents=True)
            # Include a duplicate basename `cmac.o` in arch1 when unit_count >= 4
            if i in (0, 1) and unit_count >= 4 and not real_ar:
                stem = "cmac"
                c_path = src / sub / f"cmac_{i}.c"
                o_name = "cmac.o"
            else:
                stem = f"unit_{i:02d}"
                c_path = src / sub / f"{stem}.c"
                o_name = f"{stem}.o"
            body = f"int fn_{i}(int x) {{ return x + {i * 17 + 3}; }}\n" + ("/* pad */\n" * (i * 5))
            c_path.write_text(body, encoding="utf-8")
            o_path = obj_dir / o_name
            argv = _compile_c(cc, c_path, o_path, obj_dir)
            db_entries.append({"directory": str(obj_dir), "file": str(c_path), "arguments": argv})
            if sub.startswith("ssl"):
                arch2_objs.append((o_name, o_path))
            else:
                arch1_objs.append((o_name, o_path))

        archives: list[Path] = []
        for idx, (aname, items) in enumerate([("libcrypto.a", arch1_objs), ("libssl.a", arch2_objs)]):
            if not items:
                continue
            apath = bld / aname
            if real_ar:
                subprocess.run(["ar", "qc", str(apath), *(str(p) for _, p in items)], check=True)
                subprocess.run(["ranlib", str(apath)], check=True)
            else:
                apath.write_bytes(build_ar_bytes([(name, p.read_bytes()) for name, p in items]))
            archives.append(apath)

        db = bld / "compile_commands.json"
        db.write_text(json.dumps(db_entries), encoding="utf-8")
        build_json = bld / "build.json"
        build_json.write_text(
            json.dumps(
                {
                    "project": "synthetic_openssl",
                    "source": str(src),
                    "database": str(db),
                    "archives": [str(a) for a in archives],
                }
            ),
            encoding="utf-8",
        )
        return build_json

    def test_8_way_sharding_and_merge_equals_unsharded_identically(self) -> None:
        cc = _find_cc()
        if not cc:
            self.skipTest("no C compiler available")

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            build_json = self._build_synthetic_project(root, cc, unit_count=20, real_ar=False)
            frontend = _make_fake_frontend(root / "frontend")

            # Inject failures across all stages so failures ranking & counts are exercised identically!
            pipeline = _MockPipeline(
                fail_gen_units={"crypto/bn/unit_02.c"},
                fail_emit_units={"ssl/record/unit_03.c", "crypto/bn/unit_06.c"},
                mismatch_units={"crypto/aes/unit_04.c"},
            )

            with mock.patch.object(tb, "verify_frontend", return_value="tree_shard_rt"), \
                 mock.patch.object(tb, "invoke", side_effect=pipeline.fake_invoke), \
                 mock.patch.object(tb, "_make_lean_builder", side_effect=pipeline.fake_lean_builder), \
                 mock.patch.object(shutil, "which", return_value="/usr/bin/lake"):
                # 1. Unsharded reference run (both frontend and proof)
                unsharded_out = root / "unsharded"
                tb.main(["run", "--build", str(build_json), "--frontend", str(frontend), "--out", str(unsharded_out), "--jobs", "2"])
                tb.main(["emit", "--engine", "proof", "--frontend", str(frontend), "--out", str(unsharded_out), "--jobs", "2"])
                tb.main(["compare", "--engine", "proof", "--frontend", str(frontend), "--out", str(unsharded_out), "--jobs", "2"])

                # 2. 8-way sharded runs
                shards_root = root / "shards"
                for k in range(8):
                    s_out = shards_root / f"shard-{k}"
                    tb.main([
                        "run", "--build", str(build_json), "--frontend", str(frontend),
                        "--out", str(s_out), "--jobs", "2",
                        "--shard-index", str(k), "--shard-count", "8",
                    ])
                    tb.main(["emit", "--engine", "proof", "--frontend", str(frontend), "--out", str(s_out), "--jobs", "2"])
                    tb.main(["compare", "--engine", "proof", "--frontend", str(frontend), "--out", str(s_out), "--jobs", "2"])

            # 3. Merge all 8 shards via `--all-engines`
            merged_out = root / "merged"
            tb.main([
                "merge-shards",
                "--shards-glob", str(shards_root / "shard-*"),
                "--all-engines",
                "--expected-shards", "8",
                "--out", str(merged_out),
            ])

            for eng in ("frontend", "proof"):
                u_sum = json.loads((unsharded_out / eng / "summary.json").read_text(encoding="utf-8"))
                m_sum = json.loads((merged_out / eng / "summary.json").read_text(encoding="utf-8"))
                self.assertEqual(m_sum, u_sum)
                self.assertEqual(
                    (merged_out / eng / "coverage.tsv").read_text(encoding="utf-8"),
                    (unsharded_out / eng / "coverage.tsv").read_text(encoding="utf-8"),
                )
                self.assertEqual(
                    (merged_out / eng / "summary.md").read_text(encoding="utf-8"),
                    (unsharded_out / eng / "summary.md").read_text(encoding="utf-8"),
                )

            # 4. Also test `--merge-metrics <glob> --out <json>` CLI shorthand (compact metrics only, like CI!)
            compact_root = root / "compact_ci"
            for k in range(8):
                dst = compact_root / f"translation-shard-metrics-synthetic_openssl-shard-{k}" / "frontend"
                dst.mkdir(parents=True)
                for fn in ("coverage.tsv", "summary.json"):
                    shutil.copy2(shards_root / f"shard-{k}" / "frontend" / fn, dst / fn)

            json_out = root / "merged_json" / "metrics.json"
            tb.main([
                "--merge-metrics",
                str(compact_root / "translation-shard-metrics-synthetic_openssl-shard-*" / "frontend" / "summary.json"),
                "--out",
                str(json_out),
            ])
            u_fe = json.loads((unsharded_out / "frontend" / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(json.loads(json_out.read_text(encoding="utf-8")), u_fe)

            # 5. Error checks: missing shard, duplicate shard, wrong expected-shards
            with self.assertRaises(ValueError):
                tb.merge_shards(
                    [shards_root / f"shard-{k}" for k in range(7)],
                    "frontend",
                    root / "bad_missing",
                )
            with self.assertRaises(ValueError):
                tb.merge_shards(
                    [shards_root / "shard-0", shards_root / "shard-0"],
                    "frontend",
                    root / "bad_dup",
                )
            with self.assertRaises(ValueError):
                tb.merge_shards(
                    [shards_root / f"shard-{k}" for k in range(8)],
                    "frontend",
                    root / "bad_expected",
                    expected_shards=4,
                )

    def test_all_passing_real_ar_archive_rebuild_and_empty_shards(self) -> None:
        cc = _find_cc()
        if not cc or not shutil.which("ar") or not shutil.which("ranlib"):
            self.skipTest("requires C compiler, ar, and ranlib")

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            # Only 3 units across 8 shards -> 5 shards are empty!
            build_json = self._build_synthetic_project(root, cc, unit_count=3, real_ar=True)
            frontend = _make_fake_frontend(root / "frontend")
            pipeline = _MockPipeline()

            with mock.patch.object(tb, "verify_frontend", return_value="tree_empty_shards"), \
                 mock.patch.object(tb, "invoke", side_effect=pipeline.fake_invoke), \
                 mock.patch.object(tb, "_make_lean_builder", side_effect=pipeline.fake_lean_builder), \
                 mock.patch.object(shutil, "which", return_value="/usr/bin/lake"):
                unsharded = root / "unsharded"
                tb.main(["run", "--build", str(build_json), "--frontend", str(frontend), "--out", str(unsharded), "--jobs", "2"])

                shards_dir = root / "shards"
                empty_count = 0
                for k in range(8):
                    s_out = shards_dir / f"s-{k}"
                    tb.main([
                        "run", "--build", str(build_json), "--frontend", str(frontend),
                        "--out", str(s_out), "--jobs", "2",
                        "--shard-index", str(k), "--shard-count", "8",
                    ])
                    s_sum = json.loads((s_out / "frontend" / "summary.json").read_text(encoding="utf-8"))
                    if s_sum["total"] == 0:
                        empty_count += 1
                self.assertEqual(empty_count, 5)

            merged = root / "merged"
            tb.main([
                "merge-shards",
                "--shards-glob", str(shards_dir / "s-*"),
                "--engine", "frontend",
                "--expected-shards", "8",
                "--out", str(merged),
            ])
            u_sum = json.loads((unsharded / "frontend" / "summary.json").read_text(encoding="utf-8"))
            m_sum = json.loads((merged / "frontend" / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(m_sum, u_sum)
            # Verify archive itself was rebuilt and matched identically!
            for a_info in m_sum["archives"].values():
                self.assertTrue(a_info["matched"])
                self.assertIn("emitted_sha256", a_info)

    def test_sharded_expected_members_and_minimum_percent_thresholds(self) -> None:
        cc = _find_cc()
        if not cc:
            self.skipTest("no C compiler available")

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            src = root / "src"
            bld = root / "build"
            src.mkdir()
            bld.mkdir()

            # Use real lakefile.toml project `krb5` expected-members across 4 shards
            expected_names = ["auth_none", "auth_gss", "pmap_prot2", "svc_raw"]
            db_entries = []
            members = []
            for idx, stem in enumerate(expected_names):
                c_path = src / f"{stem}.c"
                c_path.write_text(f"int {stem}_fn(int x) {{ return x + {idx + 1}; }}\n", encoding="utf-8")
                o_path = bld / f"{stem}.o"
                argv = _compile_c(cc, c_path, o_path, bld)
                db_entries.append({"directory": str(bld), "file": str(c_path), "arguments": argv})
                members.append((f"{stem}.o", o_path.read_bytes()))

            arch = bld / "libgssrpc.a"
            arch.write_bytes(build_ar_bytes(members))
            db = bld / "compile_commands.json"
            db.write_text(json.dumps(db_entries), encoding="utf-8")
            build_json = bld / "build.json"
            build_json.write_text(
                json.dumps({"project": "krb5", "source": str(src), "database": str(db), "archives": [str(arch)]}),
                encoding="utf-8",
            )
            frontend = _make_fake_frontend(root / "frontend")

            # Passing case: each of 4 shards gets 1 of the 4 expected members; none fails prematurely
            pass_pipe = _MockPipeline()
            pass_shards = root / "pass_shards"
            with mock.patch.object(tb, "verify_frontend", return_value="tree_thresh"), \
                 mock.patch.object(tb, "invoke", side_effect=pass_pipe.fake_invoke), \
                 mock.patch.object(tb, "_make_lean_builder", side_effect=pass_pipe.fake_lean_builder), \
                 mock.patch.object(shutil, "which", return_value="/usr/bin/lake"):
                for k in range(4):
                    tb.main([
                        "run", "--build", str(build_json), "--frontend", str(frontend),
                        "--out", str(pass_shards / f"s{k}"), "--jobs", "1",
                        "--shard-index", str(k), "--shard-count", "4",
                    ])
            summary, _ = tb.merge_shards(
                [pass_shards / f"s{k}" for k in range(4)],
                "frontend",
                root / "merged_pass",
                expected_shards=4,
            )
            self.assertEqual(summary["missing_expected"], [])
            self.assertEqual(summary["matched"], 4)

            # Failing case: 1 expected member fails -> shards still emit metrics, merge-shards catches regression!
            fail_pipe = _MockPipeline(mismatch_units={"svc_raw.c"})
            fail_shards = root / "fail_shards"
            with mock.patch.object(tb, "verify_frontend", return_value="tree_thresh"), \
                 mock.patch.object(tb, "invoke", side_effect=fail_pipe.fake_invoke), \
                 mock.patch.object(tb, "_make_lean_builder", side_effect=fail_pipe.fake_lean_builder), \
                 mock.patch.object(shutil, "which", return_value="/usr/bin/lake"):
                for k in range(4):
                    tb.main([
                        "run", "--build", str(build_json), "--frontend", str(frontend),
                        "--out", str(fail_shards / f"s{k}"), "--jobs", "1",
                        "--shard-index", str(k), "--shard-count", "4",
                    ])
            with self.assertRaises(SystemExit) as ctx:
                tb.merge_shards(
                    [fail_shards / f"s{k}" for k in range(4)],
                    "frontend",
                    root / "merged_fail",
                    expected_shards=4,
                )
            self.assertIn("libgssrpc.a/svc_raw.o", str(ctx.exception))

            # Verify minimum-object-percent = 90 (ngtcp2) is deferred on partial shards and enforced on merge
            src2 = root / "src_ngtcp2"
            bld2 = root / "bld_ngtcp2"
            src2.mkdir()
            bld2.mkdir()
            db2 = []
            m2 = []
            for idx in range(10):
                c_p = src2 / f"u{idx}.c"
                c_p.write_text(f"int ngtcp2_u{idx}(int x) {{ return x + {idx + 5}; }}\n", encoding="utf-8")
                o_p = bld2 / f"u{idx}.o"
                argv = _compile_c(cc, c_p, o_p, bld2)
                db2.append({"directory": str(bld2), "file": str(c_p), "arguments": argv})
                m2.append((f"u{idx}.o", o_p.read_bytes()))
            a_ngtcp2 = bld2 / "libngtcp2.a"
            a_ngtcp2.write_bytes(build_ar_bytes(m2))
            db2_path = bld2 / "compile_commands.json"
            db2_path.write_text(json.dumps(db2), encoding="utf-8")
            bj2 = bld2 / "build.json"
            bj2.write_text(
                json.dumps({"project": "ngtcp2", "source": str(src2), "database": str(db2_path), "archives": [str(a_ngtcp2)]}),
                encoding="utf-8",
            )
            # 1 mismatch -> 9/10 = 90% overall, even though one shard is 4/5 = 80% (< 90%)!
            pipe90 = _MockPipeline(mismatch_units={"u0.c"})
            sh90 = root / "ngtcp2_90"
            with mock.patch.object(tb, "verify_frontend", return_value="tree_ngtcp2"), \
                 mock.patch.object(tb, "invoke", side_effect=pipe90.fake_invoke), \
                 mock.patch.object(tb, "_make_lean_builder", side_effect=pipe90.fake_lean_builder), \
                 mock.patch.object(shutil, "which", return_value="/usr/bin/lake"):
                for k in range(2):
                    tb.main([
                        "run", "--build", str(bj2), "--frontend", str(frontend),
                        "--out", str(sh90 / f"s{k}"), "--jobs", "1",
                        "--shard-index", str(k), "--shard-count", "2",
                    ])
            sum90, _ = tb.merge_shards([sh90 / "s0", sh90 / "s1"], "frontend", root / "ngtcp2_90_merged", expected_shards=2)
            self.assertEqual((sum90["matched"], sum90["total"], sum90["minimum_object_percent"]), (9, 10, 90))

            # 2 mismatches -> 8/10 = 80% < 90% -> merge-shards MUST fail!
            pipe80 = _MockPipeline(mismatch_units={"u0.c", "u1.c"})
            sh80 = root / "ngtcp2_80"
            with mock.patch.object(tb, "verify_frontend", return_value="tree_ngtcp2"), \
                 mock.patch.object(tb, "invoke", side_effect=pipe80.fake_invoke), \
                 mock.patch.object(tb, "_make_lean_builder", side_effect=pipe80.fake_lean_builder), \
                 mock.patch.object(shutil, "which", return_value="/usr/bin/lake"):
                for k in range(2):
                    tb.main([
                        "run", "--build", str(bj2), "--frontend", str(frontend),
                        "--out", str(sh80 / f"s{k}"), "--jobs", "1",
                        "--shard-index", str(k), "--shard-count", "2",
                    ])
            with self.assertRaises(SystemExit) as ctx2:
                tb.merge_shards([sh80 / "s0", sh80 / "s1"], "frontend", root / "ngtcp2_80_merged", expected_shards=2)
            self.assertIn("below 90%", str(ctx2.exception))

    def test_ci_separate_phase_cli_sequence_and_registered_compat(self) -> None:
        cc = _find_cc()
        if not cc:
            self.skipTest("no C compiler available")

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            build_json = self._build_synthetic_project(root, cc, unit_count=6, real_ar=False)
            frontend = _make_fake_frontend(root / "frontend")
            cache_dir = root / "cache"
            dsl_h = st.compute_dsl_hash(st.ROOT)

            # Verify translation_registered.py SimpleNamespace compatibility (no shard_* attrs)
            reg_tmp = root / "reg_tmp"
            reg_tmp.mkdir()
            reg_inv = tb.inventory(
                SimpleNamespace(build=build_json, database=None, source=None, archive=None, out=reg_tmp, ar="ar")
            )
            self.assertEqual(len(reg_inv["units"]), 6)
            self.assertNotIn("shard", reg_inv)

            # Verify exact CI step-by-step invocation order with flags before & after phase
            pipe = _MockPipeline()
            shards_dir = root / "ci_shards"
            with mock.patch.object(tb, "verify_frontend", return_value="tree_ci_seq"), \
                 mock.patch.object(tb, "invoke", side_effect=pipe.fake_invoke), \
                 mock.patch.object(tb, "_make_lean_builder", side_effect=pipe.fake_lean_builder):
                for k in range(2):
                    s_out = shards_dir / f"shard-{k}"
                    tb.main([
                        "inventory", "--frontend", str(frontend), "--out", str(s_out),
                        "--build", str(build_json), "--shard-index", str(k), "--shard-count", "2",
                    ])
                    # Conflicting shard-index on an already-sharded inventory must fail cleanly
                    with self.assertRaises(ValueError):
                        tb.main([
                            "generate", "--frontend", str(frontend), "--out", str(s_out),
                            "--shard-index", str(1 - k), "--shard-count", "2",
                        ])
                    tb.main([
                        "generate", "--frontend", str(frontend), "--out", str(s_out), "--jobs", "2",
                        "--cache-dir", str(cache_dir), "--dsl-hash", dsl_h,
                    ])
                    tb.main([
                        "--frontend", str(frontend), "--out", str(s_out), "--jobs", "2",
                        "emit", "--engine", "frontend", "--cache-dir", str(cache_dir), "--dsl-hash", dsl_h,
                    ])
                    tb.main([
                        "--frontend", str(frontend), "--out", str(s_out), "--jobs", "2",
                        "compare", "--engine", "frontend", "--export", str(s_out / "frontend" / "matched"),
                    ])
                    tb.main([
                        "--frontend", str(frontend), "--out", str(s_out), "--jobs", "2",
                        "emit", "--engine", "proof", "--cache-dir", str(cache_dir), "--dsl-hash", dsl_h,
                    ])
                    tb.main([
                        "--frontend", str(frontend), "--out", str(s_out), "--jobs", "2",
                        "compare", "--engine", "proof", "--export", str(s_out / "proof" / "matched"),
                    ])

            # Merge shards into exact translation_report layout and run summarize()
            metrics_root = root / "metrics"
            merged_proj = metrics_root / "translation-metrics-synthetic_openssl"
            tb.main([
                "merge-shards",
                "--shards-glob", str(shards_dir / "shard-*"),
                "--all-engines", "--expected-shards", "2",
                "--out", str(merged_proj),
            ])
            cov_out = root / "roadmap"
            tr.summarize(metrics_root, cov_out, ["synthetic_openssl"])
            cov_json = json.loads((cov_out / "coverage.json").read_text(encoding="utf-8"))
            self.assertEqual(cov_json["frontend"]["projects"]["synthetic_openssl"]["matched"], 6)
            self.assertEqual(cov_json["proof"]["projects"]["synthetic_openssl"]["matched"], 6)
            self.assertIsNone(cov_json["frontend"]["projects"]["synthetic_openssl"]["member_identity_error"])


class TestContentAddressedCache(unittest.TestCase):
    def _make_checkout(self, base: Path, cc: str, header_val: int = 7) -> Path:
        src = base / "src"
        bld = base / "build"
        src.mkdir(parents=True)
        bld.mkdir(parents=True)
        (src / "shared.h").write_text(f"#define SHARED_VAL {header_val}\n", encoding="utf-8")
        (src / "other.h").write_text("#define OTHER_VAL 11\n", encoding="utf-8")
        units_code = [
            ("a.c", '#include "shared.h"\nint fn_a(int x) { return x + SHARED_VAL; }\n'),
            ("b.c", '#include "other.h"\nint fn_b(int x) { return x + OTHER_VAL; }\n'),
            ("c.c", '#include "other.h"\nint fn_c(int x) { return x * OTHER_VAL; }\n'),
        ]
        db_entries = []
        ar_members = []
        # Include -Werror and -ffunction-sections to verify -E -P strips -Werror cleanly!
        cflags = ["-O2", "-Werror", "-ffunction-sections", f"-I{src}"]
        for name, code in units_code:
            c_path = src / name
            c_path.write_text(code, encoding="utf-8")
            o_name = name[:-2] + ".o"
            o_path = bld / o_name
            argv = _compile_c(cc, c_path, o_path, bld, extra_flags=cflags)
            db_entries.append({"directory": str(bld), "file": str(c_path), "arguments": argv})
            ar_members.append((o_name, o_path.read_bytes()))

        arch = bld / "libcachetest.a"
        arch.write_bytes(build_ar_bytes(ar_members))
        db = bld / "compile_commands.json"
        db.write_text(json.dumps(db_entries), encoding="utf-8")
        build_json = bld / "build.json"
        build_json.write_text(
            json.dumps(
                {
                    "project": "cache_test",
                    "source": str(src),
                    "database": str(db),
                    "archives": [str(arch)],
                }
            ),
            encoding="utf-8",
        )
        return build_json

    def test_cache_hit_miss_and_invalidation_on_c_rev_dsl_dialect(self) -> None:
        cc = _find_cc()
        if not cc:
            self.skipTest("no C compiler available")

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            cache_dir = root / "tu_cache"
            frontend = _make_fake_frontend(root / "frontend")
            dsl_h1 = "1" * 64
            dsl_h2 = "2" * 64

            # Runner A checkout (cold cache)
            build_a = self._make_checkout(root / "runner_A", cc, header_val=7)
            pipe_cold = _MockPipeline(emit_companion_header=True)
            with mock.patch.object(tb, "verify_frontend", return_value="rev_v1"), \
                 mock.patch.object(tb, "invoke", side_effect=pipe_cold.fake_invoke), \
                 mock.patch.object(tb, "_make_lean_builder", side_effect=pipe_cold.fake_lean_builder):
                out_a = root / "out_A"
                tb.main([
                    "run", "--build", str(build_a), "--frontend", str(frontend), "--out", str(out_a),
                    "--jobs", "2", "--cache-dir", str(cache_dir), "--dsl-hash", dsl_h1, "--dialect", "gnu17",
                ])
            self.assertEqual(len(pipe_cold.gen_calls), 3)
            self.assertEqual(len(pipe_cold.emit_calls), 3)
            self.assertEqual(pipe_cold.lean_build_calls, 3)
            gen_stats = json.loads((out_a / "units" / "cache-stats.json").read_text(encoding="utf-8"))
            self.assertEqual((gen_stats["hits"], gen_stats["misses"], gen_stats["stores"]), (0, 3, 3))
            sum_a = json.loads((out_a / "frontend" / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(sum_a["matched"], 3)

            # Runner B checkout (DIFFERENT directory path, identical C + headers) -> 100% cache hit!
            build_b = self._make_checkout(root / "runner_B", cc, header_val=7)
            pipe_warm = _MockPipeline(emit_companion_header=True)
            with mock.patch.object(tb, "verify_frontend", return_value="rev_v1"), \
                 mock.patch.object(tb, "invoke", side_effect=pipe_warm.fake_invoke), \
                 mock.patch.object(tb, "_make_lean_builder", side_effect=pipe_warm.fake_lean_builder):
                out_b = root / "out_B"
                tb.main([
                    "run", "--build", str(build_b), "--frontend", str(frontend), "--out", str(out_b),
                    "--jobs", "2", "--cache-dir", str(cache_dir), "--dsl-hash", dsl_h1, "--dialect", "gnu17",
                ])
            # Zero tool invocations on warm cache, including zero `lake build` calls!
            self.assertEqual(pipe_warm.gen_calls, [])
            self.assertEqual(pipe_warm.emit_calls, [])
            self.assertEqual(pipe_warm.lean_build_calls, 0)
            gen_stats_b = json.loads((out_b / "units" / "cache-stats.json").read_text(encoding="utf-8"))
            emit_stats_b = json.loads((out_b / "frontend" / "cache-stats.json").read_text(encoding="utf-8"))
            self.assertEqual((gen_stats_b["hits"], gen_stats_b["misses"]), (3, 0))
            self.assertEqual((emit_stats_b["hits"], emit_stats_b["misses"]), (3, 0))
            # Companion headers were restored and `compare()` still verified byte-identical objects!
            sum_b = json.loads((out_b / "frontend" / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(sum_b["matched"], 3)

            # Edit included header `shared.h` (used ONLY by a.c) -> 1 miss, 2 hits!
            build_c = self._make_checkout(root / "runner_C", cc, header_val=42)
            pipe_hdr = _MockPipeline(emit_companion_header=True)
            with mock.patch.object(tb, "verify_frontend", return_value="rev_v1"), \
                 mock.patch.object(tb, "invoke", side_effect=pipe_hdr.fake_invoke), \
                 mock.patch.object(tb, "_make_lean_builder", side_effect=pipe_hdr.fake_lean_builder):
                out_c = root / "out_C"
                tb.main([
                    "run", "--build", str(build_c), "--frontend", str(frontend), "--out", str(out_c),
                    "--jobs", "2", "--cache-dir", str(cache_dir), "--dsl-hash", dsl_h1, "--dialect", "gnu17",
                ])
            self.assertEqual(pipe_hdr.gen_calls, ["a.c"])
            self.assertEqual(pipe_hdr.emit_calls, ["a.c"])
            self.assertEqual(json.loads((out_c / "frontend" / "summary.json").read_text(encoding="utf-8"))["matched"], 3)

            # Change c2lean rev (`frontend_tree`) -> all 3 miss!
            pipe_rev = _MockPipeline(emit_companion_header=True)
            with mock.patch.object(tb, "verify_frontend", return_value="rev_v2"), \
                 mock.patch.object(tb, "invoke", side_effect=pipe_rev.fake_invoke), \
                 mock.patch.object(tb, "_make_lean_builder", side_effect=pipe_rev.fake_lean_builder):
                tb.main([
                    "run", "--build", str(build_b), "--frontend", str(frontend), "--out", str(root / "out_rev"),
                    "--jobs", "2", "--cache-dir", str(cache_dir), "--dsl-hash", dsl_h1, "--dialect", "gnu17",
                ])
            self.assertEqual(sorted(pipe_rev.gen_calls), ["a.c", "b.c", "c.c"])
            self.assertEqual(sorted(pipe_rev.emit_calls), ["a.c", "b.c", "c.c"])

            # Change dsl_hash -> all 3 miss!
            pipe_dsl = _MockPipeline(emit_companion_header=True)
            with mock.patch.object(tb, "verify_frontend", return_value="rev_v1"), \
                 mock.patch.object(tb, "invoke", side_effect=pipe_dsl.fake_invoke), \
                 mock.patch.object(tb, "_make_lean_builder", side_effect=pipe_dsl.fake_lean_builder):
                tb.main([
                    "run", "--build", str(build_b), "--frontend", str(frontend), "--out", str(root / "out_dsl"),
                    "--jobs", "2", "--cache-dir", str(cache_dir), "--dsl-hash", dsl_h2, "--dialect", "gnu17",
                ])
            self.assertEqual(sorted(pipe_dsl.gen_calls), ["a.c", "b.c", "c.c"])
            self.assertEqual(sorted(pipe_dsl.emit_calls), ["a.c", "b.c", "c.c"])

            # Change dialect -> all 3 miss!
            pipe_dial = _MockPipeline(emit_companion_header=True)
            with mock.patch.object(tb, "verify_frontend", return_value="rev_v1"), \
                 mock.patch.object(tb, "invoke", side_effect=pipe_dial.fake_invoke), \
                 mock.patch.object(tb, "_make_lean_builder", side_effect=pipe_dial.fake_lean_builder):
                tb.main([
                    "run", "--build", str(build_b), "--frontend", str(frontend), "--out", str(root / "out_dial"),
                    "--jobs", "2", "--cache-dir", str(cache_dir), "--dsl-hash", dsl_h1, "--dialect", "c2y",
                ])
            self.assertEqual(sorted(pipe_dial.gen_calls), ["a.c", "b.c", "c.c"])
            self.assertEqual(sorted(pipe_dial.emit_calls), ["a.c", "b.c", "c.c"])


class TestTranslationWorkflowYAML(unittest.TestCase):
    def test_workflow_structure_and_matrix_generation(self) -> None:
        wf_path = st.ROOT / ".github" / "workflows" / "translation-batch.yml"
        wf = yaml.safe_load(wf_path.read_text(encoding="utf-8"))

        # PyYAML parses top-level `on` as boolean True in YAML 1.1
        triggers = wf.get("on") or wf.get(True)
        self.assertIsNotNone(triggers)
        self.assertIn("scripts/shard_translation.py", triggers["pull_request"]["paths"])
        self.assertIn("scripts/shard_translation.py", triggers["push"]["paths"])

        jobs = wf["jobs"]
        self.assertEqual(list(jobs.keys()), ["configurations", "translate", "merge-shards", "coverage"])
        self.assertEqual(jobs["translate"]["needs"], "configurations")
        self.assertEqual(jobs["merge-shards"]["needs"], ["configurations", "translate"])
        self.assertEqual(jobs["coverage"]["needs"], ["translate", "merge-shards"])

        # Verify actions/cache@v4 step is wired in `translate`
        cache_steps = [s for s in jobs["translate"]["steps"] if str(s.get("uses", "")).startswith("actions/cache@v4")]
        self.assertEqual(len(cache_steps), 1)
        cache_with = cache_steps[0]["with"]
        self.assertEqual(cache_with["path"], "build/translation-cache")
        for needle in ("matrix.project", "matrix.shard_index", "matrix.shard_count", "c2lean_pin", "dsl_hash"):
            self.assertIn(needle, cache_with["key"])
        self.assertIn("restore-keys", cache_with)

        # Verify `merge-shards` uploads `translation-metrics-${{ matrix.project }}`
        merge_uploads = [s for s in jobs["merge-shards"]["steps"] if str(s.get("uses", "")).startswith("actions/upload-artifact@v4")]
        self.assertEqual(len(merge_uploads), 1)
        self.assertEqual(merge_uploads[0]["with"]["name"], "translation-metrics-${{ matrix.project }}")

        # Verify `coverage` still uploads exact `translation-roadmap` artifact
        cov_uploads = [s for s in jobs["coverage"]["steps"] if str(s.get("uses", "")).startswith("actions/upload-artifact@v4")]
        self.assertEqual(cov_uploads[-1]["with"]["name"], "translation-roadmap")

        # Verify live matrix generated from lakefile.toml
        matrix = st.build_workflow_matrix(st.ROOT)
        entries = matrix["projects"]
        sharded = matrix["sharded_projects"]

        by_project: dict[str, list[dict]] = {}
        for e in entries:
            by_project.setdefault(e["project"], []).append(e)

        self.assertEqual(len(by_project), 15)
        self.assertEqual(len(by_project["openssl"]), 8)
        self.assertEqual([e["shard_index"] for e in by_project["openssl"]], list(range(8)))
        self.assertEqual(len(by_project["krb5"]), 4)
        self.assertEqual(len(by_project["libunistring"]), 3)
        self.assertEqual(len(by_project["curl"]), 2)
        self.assertEqual(len(by_project["openldap"]), 2)

        # Every matrix job has unique artifact suffixes and metrics artifact names
        self.assertEqual(len({e["artifact_suffix"] for e in entries}), len(entries))
        self.assertEqual(len({e["metrics_artifact"] for e in entries}), len(entries))

        # Unsharded projects publish `translation-metrics-<project>` directly;
        # sharded projects publish `translation-shard-metrics-<project>-shard-<k>` for `merge-shards`
        for e in entries:
            self.assertLessEqual(e["minutes"], 120)
            if e["shard_count"] > 1:
                self.assertTrue(e["metrics_artifact"].startswith("translation-shard-metrics-"))
                self.assertEqual(e["minutes"], 90)
            else:
                self.assertEqual(e["metrics_artifact"], f"translation-metrics-{e['project']}")

        # Sharded libraries are scheduled first (descending shard_count)
        shard_counts_order = [e["shard_count"] for e in entries]
        self.assertEqual(shard_counts_order, sorted(shard_counts_order, reverse=True))
        self.assertEqual([s["project"] for s in sharded], ["openssl", "krb5", "libunistring", "curl", "openldap"])


if __name__ == "__main__":
    unittest.main()
