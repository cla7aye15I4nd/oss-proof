#!/usr/bin/env python3
"""Unit tests for `scripts/shard_translation.py`."""

from __future__ import annotations

import json
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import shard_translation as st  # noqa: E402


def build_ar_bytes(
    members: list[tuple[str, bytes]],
    *,
    bsd_long_names: bool = False,
    include_symtab: bool = True,
) -> bytes:
    """Construct a valid GNU SVR4 or BSD `ar` archive in memory (supporting duplicate names)."""
    parts: list[bytes] = [st.AR_MAGIC]

    def _entry(name_field: str, payload: bytes) -> bytes:
        hdr = (
            f"{name_field:<16}"
            f"{'0':<12}"
            f"{'0':<6}"
            f"{'0':<6}"
            f"{'100644':<8}"
            f"{len(payload):<10}"
            f"`\n"
        ).encode("ascii")
        assert len(hdr) == 60
        pad = b"\n" if (len(payload) & 1) else b""
        return hdr + payload + pad

    if include_symtab:
        parts.append(_entry("/", b"\x00\x00\x00\x00"))

    if not bsd_long_names:
        long_table = bytearray()
        offsets: dict[str, int] = {}
        for name, _ in members:
            if len(name) > 15 and name not in offsets:
                offsets[name] = len(long_table)
                long_table.extend(f"{name}/\n".encode("utf-8"))
        if long_table:
            parts.append(_entry("//", bytes(long_table)))
        for name, payload in members:
            if len(name) > 15:
                parts.append(_entry(f"/{offsets[name]}", payload))
            else:
                parts.append(_entry(f"{name}/", payload))
    else:
        for name, payload in members:
            name_bytes = name.encode("utf-8")
            if len(name_bytes) > 15 or "/" in name:
                # Pad name to 4-byte boundary with NULs
                padded = name_bytes + b"\x00" * ((4 - len(name_bytes) % 4) % 4)
                parts.append(_entry(f"#1/{len(padded)}", padded + payload))
            else:
                parts.append(_entry(name, payload))

    return b"".join(parts)


class TestArchiveDisambiguation(unittest.TestCase):
    def test_gnu_ar_duplicate_and_long_members(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            arch = Path(td) / "libk5crypto.a"
            arch.write_bytes(
                build_ar_bytes(
                    [
                        ("cmac.o", b"ELF-cmac-builtin-impl"),
                        ("cmac.o", b"ELF-cmac-openssl-impl-longer"),
                        ("very_long_krb5_cipher_name.o", b"ELF-long-name"),
                    ]
                )
            )
            members = st.parse_ar_archive(arch, archive_relpath="krb5/libk5crypto.a")
            self.assertEqual(len(members), 3)
            self.assertEqual(members[0].canonical_key, "krb5/libk5crypto.a::cmac.o#0")
            self.assertEqual(members[1].canonical_key, "krb5/libk5crypto.a::cmac.o#1")
            self.assertEqual(members[2].canonical_key, "krb5/libk5crypto.a::very_long_krb5_cipher_name.o")
            self.assertNotEqual(members[0].sha256, members[1].sha256)
            self.assertEqual(members[0].data, b"ELF-cmac-builtin-impl")
            self.assertEqual(members[1].data, b"ELF-cmac-openssl-impl-longer")

    def test_bsd_ar_extended_names_and_symdef(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            arch = Path(td) / "libldap.a"
            arch.write_bytes(
                build_ar_bytes(
                    [
                        ("__.SYMDEF SORTED", b"symtab"),
                        ("version.o", b"ldap-v1"),
                        ("version.o", b"lber-v2"),
                        ("sub/really_long_openldap_member.o", b"sub-obj"),
                    ],
                    bsd_long_names=True,
                    include_symtab=False,
                )
            )
            members = st.parse_ar_archive(arch, archive_relpath="openldap/libldap.a")
            self.assertEqual(len(members), 3)
            self.assertEqual(
                [m.canonical_key for m in members],
                [
                    "openldap/libldap.a::version.o#0",
                    "openldap/libldap.a::version.o#1",
                    "openldap/libldap.a::sub/really_long_openldap_member.o",
                ],
            )

    def test_inventory_matches_duplicate_basenames_cleanly(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            src = root / "src"
            bld = root / "build"
            (src / "builtin").mkdir(parents=True)
            (src / "openssl").mkdir(parents=True)
            (bld / "builtin").mkdir(parents=True)
            (bld / "openssl").mkdir(parents=True)

            s1 = src / "builtin" / "cmac.c"
            s2 = src / "openssl" / "cmac.c"
            s1.write_text("int cmac_builtin(void) { return 1; }\n", encoding="utf-8")
            s2.write_text("int cmac_openssl(void) { return 2; }\n", encoding="utf-8")

            o1 = bld / "builtin" / "cmac.o"
            o2 = bld / "openssl" / "cmac.o"
            o1.write_bytes(b"OBJ-BUILTIN-CMAC-1111")
            o2.write_bytes(b"OBJ-OPENSSL-CMAC-22222222")

            # Same archive contains TWO cmac.o members + second archive ALSO contains cmac.o!
            a1 = bld / "libk5crypto.a"
            a2 = bld / "libkrb5.a"
            a1.write_bytes(build_ar_bytes([("cmac.o", o1.read_bytes()), ("cmac.o", o2.read_bytes())]))
            a2.write_bytes(build_ar_bytes([("cmac.o", o2.read_bytes())]))

            db = bld / "compile_commands.json"
            db.write_text(
                json.dumps(
                    [
                        {
                            "directory": str(bld / "builtin"),
                            "file": str(s1),
                            "arguments": ["clang", "-c", "-O2", str(s1), "-o", "cmac.o"],
                        },
                        {
                            "directory": str(bld / "openssl"),
                            "file": str(s2),
                            "arguments": ["clang", "-c", "-O2", str(s2), "-o", "cmac.o"],
                        },
                    ]
                ),
                encoding="utf-8",
            )

            snap = root / "out" / "references"
            inv = st.build_disambiguated_inventory(
                archives=[a1, a2],
                database=db,
                source=src,
                snapshot_dir=snap,
                project="krb5",
            )
            units = inv["units"]
            self.assertEqual(len(units), 3)
            for u in units:
                self.assertNotIn("issue", u)
            self.assertEqual(
                [u["canonical_key"] for u in units],
                [
                    "build/libk5crypto.a::cmac.o#0",
                    "build/libk5crypto.a::cmac.o#1",
                    "build/libkrb5.a::cmac.o",
                ],
            )
            self.assertEqual([u["unit"] for u in units], ["builtin/cmac.c", "openssl/cmac.c", "openssl/cmac.c"])
            # Ensure snapshot files do not overwrite each other
            snaps = [root / "out" / u["snapshot"] for u in units]
            self.assertEqual(snaps[0].read_bytes(), o1.read_bytes())
            self.assertEqual(snaps[1].read_bytes(), o2.read_bytes())


class TestDeterministicSharding(unittest.TestCase):
    def _make_openssl_like_units(self, count: int = 1130) -> list[dict]:
        rng = random.Random(42)
        dirs = [
            "crypto/evp", "crypto/x509", "crypto/bn", "crypto/asn1", "crypto/bio",
            "crypto/ec", "crypto/rsa", "crypto/sha", "crypto/aes", "crypto/cms",
            "crypto/pkcs7", "crypto/ocsp", "crypto/rand", "crypto/err", "crypto/pem",
            "ssl", "ssl/record", "ssl/statem", "providers/implementations/ciphers",
            "providers/implementations/kdfs", "providers/common",
        ]
        units: list[dict] = []
        for i in range(count):
            d = dirs[i % len(dirs)]
            arch = "build/libssl.a" if d.startswith("ssl") else "build/libcrypto.a"
            sz = rng.choice([800, 1600, 3200, 6400, 12000, 28000, 65000])
            units.append(
                {
                    "key": f"00-{i:05d}",
                    "canonical_key": f"{arch}::obj_{i:04d}.o",
                    "archive_id": arch,
                    "member": f"obj_{i:04d}.o",
                    "unit": f"{d}/file_{i:04d}.c",
                    "source_size_bytes": sz,
                }
            )
        return units

    def test_openssl_1130_balanced_8_way_shards(self) -> None:
        units = self._make_openssl_like_units(1130)
        bins, plan = st.partition_units(units, num_shards=8)

        self.assertEqual(len(bins), 8)
        all_keys = [r["canonical_key"] for b in bins for r in b]
        self.assertEqual(len(all_keys), 1130)
        self.assertEqual(len(set(all_keys)), 1130)
        # Tight balance (< 5% skew across 8 shards => ~5h -> ~38 min!)
        self.assertLess(plan["load_skew_ratio"], 1.05)

        # Determinism under arbitrary input permutation
        shuffled = list(units)
        random.Random(999).shuffle(shuffled)
        bins2, plan2 = st.partition_units(shuffled, num_shards=8)
        self.assertEqual(
            [[r["canonical_key"] for r in b] for b in bins],
            [[r["canonical_key"] for r in b] for b in bins2],
        )
        self.assertEqual(plan, plan2)

    def test_cli_shard_and_github_matrix(self) -> None:
        units = self._make_openssl_like_units(100)
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            inv_path = root / "inventory.json"
            inv_path.write_text(json.dumps({"build": {"project": "openssl"}, "units": units}), encoding="utf-8")

            shard3 = root / "shard3.json"
            rc = st.main(["shard", "--inventory", str(inv_path), "--shards", "8", "--shard-index", "3", "--out", str(shard3)])
            self.assertEqual(rc, 0)
            data = json.loads(shard3.read_text(encoding="utf-8"))
            self.assertEqual(data["shard"]["shard_index"], 3)
            self.assertEqual(data["shard"]["shards"], 8)
            self.assertGreater(len(data["units"]), 0)

            out_dir = root / "all_shards"
            rc = st.main(["shard", "--inventory", str(inv_path), "--shards", "8", "--out-dir", str(out_dir)])
            self.assertEqual(rc, 0)
            total = sum(
                len(json.loads((out_dir / f"shard_{i:02d}_of_08.json").read_text(encoding="utf-8"))["units"])
                for i in range(8)
            )
            self.assertEqual(total, 100)


class TestContentAddressedCache(unittest.TestCase):
    def test_dsl_hash_deterministic(self) -> None:
        h1 = st.compute_dsl_hash(st.ROOT)
        h2 = st.compute_dsl_hash(st.ROOT)
        self.assertEqual(len(h1), 64)
        self.assertEqual(h1, h2)

    def test_preprocessed_cache_key_stability_and_invalidation(self) -> None:
        cc = shutil.which("clang") or shutil.which("gcc") or shutil.which("cc")
        if not cc:
            self.skipTest("no C compiler available for -E -P test")

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            # Two separate checkout directories with identical C + header contents
            c1 = root / "checkout_runner_A"
            c2 = root / "checkout_runner_B"
            for d in (c1, c2):
                d.mkdir()
                (d / "defs.h").write_text("#define FACTOR 7\n", encoding="utf-8")
                (d / "foo.c").write_text('#include "defs.h"\nint f(int x) { return x * FACTOR; }\n', encoding="utf-8")

            row1 = {
                "canonical_key": "build/libfoo.a::foo.o",
                "unit": "foo.c",
                "file": str(c1 / "foo.c"),
                "cwd": str(c1),
                "command": [cc, "-c", "-I.", "-O2", "foo.c", "-o", "foo.o"],
            }
            row2 = {
                "canonical_key": "build/libfoo.a::foo.o",
                "unit": "foo.c",
                "file": str(c2 / "foo.c"),
                "cwd": str(c2),
                "command": [cc, "-c", "-I.", "-O2", "foo.c", "-o", "foo.o"],
            }

            pp1 = st.compute_preprocessed_sha256(row1, mode="preprocess")
            pp2 = st.compute_preprocessed_sha256(row2, mode="preprocess")
            # -P strips #line paths, so both runners get the EXACT same preprocessed SHA-256!
            self.assertEqual(pp1, pp2)

            dsl_h = st.compute_dsl_hash(st.ROOT)
            key1 = st.make_cache_key(pp1, "rev_aaa", dsl_h)
            key2 = st.make_cache_key(pp2, "rev_aaa", dsl_h)
            self.assertEqual(key1, key2)

            # Changing frontend_rev or dsl_hash busts the cache key
            self.assertNotEqual(key1, st.make_cache_key(pp1, "rev_bbb", dsl_h))
            self.assertNotEqual(key1, st.make_cache_key(pp1, "rev_aaa", "0" * 64))

            # Store & restore from cache
            cache_dir = root / "cache"
            lean_artifact = root / "foo.c.lean"
            lean_artifact.write_text("-- cached lean TU\n", encoding="utf-8")
            st.cache_store_unit(cache_dir, key1, lean_artifact, {"unit": "foo.c", "matched": True})

            restored = root / "restored" / "foo.c.lean"
            hit = st.cache_restore_unit(cache_dir, key2, restored)
            self.assertIsNotNone(hit)
            self.assertEqual(restored.read_text(encoding="utf-8"), "-- cached lean TU\n")

            # Editing an included header invalidates preprocessed_sha256 and causes a cache miss!
            (c2 / "defs.h").write_text("#define FACTOR 9\n", encoding="utf-8")
            pp2_changed = st.compute_preprocessed_sha256(row2, mode="preprocess")
            self.assertNotEqual(pp1, pp2_changed)
            key2_changed = st.make_cache_key(pp2_changed, "rev_aaa", dsl_h)
            self.assertIsNone(st.cache_lookup(cache_dir, key2_changed))

    def test_dialect_extra_files_and_corruption_detection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            cache_dir = root / "cache"
            k_a = st.make_cache_key("p" * 64, "rev1", "d" * 64, engine="generate", dialect="x86_64:gnu17")
            k_b = st.make_cache_key("p" * 64, "rev1", "d" * 64, engine="generate", dialect="x86_64:c2y")
            self.assertNotEqual(k_a, k_b)

            lean_src = root / "u.c.lean"
            lean_src.write_text("-- lean\n", encoding="utf-8")
            idx_src = root / "index.json"
            idx_src.write_text('[["u.c", "f", 1, 1]]\n', encoding="utf-8")
            st.cache_store_unit(
                cache_dir, k_a, lean_src, {"unit": "u.c"}, extra_files={"index.json": idx_src}
            )

            restore_dir = root / "restore"
            hit = st.cache_restore_unit(cache_dir, k_a, restore_dir / "u.c.lean", extra_dest_dir=restore_dir)
            self.assertIsNotNone(hit)
            self.assertEqual((restore_dir / "index.json").read_text(encoding="utf-8"), '[["u.c", "f", 1, 1]]\n')

            # Corrupting an extra file invalidates cache lookup cleanly
            extra_cached = st.cache_extra_dir(cache_dir, k_a) / "index.json"
            extra_cached.write_text("CORRUPTED", encoding="utf-8")
            self.assertIsNone(st.cache_lookup(cache_dir, k_a))

    def test_libtool_and_proximity_disambiguation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            src = root / "src"
            lber_src = src / "libraries" / "liblber"
            ldap_src = src / "libraries" / "libldap"
            lber_src.mkdir(parents=True)
            ldap_src.mkdir(parents=True)
            (lber_src / "version.c").write_text("/* empty */\n", encoding="utf-8")
            (ldap_src / "version.c").write_text("/* empty */\n", encoding="utf-8")

            # Simulate byte-identical stub objects + libtool .libs/ duplicate for liblber
            stub = b"IDENTICAL-EMPTY-STUB-OBJECT"
            (lber_src / ".libs").mkdir()
            (ldap_src / ".libs").mkdir()
            (lber_src / "version.o").write_bytes(stub)
            (lber_src / ".libs" / "version.o").write_bytes(stub)
            (ldap_src / "version.o").write_bytes(stub)

            a_lber = lber_src / ".libs" / "liblber.a"
            a_ldap = ldap_src / ".libs" / "libldap.a"
            a_lber.write_bytes(build_ar_bytes([("version.o", stub)]))
            a_ldap.write_bytes(build_ar_bytes([("version.o", stub)]))

            db = root / "build" / "compile_commands.json"
            db.parent.mkdir(parents=True)
            db.write_text(
                json.dumps(
                    [
                        {
                            "directory": str(lber_src),
                            "file": str(lber_src / "version.c"),
                            "arguments": ["clang", "-c", "-O2", "version.c", "-o", "version.o"],
                        },
                        {
                            "directory": str(lber_src),
                            "file": str(lber_src / "version.c"),
                            "arguments": ["clang", "-c", "-O2", "version.c", "-o", ".libs/version.o"],
                        },
                        {
                            "directory": str(ldap_src),
                            "file": str(ldap_src / "version.c"),
                            "arguments": ["clang", "-c", "-O2", "version.c", "-o", "version.o"],
                        },
                    ]
                ),
                encoding="utf-8",
            )
            inv = st.build_disambiguated_inventory([a_lber, a_ldap], db, src, project="openldap")
            self.assertEqual(len(inv["units"]), 2)
            for u in inv["units"]:
                self.assertNotIn("issue", u)
            self.assertEqual(
                [u["unit"] for u in inv["units"]],
                ["libraries/liblber/version.c", "libraries/libldap/version.c"],
            )

    def test_workflow_matrix_cli(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "gh_output.txt"
            rc = st.main(["workflow-matrix", "--github-output", str(out)])
            self.assertEqual(rc, 0)
            lines = dict(line.split("=", 1) for line in out.read_text(encoding="utf-8").splitlines())
            projects = json.loads(lines["projects"])
            sharded = json.loads(lines["sharded_projects"])
            self.assertEqual(len({p["project"] for p in projects}), 15)
            self.assertEqual(sum(1 for p in projects if p["project"] == "openssl"), 8)
            self.assertTrue(any(s["project"] == "openssl" and s["shards"] == 8 for s in sharded))
            self.assertEqual(len(lines["c2lean_pin"]), 16)
            self.assertEqual(len(lines["dsl_hash"]), 64)


if __name__ == "__main__":
    unittest.main()
