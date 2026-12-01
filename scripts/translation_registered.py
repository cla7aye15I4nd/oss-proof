#!/usr/bin/env python3
"""Verify maintained C units against their configured upstream archive members."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile
import tomllib
from types import SimpleNamespace

from translation_batch import compiler_args, inventory, sha

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", help="project key from lakefile.toml")
    parser.add_argument("--build", type=Path, required=True, help="translation_build.py build.json")
    parser.add_argument("--lean-dir", type=Path, required=True, help="project's emitted C directory")
    parser.add_argument("--ar", default="ar")
    args = parser.parse_args()

    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    expected_files = config["upstream"][args.project].get("files", [])
    if not expected_files:
        raise SystemExit(f"no files are registered in [upstream.{args.project}]")
    build = json.loads(args.build.read_text())
    if build.get("project") != args.project:
        raise SystemExit(f"configured build is for {build.get('project')}, expected {args.project}")
    helpers = config["translation"][args.project].get("bootstrap-checkouts", [])
    if (build.get("commit") != config["upstream"][args.project]["commit"] or
            build.get("bootstrap_commits", {}) != {h["directory"]: h["commit"] for h in helpers}):
        raise SystemExit("configured build does not match the registered source revisions")

    with tempfile.TemporaryDirectory(prefix=f"{args.project}-inventory-") as temp:
        temp = Path(temp)
        batch = inventory(SimpleNamespace(build=args.build, database=None, source=None,
                                          archive=None, out=temp, ar=args.ar))
        selected = [row for row in batch["units"] if row.get("unit") in expected_files]
        for source in expected_files:
            rows = [row for row in selected if row.get("unit") == source]
            if not rows:
                raise SystemExit(f"registered source has no archive member: {source}")
            bad = [row for row in rows if row.get("issue")]
            if bad:
                raise SystemExit(f"ambiguous or unavailable member for {source}: {bad[0]['issue']}")

        for row in selected:
            source = args.lean_dir.resolve() / row["unit"]
            if not source.is_file():
                raise SystemExit(f"emitted source missing for registered unit {row['unit']}: {source}")
            cc, flags, _ = compiler_args(row)
            output = temp / (row["key"] + ".o")
            subprocess.run([cc, *flags, "-Werror", "-c", str(source), "-o", str(output)],
                           cwd=row["cwd"], check=True)
            reference = ((temp / row["snapshot"]).read_bytes() if "snapshot" in row else
                         subprocess.check_output([args.ar, "p", row["archive"], row["member"]]))
            emitted = output.read_bytes()
            reference_hash, emitted_hash = sha(reference), sha(emitted)
            print(f"{row['archive_id']}/{row['member']}: reference={reference_hash} emitted={emitted_hash}")
            if reference != emitted:
                raise SystemExit(f"configured archive member differs from emitted C: {row['unit']}")
        covered = {row["unit"] for row in selected}
        print(f"[{args.project}] {len(covered)}/{len(expected_files)} registered translation units checked "
              f"({len(selected)} byte-identical archive members); whole library not checked")


if __name__ == "__main__":
    main()
