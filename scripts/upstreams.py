#!/usr/bin/env python3
"""Read source identities independently of Lean or any upstream checkout."""
import argparse
from pathlib import Path
import tomllib

ROOT = Path(__file__).resolve().parents[1]


def main():
    projects = tomllib.loads((ROOT / "projects/sources.toml").read_text())["projects"]
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    commands.add_parser("pins")
    commands.add_parser("pin").add_argument("project", choices=sorted(projects))
    args = parser.parse_args()
    if args.action == "pin":
        print(projects[args.project]["commit"])
        return
    print("name\tcommit\turl\tpatch\tstrict_patch")
    for name, entry in projects.items():
        print(name, entry["commit"], entry["url"], entry.get("patch", "-"),
              entry.get("strict_patch", "-"), sep="\t")


if __name__ == "__main__":
    main()
