"""Check the static link names of a configured pkg-config file against the translation roadmap."""
import argparse
from pathlib import Path
import shlex
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]


def check(project, pc_file, config):
    recipe = config["translation"][project]
    providers = recipe["link-dependencies"]
    flags = subprocess.check_output(["pkg-config", "--static", "--libs-only-l", pc_file.resolve()],
                                    text=True).strip()
    names = dict.fromkeys(flag[2:] for flag in shlex.split(flags) if flag.startswith("-l"))
    registered = config["upstream"].keys() & config["translation"].keys()
    print(f"Static link libraries from `{pc_file.name}`")
    print(f"\n`{flags}`\n")
    print("| Link name | Roadmap project or system library |")
    print("| --- | --- |")
    passed = bool(names)
    for name in names:
        provider = providers.get(name, name if name in registered else f"lib{name}")
        if provider == "system":
            label = "system runtime"
        elif provider in registered:
            label = provider
        else:
            label = "unregistered"
            passed = False
        print(f"| `-l{name}` | {label} |")
    for missing in sorted(set(recipe.get("required-link-names", [])) - names.keys()):
        print(f"\nRequired library `-l{missing}` is absent from the selected configuration.")
        passed = False
    return passed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", required=True)
    parser.add_argument("--pc-file", required=True, type=Path)
    args = parser.parse_args()
    if not args.pc_file.is_file():
        parser.error(f"pkg-config metadata missing: {args.pc_file}")
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    raise SystemExit(0 if check(args.project, args.pc_file, config) else 1)
