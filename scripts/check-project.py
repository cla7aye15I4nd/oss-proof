#!/usr/bin/env python3
"""Build a project's theorem, check its statement and axioms, and replay its imports."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tomllib


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="Lake package containing project.toml")
    parser.add_argument("--statement-only", action="store_true", help="check the declaration without fresh replay")
    args = parser.parse_args()
    directory = args.project.resolve()
    proof = tomllib.loads((directory / "project.toml").read_text())["proof"]
    module, theorem, statement = (proof[key] for key in ("module", "theorem", "statement"))
    for value in (module, theorem, statement):
        if not re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", value):
            parser.error(f"invalid qualified Lean name in project.toml: {value!r}")
    lake = os.environ.get("LAKE") or shutil.which("lake") or str(Path.home() / ".elan/bin/lake")

    def run(*arguments, source=None):
        subprocess.run([lake, *arguments], cwd=directory, input=source, text=True, check=True)

    run("build", "--wfail", "+" + module)
    run("env", "lean", "--stdin", source=f"""import Lean
import {module}
example : {statement} := {theorem}
run_cmd
  let env ← Lean.getEnv
  let some (.thmInfo _) := env.find? `{theorem} | throwError "expected a theorem"
  let axioms ← Lean.collectAxioms `{theorem}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := axioms.filter fun a => !allowed.contains a
  unless extra.isEmpty do throwError "disallowed axioms: {{extra}}"
#print axioms {theorem}
""")
    if not args.statement_only:
        run("env", "leanchecker", "--fresh", module)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.returncode) from None
