import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


class IndependentProofTests(unittest.TestCase):
    def test_standalone_library_and_transitive_axiom(self):
        with tempfile.TemporaryDirectory() as tmp:
            pkg = Path(tmp)
            (pkg / "lean-toolchain").write_text((ROOT / "lean-toolchain").read_text())
            (pkg / "lakefile.toml").write_text('name = "outside"\n[[lean_lib]]\nname = "Outside"\n')
            (pkg / "project.toml").write_text('[proof]\nmodule = "Outside"\ntheorem = "Outside.result"\n'
                                              'statement = "Outside.claim"\n')
            source = pkg / "Outside.lean"
            source.write_text("def Outside.claim := ∀ n : Nat, n + 0 = n\n"
                              "theorem Outside.result : Outside.claim := fun _ => rfl\n")
            cmd = [sys.executable, "-IB", ROOT / "scripts/check-project.py", "--statement-only", pkg]
            env = dict(os.environ, LEAN_NUM_THREADS="1")
            ok = subprocess.run(cmd, capture_output=True, text=True, env=env)
            self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
            source.write_text("def Outside.claim := False\naxiom Outside.assumption : False\n"
                              "theorem Outside.result : Outside.claim := Outside.assumption\n")
            bad = subprocess.run(cmd, capture_output=True, text=True, env=env)
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("disallowed axioms", bad.stdout + bad.stderr)
