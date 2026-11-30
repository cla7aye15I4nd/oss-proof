import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

generator = runpy.run_path(str(Path(__file__).resolve().parents[1] / "generate-project.py"))
check = generator["CHECK"]


class SourceTreeTests(unittest.TestCase):
    def test_missing_assembly_blocks_whole_project_generation(self):
        with tempfile.TemporaryDirectory() as tmp:
            upstream = Path(tmp) / "sample"
            upstream.mkdir()
            (upstream / "code.c").touch()
            sweep = generator["SWEEP"]
            with patch.dict(sweep["LIBS"], sample=("sample", ["*.c"], [])):
                with self.assertRaisesRegex(ValueError, "missing=.*optimized.S"):
                    generator["plan"](upstream, {"code.c", "optimized.S"})

    @unittest.skipUnless(shutil.which("clang"), "Clang required for source coverage")
    def test_object_equality_does_not_hide_unused_source_or_header_bodies(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            upstream = root / "sample"
            upstream.mkdir()
            (upstream / "api.h").write_text("static int from_header(void) { return 2; }\n")
            public = "int api(void) { return 0; }\n"
            full = upstream / "unit.c"
            full.write_text('#include "api.h"\nstatic int unused(void) { return 1; }\n' + public)
            other = root / "unit.c"
            other.write_text(public)
            flags = ["-O3", "-g0"]
            objects = []
            for source in (full, other):
                obj = source.with_suffix(".o")
                subprocess.run(["clang", *flags, "-c", source, "-o", obj], check=True)
                objects.append(obj.read_bytes())
            self.assertEqual(*objects)
            project = root / "Sample"
            rows = [["unit", "sample", "unit.c", public, ["api"]]]
            with patch.dict(check["SWEEP"]["LIBS"], sample=("sample", ["*.c"], [])), \
                    patch.dict(os.environ, CLANG="clang"):
                with self.assertRaisesRegex(ValueError, "from_header.*unused"):
                    check["verify"](project, upstream, {"unit.c"}, {"api.h"}, rows, [], root)
