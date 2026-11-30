import runpy
import unittest
from pathlib import Path

unit = runpy.run_path(str(Path(__file__).resolve().parents[1] / "project-unit.py"))
identity = "-- upstream-unit: sample src/read.c\n"
module = "Sample.Code.src.Read"
template = """import C99.DSL

namespace Sample.Code.src.Read

c_tu_begin sourceTU "read.c"

#[unproved]
c_fn int read(int n) {
  return n;
}

c_tu_end sourceTU

end Sample.Code.src.Read
"""


class CanonicalCodeTests(unittest.TestCase):
    def test_regeneration_preserves_inline_contract_and_adjacent_review(self):
        first = unit["canonical"](identity, template, module, "sourceTU", None)
        review = ("def «read» : C99.ReviewedFunction sourceTU_fn_read where\n"
                  "  contract := readSpec\n  signature := ⟨rfl, rfl, rfl⟩\n"
                  "c_reviewed_entry sourceTU_fn_read => «read»")
        old = first.replace("int read(int n) {", "int read(int n)\n  requires n > 0;\n{").replace(
            "abbrev «read» := sourceTU_fn_read", review)
        fresh = template.replace("return n;", "return n + 1;")
        updated = unit["canonical"](identity, fresh, module, "sourceTU", old)
        self.assertEqual(updated, old.replace("return n;", "return n + 1;"))

    def test_signature_change_requires_reconciling_existing_entries(self):
        old = unit["canonical"](identity, template, module, "sourceTU", None)
        with self.assertRaisesRegex(ValueError, "changed declaration"):
            unit["canonical"](identity, template.replace("int n)", "long n)"), module, "sourceTU", old)
