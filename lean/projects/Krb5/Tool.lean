import C99.Tool
import Krb5.Safety

namespace Krb5.Tool

def project : C99.Tool.Project where
  name := "krb5"
  files := Krb5.allFiles
  audit := {
    name := "krb5"
    root := `Krb5
    proofRoot := `Krb5.Proof
    goal := ``Krb5.Spec.Goal.safety
    proof := `Krb5.Proof.safety
    projectDir := "lean/projects/Krb5"
    statementFiles := ["lean/projects/Krb5/Contract.lean", "lean/projects/Krb5/Safety.lean"]
    statementModules := [`Krb5.Safety]
    maxStatementLoc := 100
    codeFiles := [
      "lean/projects/Krb5.lean",
      "lean/projects/Krb5/Code/src/util/et/et_name.c.lean"]
    forbiddenTokens := ["error_table_name_r", "error_table_name", "etNameTU"] }

end Krb5.Tool

/-- `lake exe krb5 …` -/
def main (args : List String) : IO UInt32 := C99.Tool.main Krb5.Tool.project args
