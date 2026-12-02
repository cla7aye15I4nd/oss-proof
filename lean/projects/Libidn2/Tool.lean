import C99.Tool
import Libidn2.Safety

namespace Libidn2.Tool

def project : C99.Tool.Project where
  name := "libidn2"
  files := Libidn2.allFiles
  audit := {
    name := "libidn2"
    root := `Libidn2
    proofRoot := `Libidn2.Proof
    goal := ``Libidn2.Spec.Goal.safety
    proof := `Libidn2.Proof.safety
    projectDir := "lean/projects/Libidn2"
    statementFiles := ["lean/projects/Libidn2/Contract.lean", "lean/projects/Libidn2/Safety.lean"]
    statementModules := [`Libidn2.Safety]
    maxStatementLoc := 100
    codeFiles := ["lean/projects/Libidn2.lean", "lean/projects/Libidn2/Code/lib/free.c.lean"]
    forbiddenTokens := ["idn2_free", "freeTU"] }

end Libidn2.Tool

/-- `lake exe libidn2 …` -/
def main (args : List String) : IO UInt32 := C99.Tool.main Libidn2.Tool.project args
