import C99.Tool
import Ngtcp2.Safety

namespace Ngtcp2.Tool

private def checkLayout (dir : System.FilePath) : IO UInt32 := do
  let info : C99.Tool.AbiStruct := ⟨"ngtcp2_info", "ngtcp2_info", "ngtcp2_info"⟩
  let unit : C99.Tool.AbiCheckUnit := {
    fileName := "layout.c"
    includes := ["#include <stddef.h>", "#include <ngtcp2/ngtcp2.h>"]
    structs := [info]
    useLeanTy := false }
  match ← C99.Tool.emitAbiChecks (C99.Sem.progOfTUs Ngtcp2.allFiles).tags [unit] dir with
  | .ok _ => return 0
  | .error msg => IO.eprintln msg; return 1

def project : C99.Tool.Project where
  name := "ngtcp2"
  files := Ngtcp2.allFiles
  abiCheck := some checkLayout
  audit := {
    name := "ngtcp2"
    root := `Ngtcp2
    proofRoot := `Ngtcp2.Proof
    goal := ``Ngtcp2.Spec.Goal.safety
    proof := `Ngtcp2.Proof.safety
    projectDir := "lean/projects/Ngtcp2"
    statementFiles := ["lean/projects/Ngtcp2/Contract.lean", "lean/projects/Ngtcp2/Safety.lean"]
    statementModules := [`Ngtcp2.Safety]
    maxStatementLoc := 100
    codeFiles := ["lean/projects/Ngtcp2.lean", "lean/projects/Ngtcp2/Code/lib/ngtcp2_version.c.lean",
      "lean/projects/Ngtcp2/Code/lib/includes/ngtcp2/ngtcp2.h.lean"]
    forbiddenTokens := ["ngtcp2_info", "ngtcp2_version", "versionTU"] }

end Ngtcp2.Tool

/-- `lake exe ngtcp2 …` -/
def main (args : List String) : IO UInt32 := C99.Tool.main Ngtcp2.Tool.project args
