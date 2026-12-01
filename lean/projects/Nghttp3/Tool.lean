import C99.Tool
import Nghttp3.Safety

namespace Nghttp3.Tool

private def checkLayout (dir : System.FilePath) : IO UInt32 := do
  let info : C99.Tool.AbiStruct := ⟨"nghttp3_info", "nghttp3_info", "nghttp3_info"⟩
  let unit : C99.Tool.AbiCheckUnit := {
    fileName := "layout.c"
    includes := ["#include <stddef.h>", "#include <nghttp3/nghttp3.h>"]
    structs := [info]
    useLeanTy := false }
  match ← C99.Tool.emitAbiChecks (C99.Sem.progOfTUs Nghttp3.allFiles).tags [unit] dir with
  | .ok _ => return 0
  | .error msg => IO.eprintln msg; return 1

def project : C99.Tool.Project where
  name := "nghttp3"
  files := Nghttp3.allFiles
  abiCheck := some checkLayout
  audit := {
    name := "nghttp3"
    root := `Nghttp3
    proofRoot := `Nghttp3.Proof
    goal := ``Nghttp3.Spec.Goal.safety
    proof := `Nghttp3.Proof.safety
    projectDir := "lean/projects/Nghttp3"
    statementFiles := ["lean/projects/Nghttp3/Contract.lean", "lean/projects/Nghttp3/Safety.lean"]
    statementModules := [`Nghttp3.Safety]
    maxStatementLoc := 100
    codeFiles := ["lean/projects/Nghttp3.lean", "lean/projects/Nghttp3/Code/lib/nghttp3_version.c.lean",
      "lean/projects/Nghttp3/Code/lib/includes/nghttp3/nghttp3.h.lean"]
    forbiddenTokens := ["nghttp3_info", "nghttp3_version", "versionTU"] }

end Nghttp3.Tool

/-- `lake exe nghttp3 …` -/
def main (args : List String) : IO UInt32 := C99.Tool.main Nghttp3.Tool.project args
