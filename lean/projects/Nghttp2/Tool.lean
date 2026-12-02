import C99.Tool
import Nghttp2.Safety

namespace Nghttp2.Tool

private def checkLayout (dir : System.FilePath) : IO UInt32 := do
  let info : C99.Tool.AbiStruct := ⟨"nghttp2_info", "nghttp2_info", "nghttp2_info"⟩
  let unit : C99.Tool.AbiCheckUnit := {
    fileName := "layout.c"
    includes := ["#include <stddef.h>", "#include <nghttp2/nghttp2.h>"]
    structs := [info]
    useLeanTy := false }
  match ← C99.Tool.emitAbiChecks (C99.Sem.progOfTUs Nghttp2.allFiles).tags [unit] dir with
  | .ok _ => return 0
  | .error msg => IO.eprintln msg; return 1

def project : C99.Tool.Project where
  name := "nghttp2"
  files := Nghttp2.allFiles
  abiCheck := some checkLayout
  audit := {
    name := "nghttp2"
    root := `Nghttp2
    proofRoot := `Nghttp2.Proof
    goal := ``Nghttp2.Spec.Goal.safety
    proof := `Nghttp2.Proof.safety
    projectDir := "lean/projects/Nghttp2"
    statementFiles := ["lean/projects/Nghttp2/Contract.lean", "lean/projects/Nghttp2/Safety.lean"]
    statementModules := [`Nghttp2.Safety]
    maxStatementLoc := 100
    codeFiles := ["lean/projects/Nghttp2.lean", "lean/projects/Nghttp2/Code/lib/nghttp2_version.c.lean",
      "lean/projects/Nghttp2/Code/lib/includes/nghttp2/nghttp2.h.lean"]
    forbiddenTokens := ["nghttp2_info", "nghttp2_version", "versionTU"] }

end Nghttp2.Tool

/-- `lake exe nghttp2 …` -/
def main (args : List String) : IO UInt32 := C99.Tool.main Nghttp2.Tool.project args
