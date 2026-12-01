import C99.Tool
import Libunistring.Safety

/-! `lake exe libunistring` — emit the maintained unit and audit the proved safety claim. -/

namespace Libunistring.Tool

def project : C99.Tool.Project where
  name := "libunistring"
  files := Libunistring.allFiles
  audit := {
    name := "libunistring"
    root := `Libunistring
    proofRoot := `Libunistring.Proof
    goal := ``Libunistring.Spec.Goal.safety
    proof := `Libunistring.Proof.safety
    projectDir := "lean/projects/Libunistring"
    statementFiles := ["lean/framework/C99/ContractSafety.lean",
      "lean/projects/Libunistring/Contract.lean",
      "lean/projects/Libunistring/Safety.lean"]
    statementModules := [`Libunistring.Safety, `Libunistring.Contract]
    maxStatementLoc := 100
    codeFiles := ["lean/projects/Libunistring.lean",
      "lean/projects/Libunistring/Code/lib/unistr/u32-check.c.lean"]
    forbiddenTokens := ["Libunistring", "u32_check", "sourceTU", "allFiles"] }

end Libunistring.Tool

def main (args : List String) : IO UInt32 := C99.Tool.main Libunistring.Tool.project args
