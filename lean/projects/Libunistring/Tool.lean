import C99.Tool
import Libunistring.Safety

/-! `lake exe libunistring` — emit the maintained unit and audit the unproved project. -/

namespace Libunistring.Tool

def project : C99.Tool.Project where
  name := "libunistring"
  files := Libunistring.allFiles
  audit := {
    name := "libunistring"
    root := `Libunistring
    proofRoot := none
    goal := none
    projectDir := "lean/projects/Libunistring"
    statementFiles := ["lean/projects/Libunistring/Contract.lean", "lean/projects/Libunistring/Safety.lean"]
    statementModules := [`Libunistring.Safety]
    maxStatementLoc := 100
    codeFiles := ["lean/projects/Libunistring.lean",
      "lean/projects/Libunistring/Code/lib/unistr/u32-check.c.lean"]
    forbiddenTokens := ["Libunistring", "u32_check", "sourceTU", "allFiles"] }

end Libunistring.Tool

def main (args : List String) : IO UInt32 := C99.Tool.main Libunistring.Tool.project args
