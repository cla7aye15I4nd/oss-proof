import C99.Tool
import Libpsl.Safety

/-!
# libpsl's entry in the command-line tool (`Libpsl.Tool`)

What `lake exe libpsl …` needs to know: the files to print and what the trusted-base audit covers.
There is no proof yet (`proofRoot` and `goal` are `none`): `check-tcb` audits the code and the
statement, then fails, saying so.
-/

namespace Libpsl.Tool

def project : C99.Tool.Project where
  name := "libpsl"
  files := Libpsl.allFiles
  audit := {
    name := "libpsl"
    root := `Libpsl
    proofRoot := none
    goal := none
    projectDir := "lean/projects/Libpsl"
    statementFiles := ["lean/projects/Libpsl/Safety.lean"]
    statementModules := [`Libpsl.Safety]
    maxStatementLoc := 100
    codeFiles := ["lean/projects/Libpsl.lean",
      "lean/projects/Libpsl/Code/src/lookup_string_in_fixed_set.c.lean",
      "lean/projects/Libpsl/Code/src/psl.c.lean"]
    forbiddenTokens := ["LookupStringInFixedSet", "GetUtfMode", "lookupTU", "dafsa", "DAFSA", "psl", "libpsl"] }

end Libpsl.Tool

/-- `lake exe libpsl …` -/
def main (args : List String) : IO UInt32 := C99.Tool.main Libpsl.Tool.project args
