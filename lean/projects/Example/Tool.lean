import C99.Tool
import Example.Safety

/-!
# The example's entry in the command-line tool (`Example.Tool`)

What `lake exe example …` needs to know: the files to print and what the trusted-base audit covers.
-/

namespace Example.Tool

def project : C99.Tool.Project where
  name := "example"
  files := Example.allFiles
  audit := {
    name := "example"
    root := `Example
    proofRoot := `Example.Proof
    goal := ``Example.Spec.Goal.safety
    proof := `Example.Proof.safety
    projectDir := "lean/projects/Example"
    statementFiles := ["lean/projects/Example/Contract.lean", "lean/projects/Example/Safety.lean"]
    statementModules := [`Example.Safety]
    maxStatementLoc := 100
    codeFiles := ["lean/projects/Example.lean", "lean/projects/Example/Code/bytes.c.lean"]
    forbiddenTokens := ["max_u", "bytesTU"] }

end Example.Tool

/-- `lake exe example …` -/
def main (args : List String) : IO UInt32 := C99.Tool.main Example.Tool.project args
