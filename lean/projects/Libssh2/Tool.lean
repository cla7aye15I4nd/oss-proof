import C99.Tool
import Libssh2.Safety

namespace Libssh2.Tool

def project : C99.Tool.Project where
  name := "libssh2"
  files := Libssh2.allFiles
  audit := {
    name := "libssh2"
    root := `Libssh2
    proofRoot := `Libssh2.Proof
    goal := ``Libssh2.Spec.Goal.safety
    proof := `Libssh2.Proof.safety
    projectDir := "lean/projects/Libssh2"
    statementFiles := ["lean/projects/Libssh2/Contract.lean", "lean/projects/Libssh2/Safety.lean"]
    statementModules := [`Libssh2.Safety]
    maxStatementLoc := 100
    codeFiles := ["lean/projects/Libssh2.lean", "lean/projects/Libssh2/Code/src/version.c.lean",
      "lean/projects/Libssh2/Code/include/libssh2.h.lean"]
    forbiddenTokens := ["libssh2_version", "libssh2_crypto_engine", "libssh2_build_options", "ssh2_build_options"] }

end Libssh2.Tool

/-- `lake exe libssh2 …` -/
def main (args : List String) : IO UInt32 := C99.Tool.main Libssh2.Tool.project args
