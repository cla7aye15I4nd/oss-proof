import C99.Tool
import OpenSSL.Safety

namespace OpenSSL.Tool

def project : C99.Tool.Project where
  name := "openssl"
  files := OpenSSL.allFiles
  audit := {
    name := "openssl"
    root := `OpenSSL
    proofRoot := `OpenSSL.Proof
    goal := ``OpenSSL.Spec.Goal.safety
    proof := `OpenSSL.Proof.safety
    projectDir := "lean/projects/OpenSSL"
    statementFiles := ["lean/projects/OpenSSL/Contract.lean", "lean/projects/OpenSSL/Safety.lean"]
    statementModules := [`OpenSSL.Safety]
    maxStatementLoc := 100
    codeFiles := ["lean/projects/OpenSSL.lean", "lean/projects/OpenSSL/Code/crypto/aes/aes_misc.c.lean"]
    forbiddenTokens := ["AES_options", "aesMiscTU"] }

end OpenSSL.Tool

/-- `lake exe openssl …` -/
def main (args : List String) : IO UInt32 := C99.Tool.main OpenSSL.Tool.project args
