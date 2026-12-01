import C99.Tool
import Curl.Safety

namespace Curl.Tool

def project : C99.Tool.Project where
  name := "curl"
  files := Curl.allFiles
  audit := {
    name := "curl"
    root := `Curl
    proofRoot := `Curl.Proof
    goal := ``Curl.Spec.Goal.safety
    proof := `Curl.Proof.safety
    projectDir := "lean/projects/Curl"
    statementFiles := ["lean/projects/Curl/Contract.lean", "lean/projects/Curl/Safety.lean"]
    statementModules := [`Curl.Safety]
    maxStatementLoc := 100
    codeFiles := [
      "lean/projects/Curl.lean",
      "lean/projects/Curl/Code/lib/curl_setup.h.lean",
      "lean/projects/Curl/Code/lib/curlx/nonblock.c.lean"]
    forbiddenTokens := ["curlx_nonblock", "curl_socket_t", "nonblockTU"] }

end Curl.Tool

/-- `lake exe curl …` -/
def main (args : List String) : IO UInt32 := C99.Tool.main Curl.Tool.project args
