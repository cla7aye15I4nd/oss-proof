import C99.Tool
import Brotli.Safety

namespace Brotli.Tool

def project : C99.Tool.Project where
  name := "brotli"
  files := Brotli.allFiles
  audit := {
    name := "brotli"
    root := `Brotli
    proofRoot := `Brotli.Proof
    goal := ``Brotli.Spec.Goal.safety
    proof := `Brotli.Proof.safety
    projectDir := "lean/projects/Brotli"
    statementFiles := ["lean/framework/C99/ContractSafety.lean", "lean/projects/Brotli/Contract.lean", "lean/projects/Brotli/Safety.lean"]
    statementModules := [`Brotli.Safety, `Brotli.Contract]
    maxStatementLoc := 100
    codeFiles := ["lean/projects/Brotli.lean", "lean/projects/Brotli/Code/c/common/context.c.lean", "lean/projects/Brotli/Code/c/common/platform.c.lean", "lean/projects/Brotli/Code/c/dec/dec_static_init.c.lean",
      "lean/projects/Brotli/Code/c/common/constants.c.lean",
      "lean/projects/Brotli/Code/c/dec/prefix.c.lean",
      "lean/projects/Brotli/Code/c/enc/command.c.lean",
      "lean/projects/Brotli/Code/c/enc/enc_static_init.c.lean"]
    forbiddenTokens := ["BrotliDefaultAllocFunc", "BrotliDefaultFreeFunc"] }

end Brotli.Tool

def main (args : List String) : IO UInt32 := C99.Tool.main Brotli.Tool.project args
