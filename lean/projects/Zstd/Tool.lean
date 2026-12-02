import C99.Tool
import Zstd.Safety

namespace Zstd.Tool

def project : C99.Tool.Project where
  name := "zstd"
  files := Zstd.allFiles
  audit := {
    name := "zstd"
    root := `Zstd
    proofRoot := `Zstd.Proof
    goal := ``Zstd.Spec.Goal.commonQueries
    proof := `Zstd.Proof.commonQueries
    projectDir := "lean/projects/Zstd"
    statementFiles := ["lean/framework/C99/ContractSafety.lean", "lean/projects/Zstd/Contract.lean", "lean/projects/Zstd/Safety.lean"]
    statementModules := [`Zstd.Safety, `Zstd.Contract]
    maxStatementLoc := 100
    codeFiles := ["lean/projects/Zstd.lean", "lean/projects/Zstd/Code/lib/zstd_errors.h.lean", "lean/projects/Zstd/Code/lib/common/error_private.c.lean", "lean/projects/Zstd/Code/lib/common/zstd_common.c.lean",
      "lean/projects/Zstd/Code/lib/common/debug.c.lean", "lean/projects/Zstd/Code/lib/common/threading.c.lean"]
    forbiddenTokens := ["ZSTD_versionNumber", "ERR_getErrorString"] }

end Zstd.Tool

def main (args : List String) : IO UInt32 := C99.Tool.main Zstd.Tool.project args
