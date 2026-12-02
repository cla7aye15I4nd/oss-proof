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
    codeFiles := [
      "lean/projects/Zstd.lean",
      "lean/projects/Zstd/Code/lib/zstd_errors.h.lean",
      "lean/projects/Zstd/Code/lib/common/error_private.c.lean",
      "lean/projects/Zstd/Code/lib/common/zstd_common.c.lean",
      "lean/projects/Zstd/Code/lib/common/debug.c.lean",
      "lean/projects/Zstd/Code/lib/common/threading.c.lean",
      "lean/projects/Zstd/Code/lib/common/entropy_common.c.lean",
      "lean/projects/Zstd/Code/lib/common/fse_decompress.c.lean",
      "lean/projects/Zstd/Code/lib/common/pool.c.lean",
      "lean/projects/Zstd/Code/lib/common/xxhash.c.lean",
      "lean/projects/Zstd/Code/lib/compress/fse_compress.c.lean",
      "lean/projects/Zstd/Code/lib/compress/hist.c.lean",
      "lean/projects/Zstd/Code/lib/compress/huf_compress.c.lean",
      "lean/projects/Zstd/Code/lib/compress/zstd_compress.c.lean",
      "lean/projects/Zstd/Code/lib/compress/zstd_compress_literals.c.lean",
      "lean/projects/Zstd/Code/lib/compress/zstd_compress_sequences.c.lean",
      "lean/projects/Zstd/Code/lib/compress/zstd_compress_superblock.c.lean",
      "lean/projects/Zstd/Code/lib/compress/zstd_double_fast.c.lean",
      "lean/projects/Zstd/Code/lib/compress/zstd_fast.c.lean",
      "lean/projects/Zstd/Code/lib/compress/zstd_lazy.c.lean",
      "lean/projects/Zstd/Code/lib/compress/zstd_ldm.c.lean",
      "lean/projects/Zstd/Code/lib/compress/zstd_opt.c.lean",
      "lean/projects/Zstd/Code/lib/compress/zstd_preSplit.c.lean",
      "lean/projects/Zstd/Code/lib/compress/zstdmt_compress.c.lean",
      "lean/projects/Zstd/Code/lib/decompress/huf_decompress.c.lean",
      "lean/projects/Zstd/Code/lib/decompress/zstd_ddict.c.lean",
      "lean/projects/Zstd/Code/lib/decompress/zstd_decompress.c.lean",
      "lean/projects/Zstd/Code/lib/decompress/zstd_decompress_block.c.lean",
      "lean/projects/Zstd/Code/lib/dictBuilder/cover.c.lean",
      "lean/projects/Zstd/Code/lib/dictBuilder/divsufsort.c.lean",
      "lean/projects/Zstd/Code/lib/dictBuilder/fastcover.c.lean",
      "lean/projects/Zstd/Code/lib/dictBuilder/zdict.c.lean"]
    forbiddenTokens := ["ZSTD_versionNumber", "ERR_getErrorString"] }

end Zstd.Tool

def main (args : List String) : IO UInt32 := C99.Tool.main Zstd.Tool.project args
