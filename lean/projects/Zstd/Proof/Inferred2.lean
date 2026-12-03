import Zstd.Proof.Inferred2.Common
import Zstd.Proof.Inferred2.Cover
import Zstd.Proof.Inferred2.EntropyCommon
import Zstd.Proof.Inferred2.Fastcover
import Zstd.Proof.Inferred2.FseCompress
import Zstd.Proof.Inferred2.FseDecompress
import Zstd.Proof.Inferred2.Hist
import Zstd.Proof.Inferred2.HufCompress
import Zstd.Proof.Inferred2.HufDecompress
import Zstd.Proof.Inferred2.Xxhash
import Zstd.Proof.Inferred2.Zdict
import Zstd.Proof.Inferred2.ZstdCompress
import Zstd.Proof.Inferred2.ZstdCompressSequences
import Zstd.Proof.Inferred2.ZstdDecompress
import Zstd.Proof.Inferred2.ZstdDecompressBlock
import Zstd.Proof.Inferred2.ZstdDoubleFast
import Zstd.Proof.Inferred2.ZstdFast
import Zstd.Proof.Inferred2.ZstdLazy
import Zstd.Proof.Inferred2.ZstdLdm
import Zstd.Proof.Inferred2.ZstdOpt
import Zstd.Proof.Inferred2.ZstdPreSplit
import Zstd.Proof.Inferred2.ZstdmtCompress

/-!
# Zstd: bodies that call functions

One module per translation unit: functions without a loop that call other functions. See
`SepLogic.PCM.AutoInfer` for what the theorems assume of the callees: the specification
inferred for the callee in `Zstd/Proof/Inferred/`, or a precondition the callee is handed.
-/
