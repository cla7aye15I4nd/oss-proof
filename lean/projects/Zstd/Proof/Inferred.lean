import Zstd.Proof.Inferred.Common
import Zstd.Proof.Inferred.Cover
import Zstd.Proof.Inferred.Divsufsort
import Zstd.Proof.Inferred.EntropyCommon
import Zstd.Proof.Inferred.ErrorStrings
import Zstd.Proof.Inferred.FseCompress
import Zstd.Proof.Inferred.HufCompress
import Zstd.Proof.Inferred.Pool
import Zstd.Proof.Inferred.Xxhash
import Zstd.Proof.Inferred.ZstdCompress
import Zstd.Proof.Inferred.ZstdCompressSequences
import Zstd.Proof.Inferred.ZstdCompressSuperblock
import Zstd.Proof.Inferred.ZstdDdict
import Zstd.Proof.Inferred.ZstdDecompress
import Zstd.Proof.Inferred.ZstdDecompressBlock
import Zstd.Proof.Inferred.ZstdLazy
import Zstd.Proof.Inferred.ZstdOpt
import Zstd.Proof.Inferred.ZstdmtCompress

/-!
# Zstd: bodies proved under an inferred footprint

One module per translation unit; see `SepLogic.PCM.AutoInfer` for how the specifications are
found and what they assume.
-/
