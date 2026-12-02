import Zstd.Code.lib.common.«debug.c»
import Zstd.Code.lib.common.«threading.c»
import Zstd.Code.lib.common.«zstd_common.c»
import Zstd.Code.lib.common.«error_private.c»

import Zstd.Code.lib.common.«entropy_common.c»
import Zstd.Code.lib.common.«fse_decompress.c»
import Zstd.Code.lib.common.«pool.c»
import Zstd.Code.lib.common.«xxhash.c»
import Zstd.Code.lib.compress.«fse_compress.c»
import Zstd.Code.lib.compress.«hist.c»
import Zstd.Code.lib.compress.«huf_compress.c»
import Zstd.Code.lib.compress.«zstd_compress.c»
import Zstd.Code.lib.compress.«zstd_compress_literals.c»
import Zstd.Code.lib.compress.«zstd_compress_sequences.c»
import Zstd.Code.lib.compress.«zstd_compress_superblock.c»
import Zstd.Code.lib.compress.«zstd_double_fast.c»
import Zstd.Code.lib.compress.«zstd_fast.c»
import Zstd.Code.lib.compress.«zstd_lazy.c»
import Zstd.Code.lib.compress.«zstd_ldm.c»
import Zstd.Code.lib.compress.«zstd_opt.c»
import Zstd.Code.lib.compress.«zstd_preSplit.c»
import Zstd.Code.lib.compress.«zstdmt_compress.c»
import Zstd.Code.lib.decompress.«huf_decompress.c»
import Zstd.Code.lib.decompress.«zstd_ddict.c»
import Zstd.Code.lib.decompress.«zstd_decompress.c»
import Zstd.Code.lib.decompress.«zstd_decompress_block.c»
import Zstd.Code.lib.dictBuilder.«cover.c»
import Zstd.Code.lib.dictBuilder.«divsufsort.c»
import Zstd.Code.lib.dictBuilder.«fastcover.c»
import Zstd.Code.lib.dictBuilder.«zdict.c»

namespace Zstd

def contractedFiles : List C99.TU := [Errors.errorsH, ErrorStrings.errorTU, Common.commonTU, Debug.debugTU, Threading.threadingTU]

def allFiles : List C99.TU := contractedFiles ++
  [
   EntropyCommon.sourceTU,
   FseDecompress.sourceTU,
   Pool.sourceTU,
   Xxhash.sourceTU,
   FseCompress.sourceTU,
   Hist.sourceTU,
   HufCompress.sourceTU,
   ZstdCompress.sourceTU,
   ZstdCompressLiterals.sourceTU,
   ZstdCompressSequences.sourceTU,
   ZstdCompressSuperblock.sourceTU,
   ZstdDoubleFast.sourceTU,
   ZstdFast.sourceTU,
   ZstdLazy.sourceTU,
   ZstdLdm.sourceTU,
   ZstdOpt.sourceTU,
   ZstdPreSplit.sourceTU,
   ZstdmtCompress.sourceTU,
   HufDecompress.sourceTU,
   ZstdDdict.sourceTU,
   ZstdDecompress.sourceTU,
   ZstdDecompressBlock.sourceTU,
   Cover.sourceTU,
   Divsufsort.sourceTU,
   Fastcover.sourceTU,
   Zdict.sourceTU]

def allContracts : List (C99.FnContract Unit) :=
  Common.commonTUContracts ++ ErrorStrings.errorTUContracts

end Zstd
