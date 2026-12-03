import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zstd.ZstdCompress

open C99

c_tu_begin sourceTU "lib/compress/zstd_compress.c"


c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int16_t int16_t;

c_typedef __int64_t int64_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_typedef __c_aligned(16) __c_vector(16) long long __m128i;

c_typedef __c_aligned(1) __c_vector(16) long long __m128i_u;

c_fwd struct __loadu_si128;

c_pp "struct __attribute__((may_alias)) __loadu_si128;"
c_struct __loadu_si128 {
  __m128i_u __v;
} c_packed;

c_pp "static inline __m128i _mm_loadu_si128(const __m128i_u *) __attribute__((always_inline, target(\"sse2,no-evex512\")));"
c_fn static inline __m128i _mm_loadu_si128(const __m128i_u * __p) {
  return ((const struct __loadu_si128 *)__p)->__v;
}

c_fwd struct __storeu_si128;

c_pp "struct __attribute__((may_alias)) __storeu_si128;"
c_struct __storeu_si128 {
  __m128i_u __v;
} c_packed;

c_pp "static inline void _mm_storeu_si128(__m128i_u *, __m128i) __attribute__((always_inline, target(\"sse2,no-evex512\")));"
c_fn static inline void _mm_storeu_si128(__m128i_u * __p, __m128i __b) {
  ((struct __storeu_si128 *)__p)->__v = __b;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_isPower2(size_t u) {
  return (u & (u - 1)) == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline ptrdiff_t ZSTD_wrappedPtrDiff(const unsigned char * lhs, const unsigned char * rhs) {
  return lhs - rhs;
}

c_pp "__attribute__((unused))"
c_fn static inline const void * ZSTD_wrappedPtrAdd(const void * ptr, ptrdiff_t add) {
  return (const char *)ptr + add;
}

c_pp "__attribute__((unused))"
c_fn static inline const void * ZSTD_wrappedPtrSub(const void * ptr, ptrdiff_t sub) {
  return (const char *)ptr - sub;
}

c_pp "__attribute__((unused))"
c_fn static inline void * ZSTD_maybeNullPtrAdd(void * ptr, ptrdiff_t add) {
  return add > 0 ? (char *)ptr + add : ptr;
}

c_typedef enum { ZSTD_error_no_error = 0, ZSTD_error_GENERIC = 1, ZSTD_error_prefix_unknown = 10, ZSTD_error_version_unsupported = 12, ZSTD_error_frameParameter_unsupported = 14, ZSTD_error_frameParameter_windowTooLarge = 16, ZSTD_error_corruption_detected = 20, ZSTD_error_checksum_wrong = 22, ZSTD_error_literals_headerWrong = 24, ZSTD_error_dictionary_corrupted = 30, ZSTD_error_dictionary_wrong = 32, ZSTD_error_dictionaryCreation_failed = 34, ZSTD_error_parameter_unsupported = 40, ZSTD_error_parameter_combination_unsupported = 41, ZSTD_error_parameter_outOfBound = 42, ZSTD_error_tableLog_tooLarge = 44, ZSTD_error_maxSymbolValue_tooLarge = 46, ZSTD_error_maxSymbolValue_tooSmall = 48, ZSTD_error_cannotProduce_uncompressedBlock = 49, ZSTD_error_stabilityCondition_notRespected = 50, ZSTD_error_stage_wrong = 60, ZSTD_error_init_missing = 62, ZSTD_error_memory_allocation = 64, ZSTD_error_workSpace_tooSmall = 66, ZSTD_error_dstSize_tooSmall = 70, ZSTD_error_srcSize_wrong = 72, ZSTD_error_dstBuffer_null = 74, ZSTD_error_noForwardProgress_destFull = 80, ZSTD_error_noForwardProgress_inputEmpty = 82, ZSTD_error_frameIndex_tooLarge = 100, ZSTD_error_seekableIO = 102, ZSTD_error_dstBuffer_wrong = 104, ZSTD_error_srcBuffer_wrong = 105, ZSTD_error_sequenceProducer_failed = 106, ZSTD_error_externalSequences_invalid = 107, ZSTD_error_maxCode = 120 } ZSTD_ErrorCode;

c_pp "size_t ZSTD_compress(void *, size_t, const void *, size_t, int) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compress(void * dst, size_t dstCapacity, const void * src, size_t srcSize, int compressionLevel);

c_pp "size_t ZSTD_compressBound(size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compressBound(size_t srcSize);

c_pp "int ZSTD_minCLevel(void) __attribute__((visibility(\"default\")));"
c_proto int ZSTD_minCLevel(void);

c_pp "int ZSTD_maxCLevel(void) __attribute__((visibility(\"default\")));"
c_proto int ZSTD_maxCLevel(void);

c_pp "int ZSTD_defaultCLevel(void) __attribute__((visibility(\"default\")));"
c_proto int ZSTD_defaultCLevel(void);

c_fwd struct ZSTD_CCtx_s;

c_typedef struct ZSTD_CCtx_s ZSTD_CCtx;

c_pp "ZSTD_CCtx * ZSTD_createCCtx(void) __attribute__((visibility(\"default\")));"
c_proto ZSTD_CCtx * ZSTD_createCCtx(void);

c_pp "size_t ZSTD_freeCCtx(ZSTD_CCtx *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_freeCCtx(ZSTD_CCtx * cctx);

c_pp "size_t ZSTD_compressCCtx(ZSTD_CCtx *, void *, size_t, const void *, size_t, int) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compressCCtx(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, int compressionLevel);

c_fwd struct ZSTD_DCtx_s;

c_typedef enum { ZSTD_fast = 1, ZSTD_dfast = 2, ZSTD_greedy = 3, ZSTD_lazy = 4, ZSTD_lazy2 = 5, ZSTD_btlazy2 = 6, ZSTD_btopt = 7, ZSTD_btultra = 8, ZSTD_btultra2 = 9 } ZSTD_strategy;

c_typedef enum { ZSTD_c_compressionLevel = 100, ZSTD_c_windowLog = 101, ZSTD_c_hashLog = 102, ZSTD_c_chainLog = 103, ZSTD_c_searchLog = 104, ZSTD_c_minMatch = 105, ZSTD_c_targetLength = 106, ZSTD_c_strategy = 107, ZSTD_c_targetCBlockSize = 130, ZSTD_c_enableLongDistanceMatching = 160, ZSTD_c_ldmHashLog = 161, ZSTD_c_ldmMinMatch = 162, ZSTD_c_ldmBucketSizeLog = 163, ZSTD_c_ldmHashRateLog = 164, ZSTD_c_contentSizeFlag = 200, ZSTD_c_checksumFlag = 201, ZSTD_c_dictIDFlag = 202, ZSTD_c_nbWorkers = 400, ZSTD_c_jobSize = 401, ZSTD_c_overlapLog = 402, ZSTD_c_experimentalParam1 = 500, ZSTD_c_experimentalParam2 = 10, ZSTD_c_experimentalParam3 = 1000, ZSTD_c_experimentalParam4 = 1001, ZSTD_c_experimentalParam5 = 1002, ZSTD_c_experimentalParam7 = 1004, ZSTD_c_experimentalParam8 = 1005, ZSTD_c_experimentalParam9 = 1006, ZSTD_c_experimentalParam10 = 1007, ZSTD_c_experimentalParam11 = 1008, ZSTD_c_experimentalParam12 = 1009, ZSTD_c_experimentalParam13 = 1010, ZSTD_c_experimentalParam14 = 1011, ZSTD_c_experimentalParam15 = 1012, ZSTD_c_experimentalParam16 = 1013, ZSTD_c_experimentalParam17 = 1014, ZSTD_c_experimentalParam18 = 1015, ZSTD_c_experimentalParam19 = 1016, ZSTD_c_experimentalParam20 = 1017 } ZSTD_cParameter;

c_typedef struct {
  size_t error;
  int lowerBound;
  int upperBound;
} ZSTD_bounds;

c_pp "ZSTD_bounds ZSTD_cParam_getBounds(ZSTD_cParameter) __attribute__((visibility(\"default\")));"
c_proto ZSTD_bounds ZSTD_cParam_getBounds(ZSTD_cParameter cParam);

c_pp "size_t ZSTD_CCtx_setParameter(ZSTD_CCtx *, ZSTD_cParameter, int) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtx_setParameter(ZSTD_CCtx * cctx, ZSTD_cParameter param, int value);

c_pp "size_t ZSTD_CCtx_setPledgedSrcSize(ZSTD_CCtx *, unsigned long long) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtx_setPledgedSrcSize(ZSTD_CCtx * cctx, unsigned long long pledgedSrcSize);

c_typedef enum { ZSTD_reset_session_only = 1, ZSTD_reset_parameters = 2, ZSTD_reset_session_and_parameters = 3 } ZSTD_ResetDirective;

c_pp "size_t ZSTD_CCtx_reset(ZSTD_CCtx *, ZSTD_ResetDirective) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtx_reset(ZSTD_CCtx * cctx, ZSTD_ResetDirective reset);

c_pp "size_t ZSTD_compress2(ZSTD_CCtx *, void *, size_t, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compress2(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize);

c_struct ZSTD_inBuffer_s {
  const void * src;
  size_t size;
  size_t pos;
};

c_typedef struct ZSTD_inBuffer_s ZSTD_inBuffer;

c_struct ZSTD_outBuffer_s {
  void * dst;
  size_t size;
  size_t pos;
};

c_typedef struct ZSTD_outBuffer_s ZSTD_outBuffer;

c_typedef ZSTD_CCtx ZSTD_CStream;

c_pp "ZSTD_CStream * ZSTD_createCStream(void) __attribute__((visibility(\"default\")));"
c_proto ZSTD_CStream * ZSTD_createCStream(void);

c_pp "size_t ZSTD_freeCStream(ZSTD_CStream *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_freeCStream(ZSTD_CStream * zcs);

c_typedef enum { ZSTD_e_continue = 0, ZSTD_e_flush = 1, ZSTD_e_end = 2 } ZSTD_EndDirective;

c_pp "size_t ZSTD_compressStream2(ZSTD_CCtx *, ZSTD_outBuffer *, ZSTD_inBuffer *, ZSTD_EndDirective) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compressStream2(ZSTD_CCtx * cctx, ZSTD_outBuffer * output, ZSTD_inBuffer * input, ZSTD_EndDirective endOp);

c_pp "size_t ZSTD_CStreamInSize(void) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CStreamInSize(void);

c_pp "size_t ZSTD_CStreamOutSize(void) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CStreamOutSize(void);

c_pp "size_t ZSTD_initCStream(ZSTD_CStream *, int) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_initCStream(ZSTD_CStream * zcs, int compressionLevel);

c_pp "size_t ZSTD_compressStream(ZSTD_CStream *, ZSTD_outBuffer *, ZSTD_inBuffer *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compressStream(ZSTD_CStream * zcs, ZSTD_outBuffer * output, ZSTD_inBuffer * input);

c_pp "size_t ZSTD_flushStream(ZSTD_CStream *, ZSTD_outBuffer *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_flushStream(ZSTD_CStream * zcs, ZSTD_outBuffer * output);

c_pp "size_t ZSTD_endStream(ZSTD_CStream *, ZSTD_outBuffer *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_endStream(ZSTD_CStream * zcs, ZSTD_outBuffer * output);

c_pp "size_t ZSTD_compress_usingDict(ZSTD_CCtx *, void *, size_t, const void *, size_t, const void *, size_t, int) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compress_usingDict(ZSTD_CCtx * ctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const void * dict, size_t dictSize, int compressionLevel);

c_fwd struct ZSTD_CDict_s;

c_typedef struct ZSTD_CDict_s ZSTD_CDict;

c_pp "ZSTD_CDict * ZSTD_createCDict(const void *, size_t, int) __attribute__((visibility(\"default\")));"
c_proto ZSTD_CDict * ZSTD_createCDict(const void * dictBuffer, size_t dictSize, int compressionLevel);

c_pp "size_t ZSTD_freeCDict(ZSTD_CDict *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_freeCDict(ZSTD_CDict * CDict);

c_pp "size_t ZSTD_compress_usingCDict(ZSTD_CCtx *, void *, size_t, const void *, size_t, const ZSTD_CDict *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compress_usingCDict(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const ZSTD_CDict * cdict);

c_pp "unsigned int ZSTD_getDictID_fromCDict(const ZSTD_CDict *) __attribute__((visibility(\"default\")));"
c_proto unsigned int ZSTD_getDictID_fromCDict(const ZSTD_CDict * cdict);

c_pp "size_t ZSTD_CCtx_loadDictionary(ZSTD_CCtx *, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtx_loadDictionary(ZSTD_CCtx * cctx, const void * dict, size_t dictSize);

c_typedef enum { ZSTD_dct_auto = 0, ZSTD_dct_rawContent = 1, ZSTD_dct_fullDict = 2 } ZSTD_dictContentType_e;

c_typedef enum { ZSTD_dlm_byCopy = 0, ZSTD_dlm_byRef = 1 } ZSTD_dictLoadMethod_e;

c_pp "size_t ZSTD_CCtx_loadDictionary_advanced(ZSTD_CCtx *, const void *, size_t, ZSTD_dictLoadMethod_e, ZSTD_dictContentType_e) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtx_loadDictionary_advanced(ZSTD_CCtx * cctx, const void * dict, size_t dictSize, ZSTD_dictLoadMethod_e dictLoadMethod, ZSTD_dictContentType_e dictContentType);

c_pp "size_t ZSTD_CCtx_refCDict(ZSTD_CCtx *, const ZSTD_CDict *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtx_refCDict(ZSTD_CCtx * cctx, const ZSTD_CDict * cdict);

c_pp "size_t ZSTD_CCtx_refPrefix(ZSTD_CCtx *, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtx_refPrefix(ZSTD_CCtx * cctx, const void * prefix, size_t prefixSize);

c_pp "size_t ZSTD_sizeof_CCtx(const ZSTD_CCtx *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_sizeof_CCtx(const ZSTD_CCtx * cctx);

c_pp "size_t ZSTD_sizeof_CStream(const ZSTD_CStream *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_sizeof_CStream(const ZSTD_CStream * zcs);

c_pp "size_t ZSTD_sizeof_CDict(const ZSTD_CDict *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_sizeof_CDict(const ZSTD_CDict * cdict);

c_fwd struct ZSTD_CCtx_params_s;

c_typedef struct ZSTD_CCtx_params_s ZSTD_CCtx_params;

c_typedef struct {
  unsigned int offset;
  unsigned int litLength;
  unsigned int matchLength;
  unsigned int rep;
} ZSTD_Sequence;

c_typedef struct {
  unsigned int windowLog;
  unsigned int chainLog;
  unsigned int hashLog;
  unsigned int searchLog;
  unsigned int minMatch;
  unsigned int targetLength;
  ZSTD_strategy strategy;
} ZSTD_compressionParameters;

c_typedef struct {
  int contentSizeFlag;
  int checksumFlag;
  int noDictIDFlag;
} ZSTD_frameParameters;

c_typedef struct {
  ZSTD_compressionParameters cParams;
  ZSTD_frameParameters fParams;
} ZSTD_parameters;

c_typedef enum { ZSTD_f_zstd1 = 0, ZSTD_f_zstd1_magicless = 1 } ZSTD_format_e;

c_typedef enum { ZSTD_dictDefaultAttach = 0, ZSTD_dictForceAttach = 1, ZSTD_dictForceCopy = 2, ZSTD_dictForceLoad = 3 } ZSTD_dictAttachPref_e;

c_typedef enum { ZSTD_ps_auto = 0, ZSTD_ps_enable = 1, ZSTD_ps_disable = 2 } ZSTD_ParamSwitch_e;

c_typedef enum { ZSTD_sf_noBlockDelimiters = 0, ZSTD_sf_explicitBlockDelimiters = 1 } ZSTD_SequenceFormat_e;

c_pp "size_t ZSTD_sequenceBound(size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_sequenceBound(size_t srcSize);

c_pp "size_t ZSTD_generateSequences(ZSTD_CCtx *, ZSTD_Sequence *, size_t, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_generateSequences(ZSTD_CCtx * zc, ZSTD_Sequence * outSeqs, size_t outSeqsCapacity, const void * src, size_t srcSize);

c_pp "size_t ZSTD_mergeBlockDelimiters(ZSTD_Sequence *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_mergeBlockDelimiters(ZSTD_Sequence * sequences, size_t seqsSize);

c_pp "size_t ZSTD_compressSequences(ZSTD_CCtx *, void *, size_t, const ZSTD_Sequence *, size_t, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compressSequences(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const ZSTD_Sequence * inSeqs, size_t inSeqsSize, const void * src, size_t srcSize);

c_pp "size_t ZSTD_compressSequencesAndLiterals(ZSTD_CCtx *, void *, size_t, const ZSTD_Sequence *, size_t, const void *, size_t, size_t, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compressSequencesAndLiterals(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const ZSTD_Sequence * inSeqs, size_t nbSequences, const void * literals, size_t litSize, size_t litBufCapacity, size_t decompressedSize);

c_pp "size_t ZSTD_writeSkippableFrame(void *, size_t, const void *, size_t, unsigned int) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_writeSkippableFrame(void * dst, size_t dstCapacity, const void * src, size_t srcSize, unsigned int magicVariant);

c_pp "size_t ZSTD_estimateCCtxSize(int) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_estimateCCtxSize(int maxCompressionLevel);

c_pp "size_t ZSTD_estimateCCtxSize_usingCParams(ZSTD_compressionParameters) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_estimateCCtxSize_usingCParams(ZSTD_compressionParameters cParams);

c_pp "size_t ZSTD_estimateCCtxSize_usingCCtxParams(const ZSTD_CCtx_params *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_estimateCCtxSize_usingCCtxParams(const ZSTD_CCtx_params * params);

c_pp "size_t ZSTD_estimateCStreamSize(int) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_estimateCStreamSize(int maxCompressionLevel);

c_pp "size_t ZSTD_estimateCStreamSize_usingCParams(ZSTD_compressionParameters) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_estimateCStreamSize_usingCParams(ZSTD_compressionParameters cParams);

c_pp "size_t ZSTD_estimateCStreamSize_usingCCtxParams(const ZSTD_CCtx_params *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_estimateCStreamSize_usingCCtxParams(const ZSTD_CCtx_params * params);

c_pp "size_t ZSTD_estimateCDictSize(size_t, int) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_estimateCDictSize(size_t dictSize, int compressionLevel);

c_pp "size_t ZSTD_estimateCDictSize_advanced(size_t, ZSTD_compressionParameters, ZSTD_dictLoadMethod_e) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_estimateCDictSize_advanced(size_t dictSize, ZSTD_compressionParameters cParams, ZSTD_dictLoadMethod_e dictLoadMethod);

c_pp "ZSTD_CCtx * ZSTD_initStaticCCtx(void *, size_t) __attribute__((visibility(\"default\")));"
c_proto ZSTD_CCtx * ZSTD_initStaticCCtx(void * workspace, size_t workspaceSize);

c_pp "ZSTD_CStream * ZSTD_initStaticCStream(void *, size_t) __attribute__((visibility(\"default\")));"
c_proto ZSTD_CStream * ZSTD_initStaticCStream(void * workspace, size_t workspaceSize);

c_pp "const ZSTD_CDict * ZSTD_initStaticCDict(void *, size_t, const void *, size_t, ZSTD_dictLoadMethod_e, ZSTD_dictContentType_e, ZSTD_compressionParameters) __attribute__((visibility(\"default\")));"
c_proto const ZSTD_CDict * ZSTD_initStaticCDict(void * workspace, size_t workspaceSize, const void * dict, size_t dictSize, ZSTD_dictLoadMethod_e dictLoadMethod, ZSTD_dictContentType_e dictContentType, ZSTD_compressionParameters cParams);

c_typedef void * (*ZSTD_allocFunction)(void *, size_t);

c_typedef void (*ZSTD_freeFunction)(void *, void *);

c_typedef struct {
  ZSTD_allocFunction customAlloc;
  ZSTD_freeFunction customFree;
  void * opaque;
} ZSTD_customMem;

c_pp "__attribute__((unused))"
c_global static const ZSTD_customMem ZSTD_defaultCMem = { 0, 0, 0 };

c_pp "ZSTD_CCtx * ZSTD_createCCtx_advanced(ZSTD_customMem) __attribute__((visibility(\"default\")));"
c_proto ZSTD_CCtx * ZSTD_createCCtx_advanced(ZSTD_customMem customMem);

c_pp "ZSTD_CStream * ZSTD_createCStream_advanced(ZSTD_customMem) __attribute__((visibility(\"default\")));"
c_proto ZSTD_CStream * ZSTD_createCStream_advanced(ZSTD_customMem customMem);

c_pp "ZSTD_CDict * ZSTD_createCDict_advanced(const void *, size_t, ZSTD_dictLoadMethod_e, ZSTD_dictContentType_e, ZSTD_compressionParameters, ZSTD_customMem) __attribute__((visibility(\"default\")));"
c_proto ZSTD_CDict * ZSTD_createCDict_advanced(const void * dict, size_t dictSize, ZSTD_dictLoadMethod_e dictLoadMethod, ZSTD_dictContentType_e dictContentType, ZSTD_compressionParameters cParams, ZSTD_customMem customMem);

c_fwd struct POOL_ctx_s;

c_typedef struct POOL_ctx_s ZSTD_threadPool;

c_pp "size_t ZSTD_CCtx_refThreadPool(ZSTD_CCtx *, ZSTD_threadPool *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtx_refThreadPool(ZSTD_CCtx * cctx, ZSTD_threadPool * pool);

c_pp "ZSTD_CDict * ZSTD_createCDict_advanced2(const void *, size_t, ZSTD_dictLoadMethod_e, ZSTD_dictContentType_e, const ZSTD_CCtx_params *, ZSTD_customMem) __attribute__((visibility(\"default\")));"
c_proto ZSTD_CDict * ZSTD_createCDict_advanced2(const void * dict, size_t dictSize, ZSTD_dictLoadMethod_e dictLoadMethod, ZSTD_dictContentType_e dictContentType, const ZSTD_CCtx_params * cctxParams, ZSTD_customMem customMem);

c_pp "ZSTD_CDict * ZSTD_createCDict_byReference(const void *, size_t, int) __attribute__((visibility(\"default\")));"
c_proto ZSTD_CDict * ZSTD_createCDict_byReference(const void * dictBuffer, size_t dictSize, int compressionLevel);

c_pp "ZSTD_compressionParameters ZSTD_getCParams(int, unsigned long long, size_t) __attribute__((visibility(\"default\")));"
c_proto ZSTD_compressionParameters ZSTD_getCParams(int compressionLevel, unsigned long long estimatedSrcSize, size_t dictSize);

c_pp "ZSTD_parameters ZSTD_getParams(int, unsigned long long, size_t) __attribute__((visibility(\"default\")));"
c_proto ZSTD_parameters ZSTD_getParams(int compressionLevel, unsigned long long estimatedSrcSize, size_t dictSize);

c_pp "size_t ZSTD_checkCParams(ZSTD_compressionParameters) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_checkCParams(ZSTD_compressionParameters params);

c_pp "ZSTD_compressionParameters ZSTD_adjustCParams(ZSTD_compressionParameters, unsigned long long, size_t) __attribute__((visibility(\"default\")));"
c_proto ZSTD_compressionParameters ZSTD_adjustCParams(ZSTD_compressionParameters cPar, unsigned long long srcSize, size_t dictSize);

c_pp "size_t ZSTD_CCtx_setCParams(ZSTD_CCtx *, ZSTD_compressionParameters) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtx_setCParams(ZSTD_CCtx * cctx, ZSTD_compressionParameters cparams);

c_pp "size_t ZSTD_CCtx_setFParams(ZSTD_CCtx *, ZSTD_frameParameters) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtx_setFParams(ZSTD_CCtx * cctx, ZSTD_frameParameters fparams);

c_pp "size_t ZSTD_CCtx_setParams(ZSTD_CCtx *, ZSTD_parameters) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtx_setParams(ZSTD_CCtx * cctx, ZSTD_parameters params);

c_pp "size_t ZSTD_compress_advanced(ZSTD_CCtx *, void *, size_t, const void *, size_t, const void *, size_t, ZSTD_parameters) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compress_advanced(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const void * dict, size_t dictSize, ZSTD_parameters params);

c_pp "size_t ZSTD_compress_usingCDict_advanced(ZSTD_CCtx *, void *, size_t, const void *, size_t, const ZSTD_CDict *, ZSTD_frameParameters) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compress_usingCDict_advanced(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const ZSTD_CDict * cdict, ZSTD_frameParameters fParams);

c_pp "size_t ZSTD_CCtx_loadDictionary_byReference(ZSTD_CCtx *, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtx_loadDictionary_byReference(ZSTD_CCtx * cctx, const void * dict, size_t dictSize);

c_pp "size_t ZSTD_CCtx_refPrefix_advanced(ZSTD_CCtx *, const void *, size_t, ZSTD_dictContentType_e) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtx_refPrefix_advanced(ZSTD_CCtx * cctx, const void * prefix, size_t prefixSize, ZSTD_dictContentType_e dictContentType);

c_pp "size_t ZSTD_CCtx_getParameter(const ZSTD_CCtx *, ZSTD_cParameter, int *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtx_getParameter(const ZSTD_CCtx * cctx, ZSTD_cParameter param, int * value);

c_pp "ZSTD_CCtx_params * ZSTD_createCCtxParams(void) __attribute__((visibility(\"default\")));"
c_proto ZSTD_CCtx_params * ZSTD_createCCtxParams(void);

c_pp "size_t ZSTD_freeCCtxParams(ZSTD_CCtx_params *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_freeCCtxParams(ZSTD_CCtx_params * params);

c_pp "size_t ZSTD_CCtxParams_reset(ZSTD_CCtx_params *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtxParams_reset(ZSTD_CCtx_params * params);

c_pp "size_t ZSTD_CCtxParams_init(ZSTD_CCtx_params *, int) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtxParams_init(ZSTD_CCtx_params * cctxParams, int compressionLevel);

c_pp "size_t ZSTD_CCtxParams_init_advanced(ZSTD_CCtx_params *, ZSTD_parameters) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtxParams_init_advanced(ZSTD_CCtx_params * cctxParams, ZSTD_parameters params);

c_pp "size_t ZSTD_CCtxParams_setParameter(ZSTD_CCtx_params *, ZSTD_cParameter, int) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtxParams_setParameter(ZSTD_CCtx_params * params, ZSTD_cParameter param, int value);

c_pp "size_t ZSTD_CCtxParams_getParameter(const ZSTD_CCtx_params *, ZSTD_cParameter, int *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtxParams_getParameter(const ZSTD_CCtx_params * params, ZSTD_cParameter param, int * value);

c_pp "size_t ZSTD_CCtx_setParametersUsingCCtxParams(ZSTD_CCtx *, const ZSTD_CCtx_params *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_CCtx_setParametersUsingCCtxParams(ZSTD_CCtx * cctx, const ZSTD_CCtx_params * params);

c_pp "size_t ZSTD_compressStream2_simpleArgs(ZSTD_CCtx *, void *, size_t, size_t *, const void *, size_t, size_t *, ZSTD_EndDirective) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compressStream2_simpleArgs(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, size_t * dstPos, const void * src, size_t srcSize, size_t * srcPos, ZSTD_EndDirective endOp);

c_pp "size_t ZSTD_initCStream_srcSize(ZSTD_CStream *, int, unsigned long long) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_initCStream_srcSize(ZSTD_CStream * zcs, int compressionLevel, unsigned long long pledgedSrcSize);

c_pp "size_t ZSTD_initCStream_usingDict(ZSTD_CStream *, const void *, size_t, int) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_initCStream_usingDict(ZSTD_CStream * zcs, const void * dict, size_t dictSize, int compressionLevel);

c_pp "size_t ZSTD_initCStream_advanced(ZSTD_CStream *, const void *, size_t, ZSTD_parameters, unsigned long long) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_initCStream_advanced(ZSTD_CStream * zcs, const void * dict, size_t dictSize, ZSTD_parameters params, unsigned long long pledgedSrcSize);

c_pp "size_t ZSTD_initCStream_usingCDict(ZSTD_CStream *, const ZSTD_CDict *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_initCStream_usingCDict(ZSTD_CStream * zcs, const ZSTD_CDict * cdict);

c_pp "size_t ZSTD_initCStream_usingCDict_advanced(ZSTD_CStream *, const ZSTD_CDict *, ZSTD_frameParameters, unsigned long long) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_initCStream_usingCDict_advanced(ZSTD_CStream * zcs, const ZSTD_CDict * cdict, ZSTD_frameParameters fParams, unsigned long long pledgedSrcSize);

c_pp "size_t ZSTD_resetCStream(ZSTD_CStream *, unsigned long long) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_resetCStream(ZSTD_CStream * zcs, unsigned long long pledgedSrcSize);

c_typedef struct {
  unsigned long long ingested;
  unsigned long long consumed;
  unsigned long long produced;
  unsigned long long flushed;
  unsigned int currentJobID;
  unsigned int nbActiveWorkers;
} ZSTD_frameProgression;

c_pp "ZSTD_frameProgression ZSTD_getFrameProgression(const ZSTD_CCtx *) __attribute__((visibility(\"default\")));"
c_proto ZSTD_frameProgression ZSTD_getFrameProgression(const ZSTD_CCtx * cctx);

c_pp "size_t ZSTD_toFlushNow(ZSTD_CCtx *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_toFlushNow(ZSTD_CCtx * cctx);

c_typedef size_t (*ZSTD_sequenceProducer_F)(void *, ZSTD_Sequence *, size_t, const void *, size_t, const void *, size_t, int, size_t);

c_pp "void ZSTD_registerSequenceProducer(ZSTD_CCtx *, void *, ZSTD_sequenceProducer_F) __attribute__((visibility(\"default\")));"
c_proto void ZSTD_registerSequenceProducer(ZSTD_CCtx * cctx, void * sequenceProducerState, ZSTD_sequenceProducer_F sequenceProducer);

c_pp "void ZSTD_CCtxParams_registerSequenceProducer(ZSTD_CCtx_params *, void *, ZSTD_sequenceProducer_F) __attribute__((visibility(\"default\")));"
c_proto void ZSTD_CCtxParams_registerSequenceProducer(ZSTD_CCtx_params * params, void * sequenceProducerState, ZSTD_sequenceProducer_F sequenceProducer);

c_pp "size_t ZSTD_compressBegin(ZSTD_CCtx *, int) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compressBegin(ZSTD_CCtx * cctx, int compressionLevel);

c_pp "size_t ZSTD_compressBegin_usingDict(ZSTD_CCtx *, const void *, size_t, int) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compressBegin_usingDict(ZSTD_CCtx * cctx, const void * dict, size_t dictSize, int compressionLevel);

c_pp "size_t ZSTD_compressBegin_usingCDict(ZSTD_CCtx *, const ZSTD_CDict *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compressBegin_usingCDict(ZSTD_CCtx * cctx, const ZSTD_CDict * cdict);

c_pp "size_t ZSTD_compressContinue(ZSTD_CCtx *, void *, size_t, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compressContinue(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize);

c_pp "size_t ZSTD_compressEnd(ZSTD_CCtx *, void *, size_t, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compressEnd(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize);

c_pp "size_t ZSTD_compressBegin_advanced(ZSTD_CCtx *, const void *, size_t, ZSTD_parameters, unsigned long long) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compressBegin_advanced(ZSTD_CCtx * cctx, const void * dict, size_t dictSize, ZSTD_parameters params, unsigned long long pledgedSrcSize);

c_pp "size_t ZSTD_compressBegin_usingCDict_advanced(ZSTD_CCtx *const, const ZSTD_CDict *const, const ZSTD_frameParameters, const unsigned long long) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compressBegin_usingCDict_advanced(ZSTD_CCtx *const cctx, const ZSTD_CDict *const cdict, const ZSTD_frameParameters fParams, const unsigned long long pledgedSrcSize);

c_pp "size_t ZSTD_getBlockSize(const ZSTD_CCtx *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_getBlockSize(const ZSTD_CCtx * cctx);

c_pp "size_t ZSTD_compressBlock(ZSTD_CCtx *, void *, size_t, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_compressBlock(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize);

c_pp "__attribute__((unused))"
c_fn static inline void * ZSTD_customMalloc(size_t size, ZSTD_customMem customMem) {
  if (customMem.customAlloc)
    return customMem.customAlloc(customMem.opaque, size);
  return malloc(size);
}

c_pp "__attribute__((unused))"
c_fn static inline void * ZSTD_customCalloc(size_t size, ZSTD_customMem customMem) {
  if (customMem.customAlloc) {
    void *const ptr = customMem.customAlloc(customMem.opaque, size);
    if (ptr == 0) {
      return 0;
    }
    __builtin_memset((ptr), (0), (size));
    return ptr;
  }
  return calloc((1), (size));
}

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_customFree(void * ptr, ZSTD_customMem customMem) {
  if (ptr != 0) {
    if (customMem.customFree)
      customMem.customFree(customMem.opaque, ptr);
    else
      free((ptr));
  }
}

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef uint8_t BYTE;

c_typedef uint8_t U8;

c_typedef uint16_t U16;

c_typedef int16_t S16;

c_typedef uint32_t U32;

c_typedef uint64_t U64;

c_typedef int64_t S64;

c_proto static inline unsigned int MEM_32bits(void);

c_proto static inline unsigned int MEM_64bits(void);

c_proto static inline unsigned int MEM_isLittleEndian(void);

c_proto static inline U16 MEM_read16(const void * memPtr);

c_proto static inline U32 MEM_read32(const void * memPtr);

c_proto static inline U64 MEM_read64(const void * memPtr);

c_proto static inline size_t MEM_readST(const void * memPtr);

c_proto static inline void MEM_write16(void * memPtr, U16 value);

c_proto static inline void MEM_write32(void * memPtr, U32 value);

c_proto static inline void MEM_write64(void * memPtr, U64 value);

c_proto static inline U16 MEM_readLE16(const void * memPtr);

c_proto static inline U32 MEM_readLE24(const void * memPtr);

c_proto static inline U32 MEM_readLE32(const void * memPtr);

c_proto static inline U64 MEM_readLE64(const void * memPtr);

c_proto static inline size_t MEM_readLEST(const void * memPtr);

c_proto static inline void MEM_writeLE16(void * memPtr, U16 val);

c_proto static inline void MEM_writeLE24(void * memPtr, U32 val);

c_proto static inline void MEM_writeLE32(void * memPtr, U32 val32);

c_proto static inline void MEM_writeLE64(void * memPtr, U64 val64);

c_proto static inline void MEM_writeLEST(void * memPtr, size_t val);

c_proto static inline U32 MEM_readBE32(const void * memPtr);

c_proto static inline U64 MEM_readBE64(const void * memPtr);

c_proto static inline size_t MEM_readBEST(const void * memPtr);

c_proto static inline void MEM_writeBE32(void * memPtr, U32 val32);

c_proto static inline void MEM_writeBE64(void * memPtr, U64 val64);

c_proto static inline void MEM_writeBEST(void * memPtr, size_t val);

c_proto static inline U32 MEM_swap32(U32 in);

c_proto static inline U64 MEM_swap64(U64 in);

c_proto static inline size_t MEM_swapST(size_t in);

c_pp "__attribute__((unused))"
c_fn static inline unsigned int MEM_32bits(void) {
  return (sizeof(size_t)) == 4;
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned int MEM_64bits(void) {
  return (sizeof(size_t)) == 8;
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned int MEM_isLittleEndian(void) {
  return 1;
}

c_typedef __c_aligned(1) U16 unalign16;

c_typedef __c_aligned(1) U32 unalign32;

c_typedef __c_aligned(1) U64 unalign64;

c_typedef __c_aligned(1) size_t unalignArch;

c_pp "__attribute__((unused))"
c_fn static inline U16 MEM_read16(const void * ptr) {
  return *(const unalign16 *)ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline U32 MEM_read32(const void * ptr) {
  return *(const unalign32 *)ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline U64 MEM_read64(const void * ptr) {
  return *(const unalign64 *)ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t MEM_readST(const void * ptr) {
  return *(const unalignArch *)ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline void MEM_write16(void * memPtr, U16 value) {
  *(unalign16 *)memPtr = value;
}

c_pp "__attribute__((unused))"
c_fn static inline void MEM_write32(void * memPtr, U32 value) {
  *(unalign32 *)memPtr = value;
}

c_pp "__attribute__((unused))"
c_fn static inline void MEM_write64(void * memPtr, U64 value) {
  *(unalign64 *)memPtr = value;
}

c_pp "__attribute__((unused))"
c_fn static inline U32 MEM_swap32_fallback(U32 in) {
  return ((in << 24) & 4278190080U) | ((in << 8) & 16711680) | ((in >> 8) & 65280) | ((in >> 24) & 255);
}

c_pp "__attribute__((unused))"
c_fn static inline U32 MEM_swap32(U32 in) {
  return __builtin_bswap32(in);
}

c_pp "__attribute__((unused))"
c_fn static inline U64 MEM_swap64_fallback(U64 in) {
  return ((in << 56) & 18374686479671623680ULL) | ((in << 40) & 71776119061217280ULL) | ((in << 24) & 280375465082880ULL) | ((in << 8) & 1095216660480ULL) | ((in >> 8) & 4278190080ULL) | ((in >> 24) & 16711680ULL) | ((in >> 40) & 65280ULL) | ((in >> 56) & 255ULL);
}

c_pp "__attribute__((unused))"
c_fn static inline U64 MEM_swap64(U64 in) {
  return __builtin_bswap64(in);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t MEM_swapST(size_t in) {
  if (MEM_32bits())
    return (size_t)MEM_swap32((U32)in);
  else
    return (size_t)MEM_swap64((U64)in);
}

c_pp "__attribute__((unused))"
c_fn static inline U16 MEM_readLE16(const void * memPtr) {
  if (MEM_isLittleEndian())
    return MEM_read16(memPtr);
  else {
    const BYTE * p = (const BYTE *)memPtr;
    return (U16)(p[0] + (p[1] << 8));
  }
}

c_pp "__attribute__((unused))"
c_fn static inline void MEM_writeLE16(void * memPtr, U16 val) {
  if (MEM_isLittleEndian()) {
    MEM_write16(memPtr, val);
  } else {
    BYTE * p = (BYTE *)memPtr;
    p[0] = (BYTE)val;
    p[1] = (BYTE)(val >> 8);
  }
}

c_pp "__attribute__((unused))"
c_fn static inline U32 MEM_readLE24(const void * memPtr) {
  return (U32)MEM_readLE16(memPtr) + ((U32)(((const BYTE *)memPtr)[2]) << 16);
}

c_pp "__attribute__((unused))"
c_fn static inline void MEM_writeLE24(void * memPtr, U32 val) {
  MEM_writeLE16(memPtr, (U16)val);
  ((BYTE *)memPtr)[2] = (BYTE)(val >> 16);
}

c_pp "__attribute__((unused))"
c_fn static inline U32 MEM_readLE32(const void * memPtr) {
  if (MEM_isLittleEndian())
    return MEM_read32(memPtr);
  else
    return MEM_swap32(MEM_read32(memPtr));
}

c_pp "__attribute__((unused))"
c_fn static inline void MEM_writeLE32(void * memPtr, U32 val32) {
  if (MEM_isLittleEndian())
    MEM_write32(memPtr, val32);
  else
    MEM_write32(memPtr, MEM_swap32(val32));
}

c_pp "__attribute__((unused))"
c_fn static inline U64 MEM_readLE64(const void * memPtr) {
  if (MEM_isLittleEndian())
    return MEM_read64(memPtr);
  else
    return MEM_swap64(MEM_read64(memPtr));
}

c_pp "__attribute__((unused))"
c_fn static inline void MEM_writeLE64(void * memPtr, U64 val64) {
  if (MEM_isLittleEndian())
    MEM_write64(memPtr, val64);
  else
    MEM_write64(memPtr, MEM_swap64(val64));
}

c_pp "__attribute__((unused))"
c_fn static inline size_t MEM_readLEST(const void * memPtr) {
  if (MEM_32bits())
    return (size_t)MEM_readLE32(memPtr);
  else
    return (size_t)MEM_readLE64(memPtr);
}

c_pp "__attribute__((unused))"
c_fn static inline void MEM_writeLEST(void * memPtr, size_t val) {
  if (MEM_32bits())
    MEM_writeLE32(memPtr, (U32)val);
  else
    MEM_writeLE64(memPtr, (U64)val);
}

c_pp "__attribute__((unused))"
c_fn static inline U32 MEM_readBE32(const void * memPtr) {
  if (MEM_isLittleEndian())
    return MEM_swap32(MEM_read32(memPtr));
  else
    return MEM_read32(memPtr);
}

c_pp "__attribute__((unused))"
c_fn static inline void MEM_writeBE32(void * memPtr, U32 val32) {
  if (MEM_isLittleEndian())
    MEM_write32(memPtr, MEM_swap32(val32));
  else
    MEM_write32(memPtr, val32);
}

c_pp "__attribute__((unused))"
c_fn static inline U64 MEM_readBE64(const void * memPtr) {
  if (MEM_isLittleEndian())
    return MEM_swap64(MEM_read64(memPtr));
  else
    return MEM_read64(memPtr);
}

c_pp "__attribute__((unused))"
c_fn static inline void MEM_writeBE64(void * memPtr, U64 val64) {
  if (MEM_isLittleEndian())
    MEM_write64(memPtr, MEM_swap64(val64));
  else
    MEM_write64(memPtr, val64);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t MEM_readBEST(const void * memPtr) {
  if (MEM_32bits())
    return (size_t)MEM_readBE32(memPtr);
  else
    return (size_t)MEM_readBE64(memPtr);
}

c_pp "__attribute__((unused))"
c_fn static inline void MEM_writeBEST(void * memPtr, size_t val) {
  if (MEM_32bits())
    MEM_writeBE32(memPtr, (U32)val);
  else
    MEM_writeBE64(memPtr, (U64)val);
}

c_pp "__attribute__((unused))"
c_fn static inline void MEM_check(void) {
  (void)(sizeof(char [1]));
}

c_typedef ZSTD_ErrorCode ERR_enum;

c_pp "__attribute__((unused))"
c_fn static unsigned int ERR_isError(size_t code) {
  return (code > ((size_t)-ZSTD_error_maxCode));
}

c_pp "__attribute__((unused))"
c_fn static ERR_enum ERR_getErrorCode(size_t code) {
  if (!ERR_isError(code))
    return (ERR_enum)0;
  return (ERR_enum)(0 - code);
}

c_proto const char * ERR_getErrorString(ERR_enum code);

c_pp "__attribute__((unused))"
c_fn static const char * ERR_getErrorName(size_t code) {
  return ERR_getErrorString(ERR_getErrorCode(code));
}

c_pp "__attribute__((unused))"
c_fn static inline void _force_has_format_string(const char * format, ...) {
  (void)format;
}

c_proto size_t HIST_count_wksp(unsigned int * count, unsigned int * maxSymbolValuePtr, const void * src, size_t srcSize, void * workSpace, size_t workSpaceSize);

c_proto size_t HIST_countFast_wksp(unsigned int * count, unsigned int * maxSymbolValuePtr, const void * src, size_t srcSize, void * workSpace, size_t workSpaceSize);

c_typedef unsigned int FSE_CTable;

c_proto size_t FSE_readNCount(short * normalizedCounter, unsigned int * maxSymbolValuePtr, unsigned int * tableLogPtr, const void * rBuffer, size_t rBuffSize);

c_typedef unsigned int FSE_DTable;

c_pp "__attribute__((unused))"
c_fn static inline unsigned int ZSTD_countTrailingZeros32_fallback(U32 val) {
  ((void)0);
  {
    static const U32 DeBruijnBytePos[32] = {
      0, 1, 28, 2, 29, 14, 24, 3,
      30, 22, 20, 15, 25, 17, 4, 8,
      31, 27, 13, 23, 21, 19, 16, 7,
      26, 12, 18, 6, 11, 5, 10, 9
    };
    return DeBruijnBytePos[((U32)((val & (0 - val)) * 125613361U)) >> 27];
  }
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned int ZSTD_countTrailingZeros32(U32 val) {
  ((void)0);
  return (unsigned int)__builtin_ctz(val);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned int ZSTD_countLeadingZeros32_fallback(U32 val) {
  ((void)0);
  {
    static const U32 DeBruijnClz[32] = {
      0, 9, 1, 10, 13, 21, 2, 29,
      11, 14, 16, 18, 22, 25, 3, 30,
      8, 12, 20, 28, 15, 17, 24, 7,
      19, 27, 23, 6, 26, 5, 4, 31
    };
    val |= val >> 1;
    val |= val >> 2;
    val |= val >> 4;
    val |= val >> 8;
    val |= val >> 16;
    return 31 - DeBruijnClz[(val * 130329821U) >> 27];
  }
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned int ZSTD_countLeadingZeros32(U32 val) {
  ((void)0);
  return (unsigned int)__builtin_clz(val);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned int ZSTD_countTrailingZeros64(U64 val) {
  ((void)0);
  return (unsigned int)__builtin_ctzll(val);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned int ZSTD_countLeadingZeros64(U64 val) {
  ((void)0);
  return (unsigned int)(__builtin_clzll(val));
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned int ZSTD_NbCommonBytes(size_t val) {
  if (MEM_isLittleEndian()) {
    if (MEM_64bits()) {
      return ZSTD_countTrailingZeros64((U64)val) >> 3;
    } else {
      return ZSTD_countTrailingZeros32((U32)val) >> 3;
    }
  } else {
    if (MEM_64bits()) {
      return ZSTD_countLeadingZeros64((U64)val) >> 3;
    } else {
      return ZSTD_countLeadingZeros32((U32)val) >> 3;
    }
  }
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned int ZSTD_highbit32(U32 val) {
  ((void)0);
  return 31 - ZSTD_countLeadingZeros32(val);
}

c_pp "__attribute__((unused))"
c_fn static inline U64 ZSTD_rotateRight_U64(const U64 value, U32 count) {
  ((void)0);
  count &= 63;
  return (value >> count) | (U64)(value << ((0U - count) & 63));
}

c_pp "__attribute__((unused))"
c_fn static inline U32 ZSTD_rotateRight_U32(const U32 value, U32 count) {
  ((void)0);
  count &= 31;
  return (value >> count) | (U32)(value << ((0U - count) & 31));
}

c_pp "__attribute__((unused))"
c_fn static inline U16 ZSTD_rotateRight_U16(const U16 value, U32 count) {
  ((void)0);
  count &= 15;
  return (value >> count) | (U16)(value << ((0U - count) & 15));
}

c_typedef size_t BitContainerType;

c_typedef struct {
  BitContainerType bitContainer;
  unsigned int bitPos;
  char * startPtr;
  char * ptr;
  char * endPtr;
} BIT_CStream_t;

c_proto static inline size_t BIT_initCStream(BIT_CStream_t * bitC, void * dstBuffer, size_t dstCapacity);

c_proto static inline void BIT_addBits(BIT_CStream_t * bitC, BitContainerType value, unsigned int nbBits);

c_proto static inline void BIT_flushBits(BIT_CStream_t * bitC);

c_proto static inline size_t BIT_closeCStream(BIT_CStream_t * bitC);

c_typedef struct {
  BitContainerType bitContainer;
  unsigned int bitsConsumed;
  const char * ptr;
  const char * start;
  const char * limitPtr;
} BIT_DStream_t;

c_typedef enum { BIT_DStream_unfinished = 0, BIT_DStream_endOfBuffer = 1, BIT_DStream_completed = 2, BIT_DStream_overflow = 3 } BIT_DStream_status;

c_proto static inline size_t BIT_initDStream(BIT_DStream_t * bitD, const void * srcBuffer, size_t srcSize);

c_pp "static inline BitContainerType BIT_readBits(BIT_DStream_t *, unsigned int) __attribute__((always_inline));"
c_proto static inline BitContainerType BIT_readBits(BIT_DStream_t * bitD, unsigned int nbBits);

c_pp "static inline BIT_DStream_status BIT_reloadDStream(BIT_DStream_t *) __attribute__((always_inline));"
c_proto static inline BIT_DStream_status BIT_reloadDStream(BIT_DStream_t * bitD);

c_proto static inline unsigned int BIT_endOfDStream(const BIT_DStream_t * bitD);

c_proto static inline void BIT_addBitsFast(BIT_CStream_t * bitC, BitContainerType value, unsigned int nbBits);

c_proto static inline void BIT_flushBitsFast(BIT_CStream_t * bitC);

c_proto static inline size_t BIT_readBitsFast(BIT_DStream_t * bitD, unsigned int nbBits);

c_global static const unsigned int BIT_mask[32] = {
  0, 1, 3, 7, 15, 31, 63, 127,
  255, 511, 1023, 2047, 4095, 8191, 16383, 32767,
  65535, 131071, 262143, 524287, 1048575, 2097151, 4194303, 8388607,
  16777215, 33554431, 67108863, 134217727, 268435455, 536870911, 1073741823, 2147483647
};

c_pp "__attribute__((unused))"
c_fn static inline size_t BIT_initCStream(BIT_CStream_t * bitC, void * startPtr, size_t dstCapacity) {
  bitC->bitContainer = 0;
  bitC->bitPos = 0;
  bitC->startPtr = (char *)startPtr;
  bitC->ptr = bitC->startPtr;
  bitC->endPtr = bitC->startPtr + dstCapacity - (sizeof((bitC->bitContainer)));
  if (dstCapacity <= (sizeof((bitC->bitContainer))))
    return ((size_t)-ZSTD_error_dstSize_tooSmall);
  return 0;
}

c_pp "static inline BitContainerType BIT_getLowerBits(BitContainerType, const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline BitContainerType BIT_getLowerBits(BitContainerType bitContainer, const U32 nbBits) {
  ((void)0);
  return bitContainer & BIT_mask[nbBits];
}

c_pp "__attribute__((unused))"
c_fn static inline void BIT_addBits(BIT_CStream_t * bitC, BitContainerType value, unsigned int nbBits) {
  (void)(sizeof(char [1]));
  ((void)0);
  ((void)0);
  bitC->bitContainer |= BIT_getLowerBits(value, nbBits) << bitC->bitPos;
  bitC->bitPos += nbBits;
}

c_pp "__attribute__((unused))"
c_fn static inline void BIT_addBitsFast(BIT_CStream_t * bitC, BitContainerType value, unsigned int nbBits) {
  ((void)0);
  ((void)0);
  bitC->bitContainer |= value << bitC->bitPos;
  bitC->bitPos += nbBits;
}

c_pp "__attribute__((unused))"
c_fn static inline void BIT_flushBitsFast(BIT_CStream_t * bitC) {
  const size_t nbBytes = bitC->bitPos >> 3;
  ((void)0);
  ((void)0);
  MEM_writeLEST(bitC->ptr, bitC->bitContainer);
  bitC->ptr += nbBytes;
  bitC->bitPos &= 7;
  bitC->bitContainer >>= nbBytes * 8;
}

c_pp "__attribute__((unused))"
c_fn static inline void BIT_flushBits(BIT_CStream_t * bitC) {
  const size_t nbBytes = bitC->bitPos >> 3;
  ((void)0);
  ((void)0);
  MEM_writeLEST(bitC->ptr, bitC->bitContainer);
  bitC->ptr += nbBytes;
  if (bitC->ptr > bitC->endPtr)
    bitC->ptr = bitC->endPtr;
  bitC->bitPos &= 7;
  bitC->bitContainer >>= nbBytes * 8;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t BIT_closeCStream(BIT_CStream_t * bitC) {
  BIT_addBitsFast(bitC, 1, 1);
  BIT_flushBits(bitC);
  if (bitC->ptr >= bitC->endPtr)
    return 0;
  return (size_t)(bitC->ptr - bitC->startPtr) + (bitC->bitPos > 0);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t BIT_initDStream(BIT_DStream_t * bitD, const void * srcBuffer, size_t srcSize) {
  if (srcSize < 1) {
    __builtin_memset((bitD), (0), ((sizeof((*bitD)))));
    return ((size_t)-ZSTD_error_srcSize_wrong);
  }
  bitD->start = (const char *)srcBuffer;
  bitD->limitPtr = bitD->start + (sizeof((bitD->bitContainer)));
  if (srcSize >= (sizeof((bitD->bitContainer)))) {
    bitD->ptr = (const char *)srcBuffer + srcSize - (sizeof((bitD->bitContainer)));
    bitD->bitContainer = MEM_readLEST(bitD->ptr);
    {
      const BYTE lastByte = ((const BYTE *)srcBuffer)[srcSize - 1];
      bitD->bitsConsumed = lastByte ? 8 - ZSTD_highbit32(lastByte) : 0;
      if (lastByte == 0)
        return ((size_t)-ZSTD_error_GENERIC);
    }
  } else {
    bitD->ptr = bitD->start;
    bitD->bitContainer = *(const BYTE *)(bitD->start);
    switch (srcSize) {
    case 7:
      bitD->bitContainer += (BitContainerType)(((const BYTE *)(srcBuffer))[6]) << ((sizeof((bitD->bitContainer))) * 8 - 16);
    ;
    ;
    case 6:
      bitD->bitContainer += (BitContainerType)(((const BYTE *)(srcBuffer))[5]) << ((sizeof((bitD->bitContainer))) * 8 - 24);
    ;
    ;
    case 5:
      bitD->bitContainer += (BitContainerType)(((const BYTE *)(srcBuffer))[4]) << ((sizeof((bitD->bitContainer))) * 8 - 32);
    ;
    ;
    case 4:
      bitD->bitContainer += (BitContainerType)(((const BYTE *)(srcBuffer))[3]) << 24;
    ;
    ;
    case 3:
      bitD->bitContainer += (BitContainerType)(((const BYTE *)(srcBuffer))[2]) << 16;
    ;
    ;
    case 2:
      bitD->bitContainer += (BitContainerType)(((const BYTE *)(srcBuffer))[1]) << 8;
    ;
    ;
    default:
      break;
    }
    {
      const BYTE lastByte = ((const BYTE *)srcBuffer)[srcSize - 1];
      bitD->bitsConsumed = lastByte ? 8 - ZSTD_highbit32(lastByte) : 0;
      if (lastByte == 0)
        return ((size_t)-ZSTD_error_corruption_detected);
    }
    bitD->bitsConsumed += (U32)((sizeof((bitD->bitContainer))) - srcSize) * 8;
  }
  return srcSize;
}

c_pp "static inline BitContainerType BIT_getUpperBits(BitContainerType, const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline BitContainerType BIT_getUpperBits(BitContainerType bitContainer, const U32 start) {
  return bitContainer >> start;
}

c_pp "static inline BitContainerType BIT_getMiddleBits(BitContainerType, const U32, const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline BitContainerType BIT_getMiddleBits(BitContainerType bitContainer, const U32 start, const U32 nbBits) {
  const U32 regMask = (sizeof((bitContainer))) * 8 - 1;
  ((void)0);
  return (bitContainer >> (start & regMask)) & ((((U64)1) << nbBits) - 1);
}

c_pp "static inline BitContainerType BIT_lookBits(const BIT_DStream_t *, U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline BitContainerType BIT_lookBits(const BIT_DStream_t * bitD, U32 nbBits) {
  return BIT_getMiddleBits(bitD->bitContainer, ((sizeof((bitD->bitContainer))) * 8) - bitD->bitsConsumed - nbBits, nbBits);
}

c_pp "__attribute__((unused))"
c_fn static inline BitContainerType BIT_lookBitsFast(const BIT_DStream_t * bitD, U32 nbBits) {
  const U32 regMask = (sizeof((bitD->bitContainer))) * 8 - 1;
  ((void)0);
  return (bitD->bitContainer << (bitD->bitsConsumed & regMask)) >> (((regMask + 1) - nbBits) & regMask);
}

c_pp "static inline void BIT_skipBits(BIT_DStream_t *, U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void BIT_skipBits(BIT_DStream_t * bitD, U32 nbBits) {
  bitD->bitsConsumed += nbBits;
}

c_pp "__attribute__((unused))"
c_fn static inline BitContainerType BIT_readBits(BIT_DStream_t * bitD, unsigned int nbBits) {
  const BitContainerType value = BIT_lookBits(bitD, nbBits);
  BIT_skipBits(bitD, nbBits);
  return value;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t BIT_readBitsFast(BIT_DStream_t * bitD, unsigned int nbBits) {
  const BitContainerType value = BIT_lookBitsFast(bitD, nbBits);
  ((void)0);
  BIT_skipBits(bitD, nbBits);
  return value;
}

c_pp "__attribute__((unused))"
c_fn static inline BIT_DStream_status BIT_reloadDStream_internal(BIT_DStream_t * bitD) {
  ((void)0);
  bitD->ptr -= bitD->bitsConsumed >> 3;
  ((void)0);
  bitD->bitsConsumed &= 7;
  bitD->bitContainer = MEM_readLEST(bitD->ptr);
  return BIT_DStream_unfinished;
}

c_pp "__attribute__((unused))"
c_fn static inline BIT_DStream_status BIT_reloadDStreamFast(BIT_DStream_t * bitD) {
  if ((__builtin_expect((bitD->ptr < bitD->limitPtr), 0)))
    return BIT_DStream_overflow;
  return BIT_reloadDStream_internal(bitD);
}

c_pp "__attribute__((unused))"
c_fn static inline BIT_DStream_status BIT_reloadDStream(BIT_DStream_t * bitD) {
  if ((__builtin_expect((bitD->bitsConsumed > ((sizeof((bitD->bitContainer))) * 8)), 0))) {
    static const BitContainerType zeroFilled = 0;
    bitD->ptr = (const char *)&zeroFilled;
    return BIT_DStream_overflow;
  }
  ((void)0);
  if (bitD->ptr >= bitD->limitPtr) {
    return BIT_reloadDStream_internal(bitD);
  }
  if (bitD->ptr == bitD->start) {
    if (bitD->bitsConsumed < (sizeof((bitD->bitContainer))) * 8)
      return BIT_DStream_endOfBuffer;
    return BIT_DStream_completed;
  }
  {
    U32 nbBytes = bitD->bitsConsumed >> 3;
    BIT_DStream_status result = BIT_DStream_unfinished;
    if (nbBytes > (size_t)(bitD->ptr - bitD->start)) {
      nbBytes = (U32)(bitD->ptr - bitD->start);
      result = BIT_DStream_endOfBuffer;
    }
    bitD->ptr -= nbBytes;
    bitD->bitsConsumed -= nbBytes * 8;
    bitD->bitContainer = MEM_readLEST(bitD->ptr);
    return result;
  }
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned int BIT_endOfDStream(const BIT_DStream_t * DStream) {
  return ((DStream->ptr == DStream->start) && (DStream->bitsConsumed == (sizeof((DStream->bitContainer))) * 8));
}

c_proto size_t FSE_buildCTable_wksp(FSE_CTable * ct, const short * normalizedCounter, unsigned int maxSymbolValue, unsigned int tableLog, void * workSpace, size_t wkspSize);

c_typedef enum { FSE_repeat_none, FSE_repeat_check, FSE_repeat_valid } FSE_repeat;

c_typedef struct {
  ptrdiff_t value;
  const void * stateTable;
  const void * symbolTT;
  unsigned int stateLog;
} FSE_CState_t;

c_proto static void FSE_initCState(FSE_CState_t * CStatePtr, const FSE_CTable * ct);

c_proto static void FSE_encodeSymbol(BIT_CStream_t * bitC, FSE_CState_t * CStatePtr, unsigned int symbol);

c_proto static void FSE_flushCState(BIT_CStream_t * bitC, const FSE_CState_t * CStatePtr);

c_typedef struct {
  size_t state;
  const void * table;
} FSE_DState_t;

c_proto static void FSE_initDState(FSE_DState_t * DStatePtr, BIT_DStream_t * bitD, const FSE_DTable * dt);

c_proto static unsigned char FSE_decodeSymbol(FSE_DState_t * DStatePtr, BIT_DStream_t * bitD);

c_proto static unsigned int FSE_endOfDState(const FSE_DState_t * DStatePtr);

c_proto static unsigned char FSE_decodeSymbolFast(FSE_DState_t * DStatePtr, BIT_DStream_t * bitD);

c_typedef struct {
  int deltaFindState;
  U32 deltaNbBits;
} FSE_symbolCompressionTransform;

c_pp "__attribute__((unused))"
c_fn static inline void FSE_initCState(FSE_CState_t * statePtr, const FSE_CTable * ct) {
  const void * ptr = ct;
  const U16 * u16ptr = (const U16 *)ptr;
  const U32 tableLog = MEM_read16(ptr);
  statePtr->value = (ptrdiff_t)1 << tableLog;
  statePtr->stateTable = u16ptr + 2;
  statePtr->symbolTT = ct + 1 + (tableLog ? (1 << (tableLog - 1)) : 1);
  statePtr->stateLog = tableLog;
}

c_pp "__attribute__((unused))"
c_fn static inline void FSE_initCState2(FSE_CState_t * statePtr, const FSE_CTable * ct, U32 symbol) {
  FSE_initCState(statePtr, ct);
  {
    const FSE_symbolCompressionTransform symbolTT = ((const FSE_symbolCompressionTransform *)(statePtr->symbolTT))[symbol];
    const U16 * stateTable = (const U16 *)(statePtr->stateTable);
    U32 nbBitsOut = (U32)((symbolTT.deltaNbBits + (1 << 15)) >> 16);
    statePtr->value = (nbBitsOut << 16) - symbolTT.deltaNbBits;
    statePtr->value = stateTable[(statePtr->value >> nbBitsOut) + symbolTT.deltaFindState];
  }
}

c_pp "__attribute__((unused))"
c_fn static inline void FSE_encodeSymbol(BIT_CStream_t * bitC, FSE_CState_t * statePtr, unsigned int symbol) {
  const FSE_symbolCompressionTransform symbolTT = ((const FSE_symbolCompressionTransform *)(statePtr->symbolTT))[symbol];
  const U16 *const stateTable = (const U16 *)(statePtr->stateTable);
  const U32 nbBitsOut = (U32)((statePtr->value + symbolTT.deltaNbBits) >> 16);
  BIT_addBits(bitC, (BitContainerType)statePtr->value, nbBitsOut);
  statePtr->value = stateTable[(statePtr->value >> nbBitsOut) + symbolTT.deltaFindState];
}

c_pp "__attribute__((unused))"
c_fn static inline void FSE_flushCState(BIT_CStream_t * bitC, const FSE_CState_t * statePtr) {
  BIT_addBits(bitC, (BitContainerType)statePtr->value, statePtr->stateLog);
  BIT_flushBits(bitC);
}

c_pp "__attribute__((unused))"
c_fn static inline U32 FSE_getMaxNbBits(const void * symbolTTPtr, U32 symbolValue) {
  const FSE_symbolCompressionTransform * symbolTT = (const FSE_symbolCompressionTransform *)symbolTTPtr;
  return (symbolTT[symbolValue].deltaNbBits + ((1 << 16) - 1)) >> 16;
}

c_pp "__attribute__((unused))"
c_fn static inline U32 FSE_bitCost(const void * symbolTTPtr, U32 tableLog, U32 symbolValue, U32 accuracyLog) {
  const FSE_symbolCompressionTransform * symbolTT = (const FSE_symbolCompressionTransform *)symbolTTPtr;
  const U32 minNbBits = symbolTT[symbolValue].deltaNbBits >> 16;
  const U32 threshold = (minNbBits + 1) << 16;
  ((void)0);
  ((void)0);
  {
    const U32 tableSize = 1 << tableLog;
    const U32 deltaFromThreshold = threshold - (symbolTT[symbolValue].deltaNbBits + tableSize);
    const U32 normalizedDeltaFromThreshold = (deltaFromThreshold << accuracyLog) >> tableLog;
    const U32 bitMultiplier = 1 << accuracyLog;
    ((void)0);
    ((void)0);
    return (minNbBits + 1) * bitMultiplier - normalizedDeltaFromThreshold;
  }
}

c_typedef struct {
  U16 tableLog;
  U16 fastMode;
} FSE_DTableHeader;

c_typedef struct {
  unsigned short newState;
  unsigned char symbol;
  unsigned char nbBits;
} FSE_decode_t;

c_pp "__attribute__((unused))"
c_fn static inline void FSE_initDState(FSE_DState_t * DStatePtr, BIT_DStream_t * bitD, const FSE_DTable * dt) {
  const void * ptr = dt;
  const FSE_DTableHeader *const DTableH = (const FSE_DTableHeader *)ptr;
  DStatePtr->state = BIT_readBits(bitD, DTableH->tableLog);
  BIT_reloadDStream(bitD);
  DStatePtr->table = dt + 1;
}

c_pp "__attribute__((unused))"
c_fn static inline BYTE FSE_peekSymbol(const FSE_DState_t * DStatePtr) {
  const FSE_decode_t DInfo = ((const FSE_decode_t *)(DStatePtr->table))[DStatePtr->state];
  return DInfo.symbol;
}

c_pp "__attribute__((unused))"
c_fn static inline void FSE_updateState(FSE_DState_t * DStatePtr, BIT_DStream_t * bitD) {
  const FSE_decode_t DInfo = ((const FSE_decode_t *)(DStatePtr->table))[DStatePtr->state];
  const U32 nbBits = DInfo.nbBits;
  const size_t lowBits = BIT_readBits(bitD, nbBits);
  DStatePtr->state = DInfo.newState + lowBits;
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned char FSE_decodeSymbol(FSE_DState_t * DStatePtr, BIT_DStream_t * bitD) {
  const FSE_decode_t DInfo = ((const FSE_decode_t *)(DStatePtr->table))[DStatePtr->state];
  const U32 nbBits = DInfo.nbBits;
  const BYTE symbol = DInfo.symbol;
  const size_t lowBits = BIT_readBits(bitD, nbBits);
  DStatePtr->state = DInfo.newState + lowBits;
  return symbol;
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned char FSE_decodeSymbolFast(FSE_DState_t * DStatePtr, BIT_DStream_t * bitD) {
  const FSE_decode_t DInfo = ((const FSE_decode_t *)(DStatePtr->table))[DStatePtr->state];
  const U32 nbBits = DInfo.nbBits;
  const BYTE symbol = DInfo.symbol;
  const size_t lowBits = BIT_readBitsFast(bitD, nbBits);
  DStatePtr->state = DInfo.newState + lowBits;
  return symbol;
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned int FSE_endOfDState(const FSE_DState_t * DStatePtr) {
  return DStatePtr->state == 0;
}

c_typedef size_t HUF_CElt;

c_enum {
  HUF_flags_bmi2 = (1 << 0),
  HUF_flags_optimalDepth = (1 << 1),
  HUF_flags_preferRepeat = (1 << 2),
  HUF_flags_suspectUncompressible = (1 << 3),
  HUF_flags_disableAsm = (1 << 4),
  HUF_flags_disableFast = (1 << 5)
};

c_proto unsigned int HUF_optimalTableLog(unsigned int maxTableLog, size_t srcSize, unsigned int maxSymbolValue, void * workSpace, size_t wkspSize, HUF_CElt * table, const unsigned int * count, int flags);

c_proto size_t HUF_writeCTable_wksp(void * dst, size_t maxDstSize, const HUF_CElt * CTable, unsigned int maxSymbolValue, unsigned int huffLog, void * workspace, size_t workspaceSize);

c_proto size_t HUF_estimateCompressedSize(const HUF_CElt * CTable, const unsigned int * count, unsigned int maxSymbolValue);

c_proto int HUF_validateCTable(const HUF_CElt * CTable, const unsigned int * count, unsigned int maxSymbolValue);

c_typedef enum { HUF_repeat_none, HUF_repeat_check, HUF_repeat_valid } HUF_repeat;

c_proto size_t HUF_buildCTable_wksp(HUF_CElt * tree, const unsigned int * count, U32 maxSymbolValue, U32 maxNbBits, void * workSpace, size_t wkspSize);

c_proto size_t HUF_readCTable(HUF_CElt * CTable, unsigned int * maxSymbolValuePtr, const void * src, size_t srcSize, unsigned int * hasZeroWeights);

c_typedef struct {
  U32 f1c;
  U32 f1d;
  U32 f7b;
  U32 f7c;
} ZSTD_cpuid_t;

c_pp "__attribute__((unused))"
c_fn static inline ZSTD_cpuid_t ZSTD_cpuid(void) {
  U32 f1c = 0;
  U32 f1d = 0;
  U32 f7b = 0;
  U32 f7c = 0;
  U32 n;
  __asm__("cpuid" : "=a"(n) : "a"(0) : "ebx", "ecx", "edx");
  if (n >= 1) {
    U32 f1a;
    __asm__("cpuid" : "=a"(f1a), "=c"(f1c), "=d"(f1d) : "a"(1) : "ebx");
  }
  if (n >= 7) {
    U32 f7a;
    __asm__("cpuid" : "=a"(f7a), "=b"(f7b), "=c"(f7c) : "a"(7), "c"(0) : "edx");
  }
  {
    ZSTD_cpuid_t cpuid;
    cpuid.f1c = f1c;
    cpuid.f1d = f1d;
    cpuid.f7b = f7b;
    cpuid.f7c = f7c;
    return cpuid;
  }
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_sse3(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 0)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_pclmuldq(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 1)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_dtes64(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 2)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_monitor(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 3)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_dscpl(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 4)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_vmx(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 5)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_smx(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 6)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_eist(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 7)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_tm2(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 8)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_ssse3(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 9)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_cnxtid(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 10)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_fma(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 12)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_cx16(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 13)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_xtpr(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 14)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_pdcm(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 15)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_pcid(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 17)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_dca(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 18)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_sse41(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 19)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_sse42(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 20)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_x2apic(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 21)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_movbe(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 22)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_popcnt(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 23)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_tscdeadline(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 24)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_aes(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 25)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_xsave(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 26)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_osxsave(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 27)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_avx(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 28)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_f16c(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 29)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_rdrand(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1c) & (1U << 30)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_fpu(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 0)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_vme(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 1)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_de(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 2)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_pse(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 3)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_tsc(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 4)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_msr(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 5)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_pae(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 6)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_mce(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 7)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_cx8(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 8)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_apic(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 9)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_sep(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 11)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_mtrr(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 12)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_pge(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 13)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_mca(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 14)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_cmov(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 15)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_pat(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 16)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_pse36(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 17)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_psn(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 18)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_clfsh(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 19)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_ds(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 21)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_acpi(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 22)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_mmx(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 23)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_fxsr(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 24)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_sse(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 25)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_sse2(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 26)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_ss(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 27)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_htt(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 28)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_tm(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 29)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_pbe(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f1d) & (1U << 31)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_bmi1(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 3)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_hle(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 4)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_avx2(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 5)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_smep(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 7)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_bmi2(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 8)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_erms(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 9)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_invpcid(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 10)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_rtm(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 11)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_mpx(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 14)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_avx512f(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 16)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_avx512dq(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 17)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_rdseed(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 18)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_adx(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 19)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_smap(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 20)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_avx512ifma(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 21)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_pcommit(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 22)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_clflushopt(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 23)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_clwb(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 24)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_avx512pf(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 26)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_avx512er(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 27)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_avx512cd(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 28)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_sha(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 29)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_avx512bw(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 30)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_avx512vl(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7b) & (1U << 31)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_prefetchwt1(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7c) & (1U << 0)) != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuid_avx512vbmi(const ZSTD_cpuid_t cpuid) {
  return ((cpuid.f7c) & (1U << 1)) != 0;
}

c_typedef enum { XXH_OK = 0, XXH_ERROR } XXH_errorcode;

c_typedef uint32_t XXH32_hash_t;

c_typedef uint64_t XXH64_hash_t;

c_fwd struct XXH64_state_s;

c_typedef struct XXH64_state_s XXH64_state_t;

c_proto XXH_errorcode ZSTD_XXH64_reset(XXH64_state_t * statePtr, XXH64_hash_t seed);

c_proto XXH_errorcode ZSTD_XXH64_update(XXH64_state_t * statePtr, const void * input, size_t length);

c_pp "XXH64_hash_t ZSTD_XXH64_digest(const XXH64_state_t *) __attribute__((pure));"
c_proto XXH64_hash_t ZSTD_XXH64_digest(const XXH64_state_t * statePtr);

c_struct XXH64_state_s {
  XXH64_hash_t total_len;
  XXH64_hash_t v[4];
  XXH64_hash_t mem64[4];
  XXH32_hash_t memsize;
  XXH32_hash_t reserved32;
  XXH64_hash_t reserved64;
};

c_fwd struct ZSTD_CCtx_s;

c_fwd struct ZSTD_CCtx_params_s;

c_typedef struct {
  unsigned int version;
  int streaming;
  unsigned int dictionaryID;
  int dictionaryIsCold;
  size_t dictionarySize;
  size_t uncompressedSize;
  size_t compressedSize;
  const struct ZSTD_CCtx_params_s * params;
  const struct ZSTD_CCtx_s * cctx;
  const struct ZSTD_DCtx_s * dctx;
} ZSTD_Trace;

c_typedef unsigned long long ZSTD_TraceCtx;

c_pp "ZSTD_TraceCtx ZSTD_trace_compress_begin(const struct ZSTD_CCtx_s *) __attribute__((weak));"
c_proto ZSTD_TraceCtx ZSTD_trace_compress_begin(const struct ZSTD_CCtx_s * cctx);

c_pp "void ZSTD_trace_compress_end(ZSTD_TraceCtx, const ZSTD_Trace *) __attribute__((weak));"
c_proto void ZSTD_trace_compress_end(ZSTD_TraceCtx ctx, const ZSTD_Trace * trace);

c_pp "__attribute__((unused))"
c_global static const U32 repStartValue[3] = { 1, 4, 8 };

c_pp "__attribute__((unused))"
c_global static const size_t ZSTD_fcs_fieldSize[4] = { 0, 2, 4, 8 };

c_pp "__attribute__((unused))"
c_global static const size_t ZSTD_did_fieldSize[4] = { 0, 1, 2, 4 };

c_pp "__attribute__((unused))"
c_global static const size_t ZSTD_blockHeaderSize = 3;

c_enum { bt_raw, bt_rle, bt_compressed, bt_reserved };

c_typedef enum { set_basic, set_rle, set_compressed, set_repeat } SymbolEncodingType_e;

c_pp "__attribute__((unused))"
c_global static const U8 LL_bits[36] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  1, 1, 1, 1, 2, 2, 3, 3,
  4, 6, 7, 8, 9, 10, 11, 12,
  13, 14, 15, 16
};

c_pp "__attribute__((unused))"
c_global static const S16 LL_defaultNorm[36] = {
  4, 3, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 1, 1, 1,
  2, 2, 2, 2, 2, 2, 2, 2,
  2, 3, 2, 1, 1, 1, 1, 1,
  -1, -1, -1, -1
};

c_pp "__attribute__((unused))"
c_global static const U32 LL_defaultNormLog = 6;

c_pp "__attribute__((unused))"
c_global static const U8 ML_bits[53] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  1, 1, 1, 1, 2, 2, 3, 3,
  4, 4, 5, 7, 8, 9, 10, 11,
  12, 13, 14, 15, 16
};

c_pp "__attribute__((unused))"
c_global static const S16 ML_defaultNorm[53] = {
  1, 4, 3, 2, 2, 2, 2, 2,
  2, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, -1, -1,
  -1, -1, -1, -1, -1
};

c_pp "__attribute__((unused))"
c_global static const U32 ML_defaultNormLog = 6;

c_pp "__attribute__((unused))"
c_global static const S16 OF_defaultNorm[29] = {
  1, 1, 1, 1, 1, 1, 2, 2,
  2, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  -1, -1, -1, -1, -1
};

c_pp "__attribute__((unused))"
c_global static const U32 OF_defaultNormLog = 5;

c_fn static void ZSTD_copy8(void * dst, const void * src) {
  __builtin_memcpy((dst), (src), (8));
}

c_fn static void ZSTD_copy16(void * dst, const void * src) {
  _mm_storeu_si128((__m128i *)dst, _mm_loadu_si128((const __m128i *)src));
}

c_typedef enum { ZSTD_no_overlap, ZSTD_overlap_src_before_dst } ZSTD_overlap_e;

c_pp "static inline void ZSTD_wildcopy(void *, const void *, size_t, const ZSTD_overlap_e) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_wildcopy(void * dst, const void * src, size_t length, const ZSTD_overlap_e ovtype) {
  ptrdiff_t diff = (BYTE *)dst - (const BYTE *)src;
  const BYTE * ip = (const BYTE *)src;
  BYTE * op = (BYTE *)dst;
  BYTE *const oend = op + length;
  if (ovtype == ZSTD_overlap_src_before_dst && diff < 16) {
    do {
      do {
        ZSTD_copy8(op, ip);
        op += 8;
        ip += 8;
      } while (0);
    } while (op < oend);
  } else {
    ((void)0);
    ZSTD_copy16(op, ip);
    if (16 >= length)
      return;
    op += 16;
    ip += 16;
    do {
      do {
        ZSTD_copy16(op, ip);
        op += 16;
        ip += 16;
      } while (0);
      do {
        ZSTD_copy16(op, ip);
        op += 16;
        ip += 16;
      } while (0);
    } while (op < oend);
  }
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_limitCopy(void * dst, size_t dstCapacity, const void * src, size_t srcSize) {
  const size_t length = ((dstCapacity) < (srcSize) ? (dstCapacity) : (srcSize));
  if (length > 0) {
    __builtin_memcpy((dst), (src), (length));
  }
  return length;
}

c_typedef enum { ZSTD_bm_buffered = 0, ZSTD_bm_stable = 1 } ZSTD_bufferMode_e;

c_proto void ZSTD_invalidateRepCodes(ZSTD_CCtx * cctx);

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuSupportsBmi2(void) {
  ZSTD_cpuid_t cpuid = ZSTD_cpuid();
  return ZSTD_cpuid_bmi1(cpuid) && ZSTD_cpuid_bmi2(cpuid);
}

c_typedef enum { ZSTD_cwksp_alloc_objects, ZSTD_cwksp_alloc_aligned_init_once, ZSTD_cwksp_alloc_aligned, ZSTD_cwksp_alloc_buffers } ZSTD_cwksp_alloc_phase_e;

c_typedef enum { ZSTD_cwksp_dynamic_alloc, ZSTD_cwksp_static_alloc } ZSTD_cwksp_static_alloc_e;

c_typedef struct {
  void * workspace;
  void * workspaceEnd;
  void * objectEnd;
  void * tableEnd;
  void * tableValidEnd;
  void * allocStart;
  void * initOnceStart;
  BYTE allocFailed;
  int workspaceOversizedDuration;
  ZSTD_cwksp_alloc_phase_e phase;
  ZSTD_cwksp_static_alloc_e isStatic;
} ZSTD_cwksp;

c_proto static inline size_t ZSTD_cwksp_available_space(ZSTD_cwksp * ws);

c_proto static inline void * ZSTD_cwksp_initialAllocStart(ZSTD_cwksp * ws);

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_cwksp_assert_internal_consistency(ZSTD_cwksp * ws) {
  (void)ws;
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_cwksp_align(size_t size, size_t align) {
  const size_t mask = align - 1;
  ((void)0);
  return (size + mask) & ~mask;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_cwksp_alloc_size(size_t size) {
  if (size == 0)
    return 0;
  return size;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_cwksp_aligned_alloc_size(size_t size, size_t alignment) {
  return ZSTD_cwksp_alloc_size(ZSTD_cwksp_align(size, alignment));
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_cwksp_aligned64_alloc_size(size_t size) {
  return ZSTD_cwksp_aligned_alloc_size(size, 64);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_cwksp_slack_space_required(void) {
  const size_t slackSpace = 64 * 2;
  return slackSpace;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_cwksp_bytes_to_align_ptr(void * ptr, const size_t alignBytes) {
  const size_t alignBytesMask = alignBytes - 1;
  const size_t bytes = (alignBytes - ((size_t)ptr & (alignBytesMask))) & alignBytesMask;
  ((void)0);
  ((void)0);
  return bytes;
}

c_pp "__attribute__((unused))"
c_fn static inline void * ZSTD_cwksp_initialAllocStart(ZSTD_cwksp * ws) {
  char * endPtr = (char *)ws->workspaceEnd;
  ((void)0);
  endPtr = endPtr - ((size_t)endPtr % 64);
  return (void *)endPtr;
}

c_pp "__attribute__((unused))"
c_fn static inline void * ZSTD_cwksp_reserve_internal_buffer_space(ZSTD_cwksp * ws, const size_t bytes) {
  void *const alloc = (BYTE *)ws->allocStart - bytes;
  void *const bottom = ws->tableEnd;
  do {
  } while (0);
  ZSTD_cwksp_assert_internal_consistency(ws);
  ((void)0);
  if (alloc < bottom) {
    do {
    } while (0);
    ws->allocFailed = 1;
    return 0;
  }
  if (alloc < ws->tableValidEnd) {
    ws->tableValidEnd = alloc;
  }
  ws->allocStart = alloc;
  return alloc;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_cwksp_internal_advance_phase(ZSTD_cwksp * ws, ZSTD_cwksp_alloc_phase_e phase) {
  ((void)0);
  if (phase > ws->phase) {
    if (ws->phase < ZSTD_cwksp_alloc_aligned_init_once && phase >= ZSTD_cwksp_alloc_aligned_init_once) {
      ws->tableValidEnd = ws->objectEnd;
      ws->initOnceStart = ZSTD_cwksp_initialAllocStart(ws);
      {
        void *const alloc = ws->objectEnd;
        const size_t bytesToAlign = ZSTD_cwksp_bytes_to_align_ptr(alloc, 64);
        void *const objectEnd = (BYTE *)alloc + bytesToAlign;
        do {
        } while (0);
        do {
          if (objectEnd > ws->workspaceEnd) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("table phase - alignment initial allocation failed!");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_memory_allocation);
          }
        } while (0);
        ws->objectEnd = objectEnd;
        ws->tableEnd = objectEnd;
        if (ws->tableValidEnd < ws->tableEnd) {
          ws->tableValidEnd = ws->tableEnd;
        }
      }
    }
    ws->phase = phase;
    ZSTD_cwksp_assert_internal_consistency(ws);
  }
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cwksp_owns_buffer(const ZSTD_cwksp * ws, const void * ptr) {
  return (ptr != 0) && (ws->workspace <= ptr) && (ptr < ws->workspaceEnd);
}

c_pp "__attribute__((unused))"
c_fn static inline void * ZSTD_cwksp_reserve_internal(ZSTD_cwksp * ws, size_t bytes, ZSTD_cwksp_alloc_phase_e phase) {
  void * alloc;
  if (ERR_isError(ZSTD_cwksp_internal_advance_phase(ws, phase)) || bytes == 0) {
    return 0;
  }
  alloc = ZSTD_cwksp_reserve_internal_buffer_space(ws, bytes);
  return alloc;
}

c_pp "__attribute__((unused))"
c_fn static inline BYTE * ZSTD_cwksp_reserve_buffer(ZSTD_cwksp * ws, size_t bytes) {
  return (BYTE *)ZSTD_cwksp_reserve_internal(ws, bytes, ZSTD_cwksp_alloc_buffers);
}

c_pp "__attribute__((unused))"
c_fn static inline void * ZSTD_cwksp_reserve_aligned_init_once(ZSTD_cwksp * ws, size_t bytes) {
  const size_t alignedBytes = ZSTD_cwksp_align(bytes, 64);
  void * ptr = ZSTD_cwksp_reserve_internal(ws, alignedBytes, ZSTD_cwksp_alloc_aligned_init_once);
  ((void)0);
  if (ptr && ptr < ws->initOnceStart) {
    __builtin_memset((ptr), (0), ((((size_t)((U8 *)ws->initOnceStart - (U8 *)ptr)) < (alignedBytes) ? ((size_t)((U8 *)ws->initOnceStart - (U8 *)ptr)) : (alignedBytes))));
    ws->initOnceStart = ptr;
  }
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline void * ZSTD_cwksp_reserve_aligned64(ZSTD_cwksp * ws, size_t bytes) {
  void *const ptr = ZSTD_cwksp_reserve_internal(ws, ZSTD_cwksp_align(bytes, 64), ZSTD_cwksp_alloc_aligned);
  ((void)0);
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline void * ZSTD_cwksp_reserve_table(ZSTD_cwksp * ws, size_t bytes) {
  const ZSTD_cwksp_alloc_phase_e phase = ZSTD_cwksp_alloc_aligned_init_once;
  void * alloc;
  void * end;
  void * top;
  if (ws->phase < phase) {
    if (ERR_isError(ZSTD_cwksp_internal_advance_phase(ws, phase))) {
      return 0;
    }
  }
  alloc = ws->tableEnd;
  end = (BYTE *)alloc + bytes;
  top = ws->allocStart;
  do {
  } while (0);
  ((void)0);
  ZSTD_cwksp_assert_internal_consistency(ws);
  ((void)0);
  if (end > top) {
    do {
    } while (0);
    ws->allocFailed = 1;
    return 0;
  }
  ws->tableEnd = end;
  ((void)0);
  ((void)0);
  return alloc;
}

c_pp "__attribute__((unused))"
c_fn static inline void * ZSTD_cwksp_reserve_object(ZSTD_cwksp * ws, size_t bytes) {
  const size_t roundedBytes = ZSTD_cwksp_align(bytes, (sizeof(void *)));
  void * alloc = ws->objectEnd;
  void * end = (BYTE *)alloc + roundedBytes;
  do {
  } while (0);
  ((void)0);
  ((void)0);
  ZSTD_cwksp_assert_internal_consistency(ws);
  if (ws->phase != ZSTD_cwksp_alloc_objects || end > ws->workspaceEnd) {
    do {
    } while (0);
    ws->allocFailed = 1;
    return 0;
  }
  ws->objectEnd = end;
  ws->tableEnd = end;
  ws->tableValidEnd = end;
  return alloc;
}

c_pp "__attribute__((unused))"
c_fn static inline void * ZSTD_cwksp_reserve_object_aligned(ZSTD_cwksp * ws, size_t byteSize, size_t alignment) {
  const size_t mask = alignment - 1;
  const size_t surplus = (alignment > (sizeof(void *))) ? alignment - (sizeof(void *)) : 0;
  void *const start = ZSTD_cwksp_reserve_object(ws, byteSize + surplus);
  if (start == 0)
    return 0;
  if (surplus == 0)
    return start;
  ((void)0);
  return (void *)(((size_t)start + surplus) & ~mask);
}

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_cwksp_mark_tables_dirty(ZSTD_cwksp * ws) {
  do {
  } while (0);
  ((void)0);
  ((void)0);
  ws->tableValidEnd = ws->objectEnd;
  ZSTD_cwksp_assert_internal_consistency(ws);
}

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_cwksp_mark_tables_clean(ZSTD_cwksp * ws) {
  do {
  } while (0);
  ((void)0);
  ((void)0);
  if (ws->tableValidEnd < ws->tableEnd) {
    ws->tableValidEnd = ws->tableEnd;
  }
  ZSTD_cwksp_assert_internal_consistency(ws);
}

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_cwksp_clean_tables(ZSTD_cwksp * ws) {
  do {
  } while (0);
  ((void)0);
  ((void)0);
  if (ws->tableValidEnd < ws->tableEnd) {
    __builtin_memset((ws->tableValidEnd), (0), ((size_t)((BYTE *)ws->tableEnd - (BYTE *)ws->tableValidEnd)));
  }
  ZSTD_cwksp_mark_tables_clean(ws);
}

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_cwksp_clear_tables(ZSTD_cwksp * ws) {
  do {
  } while (0);
  ws->tableEnd = ws->objectEnd;
  ZSTD_cwksp_assert_internal_consistency(ws);
}

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_cwksp_clear(ZSTD_cwksp * ws) {
  do {
  } while (0);
  ws->tableEnd = ws->objectEnd;
  ws->allocStart = ZSTD_cwksp_initialAllocStart(ws);
  ws->allocFailed = 0;
  if (ws->phase > ZSTD_cwksp_alloc_aligned_init_once) {
    ws->phase = ZSTD_cwksp_alloc_aligned_init_once;
  }
  ZSTD_cwksp_assert_internal_consistency(ws);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_cwksp_sizeof(const ZSTD_cwksp * ws) {
  return (size_t)((BYTE *)ws->workspaceEnd - (BYTE *)ws->workspace);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_cwksp_used(const ZSTD_cwksp * ws) {
  return (size_t)((BYTE *)ws->tableEnd - (BYTE *)ws->workspace) + (size_t)((BYTE *)ws->workspaceEnd - (BYTE *)ws->allocStart);
}

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_cwksp_init(ZSTD_cwksp * ws, void * start, size_t size, ZSTD_cwksp_static_alloc_e isStatic) {
  do {
  } while (0);
  ((void)0);
  ws->workspace = start;
  ws->workspaceEnd = (BYTE *)start + size;
  ws->objectEnd = ws->workspace;
  ws->tableValidEnd = ws->objectEnd;
  ws->initOnceStart = ZSTD_cwksp_initialAllocStart(ws);
  ws->phase = ZSTD_cwksp_alloc_objects;
  ws->isStatic = isStatic;
  ZSTD_cwksp_clear(ws);
  ws->workspaceOversizedDuration = 0;
  ZSTD_cwksp_assert_internal_consistency(ws);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_cwksp_create(ZSTD_cwksp * ws, size_t size, ZSTD_customMem customMem) {
  void * workspace = ZSTD_customMalloc(size, customMem);
  do {
  } while (0);
  do {
    if (workspace == 0) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("NULL pointer!");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_memory_allocation);
    }
  } while (0);
  ZSTD_cwksp_init(ws, workspace, size, ZSTD_cwksp_dynamic_alloc);
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_cwksp_free(ZSTD_cwksp * ws, ZSTD_customMem customMem) {
  void * ptr = ws->workspace;
  do {
  } while (0);
  __builtin_memset((ws), (0), ((sizeof(ZSTD_cwksp))));
  ZSTD_customFree(ptr, customMem);
}

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_cwksp_move(ZSTD_cwksp * dst, ZSTD_cwksp * src) {
  *dst = *src;
  __builtin_memset((src), (0), ((sizeof(ZSTD_cwksp))));
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cwksp_reserve_failed(const ZSTD_cwksp * ws) {
  return ws->allocFailed;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cwksp_estimated_space_within_bounds(const ZSTD_cwksp *const ws, const size_t estimatedSpace) {
  return (estimatedSpace - ZSTD_cwksp_slack_space_required()) <= ZSTD_cwksp_used(ws) && ZSTD_cwksp_used(ws) <= estimatedSpace;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_cwksp_available_space(ZSTD_cwksp * ws) {
  return (size_t)((BYTE *)ws->allocStart - (BYTE *)ws->tableEnd);
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cwksp_check_available(ZSTD_cwksp * ws, size_t additionalNeededSpace) {
  return ZSTD_cwksp_available_space(ws) >= additionalNeededSpace;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cwksp_check_too_large(ZSTD_cwksp * ws, size_t additionalNeededSpace) {
  return ZSTD_cwksp_check_available(ws, additionalNeededSpace * 3);
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cwksp_check_wasteful(ZSTD_cwksp * ws, size_t additionalNeededSpace) {
  return ZSTD_cwksp_check_too_large(ws, additionalNeededSpace) && ws->workspaceOversizedDuration > 128;
}

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_cwksp_bump_oversized_duration(ZSTD_cwksp * ws, size_t additionalNeededSpace) {
  if (ZSTD_cwksp_check_too_large(ws, additionalNeededSpace)) {
    ws->workspaceOversizedDuration++;
  } else {
    ws->workspaceOversizedDuration = 0;
  }
}

c_proto size_t ZSTD_splitBlock(const void * blockStart, size_t blockSize, int level, void * workspace, size_t wkspSize);

c_typedef enum { ZSTDcs_created = 0, ZSTDcs_init, ZSTDcs_ongoing, ZSTDcs_ending } ZSTD_compressionStage_e;

c_typedef enum { zcss_init = 0, zcss_load, zcss_flush } ZSTD_cStreamStage;

c_struct ZSTD_prefixDict_s {
  const void * dict;
  size_t dictSize;
  ZSTD_dictContentType_e dictContentType;
};

c_typedef struct ZSTD_prefixDict_s ZSTD_prefixDict;

c_typedef struct {
  void * dictBuffer;
  const void * dict;
  size_t dictSize;
  ZSTD_dictContentType_e dictContentType;
  ZSTD_CDict * cdict;
} ZSTD_localDict;

c_typedef struct {
  HUF_CElt CTable[257];
  HUF_repeat repeatMode;
} ZSTD_hufCTables_t;

c_typedef struct {
  FSE_CTable offcodeCTable[193];
  FSE_CTable matchlengthCTable[363];
  FSE_CTable litlengthCTable[329];
  FSE_repeat offcode_repeatMode;
  FSE_repeat matchlength_repeatMode;
  FSE_repeat litlength_repeatMode;
} ZSTD_fseCTables_t;

c_typedef struct {
  ZSTD_hufCTables_t huf;
  ZSTD_fseCTables_t fse;
} ZSTD_entropyCTables_t;

c_struct SeqDef_s {
  U32 offBase;
  U16 litLength;
  U16 mlBase;
};

c_typedef struct SeqDef_s SeqDef;

c_typedef enum { ZSTD_llt_none = 0, ZSTD_llt_literalLength = 1, ZSTD_llt_matchLength = 2 } ZSTD_longLengthType_e;

c_typedef struct {
  SeqDef * sequencesStart;
  SeqDef * sequences;
  BYTE * litStart;
  BYTE * lit;
  BYTE * llCode;
  BYTE * mlCode;
  BYTE * ofCode;
  size_t maxNbSeq;
  size_t maxNbLit;
  ZSTD_longLengthType_e longLengthType;
  U32 longLengthPos;
} SeqStore_t;

c_typedef struct {
  U32 litLength;
  U32 matchLength;
} ZSTD_SequenceLength;

c_pp "__attribute__((unused))"
c_fn static inline ZSTD_SequenceLength ZSTD_getSequenceLength(const SeqStore_t * seqStore, const SeqDef * seq) {
  ZSTD_SequenceLength seqLen;
  seqLen.litLength = seq->litLength;
  seqLen.matchLength = seq->mlBase + 3;
  if (seqStore->longLengthPos == (U32)(seq - seqStore->sequencesStart)) {
    if (seqStore->longLengthType == ZSTD_llt_literalLength) {
      seqLen.litLength += 65536;
    }
    if (seqStore->longLengthType == ZSTD_llt_matchLength) {
      seqLen.matchLength += 65536;
    }
  }
  return seqLen;
}

c_proto const SeqStore_t * ZSTD_getSeqStore(const ZSTD_CCtx * ctx);

c_proto int ZSTD_seqToCodes(const SeqStore_t * seqStorePtr);

c_proto void ZSTD_deriveSeqStoreChunk(SeqStore_t * resultSeqStore, const SeqStore_t * originalSeqStore, size_t startIdx, size_t endIdx);

c_typedef struct {
  SymbolEncodingType_e hType;
  BYTE hufDesBuffer[128];
  size_t hufDesSize;
} ZSTD_hufCTablesMetadata_t;

c_typedef struct {
  SymbolEncodingType_e llType;
  SymbolEncodingType_e ofType;
  SymbolEncodingType_e mlType;
  BYTE fseTablesBuffer[133];
  size_t fseTablesSize;
  size_t lastCountSize;
} ZSTD_fseCTablesMetadata_t;

c_typedef struct {
  ZSTD_hufCTablesMetadata_t hufMetadata;
  ZSTD_fseCTablesMetadata_t fseMetadata;
} ZSTD_entropyCTablesMetadata_t;

c_proto size_t ZSTD_buildBlockEntropyStats(const SeqStore_t * seqStorePtr, const ZSTD_entropyCTables_t * prevEntropy, ZSTD_entropyCTables_t * nextEntropy, const ZSTD_CCtx_params * cctxParams, ZSTD_entropyCTablesMetadata_t * entropyMetadata, void * workspace, size_t wkspSize);

c_typedef struct {
  U32 off;
  U32 len;
} ZSTD_match_t;

c_typedef struct {
  U32 offset;
  U32 litLength;
  U32 matchLength;
} rawSeq;

c_typedef struct {
  rawSeq * seq;
  size_t pos;
  size_t posInSequence;
  size_t size;
  size_t capacity;
} RawSeqStore_t;

c_pp "__attribute__((unused))"
c_global static const RawSeqStore_t kNullRawSeqStore = { 0, 0, 0, 0, 0 };

c_typedef struct {
  int price;
  U32 off;
  U32 mlen;
  U32 litlen;
  U32 rep[3];
} ZSTD_optimal_t;

c_typedef enum { zop_dynamic = 0, zop_predef } ZSTD_OptPrice_e;

c_typedef struct {
  unsigned int * litFreq;
  unsigned int * litLengthFreq;
  unsigned int * matchLengthFreq;
  unsigned int * offCodeFreq;
  ZSTD_match_t * matchTable;
  ZSTD_optimal_t * priceTable;
  U32 litSum;
  U32 litLengthSum;
  U32 matchLengthSum;
  U32 offCodeSum;
  U32 litSumBasePrice;
  U32 litLengthSumBasePrice;
  U32 matchLengthSumBasePrice;
  U32 offCodeSumBasePrice;
  ZSTD_OptPrice_e priceType;
  const ZSTD_entropyCTables_t * symbolCosts;
  ZSTD_ParamSwitch_e literalCompressionMode;
} optState_t;

c_typedef struct {
  ZSTD_entropyCTables_t entropy;
  U32 rep[3];
} ZSTD_compressedBlockState_t;

c_typedef struct {
  const BYTE * nextSrc;
  const BYTE * base;
  const BYTE * dictBase;
  U32 dictLimit;
  U32 lowLimit;
  U32 nbOverflowCorrections;
} ZSTD_window_t;

c_fwd struct ZSTD_MatchState_t;

c_typedef struct ZSTD_MatchState_t ZSTD_MatchState_t;

c_struct ZSTD_MatchState_t {
  ZSTD_window_t window;
  U32 loadedDictEnd;
  U32 nextToUpdate;
  U32 hashLog3;
  U32 rowHashLog;
  BYTE * tagTable;
  U32 hashCache[8];
  U64 hashSalt;
  U32 hashSaltEntropy;
  U32 * hashTable;
  U32 * hashTable3;
  U32 * chainTable;
  int forceNonContiguous;
  int dedicatedDictSearch;
  optState_t opt;
  const ZSTD_MatchState_t * dictMatchState;
  ZSTD_compressionParameters cParams;
  const RawSeqStore_t * ldmSeqStore;
  int prefetchCDictTables;
  int lazySkipping;
};

c_typedef struct {
  ZSTD_compressedBlockState_t * prevCBlock;
  ZSTD_compressedBlockState_t * nextCBlock;
  ZSTD_MatchState_t matchState;
} ZSTD_blockState_t;

c_typedef struct {
  U32 offset;
  U32 checksum;
} ldmEntry_t;

c_typedef struct {
  const BYTE * split;
  U32 hash;
  U32 checksum;
  ldmEntry_t * bucket;
} ldmMatchCandidate_t;

c_typedef struct {
  ZSTD_window_t window;
  ldmEntry_t * hashTable;
  U32 loadedDictEnd;
  BYTE * bucketOffsets;
  size_t splitIndices[64];
  ldmMatchCandidate_t matchCandidates[64];
} ldmState_t;

c_typedef struct {
  ZSTD_ParamSwitch_e enableLdm;
  U32 hashLog;
  U32 bucketSizeLog;
  U32 minMatchLength;
  U32 hashRateLog;
  U32 windowLog;
} ldmParams_t;

c_typedef struct {
  int collectSequences;
  ZSTD_Sequence * seqStart;
  size_t seqIndex;
  size_t maxSequences;
} SeqCollector;

c_struct ZSTD_CCtx_params_s {
  ZSTD_format_e format;
  ZSTD_compressionParameters cParams;
  ZSTD_frameParameters fParams;
  int compressionLevel;
  int forceWindow;
  size_t targetCBlockSize;
  int srcSizeHint;
  ZSTD_dictAttachPref_e attachDictPref;
  ZSTD_ParamSwitch_e literalCompressionMode;
  int nbWorkers;
  size_t jobSize;
  int overlapLog;
  int rsyncable;
  ldmParams_t ldmParams;
  int enableDedicatedDictSearch;
  ZSTD_bufferMode_e inBufferMode;
  ZSTD_bufferMode_e outBufferMode;
  ZSTD_SequenceFormat_e blockDelimiters;
  int validateSequences;
  ZSTD_ParamSwitch_e postBlockSplitter;
  int preBlockSplitter_level;
  size_t maxBlockSize;
  ZSTD_ParamSwitch_e useRowMatchFinder;
  int deterministicRefPrefix;
  ZSTD_customMem customMem;
  ZSTD_ParamSwitch_e prefetchCDictTables;
  int enableMatchFinderFallback;
  void * extSeqProdState;
  ZSTD_sequenceProducer_F extSeqProdFunc;
  ZSTD_ParamSwitch_e searchForExternalRepcodes;
};

c_typedef enum { ZSTDb_not_buffered, ZSTDb_buffered } ZSTD_buffered_policy_e;

c_typedef struct {
  SeqStore_t fullSeqStoreChunk;
  SeqStore_t firstHalfSeqStore;
  SeqStore_t secondHalfSeqStore;
  SeqStore_t currSeqStore;
  SeqStore_t nextSeqStore;
  U32 partitions[197];
  ZSTD_entropyCTablesMetadata_t entropyMetadata;
} ZSTD_blockSplitCtx;

c_struct ZSTD_CCtx_s {
  ZSTD_compressionStage_e stage;
  int cParamsChanged;
  int bmi2;
  ZSTD_CCtx_params requestedParams;
  ZSTD_CCtx_params appliedParams;
  ZSTD_CCtx_params simpleApiParams;
  U32 dictID;
  size_t dictContentSize;
  ZSTD_cwksp workspace;
  size_t blockSizeMax;
  unsigned long long pledgedSrcSizePlusOne;
  unsigned long long consumedSrcSize;
  unsigned long long producedCSize;
  XXH64_state_t xxhState;
  ZSTD_customMem customMem;
  ZSTD_threadPool * pool;
  size_t staticSize;
  SeqCollector seqCollector;
  int isFirstBlock;
  int initialized;
  SeqStore_t seqStore;
  ldmState_t ldmState;
  rawSeq * ldmSequences;
  size_t maxNbLdmSequences;
  RawSeqStore_t externSeqStore;
  ZSTD_blockState_t blockState;
  void * tmpWorkspace;
  size_t tmpWkspSize;
  ZSTD_buffered_policy_e bufferedPolicy;
  char * inBuff;
  size_t inBuffSize;
  size_t inToCompress;
  size_t inBuffPos;
  size_t inBuffTarget;
  char * outBuff;
  size_t outBuffSize;
  size_t outBuffContentSize;
  size_t outBuffFlushedSize;
  ZSTD_cStreamStage streamStage;
  U32 frameEnded;
  ZSTD_inBuffer expectedInBuffer;
  size_t stableIn_notConsumed;
  size_t expectedOutBufferSize;
  ZSTD_localDict localDict;
  const ZSTD_CDict * cdict;
  ZSTD_prefixDict prefixDict;
  ZSTD_TraceCtx traceCtx;
  ZSTD_blockSplitCtx blockSplitCtx;
  ZSTD_Sequence * extSeqBuf;
  size_t extSeqBufCapacity;
};

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_CCtx_get_bmi2(const struct ZSTD_CCtx_s * cctx) {
  return cctx->bmi2;
}

c_typedef enum { ZSTD_dtlm_fast, ZSTD_dtlm_full } ZSTD_dictTableLoadMethod_e;

c_typedef enum { ZSTD_tfp_forCCtx, ZSTD_tfp_forCDict } ZSTD_tableFillPurpose_e;

c_typedef enum { ZSTD_noDict = 0, ZSTD_extDict = 1, ZSTD_dictMatchState = 2, ZSTD_dedicatedDictSearch = 3 } ZSTD_dictMode_e;

c_typedef enum { ZSTD_cpm_noAttachDict = 0, ZSTD_cpm_attachDict = 1, ZSTD_cpm_createCDict = 2, ZSTD_cpm_unknown = 3 } ZSTD_CParamMode_e;

c_typedef size_t (*ZSTD_BlockCompressor_f)(ZSTD_MatchState_t *, SeqStore_t *, U32 *, const void *, size_t);

c_proto ZSTD_BlockCompressor_f ZSTD_selectBlockCompressor(ZSTD_strategy strat, ZSTD_ParamSwitch_e rowMatchfinderMode, ZSTD_dictMode_e dictMode);

c_pp "__attribute__((unused))"
c_fn static inline U32 ZSTD_LLcode(U32 litLength) {
  static const BYTE LL_Code[64] = {
    0, 1, 2, 3, 4, 5, 6, 7,
    8, 9, 10, 11, 12, 13, 14, 15,
    16, 16, 17, 17, 18, 18, 19, 19,
    20, 20, 20, 20, 21, 21, 21, 21,
    22, 22, 22, 22, 22, 22, 22, 22,
    23, 23, 23, 23, 23, 23, 23, 23,
    24, 24, 24, 24, 24, 24, 24, 24,
    24, 24, 24, 24, 24, 24, 24, 24
  };
  static const U32 LL_deltaCode = 19;
  return (litLength > 63) ? ZSTD_highbit32(litLength) + LL_deltaCode : LL_Code[litLength];
}

c_pp "__attribute__((unused))"
c_fn static inline U32 ZSTD_MLcode(U32 mlBase) {
  static const BYTE ML_Code[128] = {
    0, 1, 2, 3, 4, 5, 6, 7,
    8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23,
    24, 25, 26, 27, 28, 29, 30, 31,
    32, 32, 33, 33, 34, 34, 35, 35,
    36, 36, 36, 36, 37, 37, 37, 37,
    38, 38, 38, 38, 38, 38, 38, 38,
    39, 39, 39, 39, 39, 39, 39, 39,
    40, 40, 40, 40, 40, 40, 40, 40,
    40, 40, 40, 40, 40, 40, 40, 40,
    41, 41, 41, 41, 41, 41, 41, 41,
    41, 41, 41, 41, 41, 41, 41, 41,
    42, 42, 42, 42, 42, 42, 42, 42,
    42, 42, 42, 42, 42, 42, 42, 42,
    42, 42, 42, 42, 42, 42, 42, 42,
    42, 42, 42, 42, 42, 42, 42, 42
  };
  static const U32 ML_deltaCode = 36;
  return (mlBase > 127) ? ZSTD_highbit32(mlBase) + ML_deltaCode : ML_Code[mlBase];
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cParam_withinBounds(ZSTD_cParameter cParam, int value) {
  const ZSTD_bounds bounds = ZSTD_cParam_getBounds(cParam);
  if (ERR_isError(bounds.error))
    return 0;
  if (value < bounds.lowerBound)
    return 0;
  if (value > bounds.upperBound)
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline const BYTE * ZSTD_selectAddr(U32 index, U32 lowLimit, const BYTE * candidate, const BYTE * backup) {
  __asm__("cmp %1, %2\x0acmova %3, %0\x0a" : "+r"(candidate) : "r"(index), "r"(lowLimit), "r"(backup));
  return candidate;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_noCompressBlock(void * dst, size_t dstCapacity, const void * src, size_t srcSize, U32 lastBlock) {
  const U32 cBlockHeader24 = lastBlock + (((U32)bt_raw) << 1) + (U32)(srcSize << 3);
  do {
  } while (0);
  do {
    if (srcSize + ZSTD_blockHeaderSize > dstCapacity) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("dst buf too small for uncompressed block");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_dstSize_tooSmall);
    }
  } while (0);
  MEM_writeLE24(dst, cBlockHeader24);
  __builtin_memcpy(((BYTE *)dst + ZSTD_blockHeaderSize), (src), (srcSize));
  return ZSTD_blockHeaderSize + srcSize;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_rleCompressBlock(void * dst, size_t dstCapacity, BYTE src, size_t srcSize, U32 lastBlock) {
  BYTE *const op = (BYTE *)dst;
  const U32 cBlockHeader = lastBlock + (((U32)bt_rle) << 1) + (U32)(srcSize << 3);
  do {
    if (dstCapacity < 4) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_dstSize_tooSmall);
    }
  } while (0);
  MEM_writeLE24(op, cBlockHeader);
  op[3] = src;
  return 4;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_minGain(size_t srcSize, ZSTD_strategy strat) {
  const U32 minlog = (strat >= ZSTD_btultra) ? (U32)(strat) - 1 : 6;
  (void)(sizeof(char [1]));
  ((void)0);
  return (srcSize >> minlog) + 2;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_literalsCompressionIsDisabled(const ZSTD_CCtx_params * cctxParams) {
  switch (cctxParams->literalCompressionMode) {
  case ZSTD_ps_enable:
    return 0;
  case ZSTD_ps_disable:
    return 1;
  default:
    ((void)0);
  ;
  ;
  case ZSTD_ps_auto:
    return (cctxParams->cParams.strategy == ZSTD_fast) && (cctxParams->cParams.targetLength > 0);
  }
}

c_fn static void ZSTD_safecopyLiterals(BYTE * op, const BYTE * ip, const BYTE *const iend, const BYTE * ilimit_w) {
  ((void)0);
  if (ip <= ilimit_w) {
    ZSTD_wildcopy(op, ip, (size_t)(ilimit_w - ip), ZSTD_no_overlap);
    op += ilimit_w - ip;
    ip = ilimit_w;
  }
  while (ip < iend)
    *op++ = *ip++;
}

c_pp "static inline void ZSTD_storeSeqOnly(SeqStore_t *, size_t, U32, size_t) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_storeSeqOnly(SeqStore_t * seqStorePtr, size_t litLength, U32 offBase, size_t matchLength) {
  ((void)0);
  ((void)0);
  if ((__builtin_expect((litLength > 65535), 0))) {
    ((void)0);
    seqStorePtr->longLengthType = ZSTD_llt_literalLength;
    seqStorePtr->longLengthPos = (U32)(seqStorePtr->sequences - seqStorePtr->sequencesStart);
  }
  seqStorePtr->sequences[0].litLength = (U16)litLength;
  seqStorePtr->sequences[0].offBase = offBase;
  ((void)0);
  ((void)0);
  {
    const size_t mlBase = matchLength - 3;
    if ((__builtin_expect((mlBase > 65535), 0))) {
      ((void)0);
      seqStorePtr->longLengthType = ZSTD_llt_matchLength;
      seqStorePtr->longLengthPos = (U32)(seqStorePtr->sequences - seqStorePtr->sequencesStart);
    }
    seqStorePtr->sequences[0].mlBase = (U16)mlBase;
  }
  seqStorePtr->sequences++;
}

c_pp "static inline void ZSTD_storeSeq(SeqStore_t *, size_t, const BYTE *, const BYTE *, U32, size_t) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_storeSeq(SeqStore_t * seqStorePtr, size_t litLength, const BYTE * literals, const BYTE * litLimit, U32 offBase, size_t matchLength) {
  const BYTE *const litLimit_w = litLimit - 32;
  const BYTE *const litEnd = literals + litLength;
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  if (litEnd <= litLimit_w) {
    (void)(sizeof(char [1]));
    ZSTD_copy16(seqStorePtr->lit, literals);
    if (litLength > 16) {
      ZSTD_wildcopy(seqStorePtr->lit + 16, literals + 16, litLength - 16, ZSTD_no_overlap);
    }
  } else {
    ZSTD_safecopyLiterals(seqStorePtr->lit, literals, litEnd, litLimit_w);
  }
  seqStorePtr->lit += litLength;
  ZSTD_storeSeqOnly(seqStorePtr, litLength, offBase, matchLength);
}

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_updateRep(U32 * rep, const U32 offBase, const U32 ll0) {
  if (((offBase) > 3)) {
    rep[2] = rep[1];
    rep[1] = rep[0];
    rep[0] = (((void)0), (offBase) - 3);
  } else {
    const U32 repCode = (((void)0), (offBase)) - 1 + ll0;
    if (repCode > 0) {
      const U32 currentOffset = (repCode == 3) ? (rep[0] - 1) : rep[repCode];
      rep[2] = (repCode >= 2) ? rep[1] : rep[2];
      rep[1] = rep[0];
      rep[0] = currentOffset;
    } else {
    }
  }
}

c_struct repcodes_s {
  U32 rep[3];
};

c_typedef struct repcodes_s Repcodes_t;

c_pp "__attribute__((unused))"
c_fn static inline Repcodes_t ZSTD_newRep(const U32 * rep, const U32 offBase, const U32 ll0) {
  Repcodes_t newReps;
  __builtin_memcpy((&newReps), (rep), ((sizeof((newReps)))));
  ZSTD_updateRep(newReps.rep, offBase, ll0);
  return newReps;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_count(const BYTE * pIn, const BYTE * pMatch, const BYTE *const pInLimit) {
  const BYTE *const pStart = pIn;
  const BYTE *const pInLoopLimit = pInLimit - ((sizeof(size_t)) - 1);
  if (pIn < pInLoopLimit) {
    {
      const size_t diff = MEM_readST(pMatch) ^ MEM_readST(pIn);
      if (diff)
        return ZSTD_NbCommonBytes(diff);
    }
    pIn += (sizeof(size_t));
    pMatch += (sizeof(size_t));
    while (pIn < pInLoopLimit) {
      const size_t diff = MEM_readST(pMatch) ^ MEM_readST(pIn);
      if (!diff) {
        pIn += (sizeof(size_t));
        pMatch += (sizeof(size_t));
        continue;
      }
      pIn += ZSTD_NbCommonBytes(diff);
      return (size_t)(pIn - pStart);
    }
  }
  if (MEM_64bits() && (pIn < (pInLimit - 3)) && (MEM_read32(pMatch) == MEM_read32(pIn))) {
    pIn += 4;
    pMatch += 4;
  }
  if ((pIn < (pInLimit - 1)) && (MEM_read16(pMatch) == MEM_read16(pIn))) {
    pIn += 2;
    pMatch += 2;
  }
  if ((pIn < pInLimit) && (*pMatch == *pIn))
    pIn++;
  return (size_t)(pIn - pStart);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_count_2segments(const BYTE * ip, const BYTE * match, const BYTE * iEnd, const BYTE * mEnd, const BYTE * iStart) {
  const BYTE *const vEnd = ((ip + (mEnd - match)) < (iEnd) ? (ip + (mEnd - match)) : (iEnd));
  const size_t matchLength = ZSTD_count(ip, match, vEnd);
  if (match + matchLength != mEnd)
    return matchLength;
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  do {
  } while (0);
  return matchLength + ZSTD_count(ip + matchLength, iStart, iEnd);
}

c_global static const U32 prime3bytes = 506832829U;

c_fn static U32 ZSTD_hash3(U32 u, U32 h, U32 s) {
  ((void)0);
  return (((u << (32 - 24)) * prime3bytes) ^ s) >> (32 - h);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_hash3Ptr(const void * ptr, U32 h) {
  return ZSTD_hash3(MEM_readLE32(ptr), h, 0);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_hash3PtrS(const void * ptr, U32 h, U32 s) {
  return ZSTD_hash3(MEM_readLE32(ptr), h, s);
}

c_global static const U32 prime4bytes = 2654435761U;

c_fn static U32 ZSTD_hash4(U32 u, U32 h, U32 s) {
  ((void)0);
  return ((u * prime4bytes) ^ s) >> (32 - h);
}

c_fn static size_t ZSTD_hash4Ptr(const void * ptr, U32 h) {
  return ZSTD_hash4(MEM_readLE32(ptr), h, 0);
}

c_fn static size_t ZSTD_hash4PtrS(const void * ptr, U32 h, U32 s) {
  return ZSTD_hash4(MEM_readLE32(ptr), h, s);
}

c_global static const U64 prime5bytes = 889523592379ULL;

c_fn static size_t ZSTD_hash5(U64 u, U32 h, U64 s) {
  ((void)0);
  return (size_t)((((u << (64 - 40)) * prime5bytes) ^ s) >> (64 - h));
}

c_fn static size_t ZSTD_hash5Ptr(const void * p, U32 h) {
  return ZSTD_hash5(MEM_readLE64(p), h, 0);
}

c_fn static size_t ZSTD_hash5PtrS(const void * p, U32 h, U64 s) {
  return ZSTD_hash5(MEM_readLE64(p), h, s);
}

c_global static const U64 prime6bytes = 227718039650203ULL;

c_fn static size_t ZSTD_hash6(U64 u, U32 h, U64 s) {
  ((void)0);
  return (size_t)((((u << (64 - 48)) * prime6bytes) ^ s) >> (64 - h));
}

c_fn static size_t ZSTD_hash6Ptr(const void * p, U32 h) {
  return ZSTD_hash6(MEM_readLE64(p), h, 0);
}

c_fn static size_t ZSTD_hash6PtrS(const void * p, U32 h, U64 s) {
  return ZSTD_hash6(MEM_readLE64(p), h, s);
}

c_global static const U64 prime7bytes = 58295818150454627ULL;

c_fn static size_t ZSTD_hash7(U64 u, U32 h, U64 s) {
  ((void)0);
  return (size_t)((((u << (64 - 56)) * prime7bytes) ^ s) >> (64 - h));
}

c_fn static size_t ZSTD_hash7Ptr(const void * p, U32 h) {
  return ZSTD_hash7(MEM_readLE64(p), h, 0);
}

c_fn static size_t ZSTD_hash7PtrS(const void * p, U32 h, U64 s) {
  return ZSTD_hash7(MEM_readLE64(p), h, s);
}

c_global static const U64 prime8bytes = 14923729446382167139ULL;

c_fn static size_t ZSTD_hash8(U64 u, U32 h, U64 s) {
  ((void)0);
  return (size_t)((((u) * prime8bytes) ^ s) >> (64 - h));
}

c_fn static size_t ZSTD_hash8Ptr(const void * p, U32 h) {
  return ZSTD_hash8(MEM_readLE64(p), h, 0);
}

c_fn static size_t ZSTD_hash8PtrS(const void * p, U32 h, U64 s) {
  return ZSTD_hash8(MEM_readLE64(p), h, s);
}

c_pp "static inline size_t ZSTD_hashPtr(const void *, U32, U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_hashPtr(const void * p, U32 hBits, U32 mls) {
  ((void)0);
  switch (mls) {
  default:
  case 4:
    return ZSTD_hash4Ptr(p, hBits);
  case 5:
    return ZSTD_hash5Ptr(p, hBits);
  case 6:
    return ZSTD_hash6Ptr(p, hBits);
  case 7:
    return ZSTD_hash7Ptr(p, hBits);
  case 8:
    return ZSTD_hash8Ptr(p, hBits);
  }
}

c_pp "static inline size_t ZSTD_hashPtrSalted(const void *, U32, U32, const U64) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_hashPtrSalted(const void * p, U32 hBits, U32 mls, const U64 hashSalt) {
  ((void)0);
  switch (mls) {
  default:
  case 4:
    return ZSTD_hash4PtrS(p, hBits, (U32)hashSalt);
  case 5:
    return ZSTD_hash5PtrS(p, hBits, hashSalt);
  case 6:
    return ZSTD_hash6PtrS(p, hBits, hashSalt);
  case 7:
    return ZSTD_hash7PtrS(p, hBits, hashSalt);
  case 8:
    return ZSTD_hash8PtrS(p, hBits, hashSalt);
  }
}

c_fn static U64 ZSTD_ipow(U64 base, U64 exponent) {
  U64 power = 1;
  while (exponent) {
    if (exponent & 1)
      power *= base;
    exponent >>= 1;
    base *= base;
  }
  return power;
}

c_fn static U64 ZSTD_rollingHash_append(U64 hash, const void * buf, size_t size) {
  const BYTE * istart = (const BYTE *)buf;
  size_t pos;
  for (pos = 0; pos < size; ++pos) {
    hash *= prime8bytes;
    hash += istart[pos] + 10;
  }
  return hash;
}

c_pp "__attribute__((unused))"
c_fn static inline U64 ZSTD_rollingHash_compute(const void * buf, size_t size) {
  return ZSTD_rollingHash_append(0, buf, size);
}

c_pp "__attribute__((unused))"
c_fn static inline U64 ZSTD_rollingHash_primePower(U32 length) {
  return ZSTD_ipow(prime8bytes, length - 1);
}

c_pp "__attribute__((unused))"
c_fn static inline U64 ZSTD_rollingHash_rotate(U64 hash, BYTE toRemove, BYTE toAdd, U64 primePower) {
  hash -= (toRemove + 10) * primePower;
  hash *= prime8bytes;
  hash += toAdd + 10;
  return hash;
}

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_window_clear(ZSTD_window_t * window) {
  const size_t endT = (size_t)(window->nextSrc - window->base);
  const U32 end = (U32)endT;
  window->lowLimit = end;
  window->dictLimit = end;
}

c_pp "__attribute__((unused))"
c_fn static inline U32 ZSTD_window_isEmpty(const ZSTD_window_t window) {
  return window.dictLimit == 2 && window.lowLimit == 2 && (window.nextSrc - window.base) == 2;
}

c_pp "__attribute__((unused))"
c_fn static inline U32 ZSTD_window_hasExtDict(const ZSTD_window_t window) {
  return window.lowLimit < window.dictLimit;
}

c_pp "__attribute__((unused))"
c_fn static inline ZSTD_dictMode_e ZSTD_matchState_dictMode(const ZSTD_MatchState_t * ms) {
  return ZSTD_window_hasExtDict(ms->window) ? ZSTD_extDict : ms->dictMatchState != 0 ? (ms->dictMatchState->dedicatedDictSearch ? ZSTD_dedicatedDictSearch : ZSTD_dictMatchState) : ZSTD_noDict;
}

c_pp "__attribute__((unused))"
c_fn static inline U32 ZSTD_window_canOverflowCorrect(const ZSTD_window_t window, U32 cycleLog, U32 maxDist, U32 loadedDictEnd, const void * src) {
  const U32 cycleSize = 1U << cycleLog;
  const U32 curr = (U32)((const BYTE *)src - window.base);
  const U32 minIndexToOverflowCorrect = cycleSize + ((maxDist) > (cycleSize) ? (maxDist) : (cycleSize)) + 2;
  const U32 adjustment = window.nbOverflowCorrections + 1;
  const U32 adjustedIndex = ((minIndexToOverflowCorrect * adjustment) > (minIndexToOverflowCorrect) ? (minIndexToOverflowCorrect * adjustment) : (minIndexToOverflowCorrect));
  const U32 indexLargeEnough = curr > adjustedIndex;
  const U32 dictionaryInvalidated = curr > maxDist + loadedDictEnd;
  return indexLargeEnough && dictionaryInvalidated;
}

c_pp "__attribute__((unused))"
c_fn static inline U32 ZSTD_window_needOverflowCorrection(const ZSTD_window_t window, U32 cycleLog, U32 maxDist, U32 loadedDictEnd, const void * src, const void * srcEnd) {
  const U32 curr = (U32)((const BYTE *)srcEnd - window.base);
  if (0) {
    if (ZSTD_window_canOverflowCorrect(window, cycleLog, maxDist, loadedDictEnd, src)) {
      return 1;
    }
  }
  return curr > (MEM_64bits() ? 3500U * (1 << 20) : 2000U * (1 << 20));
}

c_pp "__attribute__((unused))"
c_fn static inline U32 ZSTD_window_correctOverflow(ZSTD_window_t * window, U32 cycleLog, U32 maxDist, const void * src) {
  const U32 cycleSize = 1U << cycleLog;
  const U32 cycleMask = cycleSize - 1;
  const U32 curr = (U32)((const BYTE *)src - window->base);
  const U32 currentCycle = curr & cycleMask;
  const U32 currentCycleCorrection = currentCycle < 2 ? ((cycleSize) > (2) ? (cycleSize) : (2)) : 0;
  const U32 newCurrent = currentCycle + currentCycleCorrection + ((maxDist) > (cycleSize) ? (maxDist) : (cycleSize));
  const U32 correction = curr - newCurrent;
  ((void)0);
  ((void)0);
  ((void)0);
  if (!0) {
    ((void)0);
  }
  window->base += correction;
  window->dictBase += correction;
  if (window->lowLimit < correction + 2) {
    window->lowLimit = 2;
  } else {
    window->lowLimit -= correction;
  }
  if (window->dictLimit < correction + 2) {
    window->dictLimit = 2;
  } else {
    window->dictLimit -= correction;
  }
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ++window->nbOverflowCorrections;
  do {
  } while (0);
  return correction;
}

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_window_enforceMaxDist(ZSTD_window_t * window, const void * blockEnd, U32 maxDist, U32 * loadedDictEndPtr, const ZSTD_MatchState_t * * dictMatchStatePtr) {
  const U32 blockEndIdx = (U32)((const BYTE *)blockEnd - window->base);
  const U32 loadedDictEnd = (loadedDictEndPtr != 0) ? *loadedDictEndPtr : 0;
  do {
  } while (0);
  if (blockEndIdx > maxDist + loadedDictEnd) {
    const U32 newLowLimit = blockEndIdx - maxDist;
    if (window->lowLimit < newLowLimit)
      window->lowLimit = newLowLimit;
    if (window->dictLimit < window->lowLimit) {
      do {
      } while (0);
      window->dictLimit = window->lowLimit;
    }
    if (loadedDictEndPtr)
      *loadedDictEndPtr = 0;
    if (dictMatchStatePtr)
      *dictMatchStatePtr = 0;
  }
}

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_checkDictValidity(const ZSTD_window_t * window, const void * blockEnd, U32 maxDist, U32 * loadedDictEndPtr, const ZSTD_MatchState_t * * dictMatchStatePtr) {
  ((void)0);
  ((void)0);
  {
    const U32 blockEndIdx = (U32)((const BYTE *)blockEnd - window->base);
    const U32 loadedDictEnd = *loadedDictEndPtr;
    do {
    } while (0);
    ((void)0);
    if (blockEndIdx > loadedDictEnd + maxDist || loadedDictEnd != window->dictLimit) {
      do {
      } while (0);
      *loadedDictEndPtr = 0;
      *dictMatchStatePtr = 0;
    } else {
      if (*loadedDictEndPtr != 0) {
        do {
        } while (0);
      }
    }
  }
}

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_window_init(ZSTD_window_t * window) {
  __builtin_memset((window), (0), ((sizeof((*window)))));
  window->base = (const BYTE *)" ";
  window->dictBase = (const BYTE *)" ";
  (void)(sizeof(char [1]));
  window->dictLimit = 2;
  window->lowLimit = 2;
  window->nextSrc = window->base + 2;
  window->nbOverflowCorrections = 0;
}

c_pp "__attribute__((unused))"
c_fn static inline U32 ZSTD_window_update(ZSTD_window_t * window, const void * src, size_t srcSize, int forceNonContiguous) {
  const BYTE *const ip = (const BYTE *)src;
  U32 contiguous = 1;
  do {
  } while (0);
  if (srcSize == 0)
    return contiguous;
  ((void)0);
  ((void)0);
  if (src != window->nextSrc || forceNonContiguous) {
    const size_t distanceFromBase = (size_t)(window->nextSrc - window->base);
    do {
    } while (0);
    window->lowLimit = window->dictLimit;
    ((void)0);
    window->dictLimit = (U32)distanceFromBase;
    window->dictBase = window->base;
    window->base = ip - distanceFromBase;
    if (window->dictLimit - window->lowLimit < 8)
      window->lowLimit = window->dictLimit;
    contiguous = 0;
  }
  window->nextSrc = ip + srcSize;
  if ((ip + srcSize > window->dictBase + window->lowLimit) & (ip < window->dictBase + window->dictLimit)) {
    const size_t highInputIdx = (size_t)((ip + srcSize) - window->dictBase);
    const U32 lowLimitMax = (highInputIdx > (size_t)window->dictLimit) ? window->dictLimit : (U32)highInputIdx;
    ((void)0);
    window->lowLimit = lowLimitMax;
    do {
    } while (0);
  }
  return contiguous;
}

c_pp "__attribute__((unused))"
c_fn static inline U32 ZSTD_getLowestMatchIndex(const ZSTD_MatchState_t * ms, U32 curr, unsigned int windowLog) {
  const U32 maxDistance = 1U << windowLog;
  const U32 lowestValid = ms->window.lowLimit;
  const U32 withinWindow = (curr - lowestValid > maxDistance) ? curr - maxDistance : lowestValid;
  const U32 isDictionary = (ms->loadedDictEnd != 0);
  const U32 matchLowest = isDictionary ? lowestValid : withinWindow;
  return matchLowest;
}

c_pp "__attribute__((unused))"
c_fn static inline U32 ZSTD_getLowestPrefixIndex(const ZSTD_MatchState_t * ms, U32 curr, unsigned int windowLog) {
  const U32 maxDistance = 1U << windowLog;
  const U32 lowestValid = ms->window.dictLimit;
  const U32 withinWindow = (curr - lowestValid > maxDistance) ? curr - maxDistance : lowestValid;
  const U32 isDictionary = (ms->loadedDictEnd != 0);
  const U32 matchLowest = isDictionary ? lowestValid : withinWindow;
  return matchLowest;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_index_overlap_check(const U32 prefixLowestIndex, const U32 repIndex) {
  return ((U32)((prefixLowestIndex - 1) - repIndex) >= 3);
}

c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_writeTaggedIndex(U32 *const hashTable, size_t hashAndTag, U32 index) {
  const size_t hash = hashAndTag >> 8;
  const U32 tag = (U32)(hashAndTag & ((1U << 8) - 1));
  ((void)0);
  hashTable[hash] = (index << 8) | tag;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_comparePackedTags(size_t packedTag1, size_t packedTag2) {
  const U32 tag1 = packedTag1 & ((1U << 8) - 1);
  const U32 tag2 = packedTag2 & ((1U << 8) - 1);
  return tag1 == tag2;
}

c_proto size_t ZSTD_loadCEntropy(ZSTD_compressedBlockState_t * bs, void * workspace, const void *const dict, size_t dictSize);

c_proto void ZSTD_reset_compressedBlockState(ZSTD_compressedBlockState_t * bs);

c_typedef struct {
  U32 idx;
  U64 posInSequence;
  size_t posInSrc;
} ZSTD_SequencePosition;

c_proto size_t ZSTD_convertBlockSequences(ZSTD_CCtx * cctx, const ZSTD_Sequence *const inSeqs, size_t nbSequences, int repcodeResolution);

c_typedef struct {
  size_t nbSequences;
  size_t blockSize;
  size_t litSize;
} BlockSummary;

c_proto BlockSummary ZSTD_get1BlockSummary(const ZSTD_Sequence * seqs, size_t nbSeqs);

c_proto ZSTD_compressionParameters ZSTD_getCParamsFromCCtxParams(const ZSTD_CCtx_params * CCtxParams, U64 srcSizeHint, size_t dictSize, ZSTD_CParamMode_e mode);

c_proto size_t ZSTD_initCStream_internal(ZSTD_CStream * zcs, const void * dict, size_t dictSize, const ZSTD_CDict * cdict, const ZSTD_CCtx_params * params, unsigned long long pledgedSrcSize);

c_proto void ZSTD_resetSeqStore(SeqStore_t * ssPtr);

c_proto ZSTD_compressionParameters ZSTD_getCParamsFromCDict(const ZSTD_CDict * cdict);

c_proto size_t ZSTD_compressBegin_advanced_internal(ZSTD_CCtx * cctx, const void * dict, size_t dictSize, ZSTD_dictContentType_e dictContentType, ZSTD_dictTableLoadMethod_e dtlm, const ZSTD_CDict * cdict, const ZSTD_CCtx_params * params, unsigned long long pledgedSrcSize);

c_proto size_t ZSTD_compress_advanced_internal(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const void * dict, size_t dictSize, const ZSTD_CCtx_params * params);

c_proto size_t ZSTD_writeLastEmptyBlock(void * dst, size_t dstCapacity);

c_proto void ZSTD_referenceExternalSequences(ZSTD_CCtx * cctx, rawSeq * seq, size_t nbSeq);

c_proto U32 ZSTD_cycleLog(U32 hashLog, ZSTD_strategy strat);

c_proto void ZSTD_CCtx_trace(ZSTD_CCtx * cctx, size_t extraCSize);

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_hasExtSeqProd(const ZSTD_CCtx_params * params) {
  return params->extSeqProdFunc != 0;
}

c_proto size_t ZSTD_compressBegin_usingCDict_deprecated(ZSTD_CCtx * cctx, const ZSTD_CDict * cdict);

c_proto size_t ZSTD_compressContinue_public(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressEnd_public(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_deprecated(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize);

c_typedef enum { ZSTD_defaultDisallowed = 0, ZSTD_defaultAllowed = 1 } ZSTD_DefaultPolicy_e;

c_proto SymbolEncodingType_e ZSTD_selectEncodingType(FSE_repeat * repeatMode, const unsigned int * count, const unsigned int max, const size_t mostFrequent, size_t nbSeq, const unsigned int FSELog, const FSE_CTable * prevCTable, const short * defaultNorm, U32 defaultNormLog, const ZSTD_DefaultPolicy_e isDefaultAllowed, const ZSTD_strategy strategy);

c_proto size_t ZSTD_buildCTable(void * dst, size_t dstCapacity, FSE_CTable * nextCTable, U32 FSELog, SymbolEncodingType_e type, unsigned int * count, U32 max, const BYTE * codeTable, size_t nbSeq, const S16 * defaultNorm, U32 defaultNormLog, U32 defaultMax, const FSE_CTable * prevCTable, size_t prevCTableSize, void * entropyWorkspace, size_t entropyWorkspaceSize);

c_proto size_t ZSTD_encodeSequences(void * dst, size_t dstCapacity, const FSE_CTable * CTable_MatchLength, const BYTE * mlCodeTable, const FSE_CTable * CTable_OffsetBits, const BYTE * ofCodeTable, const FSE_CTable * CTable_LitLength, const BYTE * llCodeTable, const SeqDef * sequences, size_t nbSeq, int longOffsets, int bmi2);

c_proto size_t ZSTD_fseBitCost(const FSE_CTable * ctable, const unsigned int * count, const unsigned int max);

c_proto size_t ZSTD_crossEntropyCost(const short * norm, unsigned int accuracyLog, const unsigned int * count, const unsigned int max);

c_proto size_t ZSTD_compressLiterals(void * dst, size_t dstCapacity, const void * src, size_t srcSize, void * entropyWorkspace, size_t entropyWorkspaceSize, const ZSTD_hufCTables_t * prevHuf, ZSTD_hufCTables_t * nextHuf, ZSTD_strategy strategy, int disableLiteralCompression, int suspectUncompressible, int bmi2);

c_proto void ZSTD_fillHashTable(ZSTD_MatchState_t * ms, const void * end, ZSTD_dictTableLoadMethod_e dtlm, ZSTD_tableFillPurpose_e tfp);

c_proto size_t ZSTD_compressBlock_fast(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_fast_dictMatchState(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_fast_extDict(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto void ZSTD_fillDoubleHashTable(ZSTD_MatchState_t * ms, const void * end, ZSTD_dictTableLoadMethod_e dtlm, ZSTD_tableFillPurpose_e tfp);

c_proto size_t ZSTD_compressBlock_doubleFast(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_doubleFast_dictMatchState(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_doubleFast_extDict(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto U32 ZSTD_insertAndFindFirstIndex(ZSTD_MatchState_t * ms, const BYTE * ip);

c_proto void ZSTD_row_update(ZSTD_MatchState_t *const ms, const BYTE * ip);

c_proto void ZSTD_dedicatedDictSearch_lazy_loadDictionary(ZSTD_MatchState_t * ms, const BYTE *const ip);

c_proto size_t ZSTD_compressBlock_greedy(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_greedy_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_greedy_dictMatchState(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_greedy_dictMatchState_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_greedy_dedicatedDictSearch(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_greedy_dedicatedDictSearch_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_greedy_extDict(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_greedy_extDict_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_lazy(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_lazy_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_lazy_dictMatchState(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_lazy_dictMatchState_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_lazy_dedicatedDictSearch(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_lazy_dedicatedDictSearch_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_lazy_extDict(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_lazy_extDict_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_lazy2(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_lazy2_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_lazy2_dictMatchState(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_lazy2_dictMatchState_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_lazy2_dedicatedDictSearch(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_lazy2_dedicatedDictSearch_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_lazy2_extDict(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_lazy2_extDict_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_btlazy2(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_btlazy2_dictMatchState(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_btlazy2_extDict(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto void ZSTD_updateTree(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE * iend);

c_proto size_t ZSTD_compressBlock_btopt(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_btopt_dictMatchState(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_btopt_extDict(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_btultra(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_btultra_dictMatchState(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_btultra_extDict(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto size_t ZSTD_compressBlock_btultra2(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize);

c_proto void ZSTD_ldm_fillHashTable(ldmState_t * state, const BYTE * ip, const BYTE * iend, const ldmParams_t * params);

c_proto size_t ZSTD_ldm_generateSequences(ldmState_t * ldms, RawSeqStore_t * sequences, const ldmParams_t * params, const void * src, size_t srcSize);

c_proto size_t ZSTD_ldm_blockCompress(RawSeqStore_t * rawSeqStore, ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, ZSTD_ParamSwitch_e useRowMatchFinder, const void * src, size_t srcSize);

c_proto void ZSTD_ldm_skipSequences(RawSeqStore_t * rawSeqStore, size_t srcSize, const U32 minMatch);

c_proto void ZSTD_ldm_skipRawSeqStoreBytes(RawSeqStore_t * rawSeqStore, size_t nbBytes);

c_proto size_t ZSTD_ldm_getTableSize(ldmParams_t params);

c_proto size_t ZSTD_ldm_getMaxNbSeq(ldmParams_t params, size_t maxChunkSize);

c_proto void ZSTD_ldm_adjustParameters(ldmParams_t * params, const ZSTD_compressionParameters * cParams);

c_proto size_t ZSTD_compressSuperBlock(ZSTD_CCtx * zc, void * dst, size_t dstCapacity, const void * src, size_t srcSize, unsigned int lastBlock);

c_proto size_t convertSequences_noRepcodes(SeqDef * dstSeqs, const ZSTD_Sequence * inSeqs, size_t nbSequences);

c_fn size_t ZSTD_compressBound(size_t srcSize) {
  const size_t r = (((size_t)(srcSize) >= (((sizeof(size_t)) == 8) ? 18374966859414961920ULL : 4278255360U)) ? 0 : (srcSize) + ((srcSize) >> 8) + (((srcSize) < (128 << 10)) ? (((128 << 10) - (srcSize)) >> 11) : 0));
  if (r == 0)
    return ((size_t)-ZSTD_error_srcSize_wrong);
  return r;
}

c_struct ZSTD_CDict_s {
  const void * dictContent;
  size_t dictContentSize;
  ZSTD_dictContentType_e dictContentType;
  U32 * entropyWorkspace;
  ZSTD_cwksp workspace;
  ZSTD_MatchState_t matchState;
  ZSTD_compressedBlockState_t cBlockState;
  ZSTD_customMem customMem;
  U32 dictID;
  int compressionLevel;
  ZSTD_ParamSwitch_e useRowMatchFinder;
};

c_fn ZSTD_CCtx * ZSTD_createCCtx(void) {
  return ZSTD_createCCtx_advanced(ZSTD_defaultCMem);
}

c_fn static void ZSTD_initCCtx(ZSTD_CCtx * cctx, ZSTD_customMem memManager) {
  ((void)0);
  __builtin_memset((cctx), (0), ((sizeof((*cctx)))));
  cctx->customMem = memManager;
  do {
    (cctx->bmi2) = (ZSTD_cpuSupportsBmi2());
  } while (0);
  {
    const size_t err = ZSTD_CCtx_reset(cctx, ZSTD_reset_parameters);
    ((void)0);
    (void)err;
  }
}

c_fn ZSTD_CCtx * ZSTD_createCCtx_advanced(ZSTD_customMem customMem) {
  (void)(sizeof(char [1]));
  (void)(sizeof(char [1]));
  if ((!customMem.customAlloc) ^ (!customMem.customFree))
    return 0;
  {
    ZSTD_CCtx *const cctx = (ZSTD_CCtx *)ZSTD_customMalloc((sizeof(ZSTD_CCtx)), customMem);
    if (!cctx)
      return 0;
    ZSTD_initCCtx(cctx, customMem);
    return cctx;
  }
}

c_fn ZSTD_CCtx * ZSTD_initStaticCCtx(void * workspace, size_t workspaceSize) {
  ZSTD_cwksp ws;
  ZSTD_CCtx * cctx;
  if (workspaceSize <= (sizeof(ZSTD_CCtx)))
    return 0;
  if ((size_t)workspace & 7)
    return 0;
  ZSTD_cwksp_init(&ws, workspace, workspaceSize, ZSTD_cwksp_static_alloc);
  cctx = (ZSTD_CCtx *)ZSTD_cwksp_reserve_object(&ws, (sizeof(ZSTD_CCtx)));
  if (cctx == 0)
    return 0;
  __builtin_memset((cctx), (0), ((sizeof(ZSTD_CCtx))));
  ZSTD_cwksp_move(&cctx->workspace, &ws);
  cctx->staticSize = workspaceSize;
  if (!ZSTD_cwksp_check_available(&cctx->workspace, ((((((8 << 10) + 512) + ((sizeof(unsigned int)) * (((35) > (52) ? (35) : (52)) + 2)))) > (8208) ? ((((8 << 10) + 512) + ((sizeof(unsigned int)) * (((35) > (52) ? (35) : (52)) + 2)))) : (8208))) + 2 * (sizeof(ZSTD_compressedBlockState_t))))
    return 0;
  cctx->blockState.prevCBlock = (ZSTD_compressedBlockState_t *)ZSTD_cwksp_reserve_object(&cctx->workspace, (sizeof(ZSTD_compressedBlockState_t)));
  cctx->blockState.nextCBlock = (ZSTD_compressedBlockState_t *)ZSTD_cwksp_reserve_object(&cctx->workspace, (sizeof(ZSTD_compressedBlockState_t)));
  cctx->tmpWorkspace = ZSTD_cwksp_reserve_object(&cctx->workspace, ((((((8 << 10) + 512) + ((sizeof(unsigned int)) * (((35) > (52) ? (35) : (52)) + 2)))) > (8208) ? ((((8 << 10) + 512) + ((sizeof(unsigned int)) * (((35) > (52) ? (35) : (52)) + 2)))) : (8208))));
  cctx->tmpWkspSize = ((((((8 << 10) + 512) + ((sizeof(unsigned int)) * (((35) > (52) ? (35) : (52)) + 2)))) > (8208) ? ((((8 << 10) + 512) + ((sizeof(unsigned int)) * (((35) > (52) ? (35) : (52)) + 2)))) : (8208)));
  do {
    (cctx->bmi2) = (ZSTD_cpuSupportsBmi2());
  } while (0);
  return cctx;
}

c_fn static void ZSTD_clearAllDicts(ZSTD_CCtx * cctx) {
  ZSTD_customFree(cctx->localDict.dictBuffer, cctx->customMem);
  ZSTD_freeCDict(cctx->localDict.cdict);
  __builtin_memset((&cctx->localDict), (0), ((sizeof((cctx->localDict)))));
  __builtin_memset((&cctx->prefixDict), (0), ((sizeof((cctx->prefixDict)))));
  cctx->cdict = 0;
}

c_fn static size_t ZSTD_sizeof_localDict(ZSTD_localDict dict) {
  const size_t bufferSize = dict.dictBuffer != 0 ? dict.dictSize : 0;
  const size_t cdictSize = ZSTD_sizeof_CDict(dict.cdict);
  return bufferSize + cdictSize;
}

c_fn static void ZSTD_freeCCtxContent(ZSTD_CCtx * cctx) {
  ((void)0);
  ((void)0);
  ZSTD_clearAllDicts(cctx);
  ZSTD_cwksp_free(&cctx->workspace, cctx->customMem);
}

c_fn size_t ZSTD_freeCCtx(ZSTD_CCtx * cctx) {
  do {
  } while (0);
  if (cctx == 0)
    return 0;
  do {
    if (cctx->staticSize) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("not compatible with static CCtx");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_memory_allocation);
    }
  } while (0);
  {
    int cctxInWorkspace = ZSTD_cwksp_owns_buffer(&cctx->workspace, cctx);
    ZSTD_freeCCtxContent(cctx);
    if (!cctxInWorkspace)
      ZSTD_customFree(cctx, cctx->customMem);
  }
  return 0;
}

c_fn static size_t ZSTD_sizeof_mtctx(const ZSTD_CCtx * cctx) {
  (void)cctx;
  return 0;
}

c_fn size_t ZSTD_sizeof_CCtx(const ZSTD_CCtx * cctx) {
  if (cctx == 0)
    return 0;
  return (cctx->workspace.workspace == cctx ? 0 : (sizeof((*cctx)))) + ZSTD_cwksp_sizeof(&cctx->workspace) + ZSTD_sizeof_localDict(cctx->localDict) + ZSTD_sizeof_mtctx(cctx);
}

c_fn size_t ZSTD_sizeof_CStream(const ZSTD_CStream * zcs) {
  return ZSTD_sizeof_CCtx(zcs);
}

c_fn const SeqStore_t * ZSTD_getSeqStore(const ZSTD_CCtx * ctx) {
  return &(ctx->seqStore);
}

c_fn static int ZSTD_rowMatchFinderSupported(const ZSTD_strategy strategy) {
  return (strategy >= ZSTD_greedy && strategy <= ZSTD_lazy2);
}

c_fn static int ZSTD_rowMatchFinderUsed(const ZSTD_strategy strategy, const ZSTD_ParamSwitch_e mode) {
  ((void)0);
  return ZSTD_rowMatchFinderSupported(strategy) && (mode == ZSTD_ps_enable);
}

c_fn static ZSTD_ParamSwitch_e ZSTD_resolveRowMatchFinderMode(ZSTD_ParamSwitch_e mode, const ZSTD_compressionParameters *const cParams) {
  const unsigned int kWindowLogLowerBound = 14;
  if (mode != ZSTD_ps_auto)
    return mode;
  mode = ZSTD_ps_disable;
  if (!ZSTD_rowMatchFinderSupported(cParams->strategy))
    return mode;
  if (cParams->windowLog > kWindowLogLowerBound)
    mode = ZSTD_ps_enable;
  return mode;
}

c_fn static ZSTD_ParamSwitch_e ZSTD_resolveBlockSplitterMode(ZSTD_ParamSwitch_e mode, const ZSTD_compressionParameters *const cParams) {
  if (mode != ZSTD_ps_auto)
    return mode;
  return (cParams->strategy >= ZSTD_btopt && cParams->windowLog >= 17) ? ZSTD_ps_enable : ZSTD_ps_disable;
}

c_fn static int ZSTD_allocateChainTable(const ZSTD_strategy strategy, const ZSTD_ParamSwitch_e useRowMatchFinder, const U32 forDDSDict) {
  ((void)0);
  return forDDSDict || ((strategy != ZSTD_fast) && !ZSTD_rowMatchFinderUsed(strategy, useRowMatchFinder));
}

c_fn static ZSTD_ParamSwitch_e ZSTD_resolveEnableLdm(ZSTD_ParamSwitch_e mode, const ZSTD_compressionParameters *const cParams) {
  if (mode != ZSTD_ps_auto)
    return mode;
  return (cParams->strategy >= ZSTD_btopt && cParams->windowLog >= 27) ? ZSTD_ps_enable : ZSTD_ps_disable;
}

c_fn static int ZSTD_resolveExternalSequenceValidation(int mode) {
  return mode;
}

c_fn static size_t ZSTD_resolveMaxBlockSize(size_t maxBlockSize) {
  if (maxBlockSize == 0) {
    return (1 << 17);
  } else {
    return maxBlockSize;
  }
}

c_fn static ZSTD_ParamSwitch_e ZSTD_resolveExternalRepcodeSearch(ZSTD_ParamSwitch_e value, int cLevel) {
  if (value != ZSTD_ps_auto)
    return value;
  if (cLevel < 10) {
    return ZSTD_ps_disable;
  } else {
    return ZSTD_ps_enable;
  }
}

c_fn static int ZSTD_CDictIndicesAreTagged(const ZSTD_compressionParameters *const cParams) {
  return cParams->strategy == ZSTD_fast || cParams->strategy == ZSTD_dfast;
}

c_fn static ZSTD_CCtx_params ZSTD_makeCCtxParamsFromCParams(ZSTD_compressionParameters cParams) {
  ZSTD_CCtx_params cctxParams;
  ZSTD_CCtxParams_init(&cctxParams, 3);
  cctxParams.cParams = cParams;
  cctxParams.ldmParams.enableLdm = ZSTD_resolveEnableLdm(cctxParams.ldmParams.enableLdm, &cParams);
  if (cctxParams.ldmParams.enableLdm == ZSTD_ps_enable) {
    ZSTD_ldm_adjustParameters(&cctxParams.ldmParams, &cParams);
    ((void)0);
    ((void)0);
  }
  cctxParams.postBlockSplitter = ZSTD_resolveBlockSplitterMode(cctxParams.postBlockSplitter, &cParams);
  cctxParams.useRowMatchFinder = ZSTD_resolveRowMatchFinderMode(cctxParams.useRowMatchFinder, &cParams);
  cctxParams.validateSequences = ZSTD_resolveExternalSequenceValidation(cctxParams.validateSequences);
  cctxParams.maxBlockSize = ZSTD_resolveMaxBlockSize(cctxParams.maxBlockSize);
  cctxParams.searchForExternalRepcodes = ZSTD_resolveExternalRepcodeSearch(cctxParams.searchForExternalRepcodes, cctxParams.compressionLevel);
  ((void)0);
  return cctxParams;
}

c_fn static ZSTD_CCtx_params * ZSTD_createCCtxParams_advanced(ZSTD_customMem customMem) {
  ZSTD_CCtx_params * params;
  if ((!customMem.customAlloc) ^ (!customMem.customFree))
    return 0;
  params = (ZSTD_CCtx_params *)ZSTD_customCalloc((sizeof(ZSTD_CCtx_params)), customMem);
  if (!params) {
    return 0;
  }
  ZSTD_CCtxParams_init(params, 3);
  params->customMem = customMem;
  return params;
}

c_fn ZSTD_CCtx_params * ZSTD_createCCtxParams(void) {
  return ZSTD_createCCtxParams_advanced(ZSTD_defaultCMem);
}

c_fn size_t ZSTD_freeCCtxParams(ZSTD_CCtx_params * params) {
  if (params == 0) {
    return 0;
  }
  ZSTD_customFree(params, params->customMem);
  return 0;
}

c_fn size_t ZSTD_CCtxParams_reset(ZSTD_CCtx_params * params) {
  return ZSTD_CCtxParams_init(params, 3);
}

c_fn size_t ZSTD_CCtxParams_init(ZSTD_CCtx_params * cctxParams, int compressionLevel) {
  do {
    if (!cctxParams) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("NULL pointer!");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_GENERIC);
    }
  } while (0);
  __builtin_memset((cctxParams), (0), ((sizeof((*cctxParams)))));
  cctxParams->compressionLevel = compressionLevel;
  cctxParams->fParams.contentSizeFlag = 1;
  return 0;
}

c_fn static void ZSTD_CCtxParams_init_internal(ZSTD_CCtx_params * cctxParams, const ZSTD_parameters * params, int compressionLevel) {
  ((void)0);
  __builtin_memset((cctxParams), (0), ((sizeof((*cctxParams)))));
  cctxParams->cParams = params->cParams;
  cctxParams->fParams = params->fParams;
  cctxParams->compressionLevel = compressionLevel;
  cctxParams->useRowMatchFinder = ZSTD_resolveRowMatchFinderMode(cctxParams->useRowMatchFinder, &params->cParams);
  cctxParams->postBlockSplitter = ZSTD_resolveBlockSplitterMode(cctxParams->postBlockSplitter, &params->cParams);
  cctxParams->ldmParams.enableLdm = ZSTD_resolveEnableLdm(cctxParams->ldmParams.enableLdm, &params->cParams);
  cctxParams->validateSequences = ZSTD_resolveExternalSequenceValidation(cctxParams->validateSequences);
  cctxParams->maxBlockSize = ZSTD_resolveMaxBlockSize(cctxParams->maxBlockSize);
  cctxParams->searchForExternalRepcodes = ZSTD_resolveExternalRepcodeSearch(cctxParams->searchForExternalRepcodes, compressionLevel);
  do {
  } while (0);
}

c_fn size_t ZSTD_CCtxParams_init_advanced(ZSTD_CCtx_params * cctxParams, ZSTD_parameters params) {
  do {
    if (!cctxParams) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("NULL pointer!");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_GENERIC);
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_checkCParams(params.cParams));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  ZSTD_CCtxParams_init_internal(cctxParams, &params, 0);
  return 0;
}

c_fn static void ZSTD_CCtxParams_setZstdParams(ZSTD_CCtx_params * cctxParams, const ZSTD_parameters * params) {
  ((void)0);
  cctxParams->cParams = params->cParams;
  cctxParams->fParams = params->fParams;
  cctxParams->compressionLevel = 0;
}

c_fn ZSTD_bounds ZSTD_cParam_getBounds(ZSTD_cParameter param) {
  ZSTD_bounds bounds = { 0, 0, 0 };
  switch (param) {
  case ZSTD_c_compressionLevel:
    bounds.lowerBound = ZSTD_minCLevel();
  bounds.upperBound = ZSTD_maxCLevel();
  return bounds;
  case ZSTD_c_windowLog:
    bounds.lowerBound = 10;
  bounds.upperBound = ((int)((sizeof(size_t)) == 4 ? 30 : 31));
  return bounds;
  case ZSTD_c_hashLog:
    bounds.lowerBound = 6;
  bounds.upperBound = ((((int)((sizeof(size_t)) == 4 ? 30 : 31)) < 30) ? ((int)((sizeof(size_t)) == 4 ? 30 : 31)) : 30);
  return bounds;
  case ZSTD_c_chainLog:
    bounds.lowerBound = 6;
  bounds.upperBound = ((int)((sizeof(size_t)) == 4 ? 29 : 30));
  return bounds;
  case ZSTD_c_searchLog:
    bounds.lowerBound = 1;
  bounds.upperBound = (((int)((sizeof(size_t)) == 4 ? 30 : 31)) - 1);
  return bounds;
  case ZSTD_c_minMatch:
    bounds.lowerBound = 3;
  bounds.upperBound = 7;
  return bounds;
  case ZSTD_c_targetLength:
    bounds.lowerBound = 0;
  bounds.upperBound = (1 << 17);
  return bounds;
  case ZSTD_c_strategy:
    bounds.lowerBound = ZSTD_fast;
  bounds.upperBound = ZSTD_btultra2;
  return bounds;
  case ZSTD_c_contentSizeFlag:
    bounds.lowerBound = 0;
  bounds.upperBound = 1;
  return bounds;
  case ZSTD_c_checksumFlag:
    bounds.lowerBound = 0;
  bounds.upperBound = 1;
  return bounds;
  case ZSTD_c_dictIDFlag:
    bounds.lowerBound = 0;
  bounds.upperBound = 1;
  return bounds;
  case ZSTD_c_nbWorkers:
    bounds.lowerBound = 0;
  bounds.upperBound = 0;
  return bounds;
  case ZSTD_c_jobSize:
    bounds.lowerBound = 0;
  bounds.upperBound = 0;
  return bounds;
  case ZSTD_c_overlapLog:
    bounds.lowerBound = 0;
  bounds.upperBound = 0;
  return bounds;
  case ZSTD_c_experimentalParam8:
    bounds.lowerBound = 0;
  bounds.upperBound = 1;
  return bounds;
  case ZSTD_c_enableLongDistanceMatching:
    bounds.lowerBound = (int)ZSTD_ps_auto;
  bounds.upperBound = (int)ZSTD_ps_disable;
  return bounds;
  case ZSTD_c_ldmHashLog:
    bounds.lowerBound = 6;
  bounds.upperBound = ((((int)((sizeof(size_t)) == 4 ? 30 : 31)) < 30) ? ((int)((sizeof(size_t)) == 4 ? 30 : 31)) : 30);
  return bounds;
  case ZSTD_c_ldmMinMatch:
    bounds.lowerBound = 4;
  bounds.upperBound = 4096;
  return bounds;
  case ZSTD_c_ldmBucketSizeLog:
    bounds.lowerBound = 1;
  bounds.upperBound = 8;
  return bounds;
  case ZSTD_c_ldmHashRateLog:
    bounds.lowerBound = 0;
  bounds.upperBound = (((int)((sizeof(size_t)) == 4 ? 30 : 31)) - 6);
  return bounds;
  case ZSTD_c_experimentalParam1:
    bounds.lowerBound = 0;
  bounds.upperBound = 1;
  return bounds;
  case ZSTD_c_experimentalParam3:
    bounds.lowerBound = 0;
  bounds.upperBound = 1;
  return bounds;
  case ZSTD_c_experimentalParam2:
    (void)(sizeof(char [1]));
  bounds.lowerBound = ZSTD_f_zstd1;
  bounds.upperBound = ZSTD_f_zstd1_magicless;
  return bounds;
  case ZSTD_c_experimentalParam4:
    (void)(sizeof(char [1]));
  bounds.lowerBound = ZSTD_dictDefaultAttach;
  bounds.upperBound = ZSTD_dictForceLoad;
  return bounds;
  case ZSTD_c_experimentalParam5:
    (void)(sizeof(char [1]));
  bounds.lowerBound = (int)ZSTD_ps_auto;
  bounds.upperBound = (int)ZSTD_ps_disable;
  return bounds;
  case ZSTD_c_targetCBlockSize:
    bounds.lowerBound = 1340;
  bounds.upperBound = (1 << 17);
  return bounds;
  case ZSTD_c_experimentalParam7:
    bounds.lowerBound = 0;
  bounds.upperBound = 2147483647;
  return bounds;
  case ZSTD_c_experimentalParam9:
  case ZSTD_c_experimentalParam10:
    bounds.lowerBound = (int)ZSTD_bm_buffered;
  bounds.upperBound = (int)ZSTD_bm_stable;
  return bounds;
  case ZSTD_c_experimentalParam11:
    bounds.lowerBound = (int)ZSTD_sf_noBlockDelimiters;
  bounds.upperBound = (int)ZSTD_sf_explicitBlockDelimiters;
  return bounds;
  case ZSTD_c_experimentalParam12:
    bounds.lowerBound = 0;
  bounds.upperBound = 1;
  return bounds;
  case ZSTD_c_experimentalParam13:
    bounds.lowerBound = (int)ZSTD_ps_auto;
  bounds.upperBound = (int)ZSTD_ps_disable;
  return bounds;
  case ZSTD_c_experimentalParam20:
    bounds.lowerBound = 0;
  bounds.upperBound = 6;
  return bounds;
  case ZSTD_c_experimentalParam14:
    bounds.lowerBound = (int)ZSTD_ps_auto;
  bounds.upperBound = (int)ZSTD_ps_disable;
  return bounds;
  case ZSTD_c_experimentalParam15:
    bounds.lowerBound = 0;
  bounds.upperBound = 1;
  return bounds;
  case ZSTD_c_experimentalParam16:
    bounds.lowerBound = (int)ZSTD_ps_auto;
  bounds.upperBound = (int)ZSTD_ps_disable;
  return bounds;
  case ZSTD_c_experimentalParam17:
    bounds.lowerBound = 0;
  bounds.upperBound = 1;
  return bounds;
  case ZSTD_c_experimentalParam18:
    bounds.lowerBound = (1 << 10);
  bounds.upperBound = (1 << 17);
  return bounds;
  case ZSTD_c_experimentalParam19:
    bounds.lowerBound = (int)ZSTD_ps_auto;
  bounds.upperBound = (int)ZSTD_ps_disable;
  return bounds;
  default:
    bounds.error = ((size_t)-ZSTD_error_parameter_unsupported);
  return bounds;
  }
}

c_fn static size_t ZSTD_cParam_clampBounds(ZSTD_cParameter cParam, int * value) {
  const ZSTD_bounds bounds = ZSTD_cParam_getBounds(cParam);
  if (ERR_isError(bounds.error))
    return bounds.error;
  if (*value < bounds.lowerBound)
    *value = bounds.lowerBound;
  if (*value > bounds.upperBound)
    *value = bounds.upperBound;
  return 0;
}

c_fn static int ZSTD_isUpdateAuthorized(ZSTD_cParameter param) {
  switch (param) {
  case ZSTD_c_compressionLevel:
  case ZSTD_c_hashLog:
  case ZSTD_c_chainLog:
  case ZSTD_c_searchLog:
  case ZSTD_c_minMatch:
  case ZSTD_c_targetLength:
  case ZSTD_c_strategy:
  case ZSTD_c_experimentalParam20:
    return 1;
  case ZSTD_c_experimentalParam2:
  case ZSTD_c_windowLog:
  case ZSTD_c_contentSizeFlag:
  case ZSTD_c_checksumFlag:
  case ZSTD_c_dictIDFlag:
  case ZSTD_c_experimentalParam3:
  case ZSTD_c_nbWorkers:
  case ZSTD_c_jobSize:
  case ZSTD_c_overlapLog:
  case ZSTD_c_experimentalParam1:
  case ZSTD_c_experimentalParam8:
  case ZSTD_c_enableLongDistanceMatching:
  case ZSTD_c_ldmHashLog:
  case ZSTD_c_ldmMinMatch:
  case ZSTD_c_ldmBucketSizeLog:
  case ZSTD_c_ldmHashRateLog:
  case ZSTD_c_experimentalParam4:
  case ZSTD_c_experimentalParam5:
  case ZSTD_c_targetCBlockSize:
  case ZSTD_c_experimentalParam7:
  case ZSTD_c_experimentalParam9:
  case ZSTD_c_experimentalParam10:
  case ZSTD_c_experimentalParam11:
  case ZSTD_c_experimentalParam12:
  case ZSTD_c_experimentalParam13:
  case ZSTD_c_experimentalParam14:
  case ZSTD_c_experimentalParam15:
  case ZSTD_c_experimentalParam16:
  case ZSTD_c_experimentalParam17:
  case ZSTD_c_experimentalParam18:
  case ZSTD_c_experimentalParam19:
  default:
    return 0;
  }
}

c_fn size_t ZSTD_CCtx_setParameter(ZSTD_CCtx * cctx, ZSTD_cParameter param, int value) {
  do {
  } while (0);
  if (cctx->streamStage != zcss_init) {
    if (ZSTD_isUpdateAuthorized(param)) {
      cctx->cParamsChanged = 1;
    } else {
      do {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("can only set params in cctx init stage");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_stage_wrong);
      } while (0);
    }
  }
  switch (param) {
  case ZSTD_c_nbWorkers:
    do {
      if ((value != 0) && cctx->staticSize) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("MT not compatible with static alloc");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_parameter_unsupported);
      }
    } while (0);
  break;
  case ZSTD_c_compressionLevel:
  case ZSTD_c_windowLog:
  case ZSTD_c_hashLog:
  case ZSTD_c_chainLog:
  case ZSTD_c_searchLog:
  case ZSTD_c_minMatch:
  case ZSTD_c_targetLength:
  case ZSTD_c_strategy:
  case ZSTD_c_ldmHashRateLog:
  case ZSTD_c_experimentalParam2:
  case ZSTD_c_contentSizeFlag:
  case ZSTD_c_checksumFlag:
  case ZSTD_c_dictIDFlag:
  case ZSTD_c_experimentalParam3:
  case ZSTD_c_experimentalParam4:
  case ZSTD_c_experimentalParam5:
  case ZSTD_c_jobSize:
  case ZSTD_c_overlapLog:
  case ZSTD_c_experimentalParam1:
  case ZSTD_c_experimentalParam8:
  case ZSTD_c_enableLongDistanceMatching:
  case ZSTD_c_ldmHashLog:
  case ZSTD_c_ldmMinMatch:
  case ZSTD_c_ldmBucketSizeLog:
  case ZSTD_c_targetCBlockSize:
  case ZSTD_c_experimentalParam7:
  case ZSTD_c_experimentalParam9:
  case ZSTD_c_experimentalParam10:
  case ZSTD_c_experimentalParam11:
  case ZSTD_c_experimentalParam12:
  case ZSTD_c_experimentalParam13:
  case ZSTD_c_experimentalParam20:
  case ZSTD_c_experimentalParam14:
  case ZSTD_c_experimentalParam15:
  case ZSTD_c_experimentalParam16:
  case ZSTD_c_experimentalParam17:
  case ZSTD_c_experimentalParam18:
  case ZSTD_c_experimentalParam19:
    break;
  default:
    do {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("unknown parameter");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_parameter_unsupported);
    } while (0);
  }
  return ZSTD_CCtxParams_setParameter(&cctx->requestedParams, param, value);
}

c_fn size_t ZSTD_CCtxParams_setParameter(ZSTD_CCtx_params * CCtxParams, ZSTD_cParameter param, int value) {
  do {
  } while (0);
  switch (param) {
  case ZSTD_c_experimentalParam2:
    do {
      do {
        if (!ZSTD_cParam_withinBounds(ZSTD_c_experimentalParam2, value)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Param out of bounds");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    } while (0);
  CCtxParams->format = (ZSTD_format_e)value;
  return (size_t)CCtxParams->format;
  case ZSTD_c_compressionLevel:
    {
      do {
        const size_t err_code = (ZSTD_cParam_clampBounds(param, &value));
        if (ERR_isError(err_code)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return err_code;
        }
      } while (0);
      if (value == 0)
        CCtxParams->compressionLevel = 3;
      else
        CCtxParams->compressionLevel = value;
      if (CCtxParams->compressionLevel >= 0)
        return (size_t)CCtxParams->compressionLevel;
      return 0;
    }
  case ZSTD_c_windowLog:
    if (value != 0)
      do {
        do {
          if (!ZSTD_cParam_withinBounds(ZSTD_c_windowLog, value)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Param out of bounds");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_parameter_outOfBound);
          }
        } while (0);
      } while (0);
  CCtxParams->cParams.windowLog = (U32)value;
  return CCtxParams->cParams.windowLog;
  case ZSTD_c_hashLog:
    if (value != 0)
      do {
        do {
          if (!ZSTD_cParam_withinBounds(ZSTD_c_hashLog, value)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Param out of bounds");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_parameter_outOfBound);
          }
        } while (0);
      } while (0);
  CCtxParams->cParams.hashLog = (U32)value;
  return CCtxParams->cParams.hashLog;
  case ZSTD_c_chainLog:
    if (value != 0)
      do {
        do {
          if (!ZSTD_cParam_withinBounds(ZSTD_c_chainLog, value)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Param out of bounds");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_parameter_outOfBound);
          }
        } while (0);
      } while (0);
  CCtxParams->cParams.chainLog = (U32)value;
  return CCtxParams->cParams.chainLog;
  case ZSTD_c_searchLog:
    if (value != 0)
      do {
        do {
          if (!ZSTD_cParam_withinBounds(ZSTD_c_searchLog, value)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Param out of bounds");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_parameter_outOfBound);
          }
        } while (0);
      } while (0);
  CCtxParams->cParams.searchLog = (U32)value;
  return (size_t)value;
  case ZSTD_c_minMatch:
    if (value != 0)
      do {
        do {
          if (!ZSTD_cParam_withinBounds(ZSTD_c_minMatch, value)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Param out of bounds");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_parameter_outOfBound);
          }
        } while (0);
      } while (0);
  CCtxParams->cParams.minMatch = (U32)value;
  return CCtxParams->cParams.minMatch;
  case ZSTD_c_targetLength:
    do {
      do {
        if (!ZSTD_cParam_withinBounds(ZSTD_c_targetLength, value)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Param out of bounds");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    } while (0);
  CCtxParams->cParams.targetLength = (U32)value;
  return CCtxParams->cParams.targetLength;
  case ZSTD_c_strategy:
    if (value != 0)
      do {
        do {
          if (!ZSTD_cParam_withinBounds(ZSTD_c_strategy, value)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Param out of bounds");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_parameter_outOfBound);
          }
        } while (0);
      } while (0);
  CCtxParams->cParams.strategy = (ZSTD_strategy)value;
  return (size_t)CCtxParams->cParams.strategy;
  case ZSTD_c_contentSizeFlag:
    do {
    } while (0);
  CCtxParams->fParams.contentSizeFlag = value != 0;
  return (size_t)CCtxParams->fParams.contentSizeFlag;
  case ZSTD_c_checksumFlag:
    CCtxParams->fParams.checksumFlag = value != 0;
  return (size_t)CCtxParams->fParams.checksumFlag;
  case ZSTD_c_dictIDFlag:
    do {
    } while (0);
  CCtxParams->fParams.noDictIDFlag = !value;
  return !CCtxParams->fParams.noDictIDFlag;
  case ZSTD_c_experimentalParam3:
    CCtxParams->forceWindow = (value != 0);
  return (size_t)CCtxParams->forceWindow;
  case ZSTD_c_experimentalParam4:
    {
      const ZSTD_dictAttachPref_e pref = (ZSTD_dictAttachPref_e)value;
      do {
        do {
          if (!ZSTD_cParam_withinBounds(ZSTD_c_experimentalParam4, (int)pref)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Param out of bounds");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_parameter_outOfBound);
          }
        } while (0);
      } while (0);
      CCtxParams->attachDictPref = pref;
      return CCtxParams->attachDictPref;
    }
  case ZSTD_c_experimentalParam5:
    {
      const ZSTD_ParamSwitch_e lcm = (ZSTD_ParamSwitch_e)value;
      do {
        do {
          if (!ZSTD_cParam_withinBounds(ZSTD_c_experimentalParam5, (int)lcm)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Param out of bounds");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_parameter_outOfBound);
          }
        } while (0);
      } while (0);
      CCtxParams->literalCompressionMode = lcm;
      return CCtxParams->literalCompressionMode;
    }
  case ZSTD_c_nbWorkers:
    do {
      if (value != 0) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("not compiled with multithreading");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_parameter_unsupported);
      }
    } while (0);
  return 0;
  case ZSTD_c_jobSize:
    do {
      if (value != 0) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("not compiled with multithreading");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_parameter_unsupported);
      }
    } while (0);
  return 0;
  case ZSTD_c_overlapLog:
    do {
      if (value != 0) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("not compiled with multithreading");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_parameter_unsupported);
      }
    } while (0);
  return 0;
  case ZSTD_c_experimentalParam1:
    do {
      if (value != 0) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("not compiled with multithreading");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_parameter_unsupported);
      }
    } while (0);
  return 0;
  case ZSTD_c_experimentalParam8:
    CCtxParams->enableDedicatedDictSearch = (value != 0);
  return (size_t)CCtxParams->enableDedicatedDictSearch;
  case ZSTD_c_enableLongDistanceMatching:
    do {
      do {
        if (!ZSTD_cParam_withinBounds(ZSTD_c_enableLongDistanceMatching, value)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Param out of bounds");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    } while (0);
  CCtxParams->ldmParams.enableLdm = (ZSTD_ParamSwitch_e)value;
  return CCtxParams->ldmParams.enableLdm;
  case ZSTD_c_ldmHashLog:
    if (value != 0)
      do {
        do {
          if (!ZSTD_cParam_withinBounds(ZSTD_c_ldmHashLog, value)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Param out of bounds");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_parameter_outOfBound);
          }
        } while (0);
      } while (0);
  CCtxParams->ldmParams.hashLog = (U32)value;
  return CCtxParams->ldmParams.hashLog;
  case ZSTD_c_ldmMinMatch:
    if (value != 0)
      do {
        do {
          if (!ZSTD_cParam_withinBounds(ZSTD_c_ldmMinMatch, value)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Param out of bounds");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_parameter_outOfBound);
          }
        } while (0);
      } while (0);
  CCtxParams->ldmParams.minMatchLength = (U32)value;
  return CCtxParams->ldmParams.minMatchLength;
  case ZSTD_c_ldmBucketSizeLog:
    if (value != 0)
      do {
        do {
          if (!ZSTD_cParam_withinBounds(ZSTD_c_ldmBucketSizeLog, value)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Param out of bounds");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_parameter_outOfBound);
          }
        } while (0);
      } while (0);
  CCtxParams->ldmParams.bucketSizeLog = (U32)value;
  return CCtxParams->ldmParams.bucketSizeLog;
  case ZSTD_c_ldmHashRateLog:
    if (value != 0)
      do {
        do {
          if (!ZSTD_cParam_withinBounds(ZSTD_c_ldmHashRateLog, value)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Param out of bounds");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_parameter_outOfBound);
          }
        } while (0);
      } while (0);
  CCtxParams->ldmParams.hashRateLog = (U32)value;
  return CCtxParams->ldmParams.hashRateLog;
  case ZSTD_c_targetCBlockSize:
    if (value != 0) {
      value = ((value) > (1340) ? (value) : (1340));
      do {
        do {
          if (!ZSTD_cParam_withinBounds(ZSTD_c_targetCBlockSize, value)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Param out of bounds");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_parameter_outOfBound);
          }
        } while (0);
      } while (0);
    }
  CCtxParams->targetCBlockSize = (U32)value;
  return CCtxParams->targetCBlockSize;
  case ZSTD_c_experimentalParam7:
    if (value != 0)
      do {
        do {
          if (!ZSTD_cParam_withinBounds(ZSTD_c_experimentalParam7, value)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Param out of bounds");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_parameter_outOfBound);
          }
        } while (0);
      } while (0);
  CCtxParams->srcSizeHint = value;
  return (size_t)CCtxParams->srcSizeHint;
  case ZSTD_c_experimentalParam9:
    do {
      do {
        if (!ZSTD_cParam_withinBounds(ZSTD_c_experimentalParam9, value)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Param out of bounds");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    } while (0);
  CCtxParams->inBufferMode = (ZSTD_bufferMode_e)value;
  return CCtxParams->inBufferMode;
  case ZSTD_c_experimentalParam10:
    do {
      do {
        if (!ZSTD_cParam_withinBounds(ZSTD_c_experimentalParam10, value)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Param out of bounds");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    } while (0);
  CCtxParams->outBufferMode = (ZSTD_bufferMode_e)value;
  return CCtxParams->outBufferMode;
  case ZSTD_c_experimentalParam11:
    do {
      do {
        if (!ZSTD_cParam_withinBounds(ZSTD_c_experimentalParam11, value)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Param out of bounds");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    } while (0);
  CCtxParams->blockDelimiters = (ZSTD_SequenceFormat_e)value;
  return CCtxParams->blockDelimiters;
  case ZSTD_c_experimentalParam12:
    do {
      do {
        if (!ZSTD_cParam_withinBounds(ZSTD_c_experimentalParam12, value)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Param out of bounds");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    } while (0);
  CCtxParams->validateSequences = value;
  return (size_t)CCtxParams->validateSequences;
  case ZSTD_c_experimentalParam13:
    do {
      do {
        if (!ZSTD_cParam_withinBounds(ZSTD_c_experimentalParam13, value)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Param out of bounds");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    } while (0);
  CCtxParams->postBlockSplitter = (ZSTD_ParamSwitch_e)value;
  return CCtxParams->postBlockSplitter;
  case ZSTD_c_experimentalParam20:
    do {
      do {
        if (!ZSTD_cParam_withinBounds(ZSTD_c_experimentalParam20, value)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Param out of bounds");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    } while (0);
  CCtxParams->preBlockSplitter_level = value;
  return (size_t)CCtxParams->preBlockSplitter_level;
  case ZSTD_c_experimentalParam14:
    do {
      do {
        if (!ZSTD_cParam_withinBounds(ZSTD_c_experimentalParam14, value)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Param out of bounds");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    } while (0);
  CCtxParams->useRowMatchFinder = (ZSTD_ParamSwitch_e)value;
  return CCtxParams->useRowMatchFinder;
  case ZSTD_c_experimentalParam15:
    do {
      do {
        if (!ZSTD_cParam_withinBounds(ZSTD_c_experimentalParam15, value)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Param out of bounds");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    } while (0);
  CCtxParams->deterministicRefPrefix = !!value;
  return (size_t)CCtxParams->deterministicRefPrefix;
  case ZSTD_c_experimentalParam16:
    do {
      do {
        if (!ZSTD_cParam_withinBounds(ZSTD_c_experimentalParam16, value)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Param out of bounds");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    } while (0);
  CCtxParams->prefetchCDictTables = (ZSTD_ParamSwitch_e)value;
  return CCtxParams->prefetchCDictTables;
  case ZSTD_c_experimentalParam17:
    do {
      do {
        if (!ZSTD_cParam_withinBounds(ZSTD_c_experimentalParam17, value)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Param out of bounds");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    } while (0);
  CCtxParams->enableMatchFinderFallback = value;
  return (size_t)CCtxParams->enableMatchFinderFallback;
  case ZSTD_c_experimentalParam18:
    if (value != 0)
      do {
        do {
          if (!ZSTD_cParam_withinBounds(ZSTD_c_experimentalParam18, value)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Param out of bounds");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_parameter_outOfBound);
          }
        } while (0);
      } while (0);
  ((void)0);
  CCtxParams->maxBlockSize = (size_t)value;
  return CCtxParams->maxBlockSize;
  case ZSTD_c_experimentalParam19:
    do {
      do {
        if (!ZSTD_cParam_withinBounds(ZSTD_c_experimentalParam19, value)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Param out of bounds");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    } while (0);
  CCtxParams->searchForExternalRepcodes = (ZSTD_ParamSwitch_e)value;
  return CCtxParams->searchForExternalRepcodes;
  default:
    do {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("unknown parameter");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_parameter_unsupported);
    } while (0);
  }
}

c_fn size_t ZSTD_CCtx_getParameter(const ZSTD_CCtx * cctx, ZSTD_cParameter param, int * value) {
  return ZSTD_CCtxParams_getParameter(&cctx->requestedParams, param, value);
}

c_fn size_t ZSTD_CCtxParams_getParameter(const ZSTD_CCtx_params * CCtxParams, ZSTD_cParameter param, int * value) {
  switch (param) {
  case ZSTD_c_experimentalParam2:
    *value = (int)CCtxParams->format;
  break;
  case ZSTD_c_compressionLevel:
    *value = CCtxParams->compressionLevel;
  break;
  case ZSTD_c_windowLog:
    *value = (int)CCtxParams->cParams.windowLog;
  break;
  case ZSTD_c_hashLog:
    *value = (int)CCtxParams->cParams.hashLog;
  break;
  case ZSTD_c_chainLog:
    *value = (int)CCtxParams->cParams.chainLog;
  break;
  case ZSTD_c_searchLog:
    *value = (int)CCtxParams->cParams.searchLog;
  break;
  case ZSTD_c_minMatch:
    *value = (int)CCtxParams->cParams.minMatch;
  break;
  case ZSTD_c_targetLength:
    *value = (int)CCtxParams->cParams.targetLength;
  break;
  case ZSTD_c_strategy:
    *value = (int)CCtxParams->cParams.strategy;
  break;
  case ZSTD_c_contentSizeFlag:
    *value = CCtxParams->fParams.contentSizeFlag;
  break;
  case ZSTD_c_checksumFlag:
    *value = CCtxParams->fParams.checksumFlag;
  break;
  case ZSTD_c_dictIDFlag:
    *value = !CCtxParams->fParams.noDictIDFlag;
  break;
  case ZSTD_c_experimentalParam3:
    *value = CCtxParams->forceWindow;
  break;
  case ZSTD_c_experimentalParam4:
    *value = (int)CCtxParams->attachDictPref;
  break;
  case ZSTD_c_experimentalParam5:
    *value = (int)CCtxParams->literalCompressionMode;
  break;
  case ZSTD_c_nbWorkers:
    ((void)0);
  *value = CCtxParams->nbWorkers;
  break;
  case ZSTD_c_jobSize:
    do {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("not compiled with multithreading");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_parameter_unsupported);
    } while (0);
  case ZSTD_c_overlapLog:
    do {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("not compiled with multithreading");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_parameter_unsupported);
    } while (0);
  case ZSTD_c_experimentalParam1:
    do {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("not compiled with multithreading");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_parameter_unsupported);
    } while (0);
  case ZSTD_c_experimentalParam8:
    *value = CCtxParams->enableDedicatedDictSearch;
  break;
  case ZSTD_c_enableLongDistanceMatching:
    *value = (int)CCtxParams->ldmParams.enableLdm;
  break;
  case ZSTD_c_ldmHashLog:
    *value = (int)CCtxParams->ldmParams.hashLog;
  break;
  case ZSTD_c_ldmMinMatch:
    *value = (int)CCtxParams->ldmParams.minMatchLength;
  break;
  case ZSTD_c_ldmBucketSizeLog:
    *value = (int)CCtxParams->ldmParams.bucketSizeLog;
  break;
  case ZSTD_c_ldmHashRateLog:
    *value = (int)CCtxParams->ldmParams.hashRateLog;
  break;
  case ZSTD_c_targetCBlockSize:
    *value = (int)CCtxParams->targetCBlockSize;
  break;
  case ZSTD_c_experimentalParam7:
    *value = (int)CCtxParams->srcSizeHint;
  break;
  case ZSTD_c_experimentalParam9:
    *value = (int)CCtxParams->inBufferMode;
  break;
  case ZSTD_c_experimentalParam10:
    *value = (int)CCtxParams->outBufferMode;
  break;
  case ZSTD_c_experimentalParam11:
    *value = (int)CCtxParams->blockDelimiters;
  break;
  case ZSTD_c_experimentalParam12:
    *value = (int)CCtxParams->validateSequences;
  break;
  case ZSTD_c_experimentalParam13:
    *value = (int)CCtxParams->postBlockSplitter;
  break;
  case ZSTD_c_experimentalParam20:
    *value = CCtxParams->preBlockSplitter_level;
  break;
  case ZSTD_c_experimentalParam14:
    *value = (int)CCtxParams->useRowMatchFinder;
  break;
  case ZSTD_c_experimentalParam15:
    *value = (int)CCtxParams->deterministicRefPrefix;
  break;
  case ZSTD_c_experimentalParam16:
    *value = (int)CCtxParams->prefetchCDictTables;
  break;
  case ZSTD_c_experimentalParam17:
    *value = CCtxParams->enableMatchFinderFallback;
  break;
  case ZSTD_c_experimentalParam18:
    *value = (int)CCtxParams->maxBlockSize;
  break;
  case ZSTD_c_experimentalParam19:
    *value = (int)CCtxParams->searchForExternalRepcodes;
  break;
  default:
    do {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("unknown parameter");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_parameter_unsupported);
    } while (0);
  }
  return 0;
}

c_fn size_t ZSTD_CCtx_setParametersUsingCCtxParams(ZSTD_CCtx * cctx, const ZSTD_CCtx_params * params) {
  do {
  } while (0);
  do {
    if (cctx->streamStage != zcss_init) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("The context is in the wrong stage!");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_stage_wrong);
    }
  } while (0);
  do {
    if (cctx->cdict) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Can't override parameters with cdict attached (some must be inherited from the cdict).");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_stage_wrong);
    }
  } while (0);
  cctx->requestedParams = *params;
  return 0;
}

c_fn size_t ZSTD_CCtx_setCParams(ZSTD_CCtx * cctx, ZSTD_compressionParameters cparams) {
  (void)(sizeof(char [1]));
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_checkCParams(cparams));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setParameter(cctx, ZSTD_c_windowLog, (int)cparams.windowLog));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setParameter(cctx, ZSTD_c_chainLog, (int)cparams.chainLog));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setParameter(cctx, ZSTD_c_hashLog, (int)cparams.hashLog));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setParameter(cctx, ZSTD_c_searchLog, (int)cparams.searchLog));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setParameter(cctx, ZSTD_c_minMatch, (int)cparams.minMatch));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setParameter(cctx, ZSTD_c_targetLength, (int)cparams.targetLength));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setParameter(cctx, ZSTD_c_strategy, (int)cparams.strategy));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  return 0;
}

c_fn size_t ZSTD_CCtx_setFParams(ZSTD_CCtx * cctx, ZSTD_frameParameters fparams) {
  (void)(sizeof(char [1]));
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setParameter(cctx, ZSTD_c_contentSizeFlag, fparams.contentSizeFlag != 0));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setParameter(cctx, ZSTD_c_checksumFlag, fparams.checksumFlag != 0));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setParameter(cctx, ZSTD_c_dictIDFlag, fparams.noDictIDFlag == 0));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  return 0;
}

c_fn size_t ZSTD_CCtx_setParams(ZSTD_CCtx * cctx, ZSTD_parameters params) {
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_checkCParams(params.cParams));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setFParams(cctx, params.fParams));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setCParams(cctx, params.cParams));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  return 0;
}

c_fn size_t ZSTD_CCtx_setPledgedSrcSize(ZSTD_CCtx * cctx, unsigned long long pledgedSrcSize) {
  do {
  } while (0);
  do {
    if (cctx->streamStage != zcss_init) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Can't set pledgedSrcSize when not in init stage.");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_stage_wrong);
    }
  } while (0);
  cctx->pledgedSrcSizePlusOne = pledgedSrcSize + 1;
  return 0;
}

c_proto static ZSTD_compressionParameters ZSTD_dedicatedDictSearch_getCParams(const int compressionLevel, const size_t dictSize);

c_proto static int ZSTD_dedicatedDictSearch_isSupported(const ZSTD_compressionParameters * cParams);

c_proto static void ZSTD_dedicatedDictSearch_revertCParams(ZSTD_compressionParameters * cParams);

c_proto static size_t ZSTD_createCDict_advanced2_internal(ZSTD_CDict * * cdictPtr, const void * dict, size_t dictSize, ZSTD_dictLoadMethod_e dictLoadMethod, ZSTD_dictContentType_e dictContentType, const ZSTD_CCtx_params * originalCctxParams, ZSTD_customMem customMem);

c_fn static size_t ZSTD_initLocalDict(ZSTD_CCtx * cctx) {
  ZSTD_localDict *const dl = &cctx->localDict;
  if (dl->dict == 0) {
    ((void)0);
    ((void)0);
    ((void)0);
    return 0;
  }
  if (dl->cdict != 0) {
    ((void)0);
    return 0;
  }
  ((void)0);
  ((void)0);
  ((void)0);
  do {
    const size_t err_code = (ZSTD_createCDict_advanced2_internal(&dl->cdict, dl->dict, dl->dictSize, ZSTD_dlm_byRef, dl->dictContentType, &cctx->requestedParams, cctx->customMem));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  cctx->cdict = dl->cdict;
  return 0;
}

c_fn size_t ZSTD_CCtx_loadDictionary_advanced(ZSTD_CCtx * cctx, const void * dict, size_t dictSize, ZSTD_dictLoadMethod_e dictLoadMethod, ZSTD_dictContentType_e dictContentType) {
  do {
  } while (0);
  do {
    if (cctx->streamStage != zcss_init) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Can't load a dictionary when cctx is not in init stage.");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_stage_wrong);
    }
  } while (0);
  ZSTD_clearAllDicts(cctx);
  if (dict == 0 || dictSize == 0)
    return 0;
  do {
    if (cctx->staticSize) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("static CCtx can't allocate for an internal dictionary");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_memory_allocation);
    }
  } while (0);
  if (dictLoadMethod == ZSTD_dlm_byRef) {
    cctx->localDict.dict = dict;
  } else {
    void * dictBuffer;
    dictBuffer = ZSTD_customMalloc(dictSize, cctx->customMem);
    do {
      if (dictBuffer == 0) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("allocation failed for dictionary content");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_memory_allocation);
      }
    } while (0);
    __builtin_memcpy((dictBuffer), (dict), (dictSize));
    cctx->localDict.dictBuffer = dictBuffer;
    cctx->localDict.dict = dictBuffer;
  }
  cctx->localDict.dictSize = dictSize;
  cctx->localDict.dictContentType = dictContentType;
  return 0;
}

c_fn size_t ZSTD_CCtx_loadDictionary_byReference(ZSTD_CCtx * cctx, const void * dict, size_t dictSize) {
  return ZSTD_CCtx_loadDictionary_advanced(cctx, dict, dictSize, ZSTD_dlm_byRef, ZSTD_dct_auto);
}

c_fn size_t ZSTD_CCtx_loadDictionary(ZSTD_CCtx * cctx, const void * dict, size_t dictSize) {
  return ZSTD_CCtx_loadDictionary_advanced(cctx, dict, dictSize, ZSTD_dlm_byCopy, ZSTD_dct_auto);
}

c_fn size_t ZSTD_CCtx_refCDict(ZSTD_CCtx * cctx, const ZSTD_CDict * cdict) {
  do {
    if (cctx->streamStage != zcss_init) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Can't ref a dict when ctx not in init stage.");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_stage_wrong);
    }
  } while (0);
  ZSTD_clearAllDicts(cctx);
  cctx->cdict = cdict;
  return 0;
}

c_fn size_t ZSTD_CCtx_refThreadPool(ZSTD_CCtx * cctx, ZSTD_threadPool * pool) {
  do {
    if (cctx->streamStage != zcss_init) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Can't ref a pool when ctx not in init stage.");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_stage_wrong);
    }
  } while (0);
  cctx->pool = pool;
  return 0;
}

c_fn size_t ZSTD_CCtx_refPrefix(ZSTD_CCtx * cctx, const void * prefix, size_t prefixSize) {
  return ZSTD_CCtx_refPrefix_advanced(cctx, prefix, prefixSize, ZSTD_dct_rawContent);
}

c_fn size_t ZSTD_CCtx_refPrefix_advanced(ZSTD_CCtx * cctx, const void * prefix, size_t prefixSize, ZSTD_dictContentType_e dictContentType) {
  do {
    if (cctx->streamStage != zcss_init) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Can't ref a prefix when ctx not in init stage.");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_stage_wrong);
    }
  } while (0);
  ZSTD_clearAllDicts(cctx);
  if (prefix != 0 && prefixSize > 0) {
    cctx->prefixDict.dict = prefix;
    cctx->prefixDict.dictSize = prefixSize;
    cctx->prefixDict.dictContentType = dictContentType;
  }
  return 0;
}

c_fn size_t ZSTD_CCtx_reset(ZSTD_CCtx * cctx, ZSTD_ResetDirective reset) {
  if ((reset == ZSTD_reset_session_only) || (reset == ZSTD_reset_session_and_parameters)) {
    cctx->streamStage = zcss_init;
    cctx->pledgedSrcSizePlusOne = 0;
    cctx->stableIn_notConsumed = 0;
  }
  if ((reset == ZSTD_reset_parameters) || (reset == ZSTD_reset_session_and_parameters)) {
    do {
      if (cctx->streamStage != zcss_init) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Reset parameters is only possible during init stage.");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_stage_wrong);
      }
    } while (0);
    ZSTD_clearAllDicts(cctx);
    return ZSTD_CCtxParams_reset(&cctx->requestedParams);
  }
  return 0;
}

c_fn size_t ZSTD_checkCParams(ZSTD_compressionParameters cParams) {
  do {
    do {
      if (!ZSTD_cParam_withinBounds(ZSTD_c_windowLog, (int)cParams.windowLog)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Param out of bounds");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_parameter_outOfBound);
      }
    } while (0);
  } while (0);
  do {
    do {
      if (!ZSTD_cParam_withinBounds(ZSTD_c_chainLog, (int)cParams.chainLog)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Param out of bounds");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_parameter_outOfBound);
      }
    } while (0);
  } while (0);
  do {
    do {
      if (!ZSTD_cParam_withinBounds(ZSTD_c_hashLog, (int)cParams.hashLog)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Param out of bounds");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_parameter_outOfBound);
      }
    } while (0);
  } while (0);
  do {
    do {
      if (!ZSTD_cParam_withinBounds(ZSTD_c_searchLog, (int)cParams.searchLog)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Param out of bounds");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_parameter_outOfBound);
      }
    } while (0);
  } while (0);
  do {
    do {
      if (!ZSTD_cParam_withinBounds(ZSTD_c_minMatch, (int)cParams.minMatch)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Param out of bounds");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_parameter_outOfBound);
      }
    } while (0);
  } while (0);
  do {
    do {
      if (!ZSTD_cParam_withinBounds(ZSTD_c_targetLength, (int)cParams.targetLength)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Param out of bounds");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_parameter_outOfBound);
      }
    } while (0);
  } while (0);
  do {
    do {
      if (!ZSTD_cParam_withinBounds(ZSTD_c_strategy, (int)cParams.strategy)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Param out of bounds");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_parameter_outOfBound);
      }
    } while (0);
  } while (0);
  return 0;
}

c_fn static ZSTD_compressionParameters ZSTD_clampCParams(ZSTD_compressionParameters cParams) {
  do {
    const ZSTD_bounds bounds = ZSTD_cParam_getBounds(ZSTD_c_windowLog);
    if ((int)cParams.windowLog < bounds.lowerBound)
      cParams.windowLog = (unsigned int)bounds.lowerBound;
    else
      if ((int)cParams.windowLog > bounds.upperBound)
        cParams.windowLog = (unsigned int)bounds.upperBound;
  } while (0);
  do {
    const ZSTD_bounds bounds = ZSTD_cParam_getBounds(ZSTD_c_chainLog);
    if ((int)cParams.chainLog < bounds.lowerBound)
      cParams.chainLog = (unsigned int)bounds.lowerBound;
    else
      if ((int)cParams.chainLog > bounds.upperBound)
        cParams.chainLog = (unsigned int)bounds.upperBound;
  } while (0);
  do {
    const ZSTD_bounds bounds = ZSTD_cParam_getBounds(ZSTD_c_hashLog);
    if ((int)cParams.hashLog < bounds.lowerBound)
      cParams.hashLog = (unsigned int)bounds.lowerBound;
    else
      if ((int)cParams.hashLog > bounds.upperBound)
        cParams.hashLog = (unsigned int)bounds.upperBound;
  } while (0);
  do {
    const ZSTD_bounds bounds = ZSTD_cParam_getBounds(ZSTD_c_searchLog);
    if ((int)cParams.searchLog < bounds.lowerBound)
      cParams.searchLog = (unsigned int)bounds.lowerBound;
    else
      if ((int)cParams.searchLog > bounds.upperBound)
        cParams.searchLog = (unsigned int)bounds.upperBound;
  } while (0);
  do {
    const ZSTD_bounds bounds = ZSTD_cParam_getBounds(ZSTD_c_minMatch);
    if ((int)cParams.minMatch < bounds.lowerBound)
      cParams.minMatch = (unsigned int)bounds.lowerBound;
    else
      if ((int)cParams.minMatch > bounds.upperBound)
        cParams.minMatch = (unsigned int)bounds.upperBound;
  } while (0);
  do {
    const ZSTD_bounds bounds = ZSTD_cParam_getBounds(ZSTD_c_targetLength);
    if ((int)cParams.targetLength < bounds.lowerBound)
      cParams.targetLength = (unsigned int)bounds.lowerBound;
    else
      if ((int)cParams.targetLength > bounds.upperBound)
        cParams.targetLength = (unsigned int)bounds.upperBound;
  } while (0);
  do {
    const ZSTD_bounds bounds = ZSTD_cParam_getBounds(ZSTD_c_strategy);
    if ((int)cParams.strategy < bounds.lowerBound)
      cParams.strategy = (ZSTD_strategy)bounds.lowerBound;
    else
      if ((int)cParams.strategy > bounds.upperBound)
        cParams.strategy = (ZSTD_strategy)bounds.upperBound;
  } while (0);
  return cParams;
}

c_fn U32 ZSTD_cycleLog(U32 hashLog, ZSTD_strategy strat) {
  const U32 btScale = ((U32)strat >= (U32)ZSTD_btlazy2);
  return hashLog - btScale;
}

c_fn static U32 ZSTD_dictAndWindowLog(U32 windowLog, U64 srcSize, U64 dictSize) {
  const U64 maxWindowSize = 1ULL << ((int)((sizeof(size_t)) == 4 ? 30 : 31));
  if (dictSize == 0) {
    return windowLog;
  }
  ((void)0);
  ((void)0);
  {
    const U64 windowSize = 1ULL << windowLog;
    const U64 dictAndWindowSize = dictSize + windowSize;
    if (windowSize >= dictSize + srcSize) {
      return windowLog;
    } else
      if (dictAndWindowSize >= maxWindowSize) {
        return ((int)((sizeof(size_t)) == 4 ? 30 : 31));
      } else {
        return ZSTD_highbit32((U32)dictAndWindowSize - 1) + 1;
      }
  }
}

c_fn static ZSTD_compressionParameters ZSTD_adjustCParams_internal(ZSTD_compressionParameters cPar, unsigned long long srcSize, size_t dictSize, ZSTD_CParamMode_e mode, ZSTD_ParamSwitch_e useRowMatchFinder) {
  const U64 minSrcSize = 513;
  const U64 maxWindowResize = 1ULL << (((int)((sizeof(size_t)) == 4 ? 30 : 31)) - 1);
  ((void)0);
  switch (mode) {
  case ZSTD_cpm_unknown:
  case ZSTD_cpm_noAttachDict:
    break;
  case ZSTD_cpm_createCDict:
    if (dictSize && srcSize == (0ULL - 1))
      srcSize = minSrcSize;
  break;
  case ZSTD_cpm_attachDict:
    dictSize = 0;
  break;
  default:
    ((void)0);
  break;
  }
  if ((srcSize <= maxWindowResize) && (dictSize <= maxWindowResize)) {
    const U32 tSize = (U32)(srcSize + dictSize);
    static const U32 hashSizeMin = 1 << 6;
    const U32 srcLog = (tSize < hashSizeMin) ? 6 : ZSTD_highbit32(tSize - 1) + 1;
    if (cPar.windowLog > srcLog)
      cPar.windowLog = srcLog;
  }
  if (srcSize != (0ULL - 1)) {
    const U32 dictAndWindowLog = ZSTD_dictAndWindowLog(cPar.windowLog, (U64)srcSize, (U64)dictSize);
    const U32 cycleLog = ZSTD_cycleLog(cPar.chainLog, cPar.strategy);
    if (cPar.hashLog > dictAndWindowLog + 1)
      cPar.hashLog = dictAndWindowLog + 1;
    if (cycleLog > dictAndWindowLog)
      cPar.chainLog -= (cycleLog - dictAndWindowLog);
  }
  if (cPar.windowLog < 10)
    cPar.windowLog = 10;
  if (mode == ZSTD_cpm_createCDict && ZSTD_CDictIndicesAreTagged(&cPar)) {
    const U32 maxShortCacheHashLog = 32 - 8;
    if (cPar.hashLog > maxShortCacheHashLog) {
      cPar.hashLog = maxShortCacheHashLog;
    }
    if (cPar.chainLog > maxShortCacheHashLog) {
      cPar.chainLog = maxShortCacheHashLog;
    }
  }
  if (useRowMatchFinder == ZSTD_ps_auto)
    useRowMatchFinder = ZSTD_ps_enable;
  if (ZSTD_rowMatchFinderUsed(cPar.strategy, useRowMatchFinder)) {
    const U32 rowLog = (((4) > (((cPar.searchLog) < (6) ? (cPar.searchLog) : (6))) ? (4) : (((cPar.searchLog) < (6) ? (cPar.searchLog) : (6)))));
    const U32 maxRowHashLog = 32 - 8;
    const U32 maxHashLog = maxRowHashLog + rowLog;
    ((void)0);
    if (cPar.hashLog > maxHashLog) {
      cPar.hashLog = maxHashLog;
    }
  }
  return cPar;
}

c_fn ZSTD_compressionParameters ZSTD_adjustCParams(ZSTD_compressionParameters cPar, unsigned long long srcSize, size_t dictSize) {
  cPar = ZSTD_clampCParams(cPar);
  if (srcSize == 0)
    srcSize = (0ULL - 1);
  return ZSTD_adjustCParams_internal(cPar, srcSize, dictSize, ZSTD_cpm_unknown, ZSTD_ps_auto);
}

c_proto static ZSTD_compressionParameters ZSTD_getCParams_internal(int compressionLevel, unsigned long long srcSizeHint, size_t dictSize, ZSTD_CParamMode_e mode);

c_proto static ZSTD_parameters ZSTD_getParams_internal(int compressionLevel, unsigned long long srcSizeHint, size_t dictSize, ZSTD_CParamMode_e mode);

c_fn static void ZSTD_overrideCParams(ZSTD_compressionParameters * cParams, const ZSTD_compressionParameters * overrides) {
  if (overrides->windowLog)
    cParams->windowLog = overrides->windowLog;
  if (overrides->hashLog)
    cParams->hashLog = overrides->hashLog;
  if (overrides->chainLog)
    cParams->chainLog = overrides->chainLog;
  if (overrides->searchLog)
    cParams->searchLog = overrides->searchLog;
  if (overrides->minMatch)
    cParams->minMatch = overrides->minMatch;
  if (overrides->targetLength)
    cParams->targetLength = overrides->targetLength;
  if (overrides->strategy)
    cParams->strategy = overrides->strategy;
}

c_fn ZSTD_compressionParameters ZSTD_getCParamsFromCCtxParams(const ZSTD_CCtx_params * CCtxParams, U64 srcSizeHint, size_t dictSize, ZSTD_CParamMode_e mode) {
  ZSTD_compressionParameters cParams;
  if (srcSizeHint == (0ULL - 1) && CCtxParams->srcSizeHint > 0) {
    ((void)0);
    srcSizeHint = (U64)CCtxParams->srcSizeHint;
  }
  cParams = ZSTD_getCParams_internal(CCtxParams->compressionLevel, srcSizeHint, dictSize, mode);
  if (CCtxParams->ldmParams.enableLdm == ZSTD_ps_enable)
    cParams.windowLog = 27;
  ZSTD_overrideCParams(&cParams, &CCtxParams->cParams);
  ((void)0);
  return ZSTD_adjustCParams_internal(cParams, srcSizeHint, dictSize, mode, CCtxParams->useRowMatchFinder);
}

c_fn static size_t ZSTD_sizeof_matchState(const ZSTD_compressionParameters *const cParams, const ZSTD_ParamSwitch_e useRowMatchFinder, const int enableDedicatedDictSearch, const U32 forCCtx) {
  const size_t chainSize = ZSTD_allocateChainTable(cParams->strategy, useRowMatchFinder, enableDedicatedDictSearch && !forCCtx) ? ((size_t)1 << cParams->chainLog) : 0;
  const size_t hSize = ((size_t)1) << cParams->hashLog;
  const U32 hashLog3 = (forCCtx && cParams->minMatch == 3) ? ((17) < (cParams->windowLog) ? (17) : (cParams->windowLog)) : 0;
  const size_t h3Size = hashLog3 ? ((size_t)1) << hashLog3 : 0;
  const size_t tableSpace = chainSize * (sizeof(U32)) + hSize * (sizeof(U32)) + h3Size * (sizeof(U32));
  const size_t optPotentialSpace = ZSTD_cwksp_aligned64_alloc_size((52 + 1) * (sizeof(U32))) + ZSTD_cwksp_aligned64_alloc_size((35 + 1) * (sizeof(U32))) + ZSTD_cwksp_aligned64_alloc_size((31 + 1) * (sizeof(U32))) + ZSTD_cwksp_aligned64_alloc_size((1 << 8) * (sizeof(U32))) + ZSTD_cwksp_aligned64_alloc_size(((1 << 12) + 3) * (sizeof(ZSTD_match_t))) + ZSTD_cwksp_aligned64_alloc_size(((1 << 12) + 3) * (sizeof(ZSTD_optimal_t)));
  const size_t lazyAdditionalSpace = ZSTD_rowMatchFinderUsed(cParams->strategy, useRowMatchFinder) ? ZSTD_cwksp_aligned64_alloc_size(hSize) : 0;
  const size_t optSpace = (forCCtx && (cParams->strategy >= ZSTD_btopt)) ? optPotentialSpace : 0;
  const size_t slackSpace = ZSTD_cwksp_slack_space_required();
  (void)(sizeof(char [1]));
  ((void)0);
  do {
  } while (0);
  return tableSpace + optSpace + slackSpace + lazyAdditionalSpace;
}

c_fn static size_t ZSTD_maxNbSeq(size_t blockSize, unsigned int minMatch, int useSequenceProducer) {
  const U32 divider = (minMatch == 3 || useSequenceProducer) ? 3 : 4;
  return blockSize / divider;
}

c_fn static size_t ZSTD_estimateCCtxSize_usingCCtxParams_internal(const ZSTD_compressionParameters * cParams, const ldmParams_t * ldmParams, const int isStatic, const ZSTD_ParamSwitch_e useRowMatchFinder, const size_t buffInSize, const size_t buffOutSize, const U64 pledgedSrcSize, int useSequenceProducer, size_t maxBlockSize) {
  const size_t windowSize = (size_t)(((1ULL) > (((1ULL << cParams->windowLog) < (pledgedSrcSize) ? (1ULL << cParams->windowLog) : (pledgedSrcSize))) ? (1ULL) : (((1ULL << cParams->windowLog) < (pledgedSrcSize) ? (1ULL << cParams->windowLog) : (pledgedSrcSize)))));
  const size_t blockSize = ((ZSTD_resolveMaxBlockSize(maxBlockSize)) < (windowSize) ? (ZSTD_resolveMaxBlockSize(maxBlockSize)) : (windowSize));
  const size_t maxNbSeq = ZSTD_maxNbSeq(blockSize, cParams->minMatch, useSequenceProducer);
  const size_t tokenSpace = ZSTD_cwksp_alloc_size(32 + blockSize) + ZSTD_cwksp_aligned64_alloc_size(maxNbSeq * (sizeof(SeqDef))) + 3 * ZSTD_cwksp_alloc_size(maxNbSeq * (sizeof(BYTE)));
  const size_t tmpWorkSpace = ZSTD_cwksp_alloc_size(((((((8 << 10) + 512) + ((sizeof(unsigned int)) * (((35) > (52) ? (35) : (52)) + 2)))) > (8208) ? ((((8 << 10) + 512) + ((sizeof(unsigned int)) * (((35) > (52) ? (35) : (52)) + 2)))) : (8208))));
  const size_t blockStateSpace = 2 * ZSTD_cwksp_alloc_size((sizeof(ZSTD_compressedBlockState_t)));
  const size_t matchStateSize = ZSTD_sizeof_matchState(cParams, useRowMatchFinder, 0, 1);
  const size_t ldmSpace = ZSTD_ldm_getTableSize(*ldmParams);
  const size_t maxNbLdmSeq = ZSTD_ldm_getMaxNbSeq(*ldmParams, blockSize);
  const size_t ldmSeqSpace = ldmParams->enableLdm == ZSTD_ps_enable ? ZSTD_cwksp_aligned64_alloc_size(maxNbLdmSeq * (sizeof(rawSeq))) : 0;
  const size_t bufferSpace = ZSTD_cwksp_alloc_size(buffInSize) + ZSTD_cwksp_alloc_size(buffOutSize);
  const size_t cctxSpace = isStatic ? ZSTD_cwksp_alloc_size((sizeof(ZSTD_CCtx))) : 0;
  const size_t maxNbExternalSeq = ZSTD_sequenceBound(blockSize);
  const size_t externalSeqSpace = useSequenceProducer ? ZSTD_cwksp_aligned64_alloc_size(maxNbExternalSeq * (sizeof(ZSTD_Sequence))) : 0;
  const size_t neededSpace = cctxSpace + tmpWorkSpace + blockStateSpace + ldmSpace + ldmSeqSpace + matchStateSize + tokenSpace + bufferSpace + externalSeqSpace;
  do {
  } while (0);
  return neededSpace;
}

c_fn size_t ZSTD_estimateCCtxSize_usingCCtxParams(const ZSTD_CCtx_params * params) {
  const ZSTD_compressionParameters cParams = ZSTD_getCParamsFromCCtxParams(params, (0ULL - 1), 0, ZSTD_cpm_noAttachDict);
  ldmParams_t ldmParams = params->ldmParams;
  const ZSTD_ParamSwitch_e useRowMatchFinder = ZSTD_resolveRowMatchFinderMode(params->useRowMatchFinder, &cParams);
  do {
    if (params->nbWorkers > 0) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Estimate CCtx size is supported for single-threaded compression only.");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_GENERIC);
    }
  } while (0);
  if (ldmParams.enableLdm == ZSTD_ps_enable) {
    ZSTD_ldm_adjustParameters(&ldmParams, &cParams);
  }
  return ZSTD_estimateCCtxSize_usingCCtxParams_internal(&cParams, &ldmParams, 1, useRowMatchFinder, 0, 0, (0ULL - 1), ZSTD_hasExtSeqProd(params), params->maxBlockSize);
}

c_fn size_t ZSTD_estimateCCtxSize_usingCParams(ZSTD_compressionParameters cParams) {
  ZSTD_CCtx_params initialParams = ZSTD_makeCCtxParamsFromCParams(cParams);
  if (ZSTD_rowMatchFinderSupported(cParams.strategy)) {
    size_t noRowCCtxSize;
    size_t rowCCtxSize;
    initialParams.useRowMatchFinder = ZSTD_ps_disable;
    noRowCCtxSize = ZSTD_estimateCCtxSize_usingCCtxParams(&initialParams);
    initialParams.useRowMatchFinder = ZSTD_ps_enable;
    rowCCtxSize = ZSTD_estimateCCtxSize_usingCCtxParams(&initialParams);
    return ((noRowCCtxSize) > (rowCCtxSize) ? (noRowCCtxSize) : (rowCCtxSize));
  } else {
    return ZSTD_estimateCCtxSize_usingCCtxParams(&initialParams);
  }
}

c_fn static size_t ZSTD_estimateCCtxSize_internal(int compressionLevel) {
  int tier = 0;
  size_t largestSize = 0;
  static const unsigned long long srcSizeTiers[4] = { 16 * (1 << 10), 128 * (1 << 10), 256 * (1 << 10), (0ULL - 1) };
  for (; tier < 4; ++tier) {
    const ZSTD_compressionParameters cParams = ZSTD_getCParams_internal(compressionLevel, srcSizeTiers[tier], 0, ZSTD_cpm_noAttachDict);
    largestSize = ((ZSTD_estimateCCtxSize_usingCParams(cParams)) > (largestSize) ? (ZSTD_estimateCCtxSize_usingCParams(cParams)) : (largestSize));
  }
  return largestSize;
}

c_fn size_t ZSTD_estimateCCtxSize(int compressionLevel) {
  int level;
  size_t memBudget = 0;
  for (level = ((compressionLevel) < (1) ? (compressionLevel) : (1)); level <= compressionLevel; level++) {
    const size_t newMB = ZSTD_estimateCCtxSize_internal(level);
    if (newMB > memBudget)
      memBudget = newMB;
  }
  return memBudget;
}

c_fn size_t ZSTD_estimateCStreamSize_usingCCtxParams(const ZSTD_CCtx_params * params) {
  do {
    if (params->nbWorkers > 0) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Estimate CCtx size is supported for single-threaded compression only.");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_GENERIC);
    }
  } while (0);
  {
    const ZSTD_compressionParameters cParams = ZSTD_getCParamsFromCCtxParams(params, (0ULL - 1), 0, ZSTD_cpm_noAttachDict);
    ldmParams_t ldmParams = params->ldmParams;
    const size_t blockSize = ((ZSTD_resolveMaxBlockSize(params->maxBlockSize)) < ((size_t)1 << cParams.windowLog) ? (ZSTD_resolveMaxBlockSize(params->maxBlockSize)) : ((size_t)1 << cParams.windowLog));
    const size_t inBuffSize = (params->inBufferMode == ZSTD_bm_buffered) ? ((size_t)1 << cParams.windowLog) + blockSize : 0;
    const size_t outBuffSize = (params->outBufferMode == ZSTD_bm_buffered) ? ZSTD_compressBound(blockSize) + 1 : 0;
    const ZSTD_ParamSwitch_e useRowMatchFinder = ZSTD_resolveRowMatchFinderMode(params->useRowMatchFinder, &params->cParams);
    if (ldmParams.enableLdm == ZSTD_ps_enable) {
      ZSTD_ldm_adjustParameters(&ldmParams, &cParams);
    }
    return ZSTD_estimateCCtxSize_usingCCtxParams_internal(&cParams, &ldmParams, 1, useRowMatchFinder, inBuffSize, outBuffSize, (0ULL - 1), ZSTD_hasExtSeqProd(params), params->maxBlockSize);
  }
}

c_fn size_t ZSTD_estimateCStreamSize_usingCParams(ZSTD_compressionParameters cParams) {
  ZSTD_CCtx_params initialParams = ZSTD_makeCCtxParamsFromCParams(cParams);
  if (ZSTD_rowMatchFinderSupported(cParams.strategy)) {
    size_t noRowCCtxSize;
    size_t rowCCtxSize;
    initialParams.useRowMatchFinder = ZSTD_ps_disable;
    noRowCCtxSize = ZSTD_estimateCStreamSize_usingCCtxParams(&initialParams);
    initialParams.useRowMatchFinder = ZSTD_ps_enable;
    rowCCtxSize = ZSTD_estimateCStreamSize_usingCCtxParams(&initialParams);
    return ((noRowCCtxSize) > (rowCCtxSize) ? (noRowCCtxSize) : (rowCCtxSize));
  } else {
    return ZSTD_estimateCStreamSize_usingCCtxParams(&initialParams);
  }
}

c_fn static size_t ZSTD_estimateCStreamSize_internal(int compressionLevel) {
  const ZSTD_compressionParameters cParams = ZSTD_getCParams_internal(compressionLevel, (0ULL - 1), 0, ZSTD_cpm_noAttachDict);
  return ZSTD_estimateCStreamSize_usingCParams(cParams);
}

c_fn size_t ZSTD_estimateCStreamSize(int compressionLevel) {
  int level;
  size_t memBudget = 0;
  for (level = ((compressionLevel) < (1) ? (compressionLevel) : (1)); level <= compressionLevel; level++) {
    const size_t newMB = ZSTD_estimateCStreamSize_internal(level);
    if (newMB > memBudget)
      memBudget = newMB;
  }
  return memBudget;
}

c_fn ZSTD_frameProgression ZSTD_getFrameProgression(const ZSTD_CCtx * cctx) {
  {
    ZSTD_frameProgression fp;
    const size_t buffered = (cctx->inBuff == 0) ? 0 : cctx->inBuffPos - cctx->inToCompress;
    if (buffered)
      ((void)0);
    ((void)0);
    fp.ingested = cctx->consumedSrcSize + buffered;
    fp.consumed = cctx->consumedSrcSize;
    fp.produced = cctx->producedCSize;
    fp.flushed = cctx->producedCSize;
    fp.currentJobID = 0;
    fp.nbActiveWorkers = 0;
    return fp;
  }
}

c_fn size_t ZSTD_toFlushNow(ZSTD_CCtx * cctx) {
  (void)cctx;
  return 0;
}

c_fn static void ZSTD_assertEqualCParams(ZSTD_compressionParameters cParams1, ZSTD_compressionParameters cParams2) {
  (void)cParams1;
  (void)cParams2;
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
}

c_fn void ZSTD_reset_compressedBlockState(ZSTD_compressedBlockState_t * bs) {
  int i;
  for (i = 0; i < 3; ++i)
    bs->rep[i] = repStartValue[i];
  bs->entropy.huf.repeatMode = HUF_repeat_none;
  bs->entropy.fse.offcode_repeatMode = FSE_repeat_none;
  bs->entropy.fse.matchlength_repeatMode = FSE_repeat_none;
  bs->entropy.fse.litlength_repeatMode = FSE_repeat_none;
}

c_fn static void ZSTD_invalidateMatchState(ZSTD_MatchState_t * ms) {
  ZSTD_window_clear(&ms->window);
  ms->nextToUpdate = ms->window.dictLimit;
  ms->loadedDictEnd = 0;
  ms->opt.litLengthSum = 0;
  ms->dictMatchState = 0;
}

c_typedef enum { ZSTDcrp_makeClean, ZSTDcrp_leaveDirty } ZSTD_compResetPolicy_e;

c_typedef enum { ZSTDirp_continue, ZSTDirp_reset } ZSTD_indexResetPolicy_e;

c_typedef enum { ZSTD_resetTarget_CDict, ZSTD_resetTarget_CCtx } ZSTD_resetTarget_e;

c_fn static U64 ZSTD_bitmix(U64 val, U64 len) {
  val ^= ZSTD_rotateRight_U64(val, 49) ^ ZSTD_rotateRight_U64(val, 24);
  val *= 11507291218515648293ULL;
  val ^= (val >> 35) + len;
  val *= 11507291218515648293ULL;
  return val ^ (val >> 28);
}

c_fn static void ZSTD_advanceHashSalt(ZSTD_MatchState_t * ms) {
  ms->hashSalt = ZSTD_bitmix(ms->hashSalt, 8) ^ ZSTD_bitmix((U64)ms->hashSaltEntropy, 4);
}

c_fn static size_t ZSTD_reset_matchState(ZSTD_MatchState_t * ms, ZSTD_cwksp * ws, const ZSTD_compressionParameters * cParams, const ZSTD_ParamSwitch_e useRowMatchFinder, const ZSTD_compResetPolicy_e crp, const ZSTD_indexResetPolicy_e forceResetIndex, const ZSTD_resetTarget_e forWho) {
  const size_t chainSize = ZSTD_allocateChainTable(cParams->strategy, useRowMatchFinder, ms->dedicatedDictSearch && (forWho == ZSTD_resetTarget_CDict)) ? ((size_t)1 << cParams->chainLog) : 0;
  const size_t hSize = ((size_t)1) << cParams->hashLog;
  const U32 hashLog3 = ((forWho == ZSTD_resetTarget_CCtx) && cParams->minMatch == 3) ? ((17) < (cParams->windowLog) ? (17) : (cParams->windowLog)) : 0;
  const size_t h3Size = hashLog3 ? ((size_t)1) << hashLog3 : 0;
  do {
  } while (0);
  ((void)0);
  if (forceResetIndex == ZSTDirp_reset) {
    ZSTD_window_init(&ms->window);
    ZSTD_cwksp_mark_tables_dirty(ws);
  }
  ms->hashLog3 = hashLog3;
  ms->lazySkipping = 0;
  ZSTD_invalidateMatchState(ms);
  ((void)0);
  ZSTD_cwksp_clear_tables(ws);
  do {
  } while (0);
  ms->hashTable = (U32 *)ZSTD_cwksp_reserve_table(ws, hSize * (sizeof(U32)));
  ms->chainTable = (U32 *)ZSTD_cwksp_reserve_table(ws, chainSize * (sizeof(U32)));
  ms->hashTable3 = (U32 *)ZSTD_cwksp_reserve_table(ws, h3Size * (sizeof(U32)));
  do {
    if (ZSTD_cwksp_reserve_failed(ws)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("failed a workspace allocation in ZSTD_reset_matchState");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_memory_allocation);
    }
  } while (0);
  do {
  } while (0);
  if (crp != ZSTDcrp_leaveDirty) {
    ZSTD_cwksp_clean_tables(ws);
  }
  if (ZSTD_rowMatchFinderUsed(cParams->strategy, useRowMatchFinder)) {
    const size_t tagTableSize = hSize;
    if (forWho == ZSTD_resetTarget_CCtx) {
      ms->tagTable = (BYTE *)ZSTD_cwksp_reserve_aligned_init_once(ws, tagTableSize);
      ZSTD_advanceHashSalt(ms);
    } else {
      ms->tagTable = (BYTE *)ZSTD_cwksp_reserve_aligned64(ws, tagTableSize);
      __builtin_memset((ms->tagTable), (0), (tagTableSize));
      ms->hashSalt = 0;
    }
    {
      const U32 rowLog = (((4) > (((cParams->searchLog) < (6) ? (cParams->searchLog) : (6))) ? (4) : (((cParams->searchLog) < (6) ? (cParams->searchLog) : (6)))));
      ((void)0);
      ms->rowHashLog = cParams->hashLog - rowLog;
    }
  }
  if ((forWho == ZSTD_resetTarget_CCtx) && (cParams->strategy >= ZSTD_btopt)) {
    do {
    } while (0);
    ms->opt.litFreq = (unsigned int *)ZSTD_cwksp_reserve_aligned64(ws, (1 << 8) * (sizeof(unsigned int)));
    ms->opt.litLengthFreq = (unsigned int *)ZSTD_cwksp_reserve_aligned64(ws, (35 + 1) * (sizeof(unsigned int)));
    ms->opt.matchLengthFreq = (unsigned int *)ZSTD_cwksp_reserve_aligned64(ws, (52 + 1) * (sizeof(unsigned int)));
    ms->opt.offCodeFreq = (unsigned int *)ZSTD_cwksp_reserve_aligned64(ws, (31 + 1) * (sizeof(unsigned int)));
    ms->opt.matchTable = (ZSTD_match_t *)ZSTD_cwksp_reserve_aligned64(ws, ((1 << 12) + 3) * (sizeof(ZSTD_match_t)));
    ms->opt.priceTable = (ZSTD_optimal_t *)ZSTD_cwksp_reserve_aligned64(ws, ((1 << 12) + 3) * (sizeof(ZSTD_optimal_t)));
  }
  ms->cParams = *cParams;
  do {
    if (ZSTD_cwksp_reserve_failed(ws)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("failed a workspace allocation in ZSTD_reset_matchState");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_memory_allocation);
    }
  } while (0);
  return 0;
}

c_fn static int ZSTD_indexTooCloseToMax(ZSTD_window_t w) {
  return (size_t)(w.nextSrc - w.base) > ((MEM_64bits() ? 3500U * (1 << 20) : 2000U * (1 << 20)) - (16 * (1 << 20)));
}

c_fn static int ZSTD_dictTooBig(const size_t loadedDictSize) {
  return loadedDictSize > (((U32)-1) - (MEM_64bits() ? 3500U * (1 << 20) : 2000U * (1 << 20)));
}

c_fn static size_t ZSTD_resetCCtx_internal(ZSTD_CCtx * zc, const ZSTD_CCtx_params * params, const U64 pledgedSrcSize, const size_t loadedDictSize, const ZSTD_compResetPolicy_e crp, const ZSTD_buffered_policy_e zbuff) {
  ZSTD_cwksp *const ws = &zc->workspace;
  do {
  } while (0);
  ((void)0);
  zc->isFirstBlock = 1;
  zc->appliedParams = *params;
  params = &zc->appliedParams;
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  if (params->ldmParams.enableLdm == ZSTD_ps_enable) {
    ZSTD_ldm_adjustParameters(&zc->appliedParams.ldmParams, &params->cParams);
    ((void)0);
    ((void)0);
  }
  {
    const size_t windowSize = ((1) > ((size_t)((((U64)1 << params->cParams.windowLog)) < (pledgedSrcSize) ? (((U64)1 << params->cParams.windowLog)) : (pledgedSrcSize))) ? (1) : ((size_t)((((U64)1 << params->cParams.windowLog)) < (pledgedSrcSize) ? (((U64)1 << params->cParams.windowLog)) : (pledgedSrcSize))));
    const size_t blockSize = ((params->maxBlockSize) < (windowSize) ? (params->maxBlockSize) : (windowSize));
    const size_t maxNbSeq = ZSTD_maxNbSeq(blockSize, params->cParams.minMatch, ZSTD_hasExtSeqProd(params));
    const size_t buffOutSize = (zbuff == ZSTDb_buffered && params->outBufferMode == ZSTD_bm_buffered) ? ZSTD_compressBound(blockSize) + 1 : 0;
    const size_t buffInSize = (zbuff == ZSTDb_buffered && params->inBufferMode == ZSTD_bm_buffered) ? windowSize + blockSize : 0;
    const size_t maxNbLdmSeq = ZSTD_ldm_getMaxNbSeq(params->ldmParams, blockSize);
    const int indexTooClose = ZSTD_indexTooCloseToMax(zc->blockState.matchState.window);
    const int dictTooBig = ZSTD_dictTooBig(loadedDictSize);
    ZSTD_indexResetPolicy_e needsIndexReset = (indexTooClose || dictTooBig || !zc->initialized) ? ZSTDirp_reset : ZSTDirp_continue;
    const size_t neededSpace = ZSTD_estimateCCtxSize_usingCCtxParams_internal(&params->cParams, &params->ldmParams, zc->staticSize != 0, params->useRowMatchFinder, buffInSize, buffOutSize, pledgedSrcSize, ZSTD_hasExtSeqProd(params), params->maxBlockSize);
    do {
      const size_t err_code = (neededSpace);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("cctx size estimate failed!");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    if (!zc->staticSize)
      ZSTD_cwksp_bump_oversized_duration(ws, 0);
    {
      const int workspaceTooSmall = ZSTD_cwksp_sizeof(ws) < neededSpace;
      const int workspaceWasteful = ZSTD_cwksp_check_wasteful(ws, neededSpace);
      int resizeWorkspace = workspaceTooSmall || workspaceWasteful;
      do {
      } while (0);
      do {
      } while (0);
      if (resizeWorkspace) {
        do {
        } while (0);
        do {
          if (zc->staticSize) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("static cctx : no resize");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_memory_allocation);
          }
        } while (0);
        needsIndexReset = ZSTDirp_reset;
        ZSTD_cwksp_free(ws, zc->customMem);
        do {
          const size_t err_code = (ZSTD_cwksp_create(ws, neededSpace, zc->customMem));
          if (ERR_isError(err_code)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return err_code;
          }
        } while (0);
        do {
        } while (0);
        ((void)0);
        zc->blockState.prevCBlock = (ZSTD_compressedBlockState_t *)ZSTD_cwksp_reserve_object(ws, (sizeof(ZSTD_compressedBlockState_t)));
        do {
          if (zc->blockState.prevCBlock == 0) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("couldn't allocate prevCBlock");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_memory_allocation);
          }
        } while (0);
        zc->blockState.nextCBlock = (ZSTD_compressedBlockState_t *)ZSTD_cwksp_reserve_object(ws, (sizeof(ZSTD_compressedBlockState_t)));
        do {
          if (zc->blockState.nextCBlock == 0) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("couldn't allocate nextCBlock");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_memory_allocation);
          }
        } while (0);
        zc->tmpWorkspace = ZSTD_cwksp_reserve_object(ws, ((((((8 << 10) + 512) + ((sizeof(unsigned int)) * (((35) > (52) ? (35) : (52)) + 2)))) > (8208) ? ((((8 << 10) + 512) + ((sizeof(unsigned int)) * (((35) > (52) ? (35) : (52)) + 2)))) : (8208))));
        do {
          if (zc->tmpWorkspace == 0) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("couldn't allocate tmpWorkspace");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_memory_allocation);
          }
        } while (0);
        zc->tmpWkspSize = ((((((8 << 10) + 512) + ((sizeof(unsigned int)) * (((35) > (52) ? (35) : (52)) + 2)))) > (8208) ? ((((8 << 10) + 512) + ((sizeof(unsigned int)) * (((35) > (52) ? (35) : (52)) + 2)))) : (8208)));
      }
    }
    ZSTD_cwksp_clear(ws);
    zc->blockState.matchState.cParams = params->cParams;
    zc->blockState.matchState.prefetchCDictTables = params->prefetchCDictTables == ZSTD_ps_enable;
    zc->pledgedSrcSizePlusOne = pledgedSrcSize + 1;
    zc->consumedSrcSize = 0;
    zc->producedCSize = 0;
    if (pledgedSrcSize == (0ULL - 1))
      zc->appliedParams.fParams.contentSizeFlag = 0;
    do {
    } while (0);
    zc->blockSizeMax = blockSize;
    ZSTD_XXH64_reset(&zc->xxhState, 0);
    zc->stage = ZSTDcs_init;
    zc->dictID = 0;
    zc->dictContentSize = 0;
    ZSTD_reset_compressedBlockState(zc->blockState.prevCBlock);
    do {
      const size_t err_code = (ZSTD_reset_matchState(&zc->blockState.matchState, ws, &params->cParams, params->useRowMatchFinder, crp, needsIndexReset, ZSTD_resetTarget_CCtx));
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    zc->seqStore.sequencesStart = (SeqDef *)ZSTD_cwksp_reserve_aligned64(ws, maxNbSeq * (sizeof(SeqDef)));
    if (params->ldmParams.enableLdm == ZSTD_ps_enable) {
      const size_t ldmHSize = ((size_t)1) << params->ldmParams.hashLog;
      zc->ldmState.hashTable = (ldmEntry_t *)ZSTD_cwksp_reserve_aligned64(ws, ldmHSize * (sizeof(ldmEntry_t)));
      __builtin_memset((zc->ldmState.hashTable), (0), (ldmHSize * (sizeof(ldmEntry_t))));
      zc->ldmSequences = (rawSeq *)ZSTD_cwksp_reserve_aligned64(ws, maxNbLdmSeq * (sizeof(rawSeq)));
      zc->maxNbLdmSequences = maxNbLdmSeq;
      ZSTD_window_init(&zc->ldmState.window);
      zc->ldmState.loadedDictEnd = 0;
    }
    if (ZSTD_hasExtSeqProd(params)) {
      const size_t maxNbExternalSeq = ZSTD_sequenceBound(blockSize);
      zc->extSeqBufCapacity = maxNbExternalSeq;
      zc->extSeqBuf = (ZSTD_Sequence *)ZSTD_cwksp_reserve_aligned64(ws, maxNbExternalSeq * (sizeof(ZSTD_Sequence)));
    }
    zc->seqStore.litStart = ZSTD_cwksp_reserve_buffer(ws, blockSize + 32);
    zc->seqStore.maxNbLit = blockSize;
    zc->bufferedPolicy = zbuff;
    zc->inBuffSize = buffInSize;
    zc->inBuff = (char *)ZSTD_cwksp_reserve_buffer(ws, buffInSize);
    zc->outBuffSize = buffOutSize;
    zc->outBuff = (char *)ZSTD_cwksp_reserve_buffer(ws, buffOutSize);
    if (params->ldmParams.enableLdm == ZSTD_ps_enable) {
      const size_t numBuckets = ((size_t)1) << (params->ldmParams.hashLog - params->ldmParams.bucketSizeLog);
      zc->ldmState.bucketOffsets = ZSTD_cwksp_reserve_buffer(ws, numBuckets);
      __builtin_memset((zc->ldmState.bucketOffsets), (0), (numBuckets));
    }
    ZSTD_referenceExternalSequences(zc, 0, 0);
    zc->seqStore.maxNbSeq = maxNbSeq;
    zc->seqStore.llCode = ZSTD_cwksp_reserve_buffer(ws, maxNbSeq * (sizeof(BYTE)));
    zc->seqStore.mlCode = ZSTD_cwksp_reserve_buffer(ws, maxNbSeq * (sizeof(BYTE)));
    zc->seqStore.ofCode = ZSTD_cwksp_reserve_buffer(ws, maxNbSeq * (sizeof(BYTE)));
    do {
    } while (0);
    ((void)0);
    zc->initialized = 1;
    return 0;
  }
}

c_fn void ZSTD_invalidateRepCodes(ZSTD_CCtx * cctx) {
  int i;
  for (i = 0; i < 3; i++)
    cctx->blockState.prevCBlock->rep[i] = 0;
  ((void)0);
}

c_global static const size_t attachDictSizeCutoffs[10] = {
  8 * (1 << 10), 8 * (1 << 10), 16 * (1 << 10), 32 * (1 << 10), 32 * (1 << 10), 32 * (1 << 10), 32 * (1 << 10), 32 * (1 << 10),
  8 * (1 << 10), 8 * (1 << 10)
};

c_fn static int ZSTD_shouldAttachDict(const ZSTD_CDict * cdict, const ZSTD_CCtx_params * params, U64 pledgedSrcSize) {
  size_t cutoff = attachDictSizeCutoffs[cdict->matchState.cParams.strategy];
  const int dedicatedDictSearch = cdict->matchState.dedicatedDictSearch;
  return dedicatedDictSearch || ((pledgedSrcSize <= cutoff || pledgedSrcSize == (0ULL - 1) || params->attachDictPref == ZSTD_dictForceAttach) && params->attachDictPref != ZSTD_dictForceCopy && !params->forceWindow);
}

c_fn static size_t ZSTD_checkDictionaryRepCodes(const U32 * rep, size_t dictContentSize) {
  U32 u;
  for (u = 0; u < 3; ++u) {
    do {
      if (rep[u] == 0 || rep[u] > dictContentSize) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("repcode %u exceeds dictionary content (%zu bytes)", rep[u], dictContentSize);
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dictionary_corrupted);
      }
    } while (0);
  }
  return 0;
}

c_fn static size_t ZSTD_resetCCtx_byAttachingCDict(ZSTD_CCtx * cctx, const ZSTD_CDict * cdict, ZSTD_CCtx_params params, U64 pledgedSrcSize, ZSTD_buffered_policy_e zbuff) {
  do {
  } while (0);
  {
    ZSTD_compressionParameters adjusted_cdict_cParams = cdict->matchState.cParams;
    const unsigned int windowLog = params.cParams.windowLog;
    ((void)0);
    if (cdict->matchState.dedicatedDictSearch) {
      ZSTD_dedicatedDictSearch_revertCParams(&adjusted_cdict_cParams);
    }
    params.cParams = ZSTD_adjustCParams_internal(adjusted_cdict_cParams, pledgedSrcSize, cdict->dictContentSize, ZSTD_cpm_attachDict, params.useRowMatchFinder);
    params.cParams.windowLog = windowLog;
    params.useRowMatchFinder = cdict->useRowMatchFinder;
    do {
      const size_t err_code = (ZSTD_resetCCtx_internal(cctx, &params, pledgedSrcSize, 0, ZSTDcrp_makeClean, zbuff));
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    ((void)0);
  }
  {
    const U32 cdictEnd = (U32)(cdict->matchState.window.nextSrc - cdict->matchState.window.base);
    const U32 cdictLen = cdictEnd - cdict->matchState.window.dictLimit;
    if (cdictLen == 0) {
      do {
      } while (0);
    } else {
      do {
        const size_t err_code = (ZSTD_checkDictionaryRepCodes(cdict->cBlockState.rep, cdictLen));
        if (ERR_isError(err_code)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return err_code;
        }
      } while (0);
      do {
      } while (0);
      cctx->blockState.matchState.dictMatchState = &cdict->matchState;
      if (cctx->blockState.matchState.window.dictLimit < cdictEnd) {
        cctx->blockState.matchState.window.nextSrc = cctx->blockState.matchState.window.base + cdictEnd;
        ZSTD_window_clear(&cctx->blockState.matchState.window);
      }
      cctx->blockState.matchState.loadedDictEnd = cctx->blockState.matchState.window.dictLimit;
    }
  }
  cctx->dictID = cdict->dictID;
  cctx->dictContentSize = cdict->dictContentSize;
  __builtin_memcpy((cctx->blockState.prevCBlock), (&cdict->cBlockState), ((sizeof((cdict->cBlockState)))));
  return 0;
}

c_fn static void ZSTD_copyCDictTableIntoCCtx(U32 * dst, const U32 * src, size_t tableSize, const ZSTD_compressionParameters * cParams) {
  if (ZSTD_CDictIndicesAreTagged(cParams)) {
    size_t i;
    for (i = 0; i < tableSize; i++) {
      const U32 taggedIndex = src[i];
      const U32 index = taggedIndex >> 8;
      dst[i] = index;
    }
  } else {
    __builtin_memcpy((dst), (src), (tableSize * (sizeof(U32))));
  }
}

c_fn static size_t ZSTD_resetCCtx_byCopyingCDict(ZSTD_CCtx * cctx, const ZSTD_CDict * cdict, ZSTD_CCtx_params params, U64 pledgedSrcSize, ZSTD_buffered_policy_e zbuff) {
  const ZSTD_compressionParameters * cdict_cParams = &cdict->matchState.cParams;
  ((void)0);
  do {
  } while (0);
  {
    const unsigned int windowLog = params.cParams.windowLog;
    ((void)0);
    params.cParams = *cdict_cParams;
    params.cParams.windowLog = windowLog;
    params.useRowMatchFinder = cdict->useRowMatchFinder;
    do {
      const size_t err_code = (ZSTD_resetCCtx_internal(cctx, &params, pledgedSrcSize, 0, ZSTDcrp_leaveDirty, zbuff));
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    ((void)0);
    ((void)0);
    ((void)0);
  }
  ZSTD_cwksp_mark_tables_dirty(&cctx->workspace);
  ((void)0);
  {
    const size_t chainSize = ZSTD_allocateChainTable(cdict_cParams->strategy, cdict->useRowMatchFinder, 0) ? ((size_t)1 << cdict_cParams->chainLog) : 0;
    const size_t hSize = (size_t)1 << cdict_cParams->hashLog;
    ZSTD_copyCDictTableIntoCCtx(cctx->blockState.matchState.hashTable, cdict->matchState.hashTable, hSize, cdict_cParams);
    if (ZSTD_allocateChainTable(cctx->appliedParams.cParams.strategy, cctx->appliedParams.useRowMatchFinder, 0)) {
      ZSTD_copyCDictTableIntoCCtx(cctx->blockState.matchState.chainTable, cdict->matchState.chainTable, chainSize, cdict_cParams);
    }
    if (ZSTD_rowMatchFinderUsed(cdict_cParams->strategy, cdict->useRowMatchFinder)) {
      const size_t tagTableSize = hSize;
      __builtin_memcpy((cctx->blockState.matchState.tagTable), (cdict->matchState.tagTable), (tagTableSize));
      cctx->blockState.matchState.hashSalt = cdict->matchState.hashSalt;
    }
  }
  ((void)0);
  {
    const U32 h3log = cctx->blockState.matchState.hashLog3;
    const size_t h3Size = h3log ? ((size_t)1 << h3log) : 0;
    ((void)0);
    __builtin_memset((cctx->blockState.matchState.hashTable3), (0), (h3Size * (sizeof(U32))));
  }
  ZSTD_cwksp_mark_tables_clean(&cctx->workspace);
  {
    const ZSTD_MatchState_t * srcMatchState = &cdict->matchState;
    ZSTD_MatchState_t * dstMatchState = &cctx->blockState.matchState;
    dstMatchState->window = srcMatchState->window;
    dstMatchState->nextToUpdate = srcMatchState->nextToUpdate;
    dstMatchState->loadedDictEnd = srcMatchState->loadedDictEnd;
  }
  cctx->dictID = cdict->dictID;
  cctx->dictContentSize = cdict->dictContentSize;
  __builtin_memcpy((cctx->blockState.prevCBlock), (&cdict->cBlockState), ((sizeof((cdict->cBlockState)))));
  return 0;
}

c_fn static size_t ZSTD_resetCCtx_usingCDict(ZSTD_CCtx * cctx, const ZSTD_CDict * cdict, const ZSTD_CCtx_params * params, U64 pledgedSrcSize, ZSTD_buffered_policy_e zbuff) {
  do {
  } while (0);
  if (ZSTD_shouldAttachDict(cdict, params, pledgedSrcSize)) {
    do {
      const size_t err_code = (ZSTD_resetCCtx_byAttachingCDict(cctx, cdict, *params, pledgedSrcSize, zbuff));
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
  } else {
    do {
      const size_t err_code = (ZSTD_resetCCtx_byCopyingCDict(cctx, cdict, *params, pledgedSrcSize, zbuff));
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
  }
  cctx->blockState.matchState.forceNonContiguous = params->deterministicRefPrefix;
  return 0;
}

c_pp "static inline void ZSTD_reduceTable_internal(U32 *const, const U32, const U32, const int) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_reduceTable_internal(U32 *const table, const U32 size, const U32 reducerValue, const int preserveMark) {
  const int nbRows = (int)size / 16;
  int cellNb = 0;
  int rowNb;
  const U32 reducerThreshold = reducerValue + 2;
  ((void)0);
  ((void)0);
  for (rowNb = 0; rowNb < nbRows; rowNb++) {
    int column;
    for (column = 0; column < 16; column++) {
      U32 newVal;
      if (preserveMark && table[cellNb] == 1) {
        newVal = 1;
      } else
        if (table[cellNb] < reducerThreshold) {
          newVal = 0;
        } else {
          newVal = table[cellNb] - reducerValue;
        }
      table[cellNb] = newVal;
      cellNb++;
    }
  }
}

c_fn static void ZSTD_reduceTable(U32 *const table, const U32 size, const U32 reducerValue) {
  ZSTD_reduceTable_internal(table, size, reducerValue, 0);
}

c_fn static void ZSTD_reduceTable_btlazy2(U32 *const table, const U32 size, const U32 reducerValue) {
  ZSTD_reduceTable_internal(table, size, reducerValue, 1);
}

c_fn static void ZSTD_reduceIndex(ZSTD_MatchState_t * ms, const ZSTD_CCtx_params * params, const U32 reducerValue) {
  {
    const U32 hSize = (U32)1 << params->cParams.hashLog;
    ZSTD_reduceTable(ms->hashTable, hSize, reducerValue);
  }
  if (ZSTD_allocateChainTable(params->cParams.strategy, params->useRowMatchFinder, (U32)ms->dedicatedDictSearch)) {
    const U32 chainSize = (U32)1 << params->cParams.chainLog;
    if (params->cParams.strategy == ZSTD_btlazy2)
      ZSTD_reduceTable_btlazy2(ms->chainTable, chainSize, reducerValue);
    else
      ZSTD_reduceTable(ms->chainTable, chainSize, reducerValue);
  }
  if (ms->hashLog3) {
    const U32 h3Size = (U32)1 << ms->hashLog3;
    ZSTD_reduceTable(ms->hashTable3, h3Size, reducerValue);
  }
}

c_fn int ZSTD_seqToCodes(const SeqStore_t * seqStorePtr) {
  const SeqDef *const sequences = seqStorePtr->sequencesStart;
  BYTE *const llCodeTable = seqStorePtr->llCode;
  BYTE *const ofCodeTable = seqStorePtr->ofCode;
  BYTE *const mlCodeTable = seqStorePtr->mlCode;
  const U32 nbSeq = (U32)(seqStorePtr->sequences - seqStorePtr->sequencesStart);
  U32 u;
  int longOffsets = 0;
  ((void)0);
  for (u = 0; u < nbSeq; u++) {
    const U32 llv = sequences[u].litLength;
    const U32 ofCode = ZSTD_highbit32(sequences[u].offBase);
    const U32 mlv = sequences[u].mlBase;
    llCodeTable[u] = (BYTE)ZSTD_LLcode(llv);
    ofCodeTable[u] = (BYTE)ofCode;
    mlCodeTable[u] = (BYTE)ZSTD_MLcode(mlv);
    ((void)0);
    if (MEM_32bits() && ofCode >= ((U32)(MEM_32bits() ? 25 : 57)))
      longOffsets = 1;
  }
  if (seqStorePtr->longLengthType == ZSTD_llt_literalLength)
    llCodeTable[seqStorePtr->longLengthPos] = 35;
  if (seqStorePtr->longLengthType == ZSTD_llt_matchLength)
    mlCodeTable[seqStorePtr->longLengthPos] = 52;
  return longOffsets;
}

c_fn static int ZSTD_useTargetCBlockSize(const ZSTD_CCtx_params * cctxParams) {
  do {
  } while (0);
  return (cctxParams->targetCBlockSize != 0);
}

c_fn static int ZSTD_blockSplitterEnabled(ZSTD_CCtx_params * cctxParams) {
  do {
  } while (0);
  ((void)0);
  return (cctxParams->postBlockSplitter == ZSTD_ps_enable);
}

c_typedef struct {
  U32 LLtype;
  U32 Offtype;
  U32 MLtype;
  size_t size;
  size_t lastCountSize;
  int longOffsets;
} ZSTD_symbolEncodingTypeStats_t;

c_fn static ZSTD_symbolEncodingTypeStats_t ZSTD_buildSequencesStatistics(const SeqStore_t * seqStorePtr, size_t nbSeq, const ZSTD_fseCTables_t * prevEntropy, ZSTD_fseCTables_t * nextEntropy, BYTE * dst, const BYTE *const dstEnd, ZSTD_strategy strategy, unsigned int * countWorkspace, void * entropyWorkspace, size_t entropyWkspSize) {
  BYTE *const ostart = dst;
  const BYTE *const oend = dstEnd;
  BYTE * op = ostart;
  FSE_CTable * CTable_LitLength = nextEntropy->litlengthCTable;
  FSE_CTable * CTable_OffsetBits = nextEntropy->offcodeCTable;
  FSE_CTable * CTable_MatchLength = nextEntropy->matchlengthCTable;
  const BYTE *const ofCodeTable = seqStorePtr->ofCode;
  const BYTE *const llCodeTable = seqStorePtr->llCode;
  const BYTE *const mlCodeTable = seqStorePtr->mlCode;
  ZSTD_symbolEncodingTypeStats_t stats;
  stats.lastCountSize = 0;
  stats.longOffsets = ZSTD_seqToCodes(seqStorePtr);
  ((void)0);
  ((void)0);
  {
    unsigned int max = 35;
    const size_t mostFrequent = HIST_countFast_wksp(countWorkspace, &max, llCodeTable, nbSeq, entropyWorkspace, entropyWkspSize);
    do {
    } while (0);
    nextEntropy->litlength_repeatMode = prevEntropy->litlength_repeatMode;
    stats.LLtype = ZSTD_selectEncodingType(&nextEntropy->litlength_repeatMode, countWorkspace, max, mostFrequent, nbSeq, 9, prevEntropy->litlengthCTable, LL_defaultNorm, LL_defaultNormLog, ZSTD_defaultAllowed, strategy);
    ((void)0);
    ((void)0);
    {
      const size_t countSize = ZSTD_buildCTable(op, (size_t)(oend - op), CTable_LitLength, 9, (SymbolEncodingType_e)stats.LLtype, countWorkspace, max, llCodeTable, nbSeq, LL_defaultNorm, LL_defaultNormLog, 35, prevEntropy->litlengthCTable, (sizeof((prevEntropy->litlengthCTable))), entropyWorkspace, entropyWkspSize);
      if (ERR_isError(countSize)) {
        do {
        } while (0);
        stats.size = countSize;
        return stats;
      }
      if (stats.LLtype == set_compressed)
        stats.lastCountSize = countSize;
      op += countSize;
      ((void)0);
    }
  }
  {
    unsigned int max = 31;
    const size_t mostFrequent = HIST_countFast_wksp(countWorkspace, &max, ofCodeTable, nbSeq, entropyWorkspace, entropyWkspSize);
    const ZSTD_DefaultPolicy_e defaultPolicy = (max <= 28) ? ZSTD_defaultAllowed : ZSTD_defaultDisallowed;
    do {
    } while (0);
    nextEntropy->offcode_repeatMode = prevEntropy->offcode_repeatMode;
    stats.Offtype = ZSTD_selectEncodingType(&nextEntropy->offcode_repeatMode, countWorkspace, max, mostFrequent, nbSeq, 8, prevEntropy->offcodeCTable, OF_defaultNorm, OF_defaultNormLog, defaultPolicy, strategy);
    ((void)0);
    {
      const size_t countSize = ZSTD_buildCTable(op, (size_t)(oend - op), CTable_OffsetBits, 8, (SymbolEncodingType_e)stats.Offtype, countWorkspace, max, ofCodeTable, nbSeq, OF_defaultNorm, OF_defaultNormLog, 28, prevEntropy->offcodeCTable, (sizeof((prevEntropy->offcodeCTable))), entropyWorkspace, entropyWkspSize);
      if (ERR_isError(countSize)) {
        do {
        } while (0);
        stats.size = countSize;
        return stats;
      }
      if (stats.Offtype == set_compressed)
        stats.lastCountSize = countSize;
      op += countSize;
      ((void)0);
    }
  }
  {
    unsigned int max = 52;
    const size_t mostFrequent = HIST_countFast_wksp(countWorkspace, &max, mlCodeTable, nbSeq, entropyWorkspace, entropyWkspSize);
    do {
    } while (0);
    nextEntropy->matchlength_repeatMode = prevEntropy->matchlength_repeatMode;
    stats.MLtype = ZSTD_selectEncodingType(&nextEntropy->matchlength_repeatMode, countWorkspace, max, mostFrequent, nbSeq, 9, prevEntropy->matchlengthCTable, ML_defaultNorm, ML_defaultNormLog, ZSTD_defaultAllowed, strategy);
    ((void)0);
    {
      const size_t countSize = ZSTD_buildCTable(op, (size_t)(oend - op), CTable_MatchLength, 9, (SymbolEncodingType_e)stats.MLtype, countWorkspace, max, mlCodeTable, nbSeq, ML_defaultNorm, ML_defaultNormLog, 52, prevEntropy->matchlengthCTable, (sizeof((prevEntropy->matchlengthCTable))), entropyWorkspace, entropyWkspSize);
      if (ERR_isError(countSize)) {
        do {
        } while (0);
        stats.size = countSize;
        return stats;
      }
      if (stats.MLtype == set_compressed)
        stats.lastCountSize = countSize;
      op += countSize;
      ((void)0);
    }
  }
  stats.size = (size_t)(op - ostart);
  return stats;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_entropyCompressSeqStore_internal(void * dst, size_t dstCapacity, const void * literals, size_t litSize, const SeqStore_t * seqStorePtr, const ZSTD_entropyCTables_t * prevEntropy, ZSTD_entropyCTables_t * nextEntropy, const ZSTD_CCtx_params * cctxParams, void * entropyWorkspace, size_t entropyWkspSize, const int bmi2) {
  const ZSTD_strategy strategy = cctxParams->cParams.strategy;
  unsigned int * count = (unsigned int *)entropyWorkspace;
  FSE_CTable * CTable_LitLength = nextEntropy->fse.litlengthCTable;
  FSE_CTable * CTable_OffsetBits = nextEntropy->fse.offcodeCTable;
  FSE_CTable * CTable_MatchLength = nextEntropy->fse.matchlengthCTable;
  const SeqDef *const sequences = seqStorePtr->sequencesStart;
  const size_t nbSeq = (size_t)(seqStorePtr->sequences - seqStorePtr->sequencesStart);
  const BYTE *const ofCodeTable = seqStorePtr->ofCode;
  const BYTE *const llCodeTable = seqStorePtr->llCode;
  const BYTE *const mlCodeTable = seqStorePtr->mlCode;
  BYTE *const ostart = (BYTE *)dst;
  BYTE *const oend = ostart + dstCapacity;
  BYTE * op = ostart;
  size_t lastCountSize;
  int longOffsets = 0;
  entropyWorkspace = count + (((35) > (52) ? (35) : (52)) + 1);
  entropyWkspSize -= (((35) > (52) ? (35) : (52)) + 1) * (sizeof((*count)));
  do {
  } while (0);
  (void)(sizeof(char [1]));
  ((void)0);
  {
    const size_t numSequences = (size_t)(seqStorePtr->sequences - seqStorePtr->sequencesStart);
    const int suspectUncompressible = (numSequences == 0) || (litSize / numSequences >= 20);
    const size_t cSize = ZSTD_compressLiterals(op, dstCapacity, literals, litSize, entropyWorkspace, entropyWkspSize, &prevEntropy->huf, &nextEntropy->huf, cctxParams->cParams.strategy, ZSTD_literalsCompressionIsDisabled(cctxParams), suspectUncompressible, bmi2);
    do {
      const size_t err_code = (cSize);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("ZSTD_compressLiterals failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    ((void)0);
    op += cSize;
  }
  do {
    if ((oend - op) < 3 + 1) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Can't fit seq hdr in output buf!");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_dstSize_tooSmall);
    }
  } while (0);
  if (nbSeq < 128) {
    *op++ = (BYTE)nbSeq;
  } else
    if (nbSeq < 32512) {
      op[0] = (BYTE)((nbSeq >> 8) + 128);
      op[1] = (BYTE)nbSeq;
      op += 2;
    } else {
      op[0] = 255;
      MEM_writeLE16(op + 1, (U16)(nbSeq - 32512));
      op += 3;
    }
  ((void)0);
  if (nbSeq == 0) {
    __builtin_memcpy((&nextEntropy->fse), (&prevEntropy->fse), ((sizeof((prevEntropy->fse)))));
    return (size_t)(op - ostart);
  }
  {
    BYTE *const seqHead = op++;
    const ZSTD_symbolEncodingTypeStats_t stats = ZSTD_buildSequencesStatistics(seqStorePtr, nbSeq, &prevEntropy->fse, &nextEntropy->fse, op, oend, strategy, count, entropyWorkspace, entropyWkspSize);
    do {
      const size_t err_code = (stats.size);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("ZSTD_buildSequencesStatistics failed!");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    *seqHead = (BYTE)((stats.LLtype << 6) + (stats.Offtype << 4) + (stats.MLtype << 2));
    lastCountSize = stats.lastCountSize;
    op += stats.size;
    longOffsets = stats.longOffsets;
  }
  {
    const size_t bitstreamSize = ZSTD_encodeSequences(op, (size_t)(oend - op), CTable_MatchLength, mlCodeTable, CTable_OffsetBits, ofCodeTable, CTable_LitLength, llCodeTable, sequences, nbSeq, longOffsets, bmi2);
    do {
      const size_t err_code = (bitstreamSize);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("ZSTD_encodeSequences failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    op += bitstreamSize;
    ((void)0);
    if (lastCountSize && (lastCountSize + bitstreamSize) < 4) {
      ((void)0);
      do {
      } while (0);
      return 0;
    }
  }
  do {
  } while (0);
  return (size_t)(op - ostart);
}

c_fn static size_t ZSTD_entropyCompressSeqStore_wExtLitBuffer(void * dst, size_t dstCapacity, const void * literals, size_t litSize, size_t blockSize, const SeqStore_t * seqStorePtr, const ZSTD_entropyCTables_t * prevEntropy, ZSTD_entropyCTables_t * nextEntropy, const ZSTD_CCtx_params * cctxParams, void * entropyWorkspace, size_t entropyWkspSize, int bmi2) {
  const size_t cSize = ZSTD_entropyCompressSeqStore_internal(dst, dstCapacity, literals, litSize, seqStorePtr, prevEntropy, nextEntropy, cctxParams, entropyWorkspace, entropyWkspSize, bmi2);
  if (cSize == 0)
    return 0;
  if ((cSize == ((size_t)-ZSTD_error_dstSize_tooSmall)) & (blockSize <= dstCapacity)) {
    do {
    } while (0);
    return 0;
  }
  do {
    const size_t err_code = (cSize);
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("ZSTD_entropyCompressSeqStore_internal failed");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  {
    const size_t maxCSize = blockSize - ZSTD_minGain(blockSize, cctxParams->cParams.strategy);
    if (cSize >= maxCSize)
      return 0;
  }
  do {
  } while (0);
  ((void)0);
  return cSize;
}

c_fn static size_t ZSTD_entropyCompressSeqStore(const SeqStore_t * seqStorePtr, const ZSTD_entropyCTables_t * prevEntropy, ZSTD_entropyCTables_t * nextEntropy, const ZSTD_CCtx_params * cctxParams, void * dst, size_t dstCapacity, size_t srcSize, void * entropyWorkspace, size_t entropyWkspSize, int bmi2) {
  return ZSTD_entropyCompressSeqStore_wExtLitBuffer(dst, dstCapacity, seqStorePtr->litStart, (size_t)(seqStorePtr->lit - seqStorePtr->litStart), srcSize, seqStorePtr, prevEntropy, nextEntropy, cctxParams, entropyWorkspace, entropyWkspSize, bmi2);
}

c_fn ZSTD_BlockCompressor_f ZSTD_selectBlockCompressor(ZSTD_strategy strat, ZSTD_ParamSwitch_e useRowMatchFinder, ZSTD_dictMode_e dictMode) {
  static const ZSTD_BlockCompressor_f blockCompressor[4][10] = { {
      ZSTD_compressBlock_fast, ZSTD_compressBlock_fast, ZSTD_compressBlock_doubleFast, ZSTD_compressBlock_greedy, ZSTD_compressBlock_lazy, ZSTD_compressBlock_lazy2, ZSTD_compressBlock_btlazy2, ZSTD_compressBlock_btopt,
      ZSTD_compressBlock_btultra, ZSTD_compressBlock_btultra2
    }, {
      ZSTD_compressBlock_fast_extDict, ZSTD_compressBlock_fast_extDict, ZSTD_compressBlock_doubleFast_extDict, ZSTD_compressBlock_greedy_extDict, ZSTD_compressBlock_lazy_extDict, ZSTD_compressBlock_lazy2_extDict, ZSTD_compressBlock_btlazy2_extDict, ZSTD_compressBlock_btopt_extDict,
      ZSTD_compressBlock_btultra_extDict, ZSTD_compressBlock_btultra_extDict
    }, {
      ZSTD_compressBlock_fast_dictMatchState, ZSTD_compressBlock_fast_dictMatchState, ZSTD_compressBlock_doubleFast_dictMatchState, ZSTD_compressBlock_greedy_dictMatchState, ZSTD_compressBlock_lazy_dictMatchState, ZSTD_compressBlock_lazy2_dictMatchState, ZSTD_compressBlock_btlazy2_dictMatchState, ZSTD_compressBlock_btopt_dictMatchState,
      ZSTD_compressBlock_btultra_dictMatchState, ZSTD_compressBlock_btultra_dictMatchState
    }, {
      0, 0, 0, ZSTD_compressBlock_greedy_dedicatedDictSearch, ZSTD_compressBlock_lazy_dedicatedDictSearch, ZSTD_compressBlock_lazy2_dedicatedDictSearch, 0, 0,
      0, 0
    } };
  ZSTD_BlockCompressor_f selectedCompressor;
  (void)(sizeof(char [1]));
  ((void)0);
  do {
  } while (0);
  if (ZSTD_rowMatchFinderUsed(strat, useRowMatchFinder)) {
    static const ZSTD_BlockCompressor_f rowBasedBlockCompressors[4][3] = { { ZSTD_compressBlock_greedy_row, ZSTD_compressBlock_lazy_row, ZSTD_compressBlock_lazy2_row }, { ZSTD_compressBlock_greedy_extDict_row, ZSTD_compressBlock_lazy_extDict_row, ZSTD_compressBlock_lazy2_extDict_row }, { ZSTD_compressBlock_greedy_dictMatchState_row, ZSTD_compressBlock_lazy_dictMatchState_row, ZSTD_compressBlock_lazy2_dictMatchState_row }, { ZSTD_compressBlock_greedy_dedicatedDictSearch_row, ZSTD_compressBlock_lazy_dedicatedDictSearch_row, ZSTD_compressBlock_lazy2_dedicatedDictSearch_row } };
    do {
    } while (0);
    ((void)0);
    selectedCompressor = rowBasedBlockCompressors[(int)dictMode][(int)strat - (int)ZSTD_greedy];
  } else {
    selectedCompressor = blockCompressor[(int)dictMode][(int)strat];
  }
  ((void)0);
  return selectedCompressor;
}

c_fn static void ZSTD_storeLastLiterals(SeqStore_t * seqStorePtr, const BYTE * anchor, size_t lastLLSize) {
  __builtin_memcpy((seqStorePtr->lit), (anchor), (lastLLSize));
  seqStorePtr->lit += lastLLSize;
}

c_fn void ZSTD_resetSeqStore(SeqStore_t * ssPtr) {
  ssPtr->lit = ssPtr->litStart;
  ssPtr->sequences = ssPtr->sequencesStart;
  ssPtr->longLengthType = ZSTD_llt_none;
}

c_fn static size_t ZSTD_postProcessSequenceProducerResult(ZSTD_Sequence * outSeqs, size_t nbExternalSeqs, size_t outSeqsCapacity, size_t srcSize) {
  do {
    if (nbExternalSeqs > outSeqsCapacity) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("External sequence producer returned error code %lu", (unsigned long)nbExternalSeqs);
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_sequenceProducer_failed);
    }
  } while (0);
  do {
    if (nbExternalSeqs == 0 && srcSize > 0) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Got zero sequences from external sequence producer for a non-empty src buffer!");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_sequenceProducer_failed);
    }
  } while (0);
  if (srcSize == 0) {
    __builtin_memset((&outSeqs[0]), (0), ((sizeof(ZSTD_Sequence))));
    return 1;
  }
  {
    const ZSTD_Sequence lastSeq = outSeqs[nbExternalSeqs - 1];
    if (lastSeq.offset == 0 && lastSeq.matchLength == 0) {
      return nbExternalSeqs;
    }
    do {
      if (nbExternalSeqs == outSeqsCapacity) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("nbExternalSeqs == outSeqsCapacity but lastSeq is not a block delimiter!");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_sequenceProducer_failed);
      }
    } while (0);
    __builtin_memset((&outSeqs[nbExternalSeqs]), (0), ((sizeof(ZSTD_Sequence))));
    return nbExternalSeqs + 1;
  }
}

c_fn static size_t ZSTD_fastSequenceLengthSum(const ZSTD_Sequence * seqBuf, size_t seqBufSize) {
  size_t matchLenSum;
  size_t litLenSum;
  size_t i;
  matchLenSum = 0;
  litLenSum = 0;
  for (i = 0; i < seqBufSize; i++) {
    litLenSum += seqBuf[i].litLength;
    matchLenSum += seqBuf[i].matchLength;
  }
  return litLenSum + matchLenSum;
}

c_fn static void ZSTD_validateSeqStore(const SeqStore_t * seqStore, const ZSTD_compressionParameters * cParams) {
  (void)seqStore;
  (void)cParams;
}

c_proto static size_t ZSTD_transferSequences_wBlockDelim(ZSTD_CCtx * cctx, ZSTD_SequencePosition * seqPos, const ZSTD_Sequence *const inSeqs, size_t inSeqsSize, const void * src, size_t blockSize, ZSTD_ParamSwitch_e externalRepSearch);

c_typedef enum { ZSTDbss_compress, ZSTDbss_noCompress } ZSTD_BuildSeqStore_e;

c_fn static size_t ZSTD_buildSeqStore(ZSTD_CCtx * zc, const void * src, size_t srcSize) {
  ZSTD_MatchState_t *const ms = &zc->blockState.matchState;
  do {
  } while (0);
  ((void)0);
  ZSTD_assertEqualCParams(zc->appliedParams.cParams, ms->cParams);
  if (srcSize < (1 + 1) + ZSTD_blockHeaderSize + 1 + 1) {
    if (zc->appliedParams.cParams.strategy >= ZSTD_btopt) {
      ZSTD_ldm_skipRawSeqStoreBytes(&zc->externSeqStore, srcSize);
    } else {
      ZSTD_ldm_skipSequences(&zc->externSeqStore, srcSize, zc->appliedParams.cParams.minMatch);
    }
    return ZSTDbss_noCompress;
  }
  ZSTD_resetSeqStore(&(zc->seqStore));
  ms->opt.symbolCosts = &zc->blockState.prevCBlock->entropy;
  ms->opt.literalCompressionMode = zc->appliedParams.literalCompressionMode;
  ((void)0);
  {
    const BYTE *const base = ms->window.base;
    const BYTE *const istart = (const BYTE *)src;
    const U32 curr = (U32)(istart - base);
    if ((sizeof(ptrdiff_t)) == 8)
      ((void)0);
    if (curr > ms->nextToUpdate + 384)
      ms->nextToUpdate = curr - ((192) < ((U32)(curr - ms->nextToUpdate - 384)) ? (192) : ((U32)(curr - ms->nextToUpdate - 384)));
  }
  {
    const ZSTD_dictMode_e dictMode = ZSTD_matchState_dictMode(ms);
    size_t lastLLSize;
    {
      int i;
      for (i = 0; i < 3; ++i)
        zc->blockState.nextCBlock->rep[i] = zc->blockState.prevCBlock->rep[i];
    }
    if (zc->externSeqStore.pos < zc->externSeqStore.size) {
      ((void)0);
      do {
        if (ZSTD_hasExtSeqProd(&zc->appliedParams)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Long-distance matching with external sequence producer enabled is not currently supported.");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_parameter_combination_unsupported);
        }
      } while (0);
      lastLLSize = ZSTD_ldm_blockCompress(&zc->externSeqStore, ms, &zc->seqStore, zc->blockState.nextCBlock->rep, zc->appliedParams.useRowMatchFinder, src, srcSize);
      ((void)0);
    } else
      if (zc->appliedParams.ldmParams.enableLdm == ZSTD_ps_enable) {
        RawSeqStore_t ldmSeqStore = kNullRawSeqStore;
        do {
          if (ZSTD_hasExtSeqProd(&zc->appliedParams)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Long-distance matching with external sequence producer enabled is not currently supported.");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_parameter_combination_unsupported);
          }
        } while (0);
        ldmSeqStore.seq = zc->ldmSequences;
        ldmSeqStore.capacity = zc->maxNbLdmSequences;
        do {
          const size_t err_code = (ZSTD_ldm_generateSequences(&zc->ldmState, &ldmSeqStore, &zc->appliedParams.ldmParams, src, srcSize));
          if (ERR_isError(err_code)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return err_code;
          }
        } while (0);
        lastLLSize = ZSTD_ldm_blockCompress(&ldmSeqStore, ms, &zc->seqStore, zc->blockState.nextCBlock->rep, zc->appliedParams.useRowMatchFinder, src, srcSize);
        ((void)0);
      } else
        if (ZSTD_hasExtSeqProd(&zc->appliedParams)) {
          ((void)0);
          ((void)0);
          {
            const U32 windowSize = (U32)1 << zc->appliedParams.cParams.windowLog;
            const size_t nbExternalSeqs = (zc->appliedParams.extSeqProdFunc)(zc->appliedParams.extSeqProdState, zc->extSeqBuf, zc->extSeqBufCapacity, src, srcSize, 0, 0, zc->appliedParams.compressionLevel, windowSize);
            const size_t nbPostProcessedSeqs = ZSTD_postProcessSequenceProducerResult(zc->extSeqBuf, nbExternalSeqs, zc->extSeqBufCapacity, srcSize);
            if (!ERR_isError(nbPostProcessedSeqs)) {
              ZSTD_SequencePosition seqPos = { 0, 0, 0 };
              const size_t seqLenSum = ZSTD_fastSequenceLengthSum(zc->extSeqBuf, nbPostProcessedSeqs);
              do {
                if (seqLenSum > srcSize) {
                  do {
                  } while (0);
                  do {
                    if (0) {
                      _force_has_format_string("External sequences imply too large a block!");
                    }
                  } while (0);
                  do {
                  } while (0);
                  do {
                  } while (0);
                  return ((size_t)-ZSTD_error_externalSequences_invalid);
                }
              } while (0);
              do {
                const size_t err_code = (ZSTD_transferSequences_wBlockDelim(zc, &seqPos, zc->extSeqBuf, nbPostProcessedSeqs, src, srcSize, zc->appliedParams.searchForExternalRepcodes));
                if (ERR_isError(err_code)) {
                  do {
                  } while (0);
                  do {
                    if (0) {
                      _force_has_format_string("Failed to copy external sequences to seqStore!");
                    }
                  } while (0);
                  do {
                  } while (0);
                  do {
                  } while (0);
                  return err_code;
                }
              } while (0);
              ms->ldmSeqStore = 0;
              do {
              } while (0);
              return ZSTDbss_compress;
            }
            if (!zc->appliedParams.enableMatchFinderFallback) {
              return nbPostProcessedSeqs;
            }
            {
              const ZSTD_BlockCompressor_f blockCompressor = ZSTD_selectBlockCompressor(zc->appliedParams.cParams.strategy, zc->appliedParams.useRowMatchFinder, dictMode);
              ms->ldmSeqStore = 0;
              do {
              } while (0);
              lastLLSize = blockCompressor(ms, &zc->seqStore, zc->blockState.nextCBlock->rep, src, srcSize);
            }
          }
        } else {
          const ZSTD_BlockCompressor_f blockCompressor = ZSTD_selectBlockCompressor(zc->appliedParams.cParams.strategy, zc->appliedParams.useRowMatchFinder, dictMode);
          ms->ldmSeqStore = 0;
          lastLLSize = blockCompressor(ms, &zc->seqStore, zc->blockState.nextCBlock->rep, src, srcSize);
        }
    {
      const BYTE *const lastLiterals = (const BYTE *)src + srcSize - lastLLSize;
      ZSTD_storeLastLiterals(&zc->seqStore, lastLiterals, lastLLSize);
    }
  }
  ZSTD_validateSeqStore(&zc->seqStore, &zc->appliedParams.cParams);
  return ZSTDbss_compress;
}

c_fn static size_t ZSTD_copyBlockSequences(SeqCollector * seqCollector, const SeqStore_t * seqStore, const U32 * prevRepcodes) {
  const SeqDef * inSeqs = seqStore->sequencesStart;
  const size_t nbInSequences = (size_t)(seqStore->sequences - inSeqs);
  const size_t nbInLiterals = (size_t)(seqStore->lit - seqStore->litStart);
  ZSTD_Sequence * outSeqs = seqCollector->seqIndex == 0 ? seqCollector->seqStart : seqCollector->seqStart + seqCollector->seqIndex;
  const size_t nbOutSequences = nbInSequences + 1;
  size_t nbOutLiterals = 0;
  Repcodes_t repcodes;
  size_t i;
  ((void)0);
  do {
    if (nbOutSequences > (size_t)(seqCollector->maxSequences - seqCollector->seqIndex)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Not enough space to copy sequences");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_dstSize_tooSmall);
    }
  } while (0);
  __builtin_memcpy((&repcodes), (prevRepcodes), ((sizeof((repcodes)))));
  for (i = 0; i < nbInSequences; ++i) {
    U32 rawOffset;
    outSeqs[i].litLength = inSeqs[i].litLength;
    outSeqs[i].matchLength = inSeqs[i].mlBase + 3;
    outSeqs[i].rep = 0;
    if (i == seqStore->longLengthPos) {
      if (seqStore->longLengthType == ZSTD_llt_literalLength) {
        outSeqs[i].litLength += 65536;
      } else
        if (seqStore->longLengthType == ZSTD_llt_matchLength) {
          outSeqs[i].matchLength += 65536;
        }
    }
    if ((1 <= (inSeqs[i].offBase) && (inSeqs[i].offBase) <= 3)) {
      const U32 repcode = (((void)0), (inSeqs[i].offBase));
      ((void)0);
      outSeqs[i].rep = repcode;
      if (outSeqs[i].litLength != 0) {
        rawOffset = repcodes.rep[repcode - 1];
      } else {
        if (repcode == 3) {
          ((void)0);
          rawOffset = repcodes.rep[0] - 1;
        } else {
          rawOffset = repcodes.rep[repcode];
        }
      }
    } else {
      rawOffset = (((void)0), (inSeqs[i].offBase) - 3);
    }
    outSeqs[i].offset = rawOffset;
    ZSTD_updateRep(repcodes.rep, inSeqs[i].offBase, inSeqs[i].litLength == 0);
    nbOutLiterals += outSeqs[i].litLength;
  }
  ((void)0);
  {
    const size_t lastLLSize = nbInLiterals - nbOutLiterals;
    outSeqs[nbInSequences].litLength = (U32)lastLLSize;
    outSeqs[nbInSequences].matchLength = 0;
    outSeqs[nbInSequences].offset = 0;
    ((void)0);
  }
  seqCollector->seqIndex += nbOutSequences;
  ((void)0);
  return 0;
}

c_fn size_t ZSTD_sequenceBound(size_t srcSize) {
  const size_t maxNbSeq = (srcSize / 3) + 1;
  const size_t maxNbDelims = (srcSize / (1 << 10)) + 1;
  return maxNbSeq + maxNbDelims;
}

c_fn size_t ZSTD_generateSequences(ZSTD_CCtx * zc, ZSTD_Sequence * outSeqs, size_t outSeqsSize, const void * src, size_t srcSize) {
  const size_t dstCapacity = ZSTD_compressBound(srcSize);
  void * dst;
  SeqCollector seqCollector;
  {
    int targetCBlockSize;
    do {
      const size_t err_code = (ZSTD_CCtx_getParameter(zc, ZSTD_c_targetCBlockSize, &targetCBlockSize));
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    do {
      if (targetCBlockSize != 0) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("targetCBlockSize != 0");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_parameter_unsupported);
      }
    } while (0);
  }
  {
    int nbWorkers;
    do {
      const size_t err_code = (ZSTD_CCtx_getParameter(zc, ZSTD_c_nbWorkers, &nbWorkers));
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    do {
      if (nbWorkers != 0) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("nbWorkers != 0");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_parameter_unsupported);
      }
    } while (0);
  }
  dst = ZSTD_customMalloc(dstCapacity, ZSTD_defaultCMem);
  do {
    if (dst == 0) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("NULL pointer!");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_memory_allocation);
    }
  } while (0);
  seqCollector.collectSequences = 1;
  seqCollector.seqStart = outSeqs;
  seqCollector.seqIndex = 0;
  seqCollector.maxSequences = outSeqsSize;
  zc->seqCollector = seqCollector;
  {
    const size_t ret = ZSTD_compress2(zc, dst, dstCapacity, src, srcSize);
    const size_t seqIndex = zc->seqCollector.seqIndex;
    __builtin_memset((&zc->seqCollector), (0), ((sizeof((zc->seqCollector)))));
    ZSTD_customFree(dst, ZSTD_defaultCMem);
    do {
      const size_t err_code = (ret);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("ZSTD_compress2 failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    ((void)0);
    return seqIndex;
  }
}

c_fn size_t ZSTD_mergeBlockDelimiters(ZSTD_Sequence * sequences, size_t seqsSize) {
  size_t in = 0;
  size_t out = 0;
  for (; in < seqsSize; ++in) {
    if (sequences[in].offset == 0 && sequences[in].matchLength == 0) {
      if (in != seqsSize - 1) {
        sequences[in + 1].litLength += sequences[in].litLength;
      }
    } else {
      sequences[out] = sequences[in];
      ++out;
    }
  }
  return out;
}

c_fn static int ZSTD_isRLE(const BYTE * src, size_t length) {
  const BYTE * ip = src;
  const BYTE value = ip[0];
  const size_t valueST = (size_t)((U64)value * 72340172838076673ULL);
  const size_t unrollSize = (sizeof(size_t)) * 4;
  const size_t unrollMask = unrollSize - 1;
  const size_t prefixLength = length & unrollMask;
  size_t i;
  if (length == 1)
    return 1;
  if (prefixLength && ZSTD_count(ip + 1, ip, ip + prefixLength) != prefixLength - 1) {
    return 0;
  }
  for (i = prefixLength; i != length; i += unrollSize) {
    size_t u;
    for (u = 0; u < unrollSize; u += (sizeof(size_t))) {
      if (MEM_readST(ip + i + u) != valueST) {
        return 0;
      }
    }
  }
  return 1;
}

c_fn static int ZSTD_maybeRLE(const SeqStore_t * seqStore) {
  const size_t nbSeqs = (size_t)(seqStore->sequences - seqStore->sequencesStart);
  const size_t nbLits = (size_t)(seqStore->lit - seqStore->litStart);
  return nbSeqs < 4 && nbLits < 10;
}

c_fn static void ZSTD_blockState_confirmRepcodesAndEntropyTables(ZSTD_blockState_t *const bs) {
  ZSTD_compressedBlockState_t *const tmp = bs->prevCBlock;
  bs->prevCBlock = bs->nextCBlock;
  bs->nextCBlock = tmp;
}

c_fn static void writeBlockHeader(void * op, size_t cSize, size_t blockSize, U32 lastBlock) {
  const U32 cBlockHeader = cSize == 1 ? lastBlock + (((U32)bt_rle) << 1) + (U32)(blockSize << 3) : lastBlock + (((U32)bt_compressed) << 1) + (U32)(cSize << 3);
  MEM_writeLE24(op, cBlockHeader);
  do {
  } while (0);
}

c_fn static size_t ZSTD_buildBlockEntropyStats_literals(void *const src, size_t srcSize, const ZSTD_hufCTables_t * prevHuf, ZSTD_hufCTables_t * nextHuf, ZSTD_hufCTablesMetadata_t * hufMetadata, const int literalsCompressionIsDisabled, void * workspace, size_t wkspSize, int hufFlags) {
  BYTE *const wkspStart = (BYTE *)workspace;
  BYTE *const wkspEnd = wkspStart + wkspSize;
  BYTE *const countWkspStart = wkspStart;
  unsigned int *const countWksp = (unsigned int *)workspace;
  const size_t countWkspSize = (255 + 1) * (sizeof(unsigned int));
  BYTE *const nodeWksp = countWkspStart + countWkspSize;
  const size_t nodeWkspSize = (size_t)(wkspEnd - nodeWksp);
  unsigned int maxSymbolValue = 255;
  unsigned int huffLog = 11;
  HUF_repeat repeat = prevHuf->repeatMode;
  do {
  } while (0);
  __builtin_memcpy((nextHuf), (prevHuf), ((sizeof((*prevHuf)))));
  if (literalsCompressionIsDisabled) {
    do {
    } while (0);
    hufMetadata->hType = set_basic;
    return 0;
  }
  {
    const size_t minLitSize = (prevHuf->repeatMode == HUF_repeat_valid) ? 6 : 63;
    if (srcSize <= minLitSize) {
      do {
      } while (0);
      hufMetadata->hType = set_basic;
      return 0;
    }
  }
  {
    const size_t largest = HIST_count_wksp(countWksp, &maxSymbolValue, (const BYTE *)src, srcSize, workspace, wkspSize);
    do {
      const size_t err_code = (largest);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("HIST_count_wksp failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    if (largest == srcSize) {
      do {
      } while (0);
      hufMetadata->hType = set_rle;
      return 0;
    }
    if (largest <= (srcSize >> 7) + 4) {
      do {
      } while (0);
      hufMetadata->hType = set_basic;
      return 0;
    }
  }
  if (repeat == HUF_repeat_check && !HUF_validateCTable((const HUF_CElt *)prevHuf->CTable, countWksp, maxSymbolValue)) {
    repeat = HUF_repeat_none;
  }
  __builtin_memset((nextHuf->CTable), (0), ((sizeof((nextHuf->CTable)))));
  huffLog = HUF_optimalTableLog(huffLog, srcSize, maxSymbolValue, nodeWksp, nodeWkspSize, nextHuf->CTable, countWksp, hufFlags);
  ((void)0);
  {
    const size_t maxBits = HUF_buildCTable_wksp((HUF_CElt *)nextHuf->CTable, countWksp, maxSymbolValue, huffLog, nodeWksp, nodeWkspSize);
    do {
      const size_t err_code = (maxBits);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("HUF_buildCTable_wksp");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    huffLog = (U32)maxBits;
  }
  {
    const size_t newCSize = HUF_estimateCompressedSize((HUF_CElt *)nextHuf->CTable, countWksp, maxSymbolValue);
    const size_t hSize = HUF_writeCTable_wksp(hufMetadata->hufDesBuffer, (sizeof((hufMetadata->hufDesBuffer))), (HUF_CElt *)nextHuf->CTable, maxSymbolValue, huffLog, nodeWksp, nodeWkspSize);
    if (repeat != HUF_repeat_none) {
      const size_t oldCSize = HUF_estimateCompressedSize((const HUF_CElt *)prevHuf->CTable, countWksp, maxSymbolValue);
      if (oldCSize < srcSize && (oldCSize <= hSize + newCSize || hSize + 12 >= srcSize)) {
        do {
        } while (0);
        __builtin_memcpy((nextHuf), (prevHuf), ((sizeof((*prevHuf)))));
        hufMetadata->hType = set_repeat;
        return 0;
      }
    }
    if (newCSize + hSize >= srcSize) {
      do {
      } while (0);
      __builtin_memcpy((nextHuf), (prevHuf), ((sizeof((*prevHuf)))));
      hufMetadata->hType = set_basic;
      return 0;
    }
    do {
    } while (0);
    hufMetadata->hType = set_compressed;
    nextHuf->repeatMode = HUF_repeat_check;
    return hSize;
  }
}

c_fn static ZSTD_symbolEncodingTypeStats_t ZSTD_buildDummySequencesStatistics(ZSTD_fseCTables_t * nextEntropy) {
  ZSTD_symbolEncodingTypeStats_t stats = { set_basic, set_basic, set_basic, 0, 0, 0 };
  nextEntropy->litlength_repeatMode = FSE_repeat_none;
  nextEntropy->offcode_repeatMode = FSE_repeat_none;
  nextEntropy->matchlength_repeatMode = FSE_repeat_none;
  return stats;
}

c_fn static size_t ZSTD_buildBlockEntropyStats_sequences(const SeqStore_t * seqStorePtr, const ZSTD_fseCTables_t * prevEntropy, ZSTD_fseCTables_t * nextEntropy, const ZSTD_CCtx_params * cctxParams, ZSTD_fseCTablesMetadata_t * fseMetadata, void * workspace, size_t wkspSize) {
  const ZSTD_strategy strategy = cctxParams->cParams.strategy;
  const size_t nbSeq = (size_t)(seqStorePtr->sequences - seqStorePtr->sequencesStart);
  BYTE *const ostart = fseMetadata->fseTablesBuffer;
  BYTE *const oend = ostart + (sizeof((fseMetadata->fseTablesBuffer)));
  BYTE * op = ostart;
  unsigned int * countWorkspace = (unsigned int *)workspace;
  unsigned int * entropyWorkspace = countWorkspace + (((35) > (52) ? (35) : (52)) + 1);
  size_t entropyWorkspaceSize = wkspSize - (((35) > (52) ? (35) : (52)) + 1) * (sizeof((*countWorkspace)));
  ZSTD_symbolEncodingTypeStats_t stats;
  do {
  } while (0);
  stats = nbSeq != 0 ? ZSTD_buildSequencesStatistics(seqStorePtr, nbSeq, prevEntropy, nextEntropy, op, oend, strategy, countWorkspace, entropyWorkspace, entropyWorkspaceSize) : ZSTD_buildDummySequencesStatistics(nextEntropy);
  do {
    const size_t err_code = (stats.size);
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("ZSTD_buildSequencesStatistics failed!");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  fseMetadata->llType = (SymbolEncodingType_e)stats.LLtype;
  fseMetadata->ofType = (SymbolEncodingType_e)stats.Offtype;
  fseMetadata->mlType = (SymbolEncodingType_e)stats.MLtype;
  fseMetadata->lastCountSize = stats.lastCountSize;
  return stats.size;
}

c_fn size_t ZSTD_buildBlockEntropyStats(const SeqStore_t * seqStorePtr, const ZSTD_entropyCTables_t * prevEntropy, ZSTD_entropyCTables_t * nextEntropy, const ZSTD_CCtx_params * cctxParams, ZSTD_entropyCTablesMetadata_t * entropyMetadata, void * workspace, size_t wkspSize) {
  const size_t litSize = (size_t)(seqStorePtr->lit - seqStorePtr->litStart);
  const int huf_useOptDepth = (cctxParams->cParams.strategy >= ZSTD_btultra);
  const int hufFlags = huf_useOptDepth ? HUF_flags_optimalDepth : 0;
  entropyMetadata->hufMetadata.hufDesSize = ZSTD_buildBlockEntropyStats_literals(seqStorePtr->litStart, litSize, &prevEntropy->huf, &nextEntropy->huf, &entropyMetadata->hufMetadata, ZSTD_literalsCompressionIsDisabled(cctxParams), workspace, wkspSize, hufFlags);
  do {
    const size_t err_code = (entropyMetadata->hufMetadata.hufDesSize);
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("ZSTD_buildBlockEntropyStats_literals failed");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  entropyMetadata->fseMetadata.fseTablesSize = ZSTD_buildBlockEntropyStats_sequences(seqStorePtr, &prevEntropy->fse, &nextEntropy->fse, cctxParams, &entropyMetadata->fseMetadata, workspace, wkspSize);
  do {
    const size_t err_code = (entropyMetadata->fseMetadata.fseTablesSize);
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("ZSTD_buildBlockEntropyStats_sequences failed");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  return 0;
}

c_fn static size_t ZSTD_estimateBlockSize_literal(const BYTE * literals, size_t litSize, const ZSTD_hufCTables_t * huf, const ZSTD_hufCTablesMetadata_t * hufMetadata, void * workspace, size_t wkspSize, int writeEntropy) {
  unsigned int *const countWksp = (unsigned int *)workspace;
  unsigned int maxSymbolValue = 255;
  size_t literalSectionHeaderSize = 3 + (litSize >= 1 * (1 << 10)) + (litSize >= 16 * (1 << 10));
  U32 singleStream = litSize < 256;
  if (hufMetadata->hType == set_basic)
    return litSize;
  else
    if (hufMetadata->hType == set_rle)
      return 1;
    else
      if (hufMetadata->hType == set_compressed || hufMetadata->hType == set_repeat) {
        const size_t largest = HIST_count_wksp(countWksp, &maxSymbolValue, (const BYTE *)literals, litSize, workspace, wkspSize);
        if (ERR_isError(largest))
          return litSize;
        {
          size_t cLitSizeEstimate = HUF_estimateCompressedSize((const HUF_CElt *)huf->CTable, countWksp, maxSymbolValue);
          if (writeEntropy)
            cLitSizeEstimate += hufMetadata->hufDesSize;
          if (!singleStream)
            cLitSizeEstimate += 6;
          return cLitSizeEstimate + literalSectionHeaderSize;
        }
      }
  ((void)0);
  return 0;
}

c_fn static size_t ZSTD_estimateBlockSize_symbolType(SymbolEncodingType_e type, const BYTE * codeTable, size_t nbSeq, unsigned int maxCode, const FSE_CTable * fseCTable, const U8 * additionalBits, const short * defaultNorm, U32 defaultNormLog, U32 defaultMax, void * workspace, size_t wkspSize) {
  unsigned int *const countWksp = (unsigned int *)workspace;
  const BYTE * ctp = codeTable;
  const BYTE *const ctStart = ctp;
  const BYTE *const ctEnd = ctStart + nbSeq;
  size_t cSymbolTypeSizeEstimateInBits = 0;
  unsigned int max = maxCode;
  HIST_countFast_wksp(countWksp, &max, codeTable, nbSeq, workspace, wkspSize);
  if (type == set_basic) {
    ((void)0);
    (void)defaultMax;
    cSymbolTypeSizeEstimateInBits = ZSTD_crossEntropyCost(defaultNorm, defaultNormLog, countWksp, max);
  } else
    if (type == set_rle) {
      cSymbolTypeSizeEstimateInBits = 0;
    } else
      if (type == set_compressed || type == set_repeat) {
        cSymbolTypeSizeEstimateInBits = ZSTD_fseBitCost(fseCTable, countWksp, max);
      }
  if (ERR_isError(cSymbolTypeSizeEstimateInBits)) {
    return nbSeq * 10;
  }
  while (ctp < ctEnd) {
    if (additionalBits)
      cSymbolTypeSizeEstimateInBits += additionalBits[*ctp];
    else
      cSymbolTypeSizeEstimateInBits += *ctp;
    ctp++;
  }
  return cSymbolTypeSizeEstimateInBits >> 3;
}

c_fn static size_t ZSTD_estimateBlockSize_sequences(const BYTE * ofCodeTable, const BYTE * llCodeTable, const BYTE * mlCodeTable, size_t nbSeq, const ZSTD_fseCTables_t * fseTables, const ZSTD_fseCTablesMetadata_t * fseMetadata, void * workspace, size_t wkspSize, int writeEntropy) {
  size_t sequencesSectionHeaderSize = 1 + 1 + (nbSeq >= 128) + (nbSeq >= 32512);
  size_t cSeqSizeEstimate = 0;
  cSeqSizeEstimate += ZSTD_estimateBlockSize_symbolType(fseMetadata->ofType, ofCodeTable, nbSeq, 31, fseTables->offcodeCTable, 0, OF_defaultNorm, OF_defaultNormLog, 28, workspace, wkspSize);
  cSeqSizeEstimate += ZSTD_estimateBlockSize_symbolType(fseMetadata->llType, llCodeTable, nbSeq, 35, fseTables->litlengthCTable, LL_bits, LL_defaultNorm, LL_defaultNormLog, 35, workspace, wkspSize);
  cSeqSizeEstimate += ZSTD_estimateBlockSize_symbolType(fseMetadata->mlType, mlCodeTable, nbSeq, 52, fseTables->matchlengthCTable, ML_bits, ML_defaultNorm, ML_defaultNormLog, 52, workspace, wkspSize);
  if (writeEntropy)
    cSeqSizeEstimate += fseMetadata->fseTablesSize;
  return cSeqSizeEstimate + sequencesSectionHeaderSize;
}

c_fn static size_t ZSTD_estimateBlockSize(const BYTE * literals, size_t litSize, const BYTE * ofCodeTable, const BYTE * llCodeTable, const BYTE * mlCodeTable, size_t nbSeq, const ZSTD_entropyCTables_t * entropy, const ZSTD_entropyCTablesMetadata_t * entropyMetadata, void * workspace, size_t wkspSize, int writeLitEntropy, int writeSeqEntropy) {
  const size_t literalsSize = ZSTD_estimateBlockSize_literal(literals, litSize, &entropy->huf, &entropyMetadata->hufMetadata, workspace, wkspSize, writeLitEntropy);
  const size_t seqSize = ZSTD_estimateBlockSize_sequences(ofCodeTable, llCodeTable, mlCodeTable, nbSeq, &entropy->fse, &entropyMetadata->fseMetadata, workspace, wkspSize, writeSeqEntropy);
  return seqSize + literalsSize + ZSTD_blockHeaderSize;
}

c_fn static size_t ZSTD_buildEntropyStatisticsAndEstimateSubBlockSize(SeqStore_t * seqStore, ZSTD_CCtx * zc) {
  ZSTD_entropyCTablesMetadata_t *const entropyMetadata = &zc->blockSplitCtx.entropyMetadata;
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_buildBlockEntropyStats(seqStore, &zc->blockState.prevCBlock->entropy, &zc->blockState.nextCBlock->entropy, &zc->appliedParams, entropyMetadata, zc->tmpWorkspace, zc->tmpWkspSize));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  return ZSTD_estimateBlockSize(seqStore->litStart, (size_t)(seqStore->lit - seqStore->litStart), seqStore->ofCode, seqStore->llCode, seqStore->mlCode, (size_t)(seqStore->sequences - seqStore->sequencesStart), &zc->blockState.nextCBlock->entropy, entropyMetadata, zc->tmpWorkspace, zc->tmpWkspSize, (int)(entropyMetadata->hufMetadata.hType == set_compressed), 1);
}

c_fn static size_t ZSTD_countSeqStoreLiteralsBytes(const SeqStore_t *const seqStore) {
  size_t literalsBytes = 0;
  const size_t nbSeqs = (size_t)(seqStore->sequences - seqStore->sequencesStart);
  size_t i;
  for (i = 0; i < nbSeqs; ++i) {
    const SeqDef seq = seqStore->sequencesStart[i];
    literalsBytes += seq.litLength;
    if (i == seqStore->longLengthPos && seqStore->longLengthType == ZSTD_llt_literalLength) {
      literalsBytes += 65536;
    }
  }
  return literalsBytes;
}

c_fn static size_t ZSTD_countSeqStoreMatchBytes(const SeqStore_t *const seqStore) {
  size_t matchBytes = 0;
  const size_t nbSeqs = (size_t)(seqStore->sequences - seqStore->sequencesStart);
  size_t i;
  for (i = 0; i < nbSeqs; ++i) {
    SeqDef seq = seqStore->sequencesStart[i];
    matchBytes += seq.mlBase + 3;
    if (i == seqStore->longLengthPos && seqStore->longLengthType == ZSTD_llt_matchLength) {
      matchBytes += 65536;
    }
  }
  return matchBytes;
}

c_fn void ZSTD_deriveSeqStoreChunk(SeqStore_t * resultSeqStore, const SeqStore_t * originalSeqStore, size_t startIdx, size_t endIdx) {
  *resultSeqStore = *originalSeqStore;
  if (startIdx > 0) {
    resultSeqStore->sequences = originalSeqStore->sequencesStart + startIdx;
    resultSeqStore->litStart += ZSTD_countSeqStoreLiteralsBytes(resultSeqStore);
  }
  if (originalSeqStore->longLengthType != ZSTD_llt_none) {
    if (originalSeqStore->longLengthPos < startIdx || originalSeqStore->longLengthPos >= endIdx) {
      resultSeqStore->longLengthType = ZSTD_llt_none;
    } else {
      resultSeqStore->longLengthPos -= (U32)startIdx;
    }
  }
  resultSeqStore->sequencesStart = originalSeqStore->sequencesStart + startIdx;
  resultSeqStore->sequences = originalSeqStore->sequencesStart + endIdx;
  if (endIdx == (size_t)(originalSeqStore->sequences - originalSeqStore->sequencesStart)) {
    ((void)0);
  } else {
    const size_t literalsBytes = ZSTD_countSeqStoreLiteralsBytes(resultSeqStore);
    resultSeqStore->lit = resultSeqStore->litStart + literalsBytes;
  }
  resultSeqStore->llCode += startIdx;
  resultSeqStore->mlCode += startIdx;
  resultSeqStore->ofCode += startIdx;
}

c_fn static U32 ZSTD_resolveRepcodeToRawOffset(const U32 * rep, const U32 offBase, const U32 ll0) {
  const U32 adjustedRepCode = (((void)0), (offBase)) - 1 + ll0;
  ((void)0);
  if (adjustedRepCode == 3) {
    ((void)0);
    return rep[0] - 1;
  }
  return rep[adjustedRepCode];
}

c_fn static void ZSTD_seqStore_resolveOffCodes(Repcodes_t *const dRepcodes, Repcodes_t *const cRepcodes, const SeqStore_t *const seqStore, const U32 nbSeq) {
  U32 idx = 0;
  const U32 longLitLenIdx = seqStore->longLengthType == ZSTD_llt_literalLength ? seqStore->longLengthPos : nbSeq;
  for (; idx < nbSeq; ++idx) {
    SeqDef *const seq = seqStore->sequencesStart + idx;
    const U32 ll0 = (seq->litLength == 0) && (idx != longLitLenIdx);
    const U32 offBase = seq->offBase;
    ((void)0);
    if ((1 <= (offBase) && (offBase) <= 3)) {
      const U32 dRawOffset = ZSTD_resolveRepcodeToRawOffset(dRepcodes->rep, offBase, ll0);
      const U32 cRawOffset = ZSTD_resolveRepcodeToRawOffset(cRepcodes->rep, offBase, ll0);
      if (dRawOffset != cRawOffset) {
        seq->offBase = (((void)0), cRawOffset + 3);
      }
    }
    ZSTD_updateRep(dRepcodes->rep, seq->offBase, ll0);
    ZSTD_updateRep(cRepcodes->rep, offBase, ll0);
  }
}

c_fn static size_t ZSTD_compressSeqStore_singleBlock(ZSTD_CCtx * zc, const SeqStore_t *const seqStore, Repcodes_t *const dRep, Repcodes_t *const cRep, void * dst, size_t dstCapacity, const void * src, size_t srcSize, U32 lastBlock, U32 isPartition) {
  const U32 rleMaxLength = 25;
  BYTE * op = (BYTE *)dst;
  const BYTE * ip = (const BYTE *)src;
  size_t cSize;
  size_t cSeqsSize;
  const Repcodes_t dRepOriginal = *dRep;
  do {
  } while (0);
  if (isPartition)
    ZSTD_seqStore_resolveOffCodes(dRep, cRep, seqStore, (U32)(seqStore->sequences - seqStore->sequencesStart));
  do {
    if (dstCapacity < ZSTD_blockHeaderSize) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Block header doesn't fit");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_dstSize_tooSmall);
    }
  } while (0);
  cSeqsSize = ZSTD_entropyCompressSeqStore(seqStore, &zc->blockState.prevCBlock->entropy, &zc->blockState.nextCBlock->entropy, &zc->appliedParams, op + ZSTD_blockHeaderSize, dstCapacity - ZSTD_blockHeaderSize, srcSize, zc->tmpWorkspace, zc->tmpWkspSize, ZSTD_CCtx_get_bmi2(zc));
  do {
    const size_t err_code = (cSeqsSize);
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("ZSTD_entropyCompressSeqStore failed!");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  if (!zc->isFirstBlock && cSeqsSize < rleMaxLength && ZSTD_isRLE((const BYTE *)src, srcSize)) {
    cSeqsSize = 1;
  }
  if (zc->seqCollector.collectSequences) {
    do {
      const size_t err_code = (ZSTD_copyBlockSequences(&zc->seqCollector, seqStore, dRepOriginal.rep));
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("copyBlockSequences failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    ZSTD_blockState_confirmRepcodesAndEntropyTables(&zc->blockState);
    return 0;
  }
  if (cSeqsSize == 0) {
    cSize = ZSTD_noCompressBlock(op, dstCapacity, ip, srcSize, lastBlock);
    do {
      const size_t err_code = (cSize);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Nocompress block failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    do {
    } while (0);
    *dRep = dRepOriginal;
  } else
    if (cSeqsSize == 1) {
      cSize = ZSTD_rleCompressBlock(op, dstCapacity, *ip, srcSize, lastBlock);
      do {
        const size_t err_code = (cSize);
        if (ERR_isError(err_code)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("RLE compress block failed");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return err_code;
        }
      } while (0);
      do {
      } while (0);
      *dRep = dRepOriginal;
    } else {
      ZSTD_blockState_confirmRepcodesAndEntropyTables(&zc->blockState);
      writeBlockHeader(op, cSeqsSize, srcSize, lastBlock);
      cSize = ZSTD_blockHeaderSize + cSeqsSize;
      do {
      } while (0);
    }
  if (zc->blockState.prevCBlock->entropy.fse.offcode_repeatMode == FSE_repeat_valid)
    zc->blockState.prevCBlock->entropy.fse.offcode_repeatMode = FSE_repeat_check;
  return cSize;
}

c_typedef struct {
  U32 * splitLocations;
  size_t idx;
} seqStoreSplits;

c_fn static void ZSTD_deriveBlockSplitsHelper(seqStoreSplits * splits, size_t startIdx, size_t endIdx, ZSTD_CCtx * zc, const SeqStore_t * origSeqStore) {
  SeqStore_t *const fullSeqStoreChunk = &zc->blockSplitCtx.fullSeqStoreChunk;
  SeqStore_t *const firstHalfSeqStore = &zc->blockSplitCtx.firstHalfSeqStore;
  SeqStore_t *const secondHalfSeqStore = &zc->blockSplitCtx.secondHalfSeqStore;
  size_t estimatedOriginalSize;
  size_t estimatedFirstHalfSize;
  size_t estimatedSecondHalfSize;
  size_t midIdx = (startIdx + endIdx) / 2;
  do {
  } while (0);
  ((void)0);
  if (endIdx - startIdx < 300 || splits->idx >= 196) {
    do {
    } while (0);
    return;
  }
  ZSTD_deriveSeqStoreChunk(fullSeqStoreChunk, origSeqStore, startIdx, endIdx);
  ZSTD_deriveSeqStoreChunk(firstHalfSeqStore, origSeqStore, startIdx, midIdx);
  ZSTD_deriveSeqStoreChunk(secondHalfSeqStore, origSeqStore, midIdx, endIdx);
  estimatedOriginalSize = ZSTD_buildEntropyStatisticsAndEstimateSubBlockSize(fullSeqStoreChunk, zc);
  estimatedFirstHalfSize = ZSTD_buildEntropyStatisticsAndEstimateSubBlockSize(firstHalfSeqStore, zc);
  estimatedSecondHalfSize = ZSTD_buildEntropyStatisticsAndEstimateSubBlockSize(secondHalfSeqStore, zc);
  do {
  } while (0);
  if (ERR_isError(estimatedOriginalSize) || ERR_isError(estimatedFirstHalfSize) || ERR_isError(estimatedSecondHalfSize)) {
    return;
  }
  if (estimatedFirstHalfSize + estimatedSecondHalfSize < estimatedOriginalSize) {
    do {
    } while (0);
    ZSTD_deriveBlockSplitsHelper(splits, startIdx, midIdx, zc, origSeqStore);
    if (splits->idx >= 196)
      return;
    splits->splitLocations[splits->idx] = (U32)midIdx;
    splits->idx++;
    ZSTD_deriveBlockSplitsHelper(splits, midIdx, endIdx, zc, origSeqStore);
  }
}

c_fn static size_t ZSTD_deriveBlockSplits(ZSTD_CCtx * zc, U32 * partitions, U32 nbSeq) {
  seqStoreSplits splits;
  splits.splitLocations = partitions;
  splits.idx = 0;
  if (nbSeq <= 4) {
    do {
    } while (0);
    return 0;
  }
  ZSTD_deriveBlockSplitsHelper(&splits, 0, nbSeq, zc, &zc->seqStore);
  ((void)0);
  splits.splitLocations[splits.idx] = nbSeq;
  do {
  } while (0);
  return splits.idx;
}

c_fn static size_t ZSTD_compressBlock_splitBlock_internal(ZSTD_CCtx * zc, void * dst, size_t dstCapacity, const void * src, size_t blockSize, U32 lastBlock, U32 nbSeq) {
  size_t cSize = 0;
  const BYTE * ip = (const BYTE *)src;
  BYTE * op = (BYTE *)dst;
  size_t i = 0;
  size_t srcBytesTotal = 0;
  U32 *const partitions = zc->blockSplitCtx.partitions;
  SeqStore_t *const nextSeqStore = &zc->blockSplitCtx.nextSeqStore;
  SeqStore_t *const currSeqStore = &zc->blockSplitCtx.currSeqStore;
  const size_t numSplits = ZSTD_deriveBlockSplits(zc, partitions, nbSeq);
  Repcodes_t dRep;
  Repcodes_t cRep;
  __builtin_memcpy((dRep.rep), (zc->blockState.prevCBlock->rep), ((sizeof(Repcodes_t))));
  __builtin_memcpy((cRep.rep), (zc->blockState.prevCBlock->rep), ((sizeof(Repcodes_t))));
  __builtin_memset((nextSeqStore), (0), ((sizeof(SeqStore_t))));
  do {
  } while (0);
  if (numSplits == 0) {
    size_t cSizeSingleBlock = ZSTD_compressSeqStore_singleBlock(zc, &zc->seqStore, &dRep, &cRep, op, dstCapacity, ip, blockSize, lastBlock, 0);
    do {
      const size_t err_code = (cSizeSingleBlock);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Compressing single block from splitBlock_internal() failed!");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    do {
    } while (0);
    ((void)0);
    ((void)0);
    return cSizeSingleBlock;
  }
  ZSTD_deriveSeqStoreChunk(currSeqStore, &zc->seqStore, 0, partitions[0]);
  for (i = 0; i <= numSplits; ++i) {
    size_t cSizeChunk;
    const U32 lastPartition = (i == numSplits);
    U32 lastBlockEntireSrc = 0;
    size_t srcBytes = ZSTD_countSeqStoreLiteralsBytes(currSeqStore) + ZSTD_countSeqStoreMatchBytes(currSeqStore);
    srcBytesTotal += srcBytes;
    if (lastPartition) {
      srcBytes += blockSize - srcBytesTotal;
      lastBlockEntireSrc = lastBlock;
    } else {
      ZSTD_deriveSeqStoreChunk(nextSeqStore, &zc->seqStore, partitions[i], partitions[i + 1]);
    }
    cSizeChunk = ZSTD_compressSeqStore_singleBlock(zc, currSeqStore, &dRep, &cRep, op, dstCapacity, ip, srcBytes, lastBlockEntireSrc, 1);
    do {
    } while (0);
    do {
      const size_t err_code = (cSizeChunk);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Compressing chunk failed!");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    ip += srcBytes;
    op += cSizeChunk;
    dstCapacity -= cSizeChunk;
    cSize += cSizeChunk;
    *currSeqStore = *nextSeqStore;
    ((void)0);
  }
  __builtin_memcpy((zc->blockState.prevCBlock->rep), (dRep.rep), ((sizeof(Repcodes_t))));
  return cSize;
}

c_fn static size_t ZSTD_compressBlock_splitBlock(ZSTD_CCtx * zc, void * dst, size_t dstCapacity, const void * src, size_t srcSize, U32 lastBlock) {
  U32 nbSeq;
  size_t cSize;
  do {
  } while (0);
  ((void)0);
  {
    const size_t bss = ZSTD_buildSeqStore(zc, src, srcSize);
    do {
      const size_t err_code = (bss);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("ZSTD_buildSeqStore failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    if (bss == ZSTDbss_noCompress) {
      if (zc->blockState.prevCBlock->entropy.fse.offcode_repeatMode == FSE_repeat_valid)
        zc->blockState.prevCBlock->entropy.fse.offcode_repeatMode = FSE_repeat_check;
      do {
        if (zc->seqCollector.collectSequences) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Uncompressible block");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_sequenceProducer_failed);
        }
      } while (0);
      cSize = ZSTD_noCompressBlock(dst, dstCapacity, src, srcSize, lastBlock);
      do {
        const size_t err_code = (cSize);
        if (ERR_isError(err_code)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("ZSTD_noCompressBlock failed");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return err_code;
        }
      } while (0);
      do {
      } while (0);
      return cSize;
    }
    nbSeq = (U32)(zc->seqStore.sequences - zc->seqStore.sequencesStart);
  }
  cSize = ZSTD_compressBlock_splitBlock_internal(zc, dst, dstCapacity, src, srcSize, lastBlock, nbSeq);
  do {
    const size_t err_code = (cSize);
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Splitting blocks failed!");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  return cSize;
}

c_fn static size_t ZSTD_compressBlock_internal(ZSTD_CCtx * zc, void * dst, size_t dstCapacity, const void * src, size_t srcSize, U32 frame) {
  const U32 rleMaxLength = 25;
  size_t cSize;
  const BYTE * ip = (const BYTE *)src;
  BYTE * op = (BYTE *)dst;
  do {
  } while (0);
  {
    const size_t bss = ZSTD_buildSeqStore(zc, src, srcSize);
    do {
      const size_t err_code = (bss);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("ZSTD_buildSeqStore failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    if (bss == ZSTDbss_noCompress) {
      do {
        if (zc->seqCollector.collectSequences) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Uncompressible block");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_sequenceProducer_failed);
        }
      } while (0);
      cSize = 0;
      goto out;
    }
  }
  if (zc->seqCollector.collectSequences) {
    do {
      const size_t err_code = (ZSTD_copyBlockSequences(&zc->seqCollector, ZSTD_getSeqStore(zc), zc->blockState.prevCBlock->rep));
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("copyBlockSequences failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    ZSTD_blockState_confirmRepcodesAndEntropyTables(&zc->blockState);
    return 0;
  }
  cSize = ZSTD_entropyCompressSeqStore(&zc->seqStore, &zc->blockState.prevCBlock->entropy, &zc->blockState.nextCBlock->entropy, &zc->appliedParams, dst, dstCapacity, srcSize, zc->tmpWorkspace, zc->tmpWkspSize, ZSTD_CCtx_get_bmi2(zc));
  if (frame && !zc->isFirstBlock && cSize < rleMaxLength && ZSTD_isRLE(ip, srcSize)) {
    cSize = 1;
    op[0] = ip[0];
  }
  out:
  if (!ERR_isError(cSize) && cSize > 1) {
    ZSTD_blockState_confirmRepcodesAndEntropyTables(&zc->blockState);
  }
  if (zc->blockState.prevCBlock->entropy.fse.offcode_repeatMode == FSE_repeat_valid)
    zc->blockState.prevCBlock->entropy.fse.offcode_repeatMode = FSE_repeat_check;
  return cSize;
}

c_fn static size_t ZSTD_compressBlock_targetCBlockSize_body(ZSTD_CCtx * zc, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const size_t bss, U32 lastBlock) {
  do {
  } while (0);
  if (bss == ZSTDbss_compress) {
    if (!zc->isFirstBlock && ZSTD_maybeRLE(&zc->seqStore) && ZSTD_isRLE((const BYTE *)src, srcSize)) {
      return ZSTD_rleCompressBlock(dst, dstCapacity, *(const BYTE *)src, srcSize, lastBlock);
    }
    {
      const size_t cSize = ZSTD_compressSuperBlock(zc, dst, dstCapacity, src, srcSize, lastBlock);
      if (cSize != ((size_t)-ZSTD_error_dstSize_tooSmall)) {
        const size_t maxCSize = srcSize - ZSTD_minGain(srcSize, zc->appliedParams.cParams.strategy);
        do {
          const size_t err_code = (cSize);
          if (ERR_isError(err_code)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("ZSTD_compressSuperBlock failed");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return err_code;
          }
        } while (0);
        if (cSize != 0 && cSize < maxCSize + ZSTD_blockHeaderSize) {
          ZSTD_blockState_confirmRepcodesAndEntropyTables(&zc->blockState);
          return cSize;
        }
      }
    }
  }
  do {
  } while (0);
  return ZSTD_noCompressBlock(dst, dstCapacity, src, srcSize, lastBlock);
}

c_fn static size_t ZSTD_compressBlock_targetCBlockSize(ZSTD_CCtx * zc, void * dst, size_t dstCapacity, const void * src, size_t srcSize, U32 lastBlock) {
  size_t cSize = 0;
  const size_t bss = ZSTD_buildSeqStore(zc, src, srcSize);
  do {
  } while (0);
  do {
    const size_t err_code = (bss);
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("ZSTD_buildSeqStore failed");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  cSize = ZSTD_compressBlock_targetCBlockSize_body(zc, dst, dstCapacity, src, srcSize, bss, lastBlock);
  do {
    const size_t err_code = (cSize);
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("ZSTD_compressBlock_targetCBlockSize_body failed");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  if (zc->blockState.prevCBlock->entropy.fse.offcode_repeatMode == FSE_repeat_valid)
    zc->blockState.prevCBlock->entropy.fse.offcode_repeatMode = FSE_repeat_check;
  return cSize;
}

c_fn static void ZSTD_overflowCorrectIfNeeded(ZSTD_MatchState_t * ms, ZSTD_cwksp * ws, const ZSTD_CCtx_params * params, const void * ip, const void * iend) {
  const U32 cycleLog = ZSTD_cycleLog(params->cParams.chainLog, params->cParams.strategy);
  const U32 maxDist = (U32)1 << params->cParams.windowLog;
  if (ZSTD_window_needOverflowCorrection(ms->window, cycleLog, maxDist, ms->loadedDictEnd, ip, iend)) {
    const U32 correction = ZSTD_window_correctOverflow(&ms->window, cycleLog, maxDist, ip);
    (void)(sizeof(char [1]));
    (void)(sizeof(char [1]));
    (void)(sizeof(char [1]));
    ZSTD_cwksp_mark_tables_dirty(ws);
    ZSTD_reduceIndex(ms, params, correction);
    ZSTD_cwksp_mark_tables_clean(ws);
    if (ms->nextToUpdate < correction)
      ms->nextToUpdate = 0;
    else
      ms->nextToUpdate -= correction;
    ms->loadedDictEnd = 0;
    ms->dictMatchState = 0;
  }
}

c_fn static size_t ZSTD_optimalBlockSize(ZSTD_CCtx * cctx, const void * src, size_t srcSize, size_t blockSizeMax, int splitLevel, ZSTD_strategy strat, S64 savings) {
  static const int splitLevels[10] = {
    0, 0, 1, 2, 2, 3, 3, 4,
    4, 4
  };
  if (srcSize < 128 * (1 << 10) || blockSizeMax < 128 * (1 << 10))
    return ((srcSize) < (blockSizeMax) ? (srcSize) : (blockSizeMax));
  if (savings < 3) {
    do {
    } while (0);
    return 128 * (1 << 10);
  }
  if (splitLevel == 1)
    return 128 * (1 << 10);
  if (splitLevel == 0) {
    ((void)0);
    splitLevel = splitLevels[strat];
  } else {
    ((void)0);
    splitLevel -= 2;
  }
  return ZSTD_splitBlock(src, blockSizeMax, splitLevel, cctx->tmpWorkspace, cctx->tmpWkspSize);
}

c_fn static size_t ZSTD_compress_frameChunk(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, U32 lastFrameChunk) {
  size_t blockSizeMax = cctx->blockSizeMax;
  size_t remaining = srcSize;
  const BYTE * ip = (const BYTE *)src;
  BYTE *const ostart = (BYTE *)dst;
  BYTE * op = ostart;
  const U32 maxDist = (U32)1 << cctx->appliedParams.cParams.windowLog;
  S64 savings = (S64)cctx->consumedSrcSize - (S64)cctx->producedCSize;
  ((void)0);
  do {
  } while (0);
  if (cctx->appliedParams.fParams.checksumFlag && srcSize)
    ZSTD_XXH64_update(&cctx->xxhState, src, srcSize);
  while (remaining) {
    ZSTD_MatchState_t *const ms = &cctx->blockState.matchState;
    const size_t blockSize = ZSTD_optimalBlockSize(cctx, ip, remaining, blockSizeMax, cctx->appliedParams.preBlockSplitter_level, cctx->appliedParams.cParams.strategy, savings);
    const U32 lastBlock = lastFrameChunk & (blockSize == remaining);
    ((void)0);
    do {
      if (dstCapacity < ZSTD_blockHeaderSize + (1 + 1) + 1) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("not enough space to store compressed block");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dstSize_tooSmall);
      }
    } while (0);
    ZSTD_overflowCorrectIfNeeded(ms, &cctx->workspace, &cctx->appliedParams, ip, ip + blockSize);
    ZSTD_checkDictValidity(&ms->window, ip + blockSize, maxDist, &ms->loadedDictEnd, &ms->dictMatchState);
    ZSTD_window_enforceMaxDist(&ms->window, ip, maxDist, &ms->loadedDictEnd, &ms->dictMatchState);
    if (ms->nextToUpdate < ms->window.lowLimit)
      ms->nextToUpdate = ms->window.lowLimit;
    {
      size_t cSize;
      if (ZSTD_useTargetCBlockSize(&cctx->appliedParams)) {
        cSize = ZSTD_compressBlock_targetCBlockSize(cctx, op, dstCapacity, ip, blockSize, lastBlock);
        do {
          const size_t err_code = (cSize);
          if (ERR_isError(err_code)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("ZSTD_compressBlock_targetCBlockSize failed");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return err_code;
          }
        } while (0);
        ((void)0);
        ((void)0);
      } else
        if (ZSTD_blockSplitterEnabled(&cctx->appliedParams)) {
          cSize = ZSTD_compressBlock_splitBlock(cctx, op, dstCapacity, ip, blockSize, lastBlock);
          do {
            const size_t err_code = (cSize);
            if (ERR_isError(err_code)) {
              do {
              } while (0);
              do {
                if (0) {
                  _force_has_format_string("ZSTD_compressBlock_splitBlock failed");
                }
              } while (0);
              do {
              } while (0);
              do {
              } while (0);
              return err_code;
            }
          } while (0);
          ((void)0);
        } else {
          cSize = ZSTD_compressBlock_internal(cctx, op + ZSTD_blockHeaderSize, dstCapacity - ZSTD_blockHeaderSize, ip, blockSize, 1);
          do {
            const size_t err_code = (cSize);
            if (ERR_isError(err_code)) {
              do {
              } while (0);
              do {
                if (0) {
                  _force_has_format_string("ZSTD_compressBlock_internal failed");
                }
              } while (0);
              do {
              } while (0);
              do {
              } while (0);
              return err_code;
            }
          } while (0);
          if (cSize == 0) {
            cSize = ZSTD_noCompressBlock(op, dstCapacity, ip, blockSize, lastBlock);
            do {
              const size_t err_code = (cSize);
              if (ERR_isError(err_code)) {
                do {
                } while (0);
                do {
                  if (0) {
                    _force_has_format_string("ZSTD_noCompressBlock failed");
                  }
                } while (0);
                do {
                } while (0);
                do {
                } while (0);
                return err_code;
              }
            } while (0);
          } else {
            const U32 cBlockHeader = cSize == 1 ? lastBlock + (((U32)bt_rle) << 1) + (U32)(blockSize << 3) : lastBlock + (((U32)bt_compressed) << 1) + (U32)(cSize << 3);
            MEM_writeLE24(op, cBlockHeader);
            cSize += ZSTD_blockHeaderSize;
          }
        }
      savings += (S64)blockSize - (S64)cSize;
      ip += blockSize;
      ((void)0);
      remaining -= blockSize;
      op += cSize;
      ((void)0);
      dstCapacity -= cSize;
      cctx->isFirstBlock = 0;
      do {
      } while (0);
    }
  }
  if (lastFrameChunk && (op > ostart))
    cctx->stage = ZSTDcs_ending;
  return (size_t)(op - ostart);
}

c_fn static size_t ZSTD_writeFrameHeader(void * dst, size_t dstCapacity, const ZSTD_CCtx_params * params, U64 pledgedSrcSize, U32 dictID) {
  BYTE *const op = (BYTE *)dst;
  const U32 dictIDSizeCodeLength = (dictID > 0) + (dictID >= 256) + (dictID >= 65536);
  const U32 dictIDSizeCode = params->fParams.noDictIDFlag ? 0 : dictIDSizeCodeLength;
  const U32 checksumFlag = params->fParams.checksumFlag > 0;
  const U32 windowSize = (U32)1 << params->cParams.windowLog;
  const U32 singleSegment = params->fParams.contentSizeFlag && (windowSize >= pledgedSrcSize);
  const BYTE windowLogByte = (BYTE)((params->cParams.windowLog - 10) << 3);
  const U32 fcsCode = params->fParams.contentSizeFlag ? (pledgedSrcSize >= 256) + (pledgedSrcSize >= 65536 + 256) + (pledgedSrcSize >= 4294967295U) : 0;
  const BYTE frameHeaderDescriptionByte = (BYTE)(dictIDSizeCode + (checksumFlag << 2) + (singleSegment << 5) + (fcsCode << 6));
  size_t pos = 0;
  ((void)0);
  do {
    if (dstCapacity < 18) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("dst buf is too small to fit worst-case frame header size.");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_dstSize_tooSmall);
    }
  } while (0);
  do {
  } while (0);
  if (params->format == ZSTD_f_zstd1) {
    MEM_writeLE32(dst, 4247762216U);
    pos = 4;
  }
  op[pos++] = frameHeaderDescriptionByte;
  if (!singleSegment)
    op[pos++] = windowLogByte;
  switch (dictIDSizeCode) {
  default:
    ((void)0);
  ;
  ;
  case 0:
    break;
  case 1:
    op[pos] = (BYTE)(dictID);
  pos++;
  break;
  case 2:
    MEM_writeLE16(op + pos, (U16)dictID);
  pos += 2;
  break;
  case 3:
    MEM_writeLE32(op + pos, dictID);
  pos += 4;
  break;
  }
  switch (fcsCode) {
  default:
    ((void)0);
  ;
  ;
  case 0:
    if (singleSegment)
      op[pos++] = (BYTE)(pledgedSrcSize);
  break;
  case 1:
    MEM_writeLE16(op + pos, (U16)(pledgedSrcSize - 256));
  pos += 2;
  break;
  case 2:
    MEM_writeLE32(op + pos, (U32)(pledgedSrcSize));
  pos += 4;
  break;
  case 3:
    MEM_writeLE64(op + pos, (U64)(pledgedSrcSize));
  pos += 8;
  break;
  }
  return pos;
}

c_fn size_t ZSTD_writeSkippableFrame(void * dst, size_t dstCapacity, const void * src, size_t srcSize, unsigned int magicVariant) {
  BYTE * op = (BYTE *)dst;
  do {
    if (dstCapacity < srcSize + 8) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Not enough room for skippable frame");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_dstSize_tooSmall);
    }
  } while (0);
  do {
    if (srcSize > (unsigned int)4294967295U) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Src size too large for skippable frame");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_srcSize_wrong);
    }
  } while (0);
  do {
    if (magicVariant > 15) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Skippable frame magic number variant not supported");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_parameter_outOfBound);
    }
  } while (0);
  MEM_writeLE32(op, (U32)(407710288 + magicVariant));
  MEM_writeLE32(op + 4, (U32)srcSize);
  __builtin_memcpy((op + 8), (src), (srcSize));
  return srcSize + 8;
}

c_fn size_t ZSTD_writeLastEmptyBlock(void * dst, size_t dstCapacity) {
  do {
    if (dstCapacity < ZSTD_blockHeaderSize) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("dst buf is too small to write frame trailer empty block.");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_dstSize_tooSmall);
    }
  } while (0);
  {
    const U32 cBlockHeader24 = 1 + (((U32)bt_raw) << 1);
    MEM_writeLE24(dst, cBlockHeader24);
    return ZSTD_blockHeaderSize;
  }
}

c_fn void ZSTD_referenceExternalSequences(ZSTD_CCtx * cctx, rawSeq * seq, size_t nbSeq) {
  ((void)0);
  ((void)0);
  cctx->externSeqStore.seq = seq;
  cctx->externSeqStore.size = nbSeq;
  cctx->externSeqStore.capacity = nbSeq;
  cctx->externSeqStore.pos = 0;
  cctx->externSeqStore.posInSequence = 0;
}

c_fn static size_t ZSTD_compressContinue_internal(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, U32 frame, U32 lastFrameChunk) {
  ZSTD_MatchState_t *const ms = &cctx->blockState.matchState;
  size_t fhSize = 0;
  do {
  } while (0);
  do {
    if (cctx->stage == ZSTDcs_created) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("missing init (ZSTD_compressBegin)");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_stage_wrong);
    }
  } while (0);
  if (frame && (cctx->stage == ZSTDcs_init)) {
    fhSize = ZSTD_writeFrameHeader(dst, dstCapacity, &cctx->appliedParams, cctx->pledgedSrcSizePlusOne - 1, cctx->dictID);
    do {
      const size_t err_code = (fhSize);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("ZSTD_writeFrameHeader failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    ((void)0);
    dstCapacity -= fhSize;
    dst = (char *)dst + fhSize;
    cctx->stage = ZSTDcs_ongoing;
  }
  if (!srcSize)
    return fhSize;
  if (!ZSTD_window_update(&ms->window, src, srcSize, ms->forceNonContiguous)) {
    ms->forceNonContiguous = 0;
    ms->nextToUpdate = ms->window.dictLimit;
  }
  if (cctx->appliedParams.ldmParams.enableLdm == ZSTD_ps_enable) {
    ZSTD_window_update(&cctx->ldmState.window, src, srcSize, 0);
  }
  if (!frame) {
    ZSTD_overflowCorrectIfNeeded(ms, &cctx->workspace, &cctx->appliedParams, src, (const BYTE *)src + srcSize);
  }
  do {
  } while (0);
  {
    const size_t cSize = frame ? ZSTD_compress_frameChunk(cctx, dst, dstCapacity, src, srcSize, lastFrameChunk) : ZSTD_compressBlock_internal(cctx, dst, dstCapacity, src, srcSize, 0);
    do {
      const size_t err_code = (cSize);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("%s", frame ? "ZSTD_compress_frameChunk failed" : "ZSTD_compressBlock_internal failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    cctx->consumedSrcSize += srcSize;
    cctx->producedCSize += (cSize + fhSize);
    ((void)0);
    if (cctx->pledgedSrcSizePlusOne != 0) {
      (void)(sizeof(char [1]));
      do {
        if (cctx->consumedSrcSize + 1 > cctx->pledgedSrcSizePlusOne) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("error : pledgedSrcSize = %u, while realSrcSize >= %u", (unsigned int)cctx->pledgedSrcSizePlusOne - 1, (unsigned int)cctx->consumedSrcSize);
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_srcSize_wrong);
        }
      } while (0);
    }
    return cSize + fhSize;
  }
}

c_fn size_t ZSTD_compressContinue_public(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize) {
  do {
  } while (0);
  return ZSTD_compressContinue_internal(cctx, dst, dstCapacity, src, srcSize, 1, 0);
}

c_fn size_t ZSTD_compressContinue(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize) {
  return ZSTD_compressContinue_public(cctx, dst, dstCapacity, src, srcSize);
}

c_fn static size_t ZSTD_getBlockSize_deprecated(const ZSTD_CCtx * cctx) {
  const ZSTD_compressionParameters cParams = cctx->appliedParams.cParams;
  ((void)0);
  return ((cctx->appliedParams.maxBlockSize) < ((size_t)1 << cParams.windowLog) ? (cctx->appliedParams.maxBlockSize) : ((size_t)1 << cParams.windowLog));
}

c_fn size_t ZSTD_getBlockSize(const ZSTD_CCtx * cctx) {
  return ZSTD_getBlockSize_deprecated(cctx);
}

c_fn size_t ZSTD_compressBlock_deprecated(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize) {
  do {
  } while (0);
  {
    const size_t blockSizeMax = ZSTD_getBlockSize_deprecated(cctx);
    do {
      if (srcSize > blockSizeMax) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("input is larger than a block");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_srcSize_wrong);
      }
    } while (0);
  }
  return ZSTD_compressContinue_internal(cctx, dst, dstCapacity, src, srcSize, 0, 0);
}

c_fn size_t ZSTD_compressBlock(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_deprecated(cctx, dst, dstCapacity, src, srcSize);
}

c_fn static size_t ZSTD_loadDictionaryContent(ZSTD_MatchState_t * ms, ldmState_t * ls, ZSTD_cwksp * ws, const ZSTD_CCtx_params * params, const void * src, size_t srcSize, ZSTD_dictTableLoadMethod_e dtlm, ZSTD_tableFillPurpose_e tfp) {
  const BYTE * ip = (const BYTE *)src;
  const BYTE *const iend = ip + srcSize;
  const int loadLdmDict = params->ldmParams.enableLdm == ZSTD_ps_enable && ls != 0;
  ZSTD_assertEqualCParams(params->cParams, ms->cParams);
  {
    U32 maxDictSize = (MEM_64bits() ? 3500U * (1 << 20) : 2000U * (1 << 20)) - 2;
    const int CDictTaggedIndices = ZSTD_CDictIndicesAreTagged(&params->cParams);
    if (CDictTaggedIndices && tfp == ZSTD_tfp_forCDict) {
      const U32 shortCacheMaxDictSize = (1U << (32 - 8)) - 2;
      maxDictSize = ((maxDictSize) < (shortCacheMaxDictSize) ? (maxDictSize) : (shortCacheMaxDictSize));
      ((void)0);
    }
    if (srcSize > maxDictSize) {
      ip = iend - maxDictSize;
      src = ip;
      srcSize = maxDictSize;
    }
  }
  if (srcSize > (((U32)-1) - (MEM_64bits() ? 3500U * (1 << 20) : 2000U * (1 << 20)))) {
    ((void)0);
    if (loadLdmDict)
      ((void)0);
  }
  ZSTD_window_update(&ms->window, src, srcSize, 0);
  do {
  } while (0);
  if (loadLdmDict) {
    do {
    } while (0);
    ZSTD_window_update(&ls->window, src, srcSize, 0);
    ls->loadedDictEnd = params->forceWindow ? 0 : (U32)(iend - ls->window.base);
    ZSTD_ldm_fillHashTable(ls, ip, iend, &params->ldmParams);
    do {
    } while (0);
  }
  {
    U32 maxDictSize = 1U << ((((params->cParams.hashLog + 3) > (params->cParams.chainLog + 1) ? (params->cParams.hashLog + 3) : (params->cParams.chainLog + 1))) < (31) ? (((params->cParams.hashLog + 3) > (params->cParams.chainLog + 1) ? (params->cParams.hashLog + 3) : (params->cParams.chainLog + 1))) : (31));
    if (srcSize > maxDictSize) {
      ip = iend - maxDictSize;
      src = ip;
      srcSize = maxDictSize;
    }
  }
  ms->nextToUpdate = (U32)(ip - ms->window.base);
  ms->loadedDictEnd = params->forceWindow ? 0 : (U32)(iend - ms->window.base);
  ms->forceNonContiguous = params->deterministicRefPrefix;
  if (srcSize <= 8)
    return 0;
  ZSTD_overflowCorrectIfNeeded(ms, ws, params, ip, iend);
  switch (params->cParams.strategy) {
  case ZSTD_fast:
    ZSTD_fillHashTable(ms, iend, dtlm, tfp);
  break;
  case ZSTD_dfast:
    ZSTD_fillDoubleHashTable(ms, iend, dtlm, tfp);
  break;
  case ZSTD_greedy:
  case ZSTD_lazy:
  case ZSTD_lazy2:
    ((void)0);
  if (ms->dedicatedDictSearch) {
    ((void)0);
    ZSTD_dedicatedDictSearch_lazy_loadDictionary(ms, iend - 8);
  } else {
    ((void)0);
    if (params->useRowMatchFinder == ZSTD_ps_enable) {
      const size_t tagTableSize = ((size_t)1 << params->cParams.hashLog);
      __builtin_memset((ms->tagTable), (0), (tagTableSize));
      ZSTD_row_update(ms, iend - 8);
      do {
      } while (0);
    } else {
      ZSTD_insertAndFindFirstIndex(ms, iend - 8);
      do {
      } while (0);
    }
  }
  break;
  case ZSTD_btlazy2:
  case ZSTD_btopt:
  case ZSTD_btultra:
  case ZSTD_btultra2:
    ((void)0);
  do {
  } while (0);
  ZSTD_updateTree(ms, iend - 8, iend);
  break;
  default:
    ((void)0);
  }
  ms->nextToUpdate = (U32)(iend - ms->window.base);
  return 0;
}

c_fn static FSE_repeat ZSTD_dictNCountRepeat(short * normalizedCounter, unsigned int dictMaxSymbolValue, unsigned int maxSymbolValue) {
  U32 s;
  if (dictMaxSymbolValue < maxSymbolValue) {
    return FSE_repeat_check;
  }
  for (s = 0; s <= maxSymbolValue; ++s) {
    if (normalizedCounter[s] == 0) {
      return FSE_repeat_check;
    }
  }
  return FSE_repeat_valid;
}

c_fn size_t ZSTD_loadCEntropy(ZSTD_compressedBlockState_t * bs, void * workspace, const void *const dict, size_t dictSize) {
  short offcodeNCount[32];
  unsigned int offcodeMaxValue = 31;
  const BYTE * dictPtr = (const BYTE *)dict;
  const BYTE *const dictEnd = dictPtr + dictSize;
  dictPtr += 8;
  bs->entropy.huf.repeatMode = HUF_repeat_check;
  {
    unsigned int maxSymbolValue = 255;
    unsigned int hasZeroWeights = 1;
    const size_t hufHeaderSize = HUF_readCTable((HUF_CElt *)bs->entropy.huf.CTable, &maxSymbolValue, dictPtr, (size_t)(dictEnd - dictPtr), &hasZeroWeights);
    if (!hasZeroWeights && maxSymbolValue == 255)
      bs->entropy.huf.repeatMode = HUF_repeat_valid;
    do {
      if (ERR_isError(hufHeaderSize)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dictionary_corrupted);
      }
    } while (0);
    dictPtr += hufHeaderSize;
  }
  {
    unsigned int offcodeLog;
    const size_t offcodeHeaderSize = FSE_readNCount(offcodeNCount, &offcodeMaxValue, &offcodeLog, dictPtr, (size_t)(dictEnd - dictPtr));
    do {
      if (ERR_isError(offcodeHeaderSize)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dictionary_corrupted);
      }
    } while (0);
    do {
      if (offcodeLog > 8) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dictionary_corrupted);
      }
    } while (0);
    do {
      if (ERR_isError(FSE_buildCTable_wksp(bs->entropy.fse.offcodeCTable, offcodeNCount, 31, offcodeLog, workspace, ((8 << 10) + 512)))) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dictionary_corrupted);
      }
    } while (0);
    dictPtr += offcodeHeaderSize;
  }
  {
    short matchlengthNCount[53];
    unsigned int matchlengthMaxValue = 52;
    unsigned int matchlengthLog;
    const size_t matchlengthHeaderSize = FSE_readNCount(matchlengthNCount, &matchlengthMaxValue, &matchlengthLog, dictPtr, (size_t)(dictEnd - dictPtr));
    do {
      if (ERR_isError(matchlengthHeaderSize)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dictionary_corrupted);
      }
    } while (0);
    do {
      if (matchlengthLog > 9) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dictionary_corrupted);
      }
    } while (0);
    do {
      if (ERR_isError(FSE_buildCTable_wksp(bs->entropy.fse.matchlengthCTable, matchlengthNCount, 52, matchlengthLog, workspace, ((8 << 10) + 512)))) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dictionary_corrupted);
      }
    } while (0);
    bs->entropy.fse.matchlength_repeatMode = ZSTD_dictNCountRepeat(matchlengthNCount, matchlengthMaxValue, 52);
    dictPtr += matchlengthHeaderSize;
  }
  {
    short litlengthNCount[36];
    unsigned int litlengthMaxValue = 35;
    unsigned int litlengthLog;
    const size_t litlengthHeaderSize = FSE_readNCount(litlengthNCount, &litlengthMaxValue, &litlengthLog, dictPtr, (size_t)(dictEnd - dictPtr));
    do {
      if (ERR_isError(litlengthHeaderSize)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dictionary_corrupted);
      }
    } while (0);
    do {
      if (litlengthLog > 9) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dictionary_corrupted);
      }
    } while (0);
    do {
      if (ERR_isError(FSE_buildCTable_wksp(bs->entropy.fse.litlengthCTable, litlengthNCount, 35, litlengthLog, workspace, ((8 << 10) + 512)))) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dictionary_corrupted);
      }
    } while (0);
    bs->entropy.fse.litlength_repeatMode = ZSTD_dictNCountRepeat(litlengthNCount, litlengthMaxValue, 35);
    dictPtr += litlengthHeaderSize;
  }
  do {
    if (dictPtr + 12 > dictEnd) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_dictionary_corrupted);
    }
  } while (0);
  bs->rep[0] = MEM_readLE32(dictPtr + 0);
  bs->rep[1] = MEM_readLE32(dictPtr + 4);
  bs->rep[2] = MEM_readLE32(dictPtr + 8);
  dictPtr += 12;
  {
    const size_t dictContentSize = (size_t)(dictEnd - dictPtr);
    U32 offcodeMax = 31;
    if (dictContentSize <= ((U32)-1) - 128 * (1 << 10)) {
      const U32 maxOffset = (U32)dictContentSize + 128 * (1 << 10);
      offcodeMax = ZSTD_highbit32(maxOffset);
    }
    bs->entropy.fse.offcode_repeatMode = ZSTD_dictNCountRepeat(offcodeNCount, offcodeMaxValue, ((offcodeMax) < (31) ? (offcodeMax) : (31)));
    do {
      const size_t err_code = (ZSTD_checkDictionaryRepCodes(bs->rep, dictContentSize));
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
  }
  return (size_t)(dictPtr - (const BYTE *)dict);
}

c_fn static size_t ZSTD_loadZstdDictionary(ZSTD_compressedBlockState_t * bs, ZSTD_MatchState_t * ms, ZSTD_cwksp * ws, const ZSTD_CCtx_params * params, const void * dict, size_t dictSize, ZSTD_dictTableLoadMethod_e dtlm, ZSTD_tableFillPurpose_e tfp, void * workspace, U32 * dictIDPtr) {
  const BYTE * dictPtr = (const BYTE *)dict;
  const BYTE *const dictEnd = dictPtr + dictSize;
  U32 dictID;
  size_t eSize;
  (void)(sizeof(char [1]));
  ((void)0);
  ((void)0);
  dictID = params->fParams.noDictIDFlag ? 0 : MEM_readLE32(dictPtr + 4);
  eSize = ZSTD_loadCEntropy(bs, workspace, dict, dictSize);
  do {
    const size_t err_code = (eSize);
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("ZSTD_loadCEntropy failed");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  dictPtr += eSize;
  {
    const size_t dictContentSize = (size_t)(dictEnd - dictPtr);
    do {
      const size_t err_code = (ZSTD_loadDictionaryContent(ms, 0, ws, params, dictPtr, dictContentSize, dtlm, tfp));
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
  }
  if (tfp == ZSTD_tfp_forCDict) {
    const U32 loadedDictSize = (U32)(ms->window.nextSrc - ms->window.base) - ms->window.lowLimit;
    ((void)0);
    do {
      const size_t err_code = (ZSTD_checkDictionaryRepCodes(bs->rep, loadedDictSize));
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
  }
  *dictIDPtr = dictID;
  return 0;
}

c_fn static size_t ZSTD_compress_insertDictionary(ZSTD_compressedBlockState_t * bs, ZSTD_MatchState_t * ms, ldmState_t * ls, ZSTD_cwksp * ws, const ZSTD_CCtx_params * params, const void * dict, size_t dictSize, ZSTD_dictContentType_e dictContentType, ZSTD_dictTableLoadMethod_e dtlm, ZSTD_tableFillPurpose_e tfp, void * workspace, U32 * dictIDPtr) {
  do {
  } while (0);
  *dictIDPtr = 0;
  if ((dict == 0) || (dictSize < 8)) {
    do {
      if (dictContentType == ZSTD_dct_fullDict) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dictionary_wrong);
      }
    } while (0);
    return 0;
  }
  ZSTD_reset_compressedBlockState(bs);
  if (dictContentType == ZSTD_dct_rawContent)
    return ZSTD_loadDictionaryContent(ms, ls, ws, params, dict, dictSize, dtlm, tfp);
  if (MEM_readLE32(dict) != 3962610743U) {
    if (dictContentType == ZSTD_dct_auto) {
      do {
      } while (0);
      return ZSTD_loadDictionaryContent(ms, ls, ws, params, dict, dictSize, dtlm, tfp);
    }
    do {
      if (dictContentType == ZSTD_dct_fullDict) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dictionary_wrong);
      }
    } while (0);
    ((void)0);
  }
  return ZSTD_loadZstdDictionary(bs, ms, ws, params, dict, dictSize, dtlm, tfp, workspace, dictIDPtr);
}

c_fn static size_t ZSTD_compressBegin_internal(ZSTD_CCtx * cctx, const void * dict, size_t dictSize, ZSTD_dictContentType_e dictContentType, ZSTD_dictTableLoadMethod_e dtlm, const ZSTD_CDict * cdict, const ZSTD_CCtx_params * params, U64 pledgedSrcSize, ZSTD_buffered_policy_e zbuff) {
  const size_t dictContentSize = cdict ? cdict->dictContentSize : dictSize;
  cctx->traceCtx = (ZSTD_trace_compress_begin != 0) ? ZSTD_trace_compress_begin(cctx) : 0;
  do {
  } while (0);
  ((void)0);
  ((void)0);
  if ((cdict) && (cdict->dictContentSize > 0) && (pledgedSrcSize < (128 * (1 << 10)) || pledgedSrcSize < cdict->dictContentSize * (6ULL) || pledgedSrcSize == (0ULL - 1) || cdict->compressionLevel == 0) && (params->attachDictPref != ZSTD_dictForceLoad)) {
    return ZSTD_resetCCtx_usingCDict(cctx, cdict, params, pledgedSrcSize, zbuff);
  }
  do {
    const size_t err_code = (ZSTD_resetCCtx_internal(cctx, params, pledgedSrcSize, dictContentSize, ZSTDcrp_makeClean, zbuff));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  {
    U32 dictID = 0;
    const size_t dictStatus = cdict ? ZSTD_compress_insertDictionary(cctx->blockState.prevCBlock, &cctx->blockState.matchState, &cctx->ldmState, &cctx->workspace, &cctx->appliedParams, cdict->dictContent, cdict->dictContentSize, cdict->dictContentType, dtlm, ZSTD_tfp_forCCtx, cctx->tmpWorkspace, &dictID) : ZSTD_compress_insertDictionary(cctx->blockState.prevCBlock, &cctx->blockState.matchState, &cctx->ldmState, &cctx->workspace, &cctx->appliedParams, dict, dictSize, dictContentType, dtlm, ZSTD_tfp_forCCtx, cctx->tmpWorkspace, &dictID);
    do {
      const size_t err_code = (dictStatus);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("ZSTD_compress_insertDictionary failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    cctx->dictID = dictID;
    cctx->dictContentSize = dictContentSize;
  }
  return 0;
}

c_fn size_t ZSTD_compressBegin_advanced_internal(ZSTD_CCtx * cctx, const void * dict, size_t dictSize, ZSTD_dictContentType_e dictContentType, ZSTD_dictTableLoadMethod_e dtlm, const ZSTD_CDict * cdict, const ZSTD_CCtx_params * params, unsigned long long pledgedSrcSize) {
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_checkCParams(params->cParams));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  return ZSTD_compressBegin_internal(cctx, dict, dictSize, dictContentType, dtlm, cdict, params, pledgedSrcSize, ZSTDb_not_buffered);
}

c_fn size_t ZSTD_compressBegin_advanced(ZSTD_CCtx * cctx, const void * dict, size_t dictSize, ZSTD_parameters params, unsigned long long pledgedSrcSize) {
  ZSTD_CCtx_params cctxParams;
  ZSTD_CCtxParams_init_internal(&cctxParams, &params, 0);
  return ZSTD_compressBegin_advanced_internal(cctx, dict, dictSize, ZSTD_dct_auto, ZSTD_dtlm_fast, 0, &cctxParams, pledgedSrcSize);
}

c_fn static size_t ZSTD_compressBegin_usingDict_deprecated(ZSTD_CCtx * cctx, const void * dict, size_t dictSize, int compressionLevel) {
  ZSTD_CCtx_params cctxParams;
  {
    const ZSTD_parameters params = ZSTD_getParams_internal(compressionLevel, (0ULL - 1), dictSize, ZSTD_cpm_noAttachDict);
    ZSTD_CCtxParams_init_internal(&cctxParams, &params, (compressionLevel == 0) ? 3 : compressionLevel);
  }
  do {
  } while (0);
  return ZSTD_compressBegin_internal(cctx, dict, dictSize, ZSTD_dct_auto, ZSTD_dtlm_fast, 0, &cctxParams, (0ULL - 1), ZSTDb_not_buffered);
}

c_fn size_t ZSTD_compressBegin_usingDict(ZSTD_CCtx * cctx, const void * dict, size_t dictSize, int compressionLevel) {
  return ZSTD_compressBegin_usingDict_deprecated(cctx, dict, dictSize, compressionLevel);
}

c_fn size_t ZSTD_compressBegin(ZSTD_CCtx * cctx, int compressionLevel) {
  return ZSTD_compressBegin_usingDict_deprecated(cctx, 0, 0, compressionLevel);
}

c_fn static size_t ZSTD_writeEpilogue(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity) {
  BYTE *const ostart = (BYTE *)dst;
  BYTE * op = ostart;
  do {
  } while (0);
  do {
    if (cctx->stage == ZSTDcs_created) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("init missing");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_stage_wrong);
    }
  } while (0);
  if (cctx->stage == ZSTDcs_init) {
    size_t fhSize = ZSTD_writeFrameHeader(dst, dstCapacity, &cctx->appliedParams, 0, 0);
    do {
      const size_t err_code = (fhSize);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("ZSTD_writeFrameHeader failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    dstCapacity -= fhSize;
    op += fhSize;
    cctx->stage = ZSTDcs_ongoing;
  }
  if (cctx->stage != ZSTDcs_ending) {
    const U32 cBlockHeader24 = 1 + (((U32)bt_raw) << 1) + 0;
    (void)(sizeof(char [1]));
    do {
      if (dstCapacity < 3) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("no room for epilogue");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dstSize_tooSmall);
      }
    } while (0);
    MEM_writeLE24(op, cBlockHeader24);
    op += ZSTD_blockHeaderSize;
    dstCapacity -= ZSTD_blockHeaderSize;
  }
  if (cctx->appliedParams.fParams.checksumFlag) {
    const U32 checksum = (U32)ZSTD_XXH64_digest(&cctx->xxhState);
    do {
      if (dstCapacity < 4) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("no room for checksum");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dstSize_tooSmall);
      }
    } while (0);
    do {
    } while (0);
    MEM_writeLE32(op, checksum);
    op += 4;
  }
  cctx->stage = ZSTDcs_created;
  return (size_t)(op - ostart);
}

c_fn void ZSTD_CCtx_trace(ZSTD_CCtx * cctx, size_t extraCSize) {
  if (cctx->traceCtx && ZSTD_trace_compress_end != 0) {
    const int streaming = cctx->inBuffSize > 0 || cctx->outBuffSize > 0 || cctx->appliedParams.nbWorkers > 0;
    ZSTD_Trace trace;
    __builtin_memset((&trace), (0), ((sizeof((trace)))));
    trace.version = (1 * 100 * 100 + 6 * 100 + 0);
    trace.streaming = streaming;
    trace.dictionaryID = cctx->dictID;
    trace.dictionarySize = cctx->dictContentSize;
    trace.uncompressedSize = cctx->consumedSrcSize;
    trace.compressedSize = cctx->producedCSize + extraCSize;
    trace.params = &cctx->appliedParams;
    trace.cctx = cctx;
    ZSTD_trace_compress_end(cctx->traceCtx, &trace);
  }
  cctx->traceCtx = 0;
}

c_fn size_t ZSTD_compressEnd_public(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize) {
  size_t endResult;
  const size_t cSize = ZSTD_compressContinue_internal(cctx, dst, dstCapacity, src, srcSize, 1, 1);
  do {
    const size_t err_code = (cSize);
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("ZSTD_compressContinue_internal failed");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  endResult = ZSTD_writeEpilogue(cctx, (char *)dst + cSize, dstCapacity - cSize);
  do {
    const size_t err_code = (endResult);
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("ZSTD_writeEpilogue failed");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  ((void)0);
  if (cctx->pledgedSrcSizePlusOne != 0) {
    (void)(sizeof(char [1]));
    do {
    } while (0);
    do {
      if (cctx->pledgedSrcSizePlusOne != cctx->consumedSrcSize + 1) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("error : pledgedSrcSize = %u, while realSrcSize = %u", (unsigned int)cctx->pledgedSrcSizePlusOne - 1, (unsigned int)cctx->consumedSrcSize);
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_srcSize_wrong);
      }
    } while (0);
  }
  ZSTD_CCtx_trace(cctx, endResult);
  return cSize + endResult;
}

c_fn size_t ZSTD_compressEnd(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize) {
  return ZSTD_compressEnd_public(cctx, dst, dstCapacity, src, srcSize);
}

c_fn size_t ZSTD_compress_advanced(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const void * dict, size_t dictSize, ZSTD_parameters params) {
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_checkCParams(params.cParams));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  ZSTD_CCtxParams_init_internal(&cctx->simpleApiParams, &params, 0);
  return ZSTD_compress_advanced_internal(cctx, dst, dstCapacity, src, srcSize, dict, dictSize, &cctx->simpleApiParams);
}

c_fn size_t ZSTD_compress_advanced_internal(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const void * dict, size_t dictSize, const ZSTD_CCtx_params * params) {
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_compressBegin_internal(cctx, dict, dictSize, ZSTD_dct_auto, ZSTD_dtlm_fast, 0, params, srcSize, ZSTDb_not_buffered));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  return ZSTD_compressEnd_public(cctx, dst, dstCapacity, src, srcSize);
}

c_fn size_t ZSTD_compress_usingDict(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const void * dict, size_t dictSize, int compressionLevel) {
  {
    const ZSTD_parameters params = ZSTD_getParams_internal(compressionLevel, srcSize, dict ? dictSize : 0, ZSTD_cpm_noAttachDict);
    ((void)0);
    ZSTD_CCtxParams_init_internal(&cctx->simpleApiParams, &params, (compressionLevel == 0) ? 3 : compressionLevel);
  }
  do {
  } while (0);
  return ZSTD_compress_advanced_internal(cctx, dst, dstCapacity, src, srcSize, dict, dictSize, &cctx->simpleApiParams);
}

c_fn size_t ZSTD_compressCCtx(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, int compressionLevel) {
  do {
  } while (0);
  ((void)0);
  return ZSTD_compress_usingDict(cctx, dst, dstCapacity, src, srcSize, 0, 0, compressionLevel);
}

c_fn size_t ZSTD_compress(void * dst, size_t dstCapacity, const void * src, size_t srcSize, int compressionLevel) {
  size_t result;
  ZSTD_CCtx ctxBody;
  ZSTD_initCCtx(&ctxBody, ZSTD_defaultCMem);
  result = ZSTD_compressCCtx(&ctxBody, dst, dstCapacity, src, srcSize, compressionLevel);
  ZSTD_freeCCtxContent(&ctxBody);
  return result;
}

c_fn static size_t ZSTD_estimateCDictSize_internal(size_t dictSize, size_t matchStateSize, ZSTD_dictLoadMethod_e dictLoadMethod) {
  const size_t baseSize = ZSTD_cwksp_alloc_size((sizeof(ZSTD_CDict))) + ZSTD_cwksp_alloc_size(((8 << 10) + 512)) + matchStateSize;
  if (dictLoadMethod == ZSTD_dlm_byRef)
    return baseSize;
  {
    const size_t alignedDictSize = ZSTD_cwksp_align(dictSize, (sizeof(void *)));
    const size_t dictAllocSize = ZSTD_cwksp_alloc_size(alignedDictSize);
    do {
      if (alignedDictSize < dictSize || dictAllocSize < alignedDictSize) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("CDict size overflow");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_memory_allocation);
      }
    } while (0);
    do {
      if (dictAllocSize > (size_t)-1 - baseSize) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("CDict workspace size overflow");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_memory_allocation);
      }
    } while (0);
    return baseSize + dictAllocSize;
  }
}

c_fn size_t ZSTD_estimateCDictSize_advanced(size_t dictSize, ZSTD_compressionParameters cParams, ZSTD_dictLoadMethod_e dictLoadMethod) {
  do {
  } while (0);
  return ZSTD_estimateCDictSize_internal(dictSize, ZSTD_sizeof_matchState(&cParams, ZSTD_resolveRowMatchFinderMode(ZSTD_ps_auto, &cParams), 1, 0), dictLoadMethod);
}

c_fn size_t ZSTD_estimateCDictSize(size_t dictSize, int compressionLevel) {
  const ZSTD_compressionParameters cParams = ZSTD_getCParams_internal(compressionLevel, (0ULL - 1), dictSize, ZSTD_cpm_createCDict);
  return ZSTD_estimateCDictSize_advanced(dictSize, cParams, ZSTD_dlm_byCopy);
}

c_fn size_t ZSTD_sizeof_CDict(const ZSTD_CDict * cdict) {
  if (cdict == 0)
    return 0;
  do {
  } while (0);
  return (cdict->workspace.workspace == cdict ? 0 : (sizeof((*cdict)))) + ZSTD_cwksp_sizeof(&cdict->workspace);
}

c_fn static size_t ZSTD_initCDict_internal(ZSTD_CDict * cdict, const void * dictBuffer, size_t dictSize, ZSTD_dictLoadMethod_e dictLoadMethod, ZSTD_dictContentType_e dictContentType, ZSTD_CCtx_params params) {
  do {
  } while (0);
  ((void)0);
  cdict->matchState.cParams = params.cParams;
  cdict->matchState.dedicatedDictSearch = params.enableDedicatedDictSearch;
  if ((dictLoadMethod == ZSTD_dlm_byRef) || (!dictBuffer) || (!dictSize)) {
    cdict->dictContent = dictBuffer;
  } else {
    void * internalBuffer = ZSTD_cwksp_reserve_object(&cdict->workspace, ZSTD_cwksp_align(dictSize, (sizeof(void *))));
    do {
      if (!internalBuffer) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("NULL pointer!");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_memory_allocation);
      }
    } while (0);
    cdict->dictContent = internalBuffer;
    __builtin_memcpy((internalBuffer), (dictBuffer), (dictSize));
  }
  cdict->dictContentSize = dictSize;
  cdict->dictContentType = dictContentType;
  cdict->entropyWorkspace = (U32 *)ZSTD_cwksp_reserve_object(&cdict->workspace, ((8 << 10) + 512));
  ZSTD_reset_compressedBlockState(&cdict->cBlockState);
  do {
    const size_t err_code = (ZSTD_reset_matchState(&cdict->matchState, &cdict->workspace, &params.cParams, params.useRowMatchFinder, ZSTDcrp_makeClean, ZSTDirp_reset, ZSTD_resetTarget_CDict));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  {
    params.compressionLevel = 3;
    params.fParams.contentSizeFlag = 1;
    {
      U32 dictID = 0;
      const size_t dictStatus = ZSTD_compress_insertDictionary(&cdict->cBlockState, &cdict->matchState, 0, &cdict->workspace, &params, cdict->dictContent, cdict->dictContentSize, dictContentType, ZSTD_dtlm_full, ZSTD_tfp_forCDict, cdict->entropyWorkspace, &dictID);
      do {
        const size_t err_code = (dictStatus);
        if (ERR_isError(err_code)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("ZSTD_compress_insertDictionary failed");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return err_code;
        }
      } while (0);
      cdict->dictID = dictID;
    }
  }
  return 0;
}

c_fn static ZSTD_CDict * ZSTD_createCDict_advanced_internal(size_t dictSize, ZSTD_dictLoadMethod_e dictLoadMethod, ZSTD_compressionParameters cParams, ZSTD_ParamSwitch_e useRowMatchFinder, int enableDedicatedDictSearch, ZSTD_customMem customMem) {
  if ((!customMem.customAlloc) ^ (!customMem.customFree))
    return 0;
  do {
  } while (0);
  {
    const size_t workspaceSize = ZSTD_estimateCDictSize_internal(dictSize, ZSTD_sizeof_matchState(&cParams, useRowMatchFinder, enableDedicatedDictSearch, 0), dictLoadMethod);
    void * workspace;
    ZSTD_cwksp ws;
    ZSTD_CDict * cdict;
    if (ERR_isError(workspaceSize))
      return 0;
    workspace = ZSTD_customMalloc(workspaceSize, customMem);
    if (!workspace) {
      ZSTD_customFree(workspace, customMem);
      return 0;
    }
    ZSTD_cwksp_init(&ws, workspace, workspaceSize, ZSTD_cwksp_dynamic_alloc);
    cdict = (ZSTD_CDict *)ZSTD_cwksp_reserve_object(&ws, (sizeof(ZSTD_CDict)));
    ((void)0);
    ZSTD_cwksp_move(&cdict->workspace, &ws);
    cdict->customMem = customMem;
    cdict->compressionLevel = 0;
    cdict->useRowMatchFinder = useRowMatchFinder;
    return cdict;
  }
}

c_fn ZSTD_CDict * ZSTD_createCDict_advanced(const void * dictBuffer, size_t dictSize, ZSTD_dictLoadMethod_e dictLoadMethod, ZSTD_dictContentType_e dictContentType, ZSTD_compressionParameters cParams, ZSTD_customMem customMem) {
  ZSTD_CCtx_params cctxParams;
  __builtin_memset((&cctxParams), (0), ((sizeof((cctxParams)))));
  do {
  } while (0);
  ZSTD_CCtxParams_init(&cctxParams, 0);
  cctxParams.cParams = cParams;
  cctxParams.customMem = customMem;
  return ZSTD_createCDict_advanced2(dictBuffer, dictSize, dictLoadMethod, dictContentType, &cctxParams, customMem);
}

c_fn static size_t ZSTD_createCDict_advanced2_internal(ZSTD_CDict * * cdictPtr, const void * dict, size_t dictSize, ZSTD_dictLoadMethod_e dictLoadMethod, ZSTD_dictContentType_e dictContentType, const ZSTD_CCtx_params * originalCctxParams, ZSTD_customMem customMem) {
  ZSTD_CCtx_params cctxParams = *originalCctxParams;
  ZSTD_compressionParameters cParams;
  ZSTD_CDict * cdict;
  *cdictPtr = 0;
  do {
  } while (0);
  do {
    if ((!customMem.customAlloc) ^ (!customMem.customFree)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Invalid custom allocator");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_parameter_combination_unsupported);
    }
  } while (0);
  if (cctxParams.enableDedicatedDictSearch) {
    cParams = ZSTD_dedicatedDictSearch_getCParams(cctxParams.compressionLevel, dictSize);
    ZSTD_overrideCParams(&cParams, &cctxParams.cParams);
  } else {
    cParams = ZSTD_getCParamsFromCCtxParams(&cctxParams, (0ULL - 1), dictSize, ZSTD_cpm_createCDict);
  }
  if (!ZSTD_dedicatedDictSearch_isSupported(&cParams)) {
    cctxParams.enableDedicatedDictSearch = 0;
    cParams = ZSTD_getCParamsFromCCtxParams(&cctxParams, (0ULL - 1), dictSize, ZSTD_cpm_createCDict);
  }
  do {
  } while (0);
  cctxParams.cParams = cParams;
  cctxParams.useRowMatchFinder = ZSTD_resolveRowMatchFinderMode(cctxParams.useRowMatchFinder, &cParams);
  cdict = ZSTD_createCDict_advanced_internal(dictSize, dictLoadMethod, cctxParams.cParams, cctxParams.useRowMatchFinder, cctxParams.enableDedicatedDictSearch, customMem);
  do {
    if (!cdict) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Could not allocate CDict");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_memory_allocation);
    }
  } while (0);
  {
    const size_t err = ZSTD_initCDict_internal(cdict, dict, dictSize, dictLoadMethod, dictContentType, cctxParams);
    if (ERR_isError(err)) {
      ZSTD_freeCDict(cdict);
      return err;
    }
  }
  *cdictPtr = cdict;
  return 0;
}

c_fn ZSTD_CDict * ZSTD_createCDict_advanced2(const void * dict, size_t dictSize, ZSTD_dictLoadMethod_e dictLoadMethod, ZSTD_dictContentType_e dictContentType, const ZSTD_CCtx_params * originalCctxParams, ZSTD_customMem customMem) {
  ZSTD_CDict * cdict;
  const size_t err = ZSTD_createCDict_advanced2_internal(&cdict, dict, dictSize, dictLoadMethod, dictContentType, originalCctxParams, customMem);
  if (ERR_isError(err))
    return 0;
  return cdict;
}

c_fn ZSTD_CDict * ZSTD_createCDict(const void * dict, size_t dictSize, int compressionLevel) {
  ZSTD_compressionParameters cParams = ZSTD_getCParams_internal(compressionLevel, (0ULL - 1), dictSize, ZSTD_cpm_createCDict);
  ZSTD_CDict *const cdict = ZSTD_createCDict_advanced(dict, dictSize, ZSTD_dlm_byCopy, ZSTD_dct_auto, cParams, ZSTD_defaultCMem);
  if (cdict)
    cdict->compressionLevel = (compressionLevel == 0) ? 3 : compressionLevel;
  return cdict;
}

c_fn ZSTD_CDict * ZSTD_createCDict_byReference(const void * dict, size_t dictSize, int compressionLevel) {
  ZSTD_compressionParameters cParams = ZSTD_getCParams_internal(compressionLevel, (0ULL - 1), dictSize, ZSTD_cpm_createCDict);
  ZSTD_CDict *const cdict = ZSTD_createCDict_advanced(dict, dictSize, ZSTD_dlm_byRef, ZSTD_dct_auto, cParams, ZSTD_defaultCMem);
  if (cdict)
    cdict->compressionLevel = (compressionLevel == 0) ? 3 : compressionLevel;
  return cdict;
}

c_fn size_t ZSTD_freeCDict(ZSTD_CDict * cdict) {
  if (cdict == 0)
    return 0;
  {
    const ZSTD_customMem cMem = cdict->customMem;
    int cdictInWorkspace = ZSTD_cwksp_owns_buffer(&cdict->workspace, cdict);
    ZSTD_cwksp_free(&cdict->workspace, cMem);
    if (!cdictInWorkspace) {
      ZSTD_customFree(cdict, cMem);
    }
    return 0;
  }
}

c_fn const ZSTD_CDict * ZSTD_initStaticCDict(void * workspace, size_t workspaceSize, const void * dict, size_t dictSize, ZSTD_dictLoadMethod_e dictLoadMethod, ZSTD_dictContentType_e dictContentType, ZSTD_compressionParameters cParams) {
  const ZSTD_ParamSwitch_e useRowMatchFinder = ZSTD_resolveRowMatchFinderMode(ZSTD_ps_auto, &cParams);
  const size_t matchStateSize = ZSTD_sizeof_matchState(&cParams, useRowMatchFinder, 1, 0);
  const size_t neededSize = ZSTD_estimateCDictSize_internal(dictSize, matchStateSize, dictLoadMethod);
  ZSTD_CDict * cdict;
  ZSTD_CCtx_params params;
  do {
  } while (0);
  if ((size_t)workspace & 7)
    return 0;
  if (ERR_isError(neededSize) || workspaceSize < neededSize)
    return 0;
  {
    ZSTD_cwksp ws;
    ZSTD_cwksp_init(&ws, workspace, workspaceSize, ZSTD_cwksp_static_alloc);
    cdict = (ZSTD_CDict *)ZSTD_cwksp_reserve_object(&ws, (sizeof(ZSTD_CDict)));
    if (cdict == 0)
      return 0;
    ZSTD_cwksp_move(&cdict->workspace, &ws);
  }
  ZSTD_CCtxParams_init(&params, 0);
  params.cParams = cParams;
  params.useRowMatchFinder = useRowMatchFinder;
  cdict->useRowMatchFinder = useRowMatchFinder;
  cdict->compressionLevel = 0;
  if (ERR_isError(ZSTD_initCDict_internal(cdict, dict, dictSize, dictLoadMethod, dictContentType, params)))
    return 0;
  return cdict;
}

c_fn ZSTD_compressionParameters ZSTD_getCParamsFromCDict(const ZSTD_CDict * cdict) {
  ((void)0);
  return cdict->matchState.cParams;
}

c_fn unsigned int ZSTD_getDictID_fromCDict(const ZSTD_CDict * cdict) {
  if (cdict == 0)
    return 0;
  return cdict->dictID;
}

c_fn static size_t ZSTD_compressBegin_usingCDict_internal(ZSTD_CCtx *const cctx, const ZSTD_CDict *const cdict, const ZSTD_frameParameters fParams, const unsigned long long pledgedSrcSize) {
  ZSTD_CCtx_params cctxParams;
  do {
  } while (0);
  do {
    if (cdict == 0) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("NULL pointer!");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_dictionary_wrong);
    }
  } while (0);
  {
    ZSTD_parameters params;
    params.fParams = fParams;
    params.cParams = (pledgedSrcSize < (128 * (1 << 10)) || pledgedSrcSize < cdict->dictContentSize * (6ULL) || pledgedSrcSize == (0ULL - 1) || cdict->compressionLevel == 0) ? ZSTD_getCParamsFromCDict(cdict) : ZSTD_getCParams(cdict->compressionLevel, pledgedSrcSize, cdict->dictContentSize);
    ZSTD_CCtxParams_init_internal(&cctxParams, &params, cdict->compressionLevel);
  }
  if (pledgedSrcSize != (0ULL - 1)) {
    const U32 limitedSrcSize = (U32)((pledgedSrcSize) < (1U << 19) ? (pledgedSrcSize) : (1U << 19));
    const U32 limitedSrcLog = limitedSrcSize > 1 ? ZSTD_highbit32(limitedSrcSize - 1) + 1 : 1;
    cctxParams.cParams.windowLog = ((cctxParams.cParams.windowLog) > (limitedSrcLog) ? (cctxParams.cParams.windowLog) : (limitedSrcLog));
  }
  return ZSTD_compressBegin_internal(cctx, 0, 0, ZSTD_dct_auto, ZSTD_dtlm_fast, cdict, &cctxParams, pledgedSrcSize, ZSTDb_not_buffered);
}

c_fn size_t ZSTD_compressBegin_usingCDict_advanced(ZSTD_CCtx *const cctx, const ZSTD_CDict *const cdict, const ZSTD_frameParameters fParams, const unsigned long long pledgedSrcSize) {
  return ZSTD_compressBegin_usingCDict_internal(cctx, cdict, fParams, pledgedSrcSize);
}

c_fn size_t ZSTD_compressBegin_usingCDict_deprecated(ZSTD_CCtx * cctx, const ZSTD_CDict * cdict) {
  const ZSTD_frameParameters fParams = { 0, 0, 0 };
  return ZSTD_compressBegin_usingCDict_internal(cctx, cdict, fParams, (0ULL - 1));
}

c_fn size_t ZSTD_compressBegin_usingCDict(ZSTD_CCtx * cctx, const ZSTD_CDict * cdict) {
  return ZSTD_compressBegin_usingCDict_deprecated(cctx, cdict);
}

c_fn static size_t ZSTD_compress_usingCDict_internal(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const ZSTD_CDict * cdict, ZSTD_frameParameters fParams) {
  do {
    const size_t err_code = (ZSTD_compressBegin_usingCDict_internal(cctx, cdict, fParams, srcSize));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  return ZSTD_compressEnd_public(cctx, dst, dstCapacity, src, srcSize);
}

c_fn size_t ZSTD_compress_usingCDict_advanced(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const ZSTD_CDict * cdict, ZSTD_frameParameters fParams) {
  return ZSTD_compress_usingCDict_internal(cctx, dst, dstCapacity, src, srcSize, cdict, fParams);
}

c_fn size_t ZSTD_compress_usingCDict(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const ZSTD_CDict * cdict) {
  const ZSTD_frameParameters fParams = { 1, 0, 0 };
  return ZSTD_compress_usingCDict_internal(cctx, dst, dstCapacity, src, srcSize, cdict, fParams);
}

c_fn ZSTD_CStream * ZSTD_createCStream(void) {
  do {
  } while (0);
  return ZSTD_createCStream_advanced(ZSTD_defaultCMem);
}

c_fn ZSTD_CStream * ZSTD_initStaticCStream(void * workspace, size_t workspaceSize) {
  return ZSTD_initStaticCCtx(workspace, workspaceSize);
}

c_fn ZSTD_CStream * ZSTD_createCStream_advanced(ZSTD_customMem customMem) {
  return ZSTD_createCCtx_advanced(customMem);
}

c_fn size_t ZSTD_freeCStream(ZSTD_CStream * zcs) {
  return ZSTD_freeCCtx(zcs);
}

c_fn size_t ZSTD_CStreamInSize(void) {
  return (1 << 17);
}

c_fn size_t ZSTD_CStreamOutSize(void) {
  return ZSTD_compressBound((1 << 17)) + ZSTD_blockHeaderSize + 4;
}

c_fn static ZSTD_CParamMode_e ZSTD_getCParamMode(const ZSTD_CDict * cdict, const ZSTD_CCtx_params * params, U64 pledgedSrcSize) {
  if (cdict != 0 && ZSTD_shouldAttachDict(cdict, params, pledgedSrcSize))
    return ZSTD_cpm_attachDict;
  else
    return ZSTD_cpm_noAttachDict;
}

c_fn size_t ZSTD_resetCStream(ZSTD_CStream * zcs, unsigned long long pss) {
  const U64 pledgedSrcSize = (pss == 0) ? (0ULL - 1) : pss;
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_reset(zcs, ZSTD_reset_session_only));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setPledgedSrcSize(zcs, pledgedSrcSize));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  return 0;
}

c_fn size_t ZSTD_initCStream_internal(ZSTD_CStream * zcs, const void * dict, size_t dictSize, const ZSTD_CDict * cdict, const ZSTD_CCtx_params * params, unsigned long long pledgedSrcSize) {
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_reset(zcs, ZSTD_reset_session_only));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setPledgedSrcSize(zcs, pledgedSrcSize));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  ((void)0);
  zcs->requestedParams = *params;
  ((void)0);
  if (dict) {
    do {
      const size_t err_code = (ZSTD_CCtx_loadDictionary(zcs, dict, dictSize));
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
  } else {
    do {
      const size_t err_code = (ZSTD_CCtx_refCDict(zcs, cdict));
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
  }
  return 0;
}

c_fn size_t ZSTD_initCStream_usingCDict_advanced(ZSTD_CStream * zcs, const ZSTD_CDict * cdict, ZSTD_frameParameters fParams, unsigned long long pledgedSrcSize) {
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_reset(zcs, ZSTD_reset_session_only));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setPledgedSrcSize(zcs, pledgedSrcSize));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  zcs->requestedParams.fParams = fParams;
  do {
    const size_t err_code = (ZSTD_CCtx_refCDict(zcs, cdict));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  return 0;
}

c_fn size_t ZSTD_initCStream_usingCDict(ZSTD_CStream * zcs, const ZSTD_CDict * cdict) {
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_reset(zcs, ZSTD_reset_session_only));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_refCDict(zcs, cdict));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  return 0;
}

c_fn size_t ZSTD_initCStream_advanced(ZSTD_CStream * zcs, const void * dict, size_t dictSize, ZSTD_parameters params, unsigned long long pss) {
  const U64 pledgedSrcSize = (pss == 0 && params.fParams.contentSizeFlag == 0) ? (0ULL - 1) : pss;
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_reset(zcs, ZSTD_reset_session_only));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setPledgedSrcSize(zcs, pledgedSrcSize));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_checkCParams(params.cParams));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  ZSTD_CCtxParams_setZstdParams(&zcs->requestedParams, &params);
  do {
    const size_t err_code = (ZSTD_CCtx_loadDictionary(zcs, dict, dictSize));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  return 0;
}

c_fn size_t ZSTD_initCStream_usingDict(ZSTD_CStream * zcs, const void * dict, size_t dictSize, int compressionLevel) {
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_reset(zcs, ZSTD_reset_session_only));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setParameter(zcs, ZSTD_c_compressionLevel, compressionLevel));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_loadDictionary(zcs, dict, dictSize));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  return 0;
}

c_fn size_t ZSTD_initCStream_srcSize(ZSTD_CStream * zcs, int compressionLevel, unsigned long long pss) {
  const U64 pledgedSrcSize = (pss == 0) ? (0ULL - 1) : pss;
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_reset(zcs, ZSTD_reset_session_only));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_refCDict(zcs, 0));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setParameter(zcs, ZSTD_c_compressionLevel, compressionLevel));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setPledgedSrcSize(zcs, pledgedSrcSize));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  return 0;
}

c_fn size_t ZSTD_initCStream(ZSTD_CStream * zcs, int compressionLevel) {
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_reset(zcs, ZSTD_reset_session_only));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_refCDict(zcs, 0));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_CCtx_setParameter(zcs, ZSTD_c_compressionLevel, compressionLevel));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  return 0;
}

c_fn static size_t ZSTD_nextInputSizeHint(const ZSTD_CCtx * cctx) {
  if (cctx->appliedParams.inBufferMode == ZSTD_bm_stable) {
    return cctx->blockSizeMax - cctx->stableIn_notConsumed;
  }
  ((void)0);
  {
    size_t hintInSize = cctx->inBuffTarget - cctx->inBuffPos;
    if (hintInSize == 0)
      hintInSize = cctx->blockSizeMax;
    return hintInSize;
  }
}

c_fn static size_t ZSTD_compressStream_generic(ZSTD_CStream * zcs, ZSTD_outBuffer * output, ZSTD_inBuffer * input, const ZSTD_EndDirective flushMode) {
  const char *const istart = (((void)0), (const char *)input->src);
  const char *const iend = (istart != 0) ? istart + input->size : istart;
  const char * ip = (istart != 0) ? istart + input->pos : istart;
  char *const ostart = (((void)0), (char *)output->dst);
  char *const oend = (ostart != 0) ? ostart + output->size : ostart;
  char * op = (ostart != 0) ? ostart + output->pos : ostart;
  U32 someMoreWork = 1;
  do {
  } while (0);
  ((void)0);
  if (zcs->appliedParams.inBufferMode == ZSTD_bm_stable) {
    ((void)0);
    input->pos -= zcs->stableIn_notConsumed;
    if (ip)
      ip -= zcs->stableIn_notConsumed;
    zcs->stableIn_notConsumed = 0;
  }
  if (zcs->appliedParams.inBufferMode == ZSTD_bm_buffered) {
    ((void)0);
    ((void)0);
  }
  if (zcs->appliedParams.outBufferMode == ZSTD_bm_buffered) {
    ((void)0);
    ((void)0);
  }
  if (input->src == 0)
    ((void)0);
  ((void)0);
  if (output->dst == 0)
    ((void)0);
  ((void)0);
  ((void)0);
  while (someMoreWork) {
    switch (zcs->streamStage) {
    case zcss_init:
      do {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("call ZSTD_initCStream() first!");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_init_missing);
      } while (0);
    case zcss_load:
      if ((flushMode == ZSTD_e_end) && ((size_t)(oend - op) >= ZSTD_compressBound((size_t)(iend - ip)) || zcs->appliedParams.outBufferMode == ZSTD_bm_stable) && (zcs->inBuffPos == 0)) {
        const size_t cSize = ZSTD_compressEnd_public(zcs, op, (size_t)(oend - op), ip, (size_t)(iend - ip));
        do {
        } while (0);
        do {
          const size_t err_code = (cSize);
          if (ERR_isError(err_code)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("ZSTD_compressEnd failed");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return err_code;
          }
        } while (0);
        ip = iend;
        op += cSize;
        zcs->frameEnded = 1;
        ZSTD_CCtx_reset(zcs, ZSTD_reset_session_only);
        someMoreWork = 0;
        break;
      }
    if (zcs->appliedParams.inBufferMode == ZSTD_bm_buffered) {
      const size_t toLoad = zcs->inBuffTarget - zcs->inBuffPos;
      const size_t loaded = ZSTD_limitCopy(zcs->inBuff + zcs->inBuffPos, toLoad, ip, (size_t)(iend - ip));
      zcs->inBuffPos += loaded;
      if (ip)
        ip += loaded;
      if ((flushMode == ZSTD_e_continue) && (zcs->inBuffPos < zcs->inBuffTarget)) {
        someMoreWork = 0;
        break;
      }
      if ((flushMode == ZSTD_e_flush) && (zcs->inBuffPos == zcs->inToCompress)) {
        someMoreWork = 0;
        break;
      }
    } else {
      ((void)0);
      if ((flushMode == ZSTD_e_continue) && ((size_t)(iend - ip) < zcs->blockSizeMax)) {
        zcs->stableIn_notConsumed = (size_t)(iend - ip);
        ip = iend;
        someMoreWork = 0;
        break;
      }
      if ((flushMode == ZSTD_e_flush) && (ip == iend)) {
        someMoreWork = 0;
        break;
      }
    }
    do {
    } while (0);
    {
      const int inputBuffered = (zcs->appliedParams.inBufferMode == ZSTD_bm_buffered);
      void * cDst;
      size_t cSize;
      size_t oSize = (size_t)(oend - op);
      const size_t iSize = inputBuffered ? zcs->inBuffPos - zcs->inToCompress : (((size_t)(iend - ip)) < (zcs->blockSizeMax) ? ((size_t)(iend - ip)) : (zcs->blockSizeMax));
      if (oSize >= ZSTD_compressBound(iSize) || zcs->appliedParams.outBufferMode == ZSTD_bm_stable)
        cDst = op;
      else
        cDst = zcs->outBuff, oSize = zcs->outBuffSize;
      if (inputBuffered) {
        const unsigned int lastBlock = (flushMode == ZSTD_e_end) && (ip == iend);
        cSize = lastBlock ? ZSTD_compressEnd_public(zcs, cDst, oSize, zcs->inBuff + zcs->inToCompress, iSize) : ZSTD_compressContinue_public(zcs, cDst, oSize, zcs->inBuff + zcs->inToCompress, iSize);
        do {
          const size_t err_code = (cSize);
          if (ERR_isError(err_code)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("%s", lastBlock ? "ZSTD_compressEnd failed" : "ZSTD_compressContinue failed");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return err_code;
          }
        } while (0);
        zcs->frameEnded = lastBlock;
        zcs->inBuffTarget = zcs->inBuffPos + zcs->blockSizeMax;
        if (zcs->inBuffTarget > zcs->inBuffSize)
          zcs->inBuffPos = 0, zcs->inBuffTarget = zcs->blockSizeMax;
        do {
        } while (0);
        if (!lastBlock)
          ((void)0);
        zcs->inToCompress = zcs->inBuffPos;
      } else {
        const unsigned int lastBlock = (flushMode == ZSTD_e_end) && (ip + iSize == iend);
        cSize = lastBlock ? ZSTD_compressEnd_public(zcs, cDst, oSize, ip, iSize) : ZSTD_compressContinue_public(zcs, cDst, oSize, ip, iSize);
        if (ip)
          ip += iSize;
        do {
          const size_t err_code = (cSize);
          if (ERR_isError(err_code)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("%s", lastBlock ? "ZSTD_compressEnd failed" : "ZSTD_compressContinue failed");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return err_code;
          }
        } while (0);
        zcs->frameEnded = lastBlock;
        if (lastBlock)
          ((void)0);
      }
      if (cDst == op) {
        op += cSize;
        if (zcs->frameEnded) {
          do {
          } while (0);
          someMoreWork = 0;
          ZSTD_CCtx_reset(zcs, ZSTD_reset_session_only);
        }
        break;
      }
      zcs->outBuffContentSize = cSize;
      zcs->outBuffFlushedSize = 0;
      zcs->streamStage = zcss_flush;
    }
    ;
    ;
    case zcss_flush:
      do {
      } while (0);
    ((void)0);
    {
      const size_t toFlush = zcs->outBuffContentSize - zcs->outBuffFlushedSize;
      const size_t flushed = ZSTD_limitCopy(op, (size_t)(oend - op), zcs->outBuff + zcs->outBuffFlushedSize, toFlush);
      do {
      } while (0);
      if (flushed)
        op += flushed;
      zcs->outBuffFlushedSize += flushed;
      if (toFlush != flushed) {
        ((void)0);
        someMoreWork = 0;
        break;
      }
      zcs->outBuffContentSize = zcs->outBuffFlushedSize = 0;
      if (zcs->frameEnded) {
        do {
        } while (0);
        someMoreWork = 0;
        ZSTD_CCtx_reset(zcs, ZSTD_reset_session_only);
        break;
      }
      zcs->streamStage = zcss_load;
      break;
    }
    default:
      ((void)0);
    }
  }
  input->pos = (size_t)(ip - istart);
  output->pos = (size_t)(op - ostart);
  if (zcs->frameEnded)
    return 0;
  return ZSTD_nextInputSizeHint(zcs);
}

c_fn static size_t ZSTD_nextInputSizeHint_MTorST(const ZSTD_CCtx * cctx) {
  return ZSTD_nextInputSizeHint(cctx);
}

c_fn size_t ZSTD_compressStream(ZSTD_CStream * zcs, ZSTD_outBuffer * output, ZSTD_inBuffer * input) {
  do {
    const size_t err_code = (ZSTD_compressStream2(zcs, output, input, ZSTD_e_continue));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  return ZSTD_nextInputSizeHint_MTorST(zcs);
}

c_fn static void ZSTD_setBufferExpectations(ZSTD_CCtx * cctx, const ZSTD_outBuffer * output, const ZSTD_inBuffer * input) {
  do {
  } while (0);
  if (cctx->appliedParams.inBufferMode == ZSTD_bm_stable) {
    cctx->expectedInBuffer = *input;
  }
  if (cctx->appliedParams.outBufferMode == ZSTD_bm_stable) {
    cctx->expectedOutBufferSize = output->size - output->pos;
  }
}

c_fn static size_t ZSTD_checkBufferStability(const ZSTD_CCtx * cctx, const ZSTD_outBuffer * output, const ZSTD_inBuffer * input, ZSTD_EndDirective endOp) {
  if (cctx->appliedParams.inBufferMode == ZSTD_bm_stable) {
    const ZSTD_inBuffer expect = cctx->expectedInBuffer;
    if (expect.src != input->src || expect.pos != input->pos)
      do {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("ZSTD_c_stableInBuffer enabled but input differs!");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_stabilityCondition_notRespected);
      } while (0);
  }
  (void)endOp;
  if (cctx->appliedParams.outBufferMode == ZSTD_bm_stable) {
    const size_t outBufferSize = output->size - output->pos;
    if (cctx->expectedOutBufferSize != outBufferSize)
      do {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("ZSTD_c_stableOutBuffer enabled but output size differs!");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_stabilityCondition_notRespected);
      } while (0);
  }
  return 0;
}

c_fn static size_t ZSTD_CCtx_init_compressStream2(ZSTD_CCtx * cctx, ZSTD_EndDirective endOp, size_t inSize) {
  ZSTD_CCtx_params params = cctx->requestedParams;
  const ZSTD_prefixDict prefixDict = cctx->prefixDict;
  do {
    const size_t err_code = (ZSTD_initLocalDict(cctx));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  __builtin_memset((&cctx->prefixDict), (0), ((sizeof((cctx->prefixDict)))));
  ((void)0);
  if (cctx->cdict && !cctx->localDict.cdict) {
    params.compressionLevel = cctx->cdict->compressionLevel;
  }
  do {
  } while (0);
  if (endOp == ZSTD_e_end)
    cctx->pledgedSrcSizePlusOne = inSize + 1;
  {
    const size_t dictSize = prefixDict.dict ? prefixDict.dictSize : (cctx->cdict ? cctx->cdict->dictContentSize : 0);
    const ZSTD_CParamMode_e mode = ZSTD_getCParamMode(cctx->cdict, &params, cctx->pledgedSrcSizePlusOne - 1);
    params.cParams = ZSTD_getCParamsFromCCtxParams(&params, cctx->pledgedSrcSizePlusOne - 1, dictSize, mode);
  }
  params.postBlockSplitter = ZSTD_resolveBlockSplitterMode(params.postBlockSplitter, &params.cParams);
  params.ldmParams.enableLdm = ZSTD_resolveEnableLdm(params.ldmParams.enableLdm, &params.cParams);
  params.useRowMatchFinder = ZSTD_resolveRowMatchFinderMode(params.useRowMatchFinder, &params.cParams);
  params.validateSequences = ZSTD_resolveExternalSequenceValidation(params.validateSequences);
  params.maxBlockSize = ZSTD_resolveMaxBlockSize(params.maxBlockSize);
  params.searchForExternalRepcodes = ZSTD_resolveExternalRepcodeSearch(params.searchForExternalRepcodes, params.compressionLevel);
  {
    const U64 pledgedSrcSize = cctx->pledgedSrcSizePlusOne - 1;
    ((void)0);
    do {
      const size_t err_code = (ZSTD_compressBegin_internal(cctx, prefixDict.dict, prefixDict.dictSize, prefixDict.dictContentType, ZSTD_dtlm_fast, cctx->cdict, &params, pledgedSrcSize, ZSTDb_buffered));
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    ((void)0);
    cctx->inToCompress = 0;
    cctx->inBuffPos = 0;
    if (cctx->appliedParams.inBufferMode == ZSTD_bm_buffered) {
      cctx->inBuffTarget = cctx->blockSizeMax + (cctx->blockSizeMax == pledgedSrcSize);
    } else {
      cctx->inBuffTarget = 0;
    }
    cctx->outBuffContentSize = cctx->outBuffFlushedSize = 0;
    cctx->streamStage = zcss_load;
    cctx->frameEnded = 0;
  }
  return 0;
}

c_fn size_t ZSTD_compressStream2(ZSTD_CCtx * cctx, ZSTD_outBuffer * output, ZSTD_inBuffer * input, ZSTD_EndDirective endOp) {
  do {
  } while (0);
  do {
    if (output->pos > output->size) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("invalid output buffer");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_dstSize_tooSmall);
    }
  } while (0);
  do {
    if (input->pos > input->size) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("invalid input buffer");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_srcSize_wrong);
    }
  } while (0);
  do {
    if ((U32)endOp > (U32)ZSTD_e_end) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("invalid endDirective");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_parameter_outOfBound);
    }
  } while (0);
  ((void)0);
  if (cctx->streamStage == zcss_init) {
    const size_t inputSize = input->size - input->pos;
    const size_t totalInputSize = inputSize + cctx->stableIn_notConsumed;
    if (cctx->stableIn_notConsumed) {
      do {
        if (cctx->requestedParams.inBufferMode != ZSTD_bm_stable) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("stableInBuffer condition not respected: disabled while input is pending");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_stabilityCondition_notRespected);
        }
      } while (0);
      do {
        if (input->src != cctx->expectedInBuffer.src) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("stableInBuffer condition not respected: wrong src pointer");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_stabilityCondition_notRespected);
        }
      } while (0);
      do {
        if (input->pos != cctx->expectedInBuffer.size) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("stableInBuffer condition not respected: externally modified pos");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_stabilityCondition_notRespected);
        }
      } while (0);
    }
    if ((cctx->requestedParams.inBufferMode == ZSTD_bm_stable) && (endOp == ZSTD_e_continue) && (totalInputSize < (1 << 17))) {
      input->pos = input->size;
      cctx->expectedInBuffer = *input;
      cctx->stableIn_notConsumed += inputSize;
      return ((cctx->requestedParams.format) == ZSTD_f_zstd1 ? 6 : 2);
    }
    do {
      const size_t err_code = (ZSTD_CCtx_init_compressStream2(cctx, endOp, totalInputSize));
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("compressStream2 initialization failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    ZSTD_setBufferExpectations(cctx, output, input);
  }
  do {
    const size_t err_code = (ZSTD_checkBufferStability(cctx, output, input, endOp));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("invalid buffers");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
    const size_t err_code = (ZSTD_compressStream_generic(cctx, output, input, endOp));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  do {
  } while (0);
  ZSTD_setBufferExpectations(cctx, output, input);
  return cctx->outBuffContentSize - cctx->outBuffFlushedSize;
}

c_fn size_t ZSTD_compressStream2_simpleArgs(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, size_t * dstPos, const void * src, size_t srcSize, size_t * srcPos, ZSTD_EndDirective endOp) {
  ZSTD_outBuffer output;
  ZSTD_inBuffer input;
  output.dst = dst;
  output.size = dstCapacity;
  output.pos = *dstPos;
  input.src = src;
  input.size = srcSize;
  input.pos = *srcPos;
  {
    const size_t cErr = ZSTD_compressStream2(cctx, &output, &input, endOp);
    *dstPos = output.pos;
    *srcPos = input.pos;
    return cErr;
  }
}

c_fn size_t ZSTD_compress2(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize) {
  const ZSTD_bufferMode_e originalInBufferMode = cctx->requestedParams.inBufferMode;
  const ZSTD_bufferMode_e originalOutBufferMode = cctx->requestedParams.outBufferMode;
  do {
  } while (0);
  ZSTD_CCtx_reset(cctx, ZSTD_reset_session_only);
  cctx->requestedParams.inBufferMode = ZSTD_bm_stable;
  cctx->requestedParams.outBufferMode = ZSTD_bm_stable;
  {
    size_t oPos = 0;
    size_t iPos = 0;
    const size_t result = ZSTD_compressStream2_simpleArgs(cctx, dst, dstCapacity, &oPos, src, srcSize, &iPos, ZSTD_e_end);
    cctx->requestedParams.inBufferMode = originalInBufferMode;
    cctx->requestedParams.outBufferMode = originalOutBufferMode;
    do {
      const size_t err_code = (result);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("ZSTD_compressStream2_simpleArgs failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    if (result != 0) {
      ((void)0);
      do {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dstSize_tooSmall);
      } while (0);
    }
    ((void)0);
    return oPos;
  }
}

c_fn static size_t ZSTD_validateSequence(U32 rawOffset, U32 matchLength, U32 minMatch, size_t posInSrc, U32 windowLog, size_t dictSize, int useSequenceProducer) {
  const U32 windowSize = 1U << windowLog;
  const size_t offsetBound = posInSrc > windowSize ? (size_t)windowSize : posInSrc + (size_t)dictSize;
  const size_t matchLenLowerBound = (minMatch == 3 || useSequenceProducer) ? 3 : 4;
  do {
    if (rawOffset == 0 || (size_t)rawOffset > offsetBound || rawOffset > ((U32)(-1) - 3)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Offset too large!");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_externalSequences_invalid);
    }
  } while (0);
  do {
    if (matchLength < matchLenLowerBound) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Matchlength too small for the minMatch");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_externalSequences_invalid);
    }
  } while (0);
  return 0;
}

c_fn static U32 ZSTD_finalizeOffBase(U32 rawOffset, const U32 * rep, U32 ll0) {
  U32 offBase = (((void)0), rawOffset + 3);
  if (!ll0 && rawOffset == rep[0]) {
    offBase = (((void)0), ((void)0), (1));
  } else
    if (rawOffset == rep[1]) {
      offBase = (((void)0), ((void)0), (2 - ll0));
    } else
      if (rawOffset == rep[2]) {
        offBase = (((void)0), ((void)0), (3 - ll0));
      } else
        if (ll0 && rawOffset == rep[0] - 1) {
          offBase = (((void)0), ((void)0), (3));
        }
  return offBase;
}

c_fn static size_t ZSTD_transferSequences_wBlockDelim(ZSTD_CCtx * cctx, ZSTD_SequencePosition * seqPos, const ZSTD_Sequence *const inSeqs, size_t inSeqsSize, const void * src, size_t blockSize, ZSTD_ParamSwitch_e externalRepSearch) {
  U32 idx = seqPos->idx;
  const U32 startIdx = idx;
  const BYTE * ip = (const BYTE *)(src);
  const BYTE *const iend = ip + blockSize;
  Repcodes_t updatedRepcodes;
  U32 dictSize;
  do {
  } while (0);
  if (cctx->cdict) {
    dictSize = (U32)cctx->cdict->dictContentSize;
  } else
    if (cctx->prefixDict.dict) {
      dictSize = (U32)cctx->prefixDict.dictSize;
    } else {
      dictSize = 0;
    }
  __builtin_memcpy((updatedRepcodes.rep), (cctx->blockState.prevCBlock->rep), ((sizeof(Repcodes_t))));
  for (; idx < inSeqsSize && (inSeqs[idx].matchLength != 0 || inSeqs[idx].offset != 0); ++idx) {
    const U32 litLength = inSeqs[idx].litLength;
    const U32 matchLength = inSeqs[idx].matchLength;
    const U32 rawOffset = inSeqs[idx].offset;
    U32 offBase;
    if (cctx->appliedParams.validateSequences) {
      seqPos->posInSrc += (size_t)litLength + matchLength;
      do {
        const size_t err_code = (ZSTD_validateSequence(rawOffset, matchLength, cctx->appliedParams.cParams.minMatch, seqPos->posInSrc, cctx->appliedParams.cParams.windowLog, dictSize, ZSTD_hasExtSeqProd(&cctx->appliedParams)));
        if (ERR_isError(err_code)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Sequence validation failed");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return err_code;
        }
      } while (0);
    }
    if (externalRepSearch == ZSTD_ps_disable) {
      offBase = (((void)0), rawOffset + 3);
    } else {
      const U32 ll0 = (litLength == 0);
      offBase = ZSTD_finalizeOffBase(rawOffset, updatedRepcodes.rep, ll0);
      ZSTD_updateRep(updatedRepcodes.rep, offBase, ll0);
    }
    do {
    } while (0);
    do {
      if (idx - seqPos->idx >= cctx->seqStore.maxNbSeq) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Not enough memory allocated. Try adjusting ZSTD_c_minMatch.");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_externalSequences_invalid);
      }
    } while (0);
    ZSTD_storeSeq(&cctx->seqStore, litLength, ip, iend, offBase, matchLength);
    ip += matchLength + litLength;
  }
  do {
    if (idx == inSeqsSize) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Block delimiter not found.");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_externalSequences_invalid);
    }
  } while (0);
  ((void)0);
  ((void)0);
  if (externalRepSearch == ZSTD_ps_disable && idx != startIdx) {
    U32 *const rep = updatedRepcodes.rep;
    U32 lastSeqIdx = idx - 1;
    if (lastSeqIdx >= startIdx + 2) {
      rep[2] = inSeqs[lastSeqIdx - 2].offset;
      rep[1] = inSeqs[lastSeqIdx - 1].offset;
      rep[0] = inSeqs[lastSeqIdx].offset;
    } else
      if (lastSeqIdx == startIdx + 1) {
        rep[2] = rep[0];
        rep[1] = inSeqs[lastSeqIdx - 1].offset;
        rep[0] = inSeqs[lastSeqIdx].offset;
      } else {
        ((void)0);
        rep[2] = rep[1];
        rep[1] = rep[0];
        rep[0] = inSeqs[lastSeqIdx].offset;
      }
  }
  __builtin_memcpy((cctx->blockState.nextCBlock->rep), (updatedRepcodes.rep), ((sizeof(Repcodes_t))));
  if (inSeqs[idx].litLength) {
    do {
    } while (0);
    ZSTD_storeLastLiterals(&cctx->seqStore, ip, inSeqs[idx].litLength);
    ip += inSeqs[idx].litLength;
    seqPos->posInSrc += inSeqs[idx].litLength;
  }
  do {
    if (ip != iend) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Blocksize doesn't agree with block delimiter!");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_externalSequences_invalid);
    }
  } while (0);
  seqPos->idx = idx + 1;
  return blockSize;
}

c_fn static size_t ZSTD_transferSequences_noDelim(ZSTD_CCtx * cctx, ZSTD_SequencePosition * seqPos, const ZSTD_Sequence *const inSeqs, size_t inSeqsSize, const void * src, size_t blockSize, ZSTD_ParamSwitch_e externalRepSearch) {
  U32 idx = seqPos->idx;
  U64 startPosInSequence = seqPos->posInSequence;
  U64 endPosInSequence = seqPos->posInSequence + blockSize;
  size_t dictSize;
  const BYTE *const istart = (const BYTE *)(src);
  const BYTE * ip = istart;
  const BYTE * iend = istart + blockSize;
  Repcodes_t updatedRepcodes;
  U32 bytesAdjustment = 0;
  U32 finalMatchSplit = 0;
  (void)externalRepSearch;
  if (cctx->cdict) {
    dictSize = cctx->cdict->dictContentSize;
  } else
    if (cctx->prefixDict.dict) {
      dictSize = cctx->prefixDict.dictSize;
    } else {
      dictSize = 0;
    }
  do {
  } while (0);
  do {
  } while (0);
  __builtin_memcpy((updatedRepcodes.rep), (cctx->blockState.prevCBlock->rep), ((sizeof(Repcodes_t))));
  while (endPosInSequence && idx < inSeqsSize && !finalMatchSplit) {
    const ZSTD_Sequence currSeq = inSeqs[idx];
    U32 litLength = currSeq.litLength;
    U32 matchLength = currSeq.matchLength;
    const U64 sequenceLength = (U64)litLength + matchLength;
    const U32 rawOffset = currSeq.offset;
    U32 offBase;
    if (endPosInSequence >= sequenceLength) {
      if (startPosInSequence >= litLength) {
        startPosInSequence -= litLength;
        litLength = 0;
        matchLength -= (U32)startPosInSequence;
      } else {
        litLength -= (U32)startPosInSequence;
      }
      endPosInSequence -= sequenceLength;
      startPosInSequence = 0;
    } else {
      do {
      } while (0);
      if (endPosInSequence > litLength) {
        U32 firstHalfMatchLength;
        litLength = startPosInSequence >= litLength ? 0 : litLength - (U32)startPosInSequence;
        firstHalfMatchLength = (U32)(endPosInSequence - startPosInSequence) - litLength;
        if (matchLength > blockSize && firstHalfMatchLength >= cctx->appliedParams.cParams.minMatch) {
          U32 secondHalfMatchLength = (U32)(sequenceLength - endPosInSequence);
          if (secondHalfMatchLength < cctx->appliedParams.cParams.minMatch) {
            endPosInSequence -= cctx->appliedParams.cParams.minMatch - secondHalfMatchLength;
            bytesAdjustment = cctx->appliedParams.cParams.minMatch - secondHalfMatchLength;
            firstHalfMatchLength -= bytesAdjustment;
          }
          matchLength = firstHalfMatchLength;
          finalMatchSplit = 1;
        } else {
          bytesAdjustment = (U32)(endPosInSequence - currSeq.litLength);
          endPosInSequence = currSeq.litLength;
          break;
        }
      } else {
        break;
      }
    }
    ((void)0);
    if (cctx->appliedParams.validateSequences) {
      seqPos->posInSrc += (size_t)litLength + matchLength;
      do {
        const size_t err_code = (ZSTD_validateSequence(rawOffset, matchLength, cctx->appliedParams.cParams.minMatch, seqPos->posInSrc, cctx->appliedParams.cParams.windowLog, dictSize, ZSTD_hasExtSeqProd(&cctx->appliedParams)));
        if (ERR_isError(err_code)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Sequence validation failed");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return err_code;
        }
      } while (0);
    }
    {
      const U32 ll0 = (litLength == 0);
      offBase = ZSTD_finalizeOffBase(rawOffset, updatedRepcodes.rep, ll0);
      ZSTD_updateRep(updatedRepcodes.rep, offBase, ll0);
    }
    do {
    } while (0);
    do {
      if (idx - seqPos->idx >= cctx->seqStore.maxNbSeq) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Not enough memory allocated. Try adjusting ZSTD_c_minMatch.");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_externalSequences_invalid);
      }
    } while (0);
    ZSTD_storeSeq(&cctx->seqStore, litLength, ip, iend, offBase, matchLength);
    ip += matchLength + litLength;
    if (!finalMatchSplit)
      idx++;
  }
  do {
  } while (0);
  ((void)0);
  seqPos->idx = idx;
  seqPos->posInSequence = endPosInSequence;
  __builtin_memcpy((cctx->blockState.nextCBlock->rep), (updatedRepcodes.rep), ((sizeof(Repcodes_t))));
  iend -= bytesAdjustment;
  if (ip != iend) {
    const U32 lastLLSize = (U32)(iend - ip);
    ((void)0);
    do {
    } while (0);
    ZSTD_storeLastLiterals(&cctx->seqStore, ip, lastLLSize);
    seqPos->posInSrc += lastLLSize;
  }
  return (size_t)(iend - istart);
}

c_typedef size_t (*ZSTD_SequenceCopier_f)(ZSTD_CCtx *, ZSTD_SequencePosition *, const ZSTD_Sequence *const, size_t, const void *, size_t, ZSTD_ParamSwitch_e);

c_fn static ZSTD_SequenceCopier_f ZSTD_selectSequenceCopier(ZSTD_SequenceFormat_e mode) {
  ((void)0);
  if (mode == ZSTD_sf_explicitBlockDelimiters) {
    return ZSTD_transferSequences_wBlockDelim;
  }
  ((void)0);
  return ZSTD_transferSequences_noDelim;
}

c_fn static size_t blockSize_explicitDelimiter(const ZSTD_Sequence * inSeqs, size_t inSeqsSize, ZSTD_SequencePosition seqPos) {
  int end = 0;
  U64 blockSize = 0;
  size_t spos = seqPos.idx;
  do {
  } while (0);
  ((void)0);
  while (spos < inSeqsSize) {
    end = (inSeqs[spos].offset == 0);
    blockSize += (U64)inSeqs[spos].litLength + inSeqs[spos].matchLength;
    do {
      if (blockSize > (1 << 17)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("sequences incorrectly define a too large block");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_externalSequences_invalid);
      }
    } while (0);
    if (end) {
      if (inSeqs[spos].matchLength != 0)
        do {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("delimiter format error : both matchlength and offset must be == 0");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_externalSequences_invalid);
        } while (0);
      break;
    }
    spos++;
  }
  if (!end)
    do {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Reached end of sequences without finding a block delimiter");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_externalSequences_invalid);
    } while (0);
  return (size_t)blockSize;
}

c_fn static size_t determine_blockSize(ZSTD_SequenceFormat_e mode, size_t blockSize, size_t remaining, const ZSTD_Sequence * inSeqs, size_t inSeqsSize, ZSTD_SequencePosition seqPos) {
  do {
  } while (0);
  if (mode == ZSTD_sf_noBlockDelimiters) {
    return ((remaining) < (blockSize) ? (remaining) : (blockSize));
  }
  ((void)0);
  {
    const size_t explicitBlockSize = blockSize_explicitDelimiter(inSeqs, inSeqsSize, seqPos);
    do {
      const size_t err_code = (explicitBlockSize);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Error while determining block size with explicit delimiters");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    if (explicitBlockSize > blockSize)
      do {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("sequences incorrectly define a too large block");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_externalSequences_invalid);
      } while (0);
    if (explicitBlockSize > remaining)
      do {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("sequences define a frame longer than source");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_externalSequences_invalid);
      } while (0);
    return explicitBlockSize;
  }
}

c_fn static size_t ZSTD_compressSequences_internal(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const ZSTD_Sequence * inSeqs, size_t inSeqsSize, const void * src, size_t srcSize) {
  size_t cSize = 0;
  size_t remaining = srcSize;
  ZSTD_SequencePosition seqPos = { 0, 0, 0 };
  const BYTE * ip = (const BYTE *)src;
  BYTE * op = (BYTE *)dst;
  const ZSTD_SequenceCopier_f sequenceCopier = ZSTD_selectSequenceCopier(cctx->appliedParams.blockDelimiters);
  do {
  } while (0);
  if (remaining == 0) {
    const U32 cBlockHeader24 = 1 + (((U32)bt_raw) << 1);
    do {
      if (dstCapacity < 4) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("No room for empty frame block header");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dstSize_tooSmall);
      }
    } while (0);
    MEM_writeLE32(op, cBlockHeader24);
    op += ZSTD_blockHeaderSize;
    dstCapacity -= ZSTD_blockHeaderSize;
    cSize += ZSTD_blockHeaderSize;
  }
  while (remaining) {
    size_t compressedSeqsSize;
    size_t cBlockSize;
    size_t blockSize = determine_blockSize(cctx->appliedParams.blockDelimiters, cctx->blockSizeMax, remaining, inSeqs, inSeqsSize, seqPos);
    const U32 lastBlock = (blockSize == remaining);
    do {
      const size_t err_code = (blockSize);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Error while trying to determine block size");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    ((void)0);
    ZSTD_resetSeqStore(&cctx->seqStore);
    blockSize = sequenceCopier(cctx, &seqPos, inSeqs, inSeqsSize, ip, blockSize, cctx->appliedParams.searchForExternalRepcodes);
    do {
      const size_t err_code = (blockSize);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Bad sequence copy");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    if (blockSize < (1 + 1) + ZSTD_blockHeaderSize + 1 + 1) {
      cBlockSize = ZSTD_noCompressBlock(op, dstCapacity, ip, blockSize, lastBlock);
      do {
        const size_t err_code = (cBlockSize);
        if (ERR_isError(err_code)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Nocompress block failed");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return err_code;
        }
      } while (0);
      do {
      } while (0);
      cSize += cBlockSize;
      ip += blockSize;
      op += cBlockSize;
      remaining -= blockSize;
      dstCapacity -= cBlockSize;
      continue;
    }
    do {
      if (dstCapacity < ZSTD_blockHeaderSize) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("not enough dstCapacity to write a new compressed block");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dstSize_tooSmall);
      }
    } while (0);
    compressedSeqsSize = ZSTD_entropyCompressSeqStore(&cctx->seqStore, &cctx->blockState.prevCBlock->entropy, &cctx->blockState.nextCBlock->entropy, &cctx->appliedParams, op + ZSTD_blockHeaderSize, dstCapacity - ZSTD_blockHeaderSize, blockSize, cctx->tmpWorkspace, cctx->tmpWkspSize, ZSTD_CCtx_get_bmi2(cctx));
    do {
      const size_t err_code = (compressedSeqsSize);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Compressing sequences of block failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    do {
    } while (0);
    if (!cctx->isFirstBlock && ZSTD_maybeRLE(&cctx->seqStore) && ZSTD_isRLE(ip, blockSize)) {
      compressedSeqsSize = 1;
    }
    if (compressedSeqsSize == 0) {
      cBlockSize = ZSTD_noCompressBlock(op, dstCapacity, ip, blockSize, lastBlock);
      do {
        const size_t err_code = (cBlockSize);
        if (ERR_isError(err_code)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("ZSTD_noCompressBlock failed");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return err_code;
        }
      } while (0);
      do {
      } while (0);
    } else
      if (compressedSeqsSize == 1) {
        cBlockSize = ZSTD_rleCompressBlock(op, dstCapacity, *ip, blockSize, lastBlock);
        do {
          const size_t err_code = (cBlockSize);
          if (ERR_isError(err_code)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("ZSTD_rleCompressBlock failed");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return err_code;
          }
        } while (0);
        do {
        } while (0);
      } else {
        U32 cBlockHeader;
        ZSTD_blockState_confirmRepcodesAndEntropyTables(&cctx->blockState);
        if (cctx->blockState.prevCBlock->entropy.fse.offcode_repeatMode == FSE_repeat_valid)
          cctx->blockState.prevCBlock->entropy.fse.offcode_repeatMode = FSE_repeat_check;
        cBlockHeader = lastBlock + (((U32)bt_compressed) << 1) + (U32)(compressedSeqsSize << 3);
        MEM_writeLE24(op, cBlockHeader);
        cBlockSize = ZSTD_blockHeaderSize + compressedSeqsSize;
        do {
        } while (0);
      }
    cSize += cBlockSize;
    if (lastBlock) {
      break;
    } else {
      ip += blockSize;
      op += cBlockSize;
      remaining -= blockSize;
      dstCapacity -= cBlockSize;
      cctx->isFirstBlock = 0;
    }
    do {
    } while (0);
  }
  do {
  } while (0);
  return cSize;
}

c_fn size_t ZSTD_compressSequences(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const ZSTD_Sequence * inSeqs, size_t inSeqsSize, const void * src, size_t srcSize) {
  BYTE * op = (BYTE *)dst;
  size_t cSize = 0;
  do {
  } while (0);
  ((void)0);
  do {
    const size_t err_code = (ZSTD_CCtx_init_compressStream2(cctx, ZSTD_e_end, srcSize));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("CCtx initialization failed");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  {
    const size_t frameHeaderSize = ZSTD_writeFrameHeader(op, dstCapacity, &cctx->appliedParams, srcSize, cctx->dictID);
    do {
      const size_t err_code = (frameHeaderSize);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("ZSTD_writeFrameHeader failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    op += frameHeaderSize;
    ((void)0);
    dstCapacity -= frameHeaderSize;
    cSize += frameHeaderSize;
  }
  if (cctx->appliedParams.fParams.checksumFlag && srcSize) {
    ZSTD_XXH64_update(&cctx->xxhState, src, srcSize);
  }
  {
    const size_t cBlocksSize = ZSTD_compressSequences_internal(cctx, op, dstCapacity, inSeqs, inSeqsSize, src, srcSize);
    do {
      const size_t err_code = (cBlocksSize);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Compressing blocks failed!");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    cSize += cBlocksSize;
    ((void)0);
    dstCapacity -= cBlocksSize;
  }
  if (cctx->appliedParams.fParams.checksumFlag) {
    const U32 checksum = (U32)ZSTD_XXH64_digest(&cctx->xxhState);
    do {
      if (dstCapacity < 4) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("no room for checksum");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dstSize_tooSmall);
      }
    } while (0);
    do {
    } while (0);
    MEM_writeLE32((char *)dst + cSize, checksum);
    cSize += 4;
  }
  do {
  } while (0);
  return cSize;
}

c_fn size_t convertSequences_noRepcodes(SeqDef * dstSeqs, const ZSTD_Sequence * inSeqs, size_t nbSequences) {
  size_t longLen = 0;
  size_t n;
  for (n = 0; n < nbSequences; n++) {
    dstSeqs[n].offBase = (((void)0), inSeqs[n].offset + 3);
    dstSeqs[n].litLength = (U16)inSeqs[n].litLength;
    dstSeqs[n].mlBase = (U16)(inSeqs[n].matchLength - 3);
    if ((__builtin_expect((inSeqs[n].matchLength > 65535 + 3), 0))) {
      ((void)0);
      longLen = n + 1;
    }
    if ((__builtin_expect((inSeqs[n].litLength > 65535), 0))) {
      ((void)0);
      longLen = n + nbSequences + 1;
    }
  }
  return longLen;
}

c_fn size_t ZSTD_convertBlockSequences(ZSTD_CCtx * cctx, const ZSTD_Sequence *const inSeqs, size_t nbSequences, int repcodeResolution) {
  Repcodes_t updatedRepcodes;
  size_t seqNb = 0;
  do {
  } while (0);
  do {
    if (nbSequences >= cctx->seqStore.maxNbSeq) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Not enough memory allocated. Try adjusting ZSTD_c_minMatch.");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_externalSequences_invalid);
    }
  } while (0);
  __builtin_memcpy((updatedRepcodes.rep), (cctx->blockState.prevCBlock->rep), ((sizeof(Repcodes_t))));
  ((void)0);
  ((void)0);
  ((void)0);
  if (!repcodeResolution) {
    const size_t longl = convertSequences_noRepcodes(cctx->seqStore.sequencesStart, inSeqs, nbSequences - 1);
    cctx->seqStore.sequences = cctx->seqStore.sequencesStart + nbSequences - 1;
    if (longl) {
      do {
      } while (0);
      ((void)0);
      if (longl <= nbSequences - 1) {
        do {
        } while (0);
        cctx->seqStore.longLengthType = ZSTD_llt_matchLength;
        cctx->seqStore.longLengthPos = (U32)(longl - 1);
      } else {
        do {
        } while (0);
        ((void)0);
        cctx->seqStore.longLengthType = ZSTD_llt_literalLength;
        cctx->seqStore.longLengthPos = (U32)(longl - (nbSequences - 1) - 1);
      }
    }
  } else {
    for (seqNb = 0; seqNb < nbSequences - 1; seqNb++) {
      const U32 litLength = inSeqs[seqNb].litLength;
      const U32 matchLength = inSeqs[seqNb].matchLength;
      const U32 ll0 = (litLength == 0);
      const U32 offBase = ZSTD_finalizeOffBase(inSeqs[seqNb].offset, updatedRepcodes.rep, ll0);
      do {
      } while (0);
      ZSTD_storeSeqOnly(&cctx->seqStore, litLength, offBase, matchLength);
      ZSTD_updateRep(updatedRepcodes.rep, offBase, ll0);
    }
  }
  if (!repcodeResolution && nbSequences > 1) {
    U32 *const rep = updatedRepcodes.rep;
    if (nbSequences >= 4) {
      U32 lastSeqIdx = (U32)nbSequences - 2;
      rep[2] = inSeqs[lastSeqIdx - 2].offset;
      rep[1] = inSeqs[lastSeqIdx - 1].offset;
      rep[0] = inSeqs[lastSeqIdx].offset;
    } else
      if (nbSequences == 3) {
        rep[2] = rep[0];
        rep[1] = inSeqs[0].offset;
        rep[0] = inSeqs[1].offset;
      } else {
        ((void)0);
        rep[2] = rep[1];
        rep[1] = rep[0];
        rep[0] = inSeqs[0].offset;
      }
  }
  __builtin_memcpy((cctx->blockState.nextCBlock->rep), (updatedRepcodes.rep), ((sizeof(Repcodes_t))));
  return 0;
}

c_pp "static inline int matchLengthHalfIsZero(U64) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline int matchLengthHalfIsZero(U64 litMatchLength) {
  if (MEM_isLittleEndian()) {
    return litMatchLength <= 4294967295ULL;
  } else {
    return (U32)litMatchLength == 0;
  }
}

c_fn BlockSummary ZSTD_get1BlockSummary(const ZSTD_Sequence * seqs, size_t nbSeqs) {
  U64 litMatchSize0 = 0;
  U64 litMatchSize1 = 0;
  U64 litMatchSize2 = 0;
  U64 litMatchSize3 = 0;
  size_t n = 0;
  (void)(sizeof(char [1]));
  (void)(sizeof(char [1]));
  ((void)0);
  if (nbSeqs > 3) {
    do {
      U64 litMatchLength = MEM_read64(&seqs[n].litLength);
      litMatchSize0 += litMatchLength;
      if (matchLengthHalfIsZero(litMatchLength)) {
        ((void)0);
        goto _out;
      }
      litMatchLength = MEM_read64(&seqs[n + 1].litLength);
      litMatchSize1 += litMatchLength;
      if (matchLengthHalfIsZero(litMatchLength)) {
        n += 1;
        ((void)0);
        goto _out;
      }
      litMatchLength = MEM_read64(&seqs[n + 2].litLength);
      litMatchSize2 += litMatchLength;
      if (matchLengthHalfIsZero(litMatchLength)) {
        n += 2;
        ((void)0);
        goto _out;
      }
      litMatchLength = MEM_read64(&seqs[n + 3].litLength);
      litMatchSize3 += litMatchLength;
      if (matchLengthHalfIsZero(litMatchLength)) {
        n += 3;
        ((void)0);
        goto _out;
      }
      n += 4;
    } while (n < nbSeqs - 3);
  }
  for (; n < nbSeqs; n++) {
    U64 litMatchLength = MEM_read64(&seqs[n].litLength);
    litMatchSize0 += litMatchLength;
    if (matchLengthHalfIsZero(litMatchLength)) {
      ((void)0);
      goto _out;
    }
  }
  {
    BlockSummary bs;
    bs.nbSequences = ((size_t)-ZSTD_error_externalSequences_invalid);
    return bs;
  }
  _out:
  litMatchSize0 += litMatchSize1 + litMatchSize2 + litMatchSize3;
  {
    BlockSummary bs;
    bs.nbSequences = n + 1;
    if (MEM_isLittleEndian()) {
      bs.litSize = (U32)litMatchSize0;
      bs.blockSize = bs.litSize + (litMatchSize0 >> 32);
    } else {
      bs.litSize = litMatchSize0 >> 32;
      bs.blockSize = bs.litSize + (U32)litMatchSize0;
    }
    return bs;
  }
}

c_fn static size_t ZSTD_compressSequencesAndLiterals_internal(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const ZSTD_Sequence * inSeqs, size_t nbSequences, const void * literals, size_t litSize, size_t srcSize) {
  size_t remaining = srcSize;
  size_t cSize = 0;
  BYTE * op = (BYTE *)dst;
  const int repcodeResolution = (cctx->appliedParams.searchForExternalRepcodes == ZSTD_ps_enable);
  ((void)0);
  do {
  } while (0);
  do {
    if (nbSequences == 0) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Requires at least 1 end-of-block");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_externalSequences_invalid);
    }
  } while (0);
  if ((nbSequences == 1) && (inSeqs[0].litLength == 0)) {
    const U32 cBlockHeader24 = 1 + (((U32)bt_raw) << 1);
    do {
      if (dstCapacity < 3) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("No room for empty frame block header");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dstSize_tooSmall);
      }
    } while (0);
    MEM_writeLE24(op, cBlockHeader24);
    op += ZSTD_blockHeaderSize;
    dstCapacity -= ZSTD_blockHeaderSize;
    cSize += ZSTD_blockHeaderSize;
  }
  while (nbSequences) {
    size_t compressedSeqsSize;
    size_t cBlockSize;
    size_t conversionStatus;
    const BlockSummary block = ZSTD_get1BlockSummary(inSeqs, nbSequences);
    const U32 lastBlock = (block.nbSequences == nbSequences);
    do {
      const size_t err_code = (block.nbSequences);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Error while trying to determine nb of sequences for a block");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    ((void)0);
    do {
      if (block.litSize > litSize) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("discrepancy: Sequences require more literals than present in buffer");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_externalSequences_invalid);
      }
    } while (0);
    do {
      if (block.blockSize > cctx->blockSizeMax) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("sequences incorrectly define a too large block");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_externalSequences_invalid);
      }
    } while (0);
    ZSTD_resetSeqStore(&cctx->seqStore);
    conversionStatus = ZSTD_convertBlockSequences(cctx, inSeqs, block.nbSequences, repcodeResolution);
    do {
      const size_t err_code = (conversionStatus);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Bad sequence conversion");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    inSeqs += block.nbSequences;
    nbSequences -= block.nbSequences;
    remaining -= block.blockSize;
    do {
      if (dstCapacity < ZSTD_blockHeaderSize) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("not enough dstCapacity to write a new compressed block");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dstSize_tooSmall);
      }
    } while (0);
    compressedSeqsSize = ZSTD_entropyCompressSeqStore_internal(op + ZSTD_blockHeaderSize, dstCapacity - ZSTD_blockHeaderSize, literals, block.litSize, &cctx->seqStore, &cctx->blockState.prevCBlock->entropy, &cctx->blockState.nextCBlock->entropy, &cctx->appliedParams, cctx->tmpWorkspace, cctx->tmpWkspSize, ZSTD_CCtx_get_bmi2(cctx));
    do {
      const size_t err_code = (compressedSeqsSize);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Compressing sequences of block failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    if (compressedSeqsSize > cctx->blockSizeMax)
      compressedSeqsSize = 0;
    do {
    } while (0);
    litSize -= block.litSize;
    literals = (const char *)literals + block.litSize;
    if (compressedSeqsSize == 0) {
      do {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("ZSTD_compressSequencesAndLiterals cannot generate an uncompressed block");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_cannotProduce_uncompressedBlock);
      } while (0);
    } else {
      U32 cBlockHeader;
      ((void)0);
      ZSTD_blockState_confirmRepcodesAndEntropyTables(&cctx->blockState);
      if (cctx->blockState.prevCBlock->entropy.fse.offcode_repeatMode == FSE_repeat_valid)
        cctx->blockState.prevCBlock->entropy.fse.offcode_repeatMode = FSE_repeat_check;
      cBlockHeader = lastBlock + (((U32)bt_compressed) << 1) + (U32)(compressedSeqsSize << 3);
      MEM_writeLE24(op, cBlockHeader);
      cBlockSize = ZSTD_blockHeaderSize + compressedSeqsSize;
      do {
      } while (0);
    }
    cSize += cBlockSize;
    op += cBlockSize;
    dstCapacity -= cBlockSize;
    cctx->isFirstBlock = 0;
    do {
    } while (0);
    if (lastBlock) {
      ((void)0);
      break;
    }
  }
  do {
    if (litSize != 0) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("literals must be entirely and exactly consumed");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_externalSequences_invalid);
    }
  } while (0);
  do {
    if (remaining != 0) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Sequences must represent a total of exactly srcSize=%zu", srcSize);
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_externalSequences_invalid);
    }
  } while (0);
  do {
  } while (0);
  return cSize;
}

c_fn size_t ZSTD_compressSequencesAndLiterals(ZSTD_CCtx * cctx, void * dst, size_t dstCapacity, const ZSTD_Sequence * inSeqs, size_t inSeqsSize, const void * literals, size_t litSize, size_t litCapacity, size_t decompressedSize) {
  BYTE * op = (BYTE *)dst;
  size_t cSize = 0;
  do {
  } while (0);
  ((void)0);
  if (litCapacity < litSize || litCapacity - litSize < 8) {
    do {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("literals buffer is not large enough: must be at least 8 bytes larger than litSize (risk of read out-of-bound)");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_workSpace_tooSmall);
    } while (0);
  }
  do {
    const size_t err_code = (ZSTD_CCtx_init_compressStream2(cctx, ZSTD_e_end, decompressedSize));
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("CCtx initialization failed");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  if (cctx->appliedParams.blockDelimiters == ZSTD_sf_noBlockDelimiters) {
    do {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("This mode is only compatible with explicit delimiters");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_frameParameter_unsupported);
    } while (0);
  }
  if (cctx->appliedParams.validateSequences) {
    do {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("This mode is not compatible with Sequence validation");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_parameter_unsupported);
    } while (0);
  }
  if (cctx->appliedParams.fParams.checksumFlag) {
    do {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("this mode is not compatible with frame checksum");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_frameParameter_unsupported);
    } while (0);
  }
  {
    const size_t frameHeaderSize = ZSTD_writeFrameHeader(op, dstCapacity, &cctx->appliedParams, decompressedSize, cctx->dictID);
    do {
      const size_t err_code = (frameHeaderSize);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("ZSTD_writeFrameHeader failed");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    op += frameHeaderSize;
    ((void)0);
    dstCapacity -= frameHeaderSize;
    cSize += frameHeaderSize;
  }
  {
    const size_t cBlocksSize = ZSTD_compressSequencesAndLiterals_internal(cctx, op, dstCapacity, inSeqs, inSeqsSize, literals, litSize, decompressedSize);
    do {
      const size_t err_code = (cBlocksSize);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Compressing blocks failed!");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    cSize += cBlocksSize;
    ((void)0);
    dstCapacity -= cBlocksSize;
  }
  do {
  } while (0);
  return cSize;
}

c_fn static ZSTD_inBuffer inBuffer_forEndFlush(const ZSTD_CStream * zcs) {
  const ZSTD_inBuffer nullInput = { 0, 0, 0 };
  const int stableInput = (zcs->appliedParams.inBufferMode == ZSTD_bm_stable) || (zcs->stableIn_notConsumed > 0);
  return stableInput ? zcs->expectedInBuffer : nullInput;
}

c_fn size_t ZSTD_flushStream(ZSTD_CStream * zcs, ZSTD_outBuffer * output) {
  ZSTD_inBuffer input = inBuffer_forEndFlush(zcs);
  input.size = input.pos;
  return ZSTD_compressStream2(zcs, output, &input, ZSTD_e_flush);
}

c_fn size_t ZSTD_endStream(ZSTD_CStream * zcs, ZSTD_outBuffer * output) {
  ZSTD_inBuffer input = inBuffer_forEndFlush(zcs);
  const size_t remainingToFlush = ZSTD_compressStream2(zcs, output, &input, ZSTD_e_end);
  do {
    const size_t err_code = (remainingToFlush);
    if (ERR_isError(err_code)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("ZSTD_compressStream2(,,ZSTD_e_end) failed");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return err_code;
    }
  } while (0);
  if (zcs->appliedParams.nbWorkers > 0)
    return remainingToFlush;
  {
    const size_t lastBlockSize = zcs->frameEnded ? 0 : 3;
    const size_t checksumSize = (size_t)(zcs->frameEnded ? 0 : zcs->appliedParams.fParams.checksumFlag * 4);
    const size_t toFlush = remainingToFlush + lastBlockSize + checksumSize;
    do {
    } while (0);
    return toFlush;
  }
}

c_pp "__attribute__((unused))"
c_global static const ZSTD_compressionParameters ZSTD_defaultCParameters[4][23] = { {
    { 19, 12, 13, 1, 6, 1, ZSTD_fast }, { 19, 13, 14, 1, 7, 0, ZSTD_fast }, { 20, 15, 16, 1, 6, 0, ZSTD_fast }, { 21, 16, 17, 1, 5, 0, ZSTD_dfast }, { 21, 18, 18, 1, 5, 0, ZSTD_dfast }, { 21, 18, 19, 3, 5, 2, ZSTD_greedy }, { 21, 18, 19, 3, 5, 4, ZSTD_lazy }, { 21, 19, 20, 4, 5, 8, ZSTD_lazy },
    { 21, 19, 20, 4, 5, 16, ZSTD_lazy2 }, { 22, 20, 21, 4, 5, 16, ZSTD_lazy2 }, { 22, 21, 22, 5, 5, 16, ZSTD_lazy2 }, { 22, 21, 22, 6, 5, 16, ZSTD_lazy2 }, { 22, 22, 23, 6, 5, 32, ZSTD_lazy2 }, { 22, 22, 22, 4, 5, 32, ZSTD_btlazy2 }, { 22, 22, 23, 5, 5, 32, ZSTD_btlazy2 }, { 22, 23, 23, 6, 5, 32, ZSTD_btlazy2 },
    { 22, 22, 22, 5, 5, 48, ZSTD_btopt }, { 23, 23, 22, 5, 4, 64, ZSTD_btopt }, { 23, 23, 22, 6, 3, 64, ZSTD_btultra }, { 23, 24, 22, 7, 3, 256, ZSTD_btultra2 }, { 25, 25, 23, 7, 3, 256, ZSTD_btultra2 }, { 26, 26, 24, 7, 3, 512, ZSTD_btultra2 }, { 27, 27, 25, 9, 3, 999, ZSTD_btultra2 }
  }, {
    { 18, 12, 13, 1, 5, 1, ZSTD_fast }, { 18, 13, 14, 1, 6, 0, ZSTD_fast }, { 18, 14, 14, 1, 5, 0, ZSTD_dfast }, { 18, 16, 16, 1, 4, 0, ZSTD_dfast }, { 18, 16, 17, 3, 5, 2, ZSTD_greedy }, { 18, 17, 18, 5, 5, 2, ZSTD_greedy }, { 18, 18, 19, 3, 5, 4, ZSTD_lazy }, { 18, 18, 19, 4, 4, 4, ZSTD_lazy },
    { 18, 18, 19, 4, 4, 8, ZSTD_lazy2 }, { 18, 18, 19, 5, 4, 8, ZSTD_lazy2 }, { 18, 18, 19, 6, 4, 8, ZSTD_lazy2 }, { 18, 18, 19, 5, 4, 12, ZSTD_btlazy2 }, { 18, 19, 19, 7, 4, 12, ZSTD_btlazy2 }, { 18, 18, 19, 4, 4, 16, ZSTD_btopt }, { 18, 18, 19, 4, 3, 32, ZSTD_btopt }, { 18, 18, 19, 6, 3, 128, ZSTD_btopt },
    { 18, 19, 19, 6, 3, 128, ZSTD_btultra }, { 18, 19, 19, 8, 3, 256, ZSTD_btultra }, { 18, 19, 19, 6, 3, 128, ZSTD_btultra2 }, { 18, 19, 19, 8, 3, 256, ZSTD_btultra2 }, { 18, 19, 19, 10, 3, 512, ZSTD_btultra2 }, { 18, 19, 19, 12, 3, 512, ZSTD_btultra2 }, { 18, 19, 19, 13, 3, 999, ZSTD_btultra2 }
  }, {
    { 17, 12, 12, 1, 5, 1, ZSTD_fast }, { 17, 12, 13, 1, 6, 0, ZSTD_fast }, { 17, 13, 15, 1, 5, 0, ZSTD_fast }, { 17, 15, 16, 2, 5, 0, ZSTD_dfast }, { 17, 17, 17, 2, 4, 0, ZSTD_dfast }, { 17, 16, 17, 3, 4, 2, ZSTD_greedy }, { 17, 16, 17, 3, 4, 4, ZSTD_lazy }, { 17, 16, 17, 3, 4, 8, ZSTD_lazy2 },
    { 17, 16, 17, 4, 4, 8, ZSTD_lazy2 }, { 17, 16, 17, 5, 4, 8, ZSTD_lazy2 }, { 17, 16, 17, 6, 4, 8, ZSTD_lazy2 }, { 17, 17, 17, 5, 4, 8, ZSTD_btlazy2 }, { 17, 18, 17, 7, 4, 12, ZSTD_btlazy2 }, { 17, 18, 17, 3, 4, 12, ZSTD_btopt }, { 17, 18, 17, 4, 3, 32, ZSTD_btopt }, { 17, 18, 17, 6, 3, 256, ZSTD_btopt },
    { 17, 18, 17, 6, 3, 128, ZSTD_btultra }, { 17, 18, 17, 8, 3, 256, ZSTD_btultra }, { 17, 18, 17, 10, 3, 512, ZSTD_btultra }, { 17, 18, 17, 5, 3, 256, ZSTD_btultra2 }, { 17, 18, 17, 7, 3, 512, ZSTD_btultra2 }, { 17, 18, 17, 9, 3, 512, ZSTD_btultra2 }, { 17, 18, 17, 11, 3, 999, ZSTD_btultra2 }
  }, {
    { 14, 12, 13, 1, 5, 1, ZSTD_fast }, { 14, 14, 15, 1, 5, 0, ZSTD_fast }, { 14, 14, 15, 1, 4, 0, ZSTD_fast }, { 14, 14, 15, 2, 4, 0, ZSTD_dfast }, { 14, 14, 14, 4, 4, 2, ZSTD_greedy }, { 14, 14, 14, 3, 4, 4, ZSTD_lazy }, { 14, 14, 14, 4, 4, 8, ZSTD_lazy2 }, { 14, 14, 14, 6, 4, 8, ZSTD_lazy2 },
    { 14, 14, 14, 8, 4, 8, ZSTD_lazy2 }, { 14, 15, 14, 5, 4, 8, ZSTD_btlazy2 }, { 14, 15, 14, 9, 4, 8, ZSTD_btlazy2 }, { 14, 15, 14, 3, 4, 12, ZSTD_btopt }, { 14, 15, 14, 4, 3, 24, ZSTD_btopt }, { 14, 15, 14, 5, 3, 32, ZSTD_btultra }, { 14, 15, 15, 6, 3, 64, ZSTD_btultra }, { 14, 15, 15, 7, 3, 256, ZSTD_btultra },
    { 14, 15, 15, 5, 3, 48, ZSTD_btultra2 }, { 14, 15, 15, 6, 3, 128, ZSTD_btultra2 }, { 14, 15, 15, 7, 3, 256, ZSTD_btultra2 }, { 14, 15, 15, 8, 3, 256, ZSTD_btultra2 }, { 14, 15, 15, 8, 3, 512, ZSTD_btultra2 }, { 14, 15, 15, 9, 3, 512, ZSTD_btultra2 }, { 14, 15, 15, 10, 3, 999, ZSTD_btultra2 }
  } };

c_fn int ZSTD_maxCLevel(void) {
  return 22;
}

c_fn int ZSTD_minCLevel(void) {
  return (int)-(1 << 17);
}

c_fn int ZSTD_defaultCLevel(void) {
  return 3;
}

c_fn static ZSTD_compressionParameters ZSTD_dedicatedDictSearch_getCParams(const int compressionLevel, const size_t dictSize) {
  ZSTD_compressionParameters cParams = ZSTD_getCParams_internal(compressionLevel, 0, dictSize, ZSTD_cpm_createCDict);
  switch (cParams.strategy) {
  case ZSTD_fast:
  case ZSTD_dfast:
    break;
  case ZSTD_greedy:
  case ZSTD_lazy:
  case ZSTD_lazy2:
    cParams.hashLog += 2;
  break;
  case ZSTD_btlazy2:
  case ZSTD_btopt:
  case ZSTD_btultra:
  case ZSTD_btultra2:
    break;
  }
  return cParams;
}

c_fn static int ZSTD_dedicatedDictSearch_isSupported(const ZSTD_compressionParameters * cParams) {
  return (cParams->strategy >= ZSTD_greedy) && (cParams->strategy <= ZSTD_lazy2) && (cParams->hashLog > cParams->chainLog) && (cParams->chainLog <= 24);
}

c_fn static void ZSTD_dedicatedDictSearch_revertCParams(ZSTD_compressionParameters * cParams) {
  switch (cParams->strategy) {
  case ZSTD_fast:
  case ZSTD_dfast:
    break;
  case ZSTD_greedy:
  case ZSTD_lazy:
  case ZSTD_lazy2:
    cParams->hashLog -= 2;
  if (cParams->hashLog < 6) {
    cParams->hashLog = 6;
  }
  break;
  case ZSTD_btlazy2:
  case ZSTD_btopt:
  case ZSTD_btultra:
  case ZSTD_btultra2:
    break;
  }
}

c_fn static U64 ZSTD_getCParamRowSize(U64 srcSizeHint, size_t dictSize, ZSTD_CParamMode_e mode) {
  switch (mode) {
  case ZSTD_cpm_unknown:
  case ZSTD_cpm_noAttachDict:
  case ZSTD_cpm_createCDict:
    break;
  case ZSTD_cpm_attachDict:
    dictSize = 0;
  break;
  default:
    ((void)0);
  break;
  }
  {
    const int unknown = srcSizeHint == (0ULL - 1);
    const size_t addedSize = unknown && dictSize > 0 ? 500 : 0;
    return unknown && dictSize == 0 ? (0ULL - 1) : srcSizeHint + dictSize + addedSize;
  }
}

c_fn static ZSTD_compressionParameters ZSTD_getCParams_internal(int compressionLevel, unsigned long long srcSizeHint, size_t dictSize, ZSTD_CParamMode_e mode) {
  const U64 rSize = ZSTD_getCParamRowSize(srcSizeHint, dictSize, mode);
  const U32 tableID = (rSize <= 256 * (1 << 10)) + (rSize <= 128 * (1 << 10)) + (rSize <= 16 * (1 << 10));
  int row;
  do {
  } while (0);
  if (compressionLevel == 0)
    row = 3;
  else
    if (compressionLevel < 0)
      row = 0;
    else
      if (compressionLevel > 22)
        row = 22;
      else
        row = compressionLevel;
  {
    ZSTD_compressionParameters cp = ZSTD_defaultCParameters[tableID][row];
    do {
    } while (0);
    if (compressionLevel < 0) {
      const int clampedCompressionLevel = ((ZSTD_minCLevel()) > (compressionLevel) ? (ZSTD_minCLevel()) : (compressionLevel));
      cp.targetLength = (unsigned int)(-clampedCompressionLevel);
    }
    return ZSTD_adjustCParams_internal(cp, srcSizeHint, dictSize, mode, ZSTD_ps_auto);
  }
}

c_fn ZSTD_compressionParameters ZSTD_getCParams(int compressionLevel, unsigned long long srcSizeHint, size_t dictSize) {
  if (srcSizeHint == 0)
    srcSizeHint = (0ULL - 1);
  return ZSTD_getCParams_internal(compressionLevel, srcSizeHint, dictSize, ZSTD_cpm_unknown);
}

c_fn static ZSTD_parameters ZSTD_getParams_internal(int compressionLevel, unsigned long long srcSizeHint, size_t dictSize, ZSTD_CParamMode_e mode) {
  ZSTD_parameters params;
  const ZSTD_compressionParameters cParams = ZSTD_getCParams_internal(compressionLevel, srcSizeHint, dictSize, mode);
  do {
  } while (0);
  __builtin_memset((&params), (0), ((sizeof((params)))));
  params.cParams = cParams;
  params.fParams.contentSizeFlag = 1;
  return params;
}

c_fn ZSTD_parameters ZSTD_getParams(int compressionLevel, unsigned long long srcSizeHint, size_t dictSize) {
  if (srcSizeHint == 0)
    srcSizeHint = (0ULL - 1);
  return ZSTD_getParams_internal(compressionLevel, srcSizeHint, dictSize, ZSTD_cpm_unknown);
}

c_fn void ZSTD_registerSequenceProducer(ZSTD_CCtx * zc, void * extSeqProdState, ZSTD_sequenceProducer_F extSeqProdFunc) {
  ((void)0);
  ZSTD_CCtxParams_registerSequenceProducer(&zc->requestedParams, extSeqProdState, extSeqProdFunc);
}

c_fn void ZSTD_CCtxParams_registerSequenceProducer(ZSTD_CCtx_params * params, void * extSeqProdState, ZSTD_sequenceProducer_F extSeqProdFunc) {
  ((void)0);
  if (extSeqProdFunc != 0) {
    params->extSeqProdFunc = extSeqProdFunc;
    params->extSeqProdState = extSeqProdState;
  } else {
    params->extSeqProdFunc = 0;
    params->extSeqProdState = 0;
  }
}

c_tu_end sourceTU

end Zstd.ZstdCompress
