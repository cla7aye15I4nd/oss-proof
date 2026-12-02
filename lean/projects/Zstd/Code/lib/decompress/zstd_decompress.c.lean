import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zstd.ZstdDecompress

open C99

c_tu_begin sourceTU "lib/decompress/zstd_decompress.c"


c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __int16_t int16_t;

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

c_pp "size_t ZSTD_decompress(void *, size_t, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_decompress(void * dst, size_t dstCapacity, const void * src, size_t compressedSize);

c_pp "unsigned long long ZSTD_getFrameContentSize(const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto unsigned long long ZSTD_getFrameContentSize(const void * src, size_t srcSize);

c_pp "unsigned long long ZSTD_getDecompressedSize(const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto unsigned long long ZSTD_getDecompressedSize(const void * src, size_t srcSize);

c_pp "size_t ZSTD_findFrameCompressedSize(const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_findFrameCompressedSize(const void * src, size_t srcSize);

c_typedef enum { ZSTD_frame, ZSTD_skippableFrame } ZSTD_FrameType_e;

c_typedef struct {
  unsigned long long frameContentSize;
  unsigned long long windowSize;
  unsigned int blockSizeMax;
  ZSTD_FrameType_e frameType;
  unsigned int headerSize;
  unsigned int dictID;
  unsigned int checksumFlag;
  unsigned int _reserved1;
  unsigned int _reserved2;
} ZSTD_FrameHeader;

c_pp "size_t ZSTD_getFrameHeader(ZSTD_FrameHeader *, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_getFrameHeader(ZSTD_FrameHeader * zfhPtr, const void * src, size_t srcSize);

c_pp "ZSTD_ErrorCode ZSTD_getErrorCode(size_t) __attribute__((visibility(\"default\")));"
c_proto ZSTD_ErrorCode ZSTD_getErrorCode(size_t functionResult);

c_fwd struct ZSTD_CCtx_s;

c_fwd struct ZSTD_DCtx_s;

c_typedef struct ZSTD_DCtx_s ZSTD_DCtx;

c_pp "ZSTD_DCtx * ZSTD_createDCtx(void) __attribute__((visibility(\"default\")));"
c_proto ZSTD_DCtx * ZSTD_createDCtx(void);

c_pp "size_t ZSTD_freeDCtx(ZSTD_DCtx *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_freeDCtx(ZSTD_DCtx * dctx);

c_pp "size_t ZSTD_decompressDCtx(ZSTD_DCtx *, void *, size_t, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_decompressDCtx(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize);

c_typedef struct {
  size_t error;
  int lowerBound;
  int upperBound;
} ZSTD_bounds;

c_typedef enum { ZSTD_reset_session_only = 1, ZSTD_reset_parameters = 2, ZSTD_reset_session_and_parameters = 3 } ZSTD_ResetDirective;

c_typedef enum { ZSTD_d_windowLogMax = 100, ZSTD_d_experimentalParam1 = 1000, ZSTD_d_experimentalParam2 = 1001, ZSTD_d_experimentalParam3 = 1002, ZSTD_d_experimentalParam4 = 1003, ZSTD_d_experimentalParam5 = 1004, ZSTD_d_experimentalParam6 = 1005 } ZSTD_dParameter;

c_pp "ZSTD_bounds ZSTD_dParam_getBounds(ZSTD_dParameter) __attribute__((visibility(\"default\")));"
c_proto ZSTD_bounds ZSTD_dParam_getBounds(ZSTD_dParameter dParam);

c_pp "size_t ZSTD_DCtx_setParameter(ZSTD_DCtx *, ZSTD_dParameter, int) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_DCtx_setParameter(ZSTD_DCtx * dctx, ZSTD_dParameter param, int value);

c_pp "size_t ZSTD_DCtx_reset(ZSTD_DCtx *, ZSTD_ResetDirective) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_DCtx_reset(ZSTD_DCtx * dctx, ZSTD_ResetDirective reset);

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

c_typedef ZSTD_DCtx ZSTD_DStream;

c_pp "ZSTD_DStream * ZSTD_createDStream(void) __attribute__((visibility(\"default\")));"
c_proto ZSTD_DStream * ZSTD_createDStream(void);

c_pp "size_t ZSTD_freeDStream(ZSTD_DStream *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_freeDStream(ZSTD_DStream * zds);

c_pp "size_t ZSTD_initDStream(ZSTD_DStream *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_initDStream(ZSTD_DStream * zds);

c_pp "size_t ZSTD_decompressStream(ZSTD_DStream *, ZSTD_outBuffer *, ZSTD_inBuffer *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_decompressStream(ZSTD_DStream * zds, ZSTD_outBuffer * output, ZSTD_inBuffer * input);

c_pp "size_t ZSTD_DStreamInSize(void) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_DStreamInSize(void);

c_pp "size_t ZSTD_DStreamOutSize(void) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_DStreamOutSize(void);

c_pp "size_t ZSTD_decompress_usingDict(ZSTD_DCtx *, void *, size_t, const void *, size_t, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_decompress_usingDict(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const void * dict, size_t dictSize);

c_fwd struct ZSTD_DDict_s;

c_typedef struct ZSTD_DDict_s ZSTD_DDict;

c_pp "size_t ZSTD_freeDDict(ZSTD_DDict *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_freeDDict(ZSTD_DDict * ddict);

c_pp "size_t ZSTD_decompress_usingDDict(ZSTD_DCtx *, void *, size_t, const void *, size_t, const ZSTD_DDict *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_decompress_usingDDict(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const ZSTD_DDict * ddict);

c_pp "unsigned int ZSTD_getDictID_fromDict(const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto unsigned int ZSTD_getDictID_fromDict(const void * dict, size_t dictSize);

c_pp "unsigned int ZSTD_getDictID_fromDDict(const ZSTD_DDict *) __attribute__((visibility(\"default\")));"
c_proto unsigned int ZSTD_getDictID_fromDDict(const ZSTD_DDict * ddict);

c_pp "unsigned int ZSTD_getDictID_fromFrame(const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto unsigned int ZSTD_getDictID_fromFrame(const void * src, size_t srcSize);

c_typedef enum { ZSTD_dct_auto = 0, ZSTD_dct_rawContent = 1, ZSTD_dct_fullDict = 2 } ZSTD_dictContentType_e;

c_typedef enum { ZSTD_dlm_byCopy = 0, ZSTD_dlm_byRef = 1 } ZSTD_dictLoadMethod_e;

c_pp "size_t ZSTD_DCtx_loadDictionary(ZSTD_DCtx *, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_DCtx_loadDictionary(ZSTD_DCtx * dctx, const void * dict, size_t dictSize);

c_pp "size_t ZSTD_DCtx_loadDictionary_advanced(ZSTD_DCtx *, const void *, size_t, ZSTD_dictLoadMethod_e, ZSTD_dictContentType_e) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_DCtx_loadDictionary_advanced(ZSTD_DCtx * dctx, const void * dict, size_t dictSize, ZSTD_dictLoadMethod_e dictLoadMethod, ZSTD_dictContentType_e dictContentType);

c_pp "size_t ZSTD_DCtx_refDDict(ZSTD_DCtx *, const ZSTD_DDict *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_DCtx_refDDict(ZSTD_DCtx * dctx, const ZSTD_DDict * ddict);

c_pp "size_t ZSTD_DCtx_refPrefix(ZSTD_DCtx *, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_DCtx_refPrefix(ZSTD_DCtx * dctx, const void * prefix, size_t prefixSize);

c_pp "size_t ZSTD_sizeof_DCtx(const ZSTD_DCtx *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_sizeof_DCtx(const ZSTD_DCtx * dctx);

c_pp "size_t ZSTD_sizeof_DStream(const ZSTD_DStream *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_sizeof_DStream(const ZSTD_DStream * zds);

c_pp "size_t ZSTD_sizeof_DDict(const ZSTD_DDict *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_sizeof_DDict(const ZSTD_DDict * ddict);

c_fwd struct ZSTD_CCtx_params_s;

c_typedef enum { ZSTD_f_zstd1 = 0, ZSTD_f_zstd1_magicless = 1 } ZSTD_format_e;

c_typedef enum { ZSTD_d_validateChecksum = 0, ZSTD_d_ignoreChecksum = 1 } ZSTD_forceIgnoreChecksum_e;

c_typedef enum { ZSTD_rmd_refSingleDDict = 0, ZSTD_rmd_refMultipleDDicts = 1 } ZSTD_refMultipleDDicts_e;

c_pp "unsigned long long ZSTD_findDecompressedSize(const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto unsigned long long ZSTD_findDecompressedSize(const void * src, size_t srcSize);

c_pp "unsigned long long ZSTD_decompressBound(const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto unsigned long long ZSTD_decompressBound(const void * src, size_t srcSize);

c_pp "size_t ZSTD_frameHeaderSize(const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_frameHeaderSize(const void * src, size_t srcSize);

c_pp "size_t ZSTD_getFrameHeader_advanced(ZSTD_FrameHeader *, const void *, size_t, ZSTD_format_e) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_getFrameHeader_advanced(ZSTD_FrameHeader * zfhPtr, const void * src, size_t srcSize, ZSTD_format_e format);

c_pp "size_t ZSTD_decompressionMargin(const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_decompressionMargin(const void * src, size_t srcSize);

c_pp "size_t ZSTD_readSkippableFrame(void *, size_t, unsigned int *, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_readSkippableFrame(void * dst, size_t dstCapacity, unsigned int * magicVariant, const void * src, size_t srcSize);

c_pp "unsigned int ZSTD_isSkippableFrame(const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto unsigned int ZSTD_isSkippableFrame(const void * buffer, size_t size);

c_pp "size_t ZSTD_estimateDCtxSize(void) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_estimateDCtxSize(void);

c_pp "size_t ZSTD_estimateDStreamSize(size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_estimateDStreamSize(size_t maxWindowSize);

c_pp "size_t ZSTD_estimateDStreamSize_fromFrame(const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_estimateDStreamSize_fromFrame(const void * src, size_t srcSize);

c_pp "ZSTD_DCtx * ZSTD_initStaticDCtx(void *, size_t) __attribute__((visibility(\"default\")));"
c_proto ZSTD_DCtx * ZSTD_initStaticDCtx(void * workspace, size_t workspaceSize);

c_pp "ZSTD_DStream * ZSTD_initStaticDStream(void *, size_t) __attribute__((visibility(\"default\")));"
c_proto ZSTD_DStream * ZSTD_initStaticDStream(void * workspace, size_t workspaceSize);

c_typedef void * (*ZSTD_allocFunction)(void *, size_t);

c_typedef void (*ZSTD_freeFunction)(void *, void *);

c_typedef struct {
  ZSTD_allocFunction customAlloc;
  ZSTD_freeFunction customFree;
  void * opaque;
} ZSTD_customMem;

c_pp "__attribute__((unused))"
c_global static const ZSTD_customMem ZSTD_defaultCMem = { 0, 0, 0 };

c_pp "ZSTD_DCtx * ZSTD_createDCtx_advanced(ZSTD_customMem) __attribute__((visibility(\"default\")));"
c_proto ZSTD_DCtx * ZSTD_createDCtx_advanced(ZSTD_customMem customMem);

c_pp "ZSTD_DStream * ZSTD_createDStream_advanced(ZSTD_customMem) __attribute__((visibility(\"default\")));"
c_proto ZSTD_DStream * ZSTD_createDStream_advanced(ZSTD_customMem customMem);

c_pp "unsigned int ZSTD_isFrame(const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto unsigned int ZSTD_isFrame(const void * buffer, size_t size);

c_pp "size_t ZSTD_DCtx_loadDictionary_byReference(ZSTD_DCtx *, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_DCtx_loadDictionary_byReference(ZSTD_DCtx * dctx, const void * dict, size_t dictSize);

c_pp "size_t ZSTD_DCtx_refPrefix_advanced(ZSTD_DCtx *, const void *, size_t, ZSTD_dictContentType_e) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_DCtx_refPrefix_advanced(ZSTD_DCtx * dctx, const void * prefix, size_t prefixSize, ZSTD_dictContentType_e dictContentType);

c_pp "size_t ZSTD_DCtx_setMaxWindowSize(ZSTD_DCtx *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_DCtx_setMaxWindowSize(ZSTD_DCtx * dctx, size_t maxWindowSize);

c_pp "size_t ZSTD_DCtx_getParameter(ZSTD_DCtx *, ZSTD_dParameter, int *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_DCtx_getParameter(ZSTD_DCtx * dctx, ZSTD_dParameter param, int * value);

c_pp "size_t ZSTD_DCtx_setFormat(ZSTD_DCtx *, ZSTD_format_e) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_DCtx_setFormat(ZSTD_DCtx * dctx, ZSTD_format_e format);

c_pp "size_t ZSTD_decompressStream_simpleArgs(ZSTD_DCtx *, void *, size_t, size_t *, const void *, size_t, size_t *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_decompressStream_simpleArgs(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, size_t * dstPos, const void * src, size_t srcSize, size_t * srcPos);

c_pp "size_t ZSTD_initDStream_usingDict(ZSTD_DStream *, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_initDStream_usingDict(ZSTD_DStream * zds, const void * dict, size_t dictSize);

c_pp "size_t ZSTD_initDStream_usingDDict(ZSTD_DStream *, const ZSTD_DDict *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_initDStream_usingDDict(ZSTD_DStream * zds, const ZSTD_DDict * ddict);

c_pp "size_t ZSTD_resetDStream(ZSTD_DStream *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_resetDStream(ZSTD_DStream * zds);

c_pp "size_t ZSTD_decodingBufferSize_min(unsigned long long, unsigned long long) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_decodingBufferSize_min(unsigned long long windowSize, unsigned long long frameContentSize);

c_pp "size_t ZSTD_decompressBegin(ZSTD_DCtx *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_decompressBegin(ZSTD_DCtx * dctx);

c_pp "size_t ZSTD_decompressBegin_usingDict(ZSTD_DCtx *, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_decompressBegin_usingDict(ZSTD_DCtx * dctx, const void * dict, size_t dictSize);

c_pp "size_t ZSTD_decompressBegin_usingDDict(ZSTD_DCtx *, const ZSTD_DDict *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_decompressBegin_usingDDict(ZSTD_DCtx * dctx, const ZSTD_DDict * ddict);

c_pp "size_t ZSTD_nextSrcSizeToDecompress(ZSTD_DCtx *) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_nextSrcSizeToDecompress(ZSTD_DCtx * dctx);

c_pp "size_t ZSTD_decompressContinue(ZSTD_DCtx *, void *, size_t, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_decompressContinue(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize);

c_typedef enum { ZSTDnit_frameHeader, ZSTDnit_blockHeader, ZSTDnit_block, ZSTDnit_lastBlock, ZSTDnit_checksum, ZSTDnit_skippableFrame } ZSTD_nextInputType_e;

c_pp "ZSTD_nextInputType_e ZSTD_nextInputType(ZSTD_DCtx *) __attribute__((visibility(\"default\")));"
c_proto ZSTD_nextInputType_e ZSTD_nextInputType(ZSTD_DCtx * dctx);

c_pp "size_t ZSTD_insertBlock(ZSTD_DCtx *, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_insertBlock(ZSTD_DCtx * dctx, const void * blockStart, size_t blockSize);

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

c_typedef U32 HUF_DTable;

c_proto size_t HUF_readDTableX2_wksp(HUF_DTable * DTable, const void * src, size_t srcSize, void * workSpace, size_t wkspSize, int flags);

c_typedef enum { XXH_OK = 0, XXH_ERROR } XXH_errorcode;

c_typedef uint32_t XXH32_hash_t;

c_typedef uint64_t XXH64_hash_t;

c_pp "XXH64_hash_t ZSTD_XXH64(const void *, size_t, XXH64_hash_t) __attribute__((pure));"
c_proto XXH64_hash_t ZSTD_XXH64(const void * input, size_t length, XXH64_hash_t seed);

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

c_fwd struct ZSTD_DCtx_s;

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

c_pp "ZSTD_TraceCtx ZSTD_trace_decompress_begin(const struct ZSTD_DCtx_s *) __attribute__((weak));"
c_proto ZSTD_TraceCtx ZSTD_trace_decompress_begin(const struct ZSTD_DCtx_s * dctx);

c_pp "void ZSTD_trace_decompress_end(ZSTD_TraceCtx, const ZSTD_Trace *) __attribute__((weak));"
c_proto void ZSTD_trace_decompress_end(ZSTD_TraceCtx ctx, const ZSTD_Trace * trace);

c_pp "__attribute__((unused))"
c_global static const U32 repStartValue[3] = { 1, 4, 8 };

c_pp "__attribute__((unused))"
c_global static const size_t ZSTD_fcs_fieldSize[4] = { 0, 2, 4, 8 };

c_pp "__attribute__((unused))"
c_global static const size_t ZSTD_did_fieldSize[4] = { 0, 1, 2, 4 };

c_pp "__attribute__((unused))"
c_global static const size_t ZSTD_blockHeaderSize = 3;

c_typedef enum { bt_raw, bt_rle, bt_compressed, bt_reserved } blockType_e;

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

c_typedef struct {
  size_t nbBlocks;
  size_t compressedSize;
  unsigned long long decompressedBound;
} ZSTD_frameSizeInfo;

c_typedef struct {
  blockType_e blockType;
  U32 lastBlock;
  U32 origSize;
} blockProperties_t;

c_proto size_t ZSTD_getcBlockSize(const void * src, size_t srcSize, blockProperties_t * bpPtr);

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuSupportsBmi2(void) {
  ZSTD_cpuid_t cpuid = ZSTD_cpuid();
  return ZSTD_cpuid_bmi1(cpuid) && ZSTD_cpuid_bmi2(cpuid);
}

c_pp "__attribute__((unused))"
c_global static const U32 LL_base[36] = {
  0, 1, 2, 3, 4, 5, 6, 7,
  8, 9, 10, 11, 12, 13, 14, 15,
  16, 18, 20, 22, 24, 28, 32, 40,
  48, 64, 128, 256, 512, 1024, 2048, 4096,
  8192, 16384, 32768, 65536
};

c_pp "__attribute__((unused))"
c_global static const U32 OF_base[32] = {
  0, 1, 1, 5, 13, 29, 61, 125,
  253, 509, 1021, 2045, 4093, 8189, 16381, 32765,
  65533, 131069, 262141, 524285, 1048573, 2097149, 4194301, 8388605,
  16777213, 33554429, 67108861, 134217725, 268435453, 536870909, 1073741821, 2147483645
};

c_pp "__attribute__((unused))"
c_global static const U8 OF_bits[32] = {
  0, 1, 2, 3, 4, 5, 6, 7,
  8, 9, 10, 11, 12, 13, 14, 15,
  16, 17, 18, 19, 20, 21, 22, 23,
  24, 25, 26, 27, 28, 29, 30, 31
};

c_pp "__attribute__((unused))"
c_global static const U32 ML_base[53] = {
  3, 4, 5, 6, 7, 8, 9, 10,
  11, 12, 13, 14, 15, 16, 17, 18,
  19, 20, 21, 22, 23, 24, 25, 26,
  27, 28, 29, 30, 31, 32, 33, 34,
  35, 37, 39, 41, 43, 47, 51, 59,
  67, 83, 99, 131, 259, 515, 1027, 2051,
  4099, 8195, 16387, 32771, 65539
};

c_typedef struct {
  U16 nextState;
  BYTE nbAdditionalBits;
  BYTE nbBits;
  U32 baseValue;
} ZSTD_seqSymbol;

c_typedef struct {
  ZSTD_seqSymbol LLTable[513];
  ZSTD_seqSymbol OFTable[257];
  ZSTD_seqSymbol MLTable[513];
  HUF_DTable hufTable[4097];
  U32 rep[3];
  U32 workspace[157];
} ZSTD_entropyDTables_t;

c_typedef enum { ZSTDds_getFrameHeaderSize, ZSTDds_decodeFrameHeader, ZSTDds_decodeBlockHeader, ZSTDds_decompressBlock, ZSTDds_decompressLastBlock, ZSTDds_checkChecksum, ZSTDds_decodeSkippableHeader, ZSTDds_skipFrame } ZSTD_dStage;

c_typedef enum { zdss_init = 0, zdss_loadHeader, zdss_read, zdss_load, zdss_flush } ZSTD_dStreamStage;

c_typedef enum { ZSTD_use_indefinitely = -1, ZSTD_dont_use = 0, ZSTD_use_once = 1 } ZSTD_dictUses_e;

c_typedef struct {
  const ZSTD_DDict * * ddictPtrTable;
  size_t ddictPtrTableSize;
  size_t ddictPtrCount;
} ZSTD_DDictHashSet;

c_typedef enum { ZSTD_not_in_dst = 0, ZSTD_in_dst = 1, ZSTD_split = 2 } ZSTD_litLocation_e;

c_struct ZSTD_DCtx_s {
  const ZSTD_seqSymbol * LLTptr;
  const ZSTD_seqSymbol * MLTptr;
  const ZSTD_seqSymbol * OFTptr;
  const HUF_DTable * HUFptr;
  ZSTD_entropyDTables_t entropy;
  U32 workspace[640];
  const void * previousDstEnd;
  const void * prefixStart;
  const void * virtualStart;
  const void * dictEnd;
  size_t expected;
  ZSTD_FrameHeader fParams;
  U64 processedCSize;
  U64 decodedSize;
  blockType_e bType;
  ZSTD_dStage stage;
  U32 litEntropy;
  U32 fseEntropy;
  XXH64_state_t xxhState;
  size_t headerSize;
  ZSTD_format_e format;
  ZSTD_forceIgnoreChecksum_e forceIgnoreChecksum;
  U32 validateChecksum;
  const BYTE * litPtr;
  ZSTD_customMem customMem;
  size_t litSize;
  size_t rleSize;
  size_t staticSize;
  int isFrameDecompression;
  int bmi2;
  ZSTD_DDict * ddictLocal;
  const ZSTD_DDict * ddict;
  U32 dictID;
  int ddictIsCold;
  ZSTD_dictUses_e dictUses;
  ZSTD_DDictHashSet * ddictSet;
  ZSTD_refMultipleDDicts_e refMultipleDDicts;
  int disableHufAsm;
  int maxBlockSizeParam;
  ZSTD_dStreamStage streamStage;
  char * inBuff;
  size_t inBuffSize;
  size_t inPos;
  size_t maxWindowSize;
  char * outBuff;
  size_t outBuffSize;
  size_t outStart;
  size_t outEnd;
  size_t lhSize;
  U32 hostageByte;
  int noForwardProgress;
  ZSTD_bufferMode_e outBufferMode;
  ZSTD_outBuffer expectedOutBuffer;
  BYTE * litBuffer;
  const BYTE * litBufferEnd;
  ZSTD_litLocation_e litBufferLocation;
  BYTE litExtraBuffer[65568];
  BYTE headerBuffer[18];
  size_t oversizedDuration;
  ZSTD_TraceCtx traceCtx;
  size_t traceDictSize;
};

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_DCtx_get_bmi2(const struct ZSTD_DCtx_s * dctx) {
  return dctx->bmi2;
}

c_proto size_t ZSTD_loadDEntropy(ZSTD_entropyDTables_t * entropy, const void *const dict, const size_t dictSize);

c_proto void ZSTD_checkContinuity(ZSTD_DCtx * dctx, const void * dst, size_t dstSize);

c_proto const void * ZSTD_DDict_dictContent(const ZSTD_DDict * ddict);

c_proto size_t ZSTD_DDict_dictSize(const ZSTD_DDict * ddict);

c_proto void ZSTD_copyDDictParameters(ZSTD_DCtx * dctx, const ZSTD_DDict * ddict);

c_proto size_t ZSTD_createDDict_advanced_internal(ZSTD_DDict * * ddictPtr, const void * dict, size_t dictSize, ZSTD_dictLoadMethod_e dictLoadMethod, ZSTD_dictContentType_e dictContentType, ZSTD_customMem customMem);

c_typedef enum { not_streaming = 0, is_streaming = 1 } streaming_operation;

c_proto size_t ZSTD_decompressBlock_internal(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const streaming_operation streaming);

c_proto void ZSTD_buildFSETable(ZSTD_seqSymbol * dt, const short * normalizedCounter, unsigned int maxSymbolValue, const U32 * baseValue, const U8 * nbAdditionalBits, unsigned int tableLog, void * wksp, size_t wkspSize, int bmi2);

c_fn static size_t ZSTD_DDictHashSet_getIndex(const ZSTD_DDictHashSet * hashSet, U32 dictID) {
  const U64 hash = ZSTD_XXH64(&dictID, (sizeof(U32)), 0);
  return hash & (hashSet->ddictPtrTableSize - 1);
}

c_fn static size_t ZSTD_DDictHashSet_emplaceDDict(ZSTD_DDictHashSet * hashSet, const ZSTD_DDict * ddict) {
  const U32 dictID = ZSTD_getDictID_fromDDict(ddict);
  size_t idx = ZSTD_DDictHashSet_getIndex(hashSet, dictID);
  const size_t idxRangeMask = hashSet->ddictPtrTableSize - 1;
  do {
    if (hashSet->ddictPtrCount == hashSet->ddictPtrTableSize) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Hash set is full!");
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
  } while (0);
  while (hashSet->ddictPtrTable[idx] != 0) {
    if (ZSTD_getDictID_fromDDict(hashSet->ddictPtrTable[idx]) == dictID) {
      do {
      } while (0);
      hashSet->ddictPtrTable[idx] = ddict;
      return 0;
    }
    idx = (idx + 1) & idxRangeMask;
  }
  do {
  } while (0);
  hashSet->ddictPtrTable[idx] = ddict;
  hashSet->ddictPtrCount++;
  return 0;
}

c_fn static size_t ZSTD_DDictHashSet_expand(ZSTD_DDictHashSet * hashSet, ZSTD_customMem customMem) {
  size_t newTableSize = hashSet->ddictPtrTableSize * 2;
  const ZSTD_DDict * * newTable = (const ZSTD_DDict * *)ZSTD_customCalloc((sizeof(ZSTD_DDict *)) * newTableSize, customMem);
  const ZSTD_DDict * * oldTable = hashSet->ddictPtrTable;
  size_t oldTableSize = hashSet->ddictPtrTableSize;
  size_t i;
  do {
  } while (0);
  do {
    if (!newTable) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Expanded hashset allocation failed!");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_memory_allocation);
    }
  } while (0);
  hashSet->ddictPtrTable = newTable;
  hashSet->ddictPtrTableSize = newTableSize;
  hashSet->ddictPtrCount = 0;
  for (i = 0; i < oldTableSize; ++i) {
    if (oldTable[i] != 0) {
      do {
        const size_t err_code = (ZSTD_DDictHashSet_emplaceDDict(hashSet, oldTable[i]));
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
  }
  ZSTD_customFree((void *)oldTable, customMem);
  do {
  } while (0);
  return 0;
}

c_fn static const ZSTD_DDict * ZSTD_DDictHashSet_getDDict(const ZSTD_DDictHashSet * hashSet, U32 dictID) {
  size_t idx = ZSTD_DDictHashSet_getIndex(hashSet, dictID);
  const size_t idxRangeMask = hashSet->ddictPtrTableSize - 1;
  do {
  } while (0);
  while (hashSet->ddictPtrTable[idx] != 0) {
    if (ZSTD_getDictID_fromDDict(hashSet->ddictPtrTable[idx]) == dictID)
      break;
    idx = (idx + 1) & idxRangeMask;
  }
  do {
  } while (0);
  return hashSet->ddictPtrTable[idx];
}

c_fn static ZSTD_DDictHashSet * ZSTD_createDDictHashSet(ZSTD_customMem customMem) {
  ZSTD_DDictHashSet * ret = (ZSTD_DDictHashSet *)ZSTD_customMalloc((sizeof(ZSTD_DDictHashSet)), customMem);
  do {
  } while (0);
  if (!ret)
    return 0;
  ret->ddictPtrTable = (const ZSTD_DDict * *)ZSTD_customCalloc(64 * (sizeof(ZSTD_DDict *)), customMem);
  if (!ret->ddictPtrTable) {
    ZSTD_customFree(ret, customMem);
    return 0;
  }
  ret->ddictPtrTableSize = 64;
  ret->ddictPtrCount = 0;
  return ret;
}

c_fn static void ZSTD_freeDDictHashSet(ZSTD_DDictHashSet * hashSet, ZSTD_customMem customMem) {
  do {
  } while (0);
  if (hashSet && hashSet->ddictPtrTable) {
    ZSTD_customFree((void *)hashSet->ddictPtrTable, customMem);
  }
  if (hashSet) {
    ZSTD_customFree(hashSet, customMem);
  }
}

c_fn static size_t ZSTD_DDictHashSet_addDDict(ZSTD_DDictHashSet * hashSet, const ZSTD_DDict * ddict, ZSTD_customMem customMem) {
  do {
  } while (0);
  if (hashSet->ddictPtrCount * 4 >= hashSet->ddictPtrTableSize * 3) {
    do {
      const size_t err_code = (ZSTD_DDictHashSet_expand(hashSet, customMem));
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
  do {
    const size_t err_code = (ZSTD_DDictHashSet_emplaceDDict(hashSet, ddict));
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

c_fn size_t ZSTD_sizeof_DCtx(const ZSTD_DCtx * dctx) {
  if (dctx == 0)
    return 0;
  return (sizeof((*dctx))) + ZSTD_sizeof_DDict(dctx->ddictLocal) + dctx->inBuffSize + dctx->outBuffSize;
}

c_fn size_t ZSTD_estimateDCtxSize(void) {
  return (sizeof(ZSTD_DCtx));
}

c_fn static size_t ZSTD_startingInputLength(ZSTD_format_e format) {
  const size_t startingInputLength = ((format) == ZSTD_f_zstd1 ? 5 : 1);
  ((void)0);
  return startingInputLength;
}

c_fn static void ZSTD_DCtx_resetParameters(ZSTD_DCtx * dctx) {
  ((void)0);
  dctx->format = ZSTD_f_zstd1;
  dctx->maxWindowSize = (((U32)1 << 27) + 1);
  dctx->outBufferMode = ZSTD_bm_buffered;
  dctx->forceIgnoreChecksum = ZSTD_d_validateChecksum;
  dctx->refMultipleDDicts = ZSTD_rmd_refSingleDDict;
  dctx->disableHufAsm = 0;
  dctx->maxBlockSizeParam = 0;
}

c_fn static void ZSTD_initDCtx_internal(ZSTD_DCtx * dctx, ZSTD_customMem customMem) {
  dctx->customMem = customMem;
  dctx->staticSize = 0;
  dctx->ddict = 0;
  dctx->ddictLocal = 0;
  dctx->dictEnd = 0;
  dctx->ddictIsCold = 0;
  dctx->dictUses = ZSTD_dont_use;
  dctx->inBuff = 0;
  dctx->inBuffSize = 0;
  dctx->outBuffSize = 0;
  dctx->streamStage = zdss_init;
  dctx->stage = ZSTDds_getFrameHeaderSize;
  dctx->expected = 0;
  dctx->noForwardProgress = 0;
  dctx->oversizedDuration = 0;
  dctx->isFrameDecompression = 1;
  do {
    (dctx->bmi2) = (ZSTD_cpuSupportsBmi2());
  } while (0);
  dctx->ddictSet = 0;
  ZSTD_DCtx_resetParameters(dctx);
}

c_fn ZSTD_DCtx * ZSTD_initStaticDCtx(void * workspace, size_t workspaceSize) {
  ZSTD_DCtx *const dctx = (ZSTD_DCtx *)workspace;
  if ((size_t)workspace & 7)
    return 0;
  if (workspaceSize < (sizeof(ZSTD_DCtx)))
    return 0;
  ZSTD_initDCtx_internal(dctx, ZSTD_defaultCMem);
  dctx->staticSize = workspaceSize;
  dctx->inBuff = (char *)(dctx + 1);
  return dctx;
}

c_fn static ZSTD_DCtx * ZSTD_createDCtx_internal(ZSTD_customMem customMem) {
  if ((!customMem.customAlloc) ^ (!customMem.customFree))
    return 0;
  {
    ZSTD_DCtx *const dctx = (ZSTD_DCtx *)ZSTD_customMalloc((sizeof((*dctx))), customMem);
    if (!dctx)
      return 0;
    ZSTD_initDCtx_internal(dctx, customMem);
    return dctx;
  }
}

c_fn ZSTD_DCtx * ZSTD_createDCtx_advanced(ZSTD_customMem customMem) {
  return ZSTD_createDCtx_internal(customMem);
}

c_fn ZSTD_DCtx * ZSTD_createDCtx(void) {
  do {
  } while (0);
  return ZSTD_createDCtx_internal(ZSTD_defaultCMem);
}

c_fn static void ZSTD_clearDict(ZSTD_DCtx * dctx) {
  ZSTD_freeDDict(dctx->ddictLocal);
  dctx->ddictLocal = 0;
  dctx->ddict = 0;
  dctx->dictUses = ZSTD_dont_use;
}

c_fn static void ZSTD_DCtx_resetSession(ZSTD_DCtx * dctx) {
  if (dctx->streamStage != zdss_init && dctx->dictUses == ZSTD_use_once)
    ZSTD_clearDict(dctx);
  dctx->streamStage = zdss_init;
  dctx->noForwardProgress = 0;
  dctx->isFrameDecompression = 1;
}

c_fn static void ZSTD_clearDDictSet(ZSTD_DCtx * dctx) {
  if (dctx->ddictSet != 0) {
    ((void)0);
    ZSTD_freeDDictHashSet(dctx->ddictSet, dctx->customMem);
    dctx->ddictSet = 0;
  }
}

c_fn size_t ZSTD_freeDCtx(ZSTD_DCtx * dctx) {
  if (dctx == 0)
    return 0;
  do {
    if (dctx->staticSize) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("not compatible with static DCtx");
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
    const ZSTD_customMem cMem = dctx->customMem;
    ZSTD_clearDict(dctx);
    ZSTD_customFree(dctx->inBuff, cMem);
    dctx->inBuff = 0;
    ZSTD_clearDDictSet(dctx);
    ZSTD_customFree(dctx, cMem);
    return 0;
  }
}

c_fn static size_t ZSTD_DCtx_getFrameDDict(const ZSTD_DCtx * dctx, U32 dictID, const ZSTD_DDict * * ddict) {
  const ZSTD_DDict * frameDDict;
  ((void)0);
  ((void)0);
  ((void)0);
  do {
  } while (0);
  frameDDict = ZSTD_DDictHashSet_getDDict(dctx->ddictSet, dictID);
  do {
    if (frameDDict == 0 && dictID != 0) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("No matching DDict in the set");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_dictionary_wrong);
    }
  } while (0);
  do {
  } while (0);
  ((void)0);
  *ddict = frameDDict;
  return 0;
}

c_fn unsigned int ZSTD_isFrame(const void * buffer, size_t size) {
  if (size < 4)
    return 0;
  {
    const U32 magic = MEM_readLE32(buffer);
    if (magic == 4247762216U)
      return 1;
    if ((magic & 4294967280U) == 407710288)
      return 1;
  }
  return 0;
}

c_fn unsigned int ZSTD_isSkippableFrame(const void * buffer, size_t size) {
  if (size < 4)
    return 0;
  {
    const U32 magic = MEM_readLE32(buffer);
    if ((magic & 4294967280U) == 407710288)
      return 1;
  }
  return 0;
}

c_fn static size_t ZSTD_frameHeaderSize_internal(const void * src, size_t srcSize, ZSTD_format_e format) {
  const size_t minInputSize = ZSTD_startingInputLength(format);
  do {
    if (srcSize < minInputSize) {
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
      return ((size_t)-ZSTD_error_srcSize_wrong);
    }
  } while (0);
  {
    const BYTE fhd = ((const BYTE *)src)[minInputSize - 1];
    const U32 dictID = fhd & 3;
    const U32 singleSegment = (fhd >> 5) & 1;
    const U32 fcsId = fhd >> 6;
    return minInputSize + !singleSegment + ZSTD_did_fieldSize[dictID] + ZSTD_fcs_fieldSize[fcsId] + (singleSegment && !fcsId);
  }
}

c_fn size_t ZSTD_frameHeaderSize(const void * src, size_t srcSize) {
  return ZSTD_frameHeaderSize_internal(src, srcSize, ZSTD_f_zstd1);
}

c_fn size_t ZSTD_getFrameHeader_advanced(ZSTD_FrameHeader * zfhPtr, const void * src, size_t srcSize, ZSTD_format_e format) {
  const BYTE * ip = (const BYTE *)src;
  const size_t minInputSize = ZSTD_startingInputLength(format);
  do {
  } while (0);
  if (srcSize > 0) {
    do {
      if (src == 0) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("invalid parameter : src==NULL, but srcSize>0");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_GENERIC);
      }
    } while (0);
  }
  if (srcSize < minInputSize) {
    if (srcSize > 0 && format != ZSTD_f_zstd1_magicless) {
      const size_t toCopy = ((4) < (srcSize) ? (4) : (srcSize));
      unsigned char hbuf[4];
      MEM_writeLE32(hbuf, 4247762216U);
      ((void)0);
      __builtin_memcpy((hbuf), (src), (toCopy));
      if (MEM_readLE32(hbuf) != 4247762216U) {
        MEM_writeLE32(hbuf, 407710288);
        __builtin_memcpy((hbuf), (src), (toCopy));
        if ((MEM_readLE32(hbuf) & 4294967280U) != 407710288) {
          do {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("first bytes don't correspond to any supported magic number");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_prefix_unknown);
          } while (0);
        }
      }
    }
    return minInputSize;
  }
  __builtin_memset((zfhPtr), (0), ((sizeof((*zfhPtr)))));
  if ((format != ZSTD_f_zstd1_magicless) && (MEM_readLE32(src) != 4247762216U)) {
    if ((MEM_readLE32(src) & 4294967280U) == 407710288) {
      if (srcSize < 8)
        return 8;
      __builtin_memset((zfhPtr), (0), ((sizeof((*zfhPtr)))));
      zfhPtr->frameType = ZSTD_skippableFrame;
      zfhPtr->dictID = MEM_readLE32(src) - 407710288;
      zfhPtr->headerSize = 8;
      zfhPtr->frameContentSize = MEM_readLE32((const char *)src + 4);
      return 0;
    }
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
      return ((size_t)-ZSTD_error_prefix_unknown);
    } while (0);
  }
  {
    const size_t fhsize = ZSTD_frameHeaderSize_internal(src, srcSize, format);
    if (srcSize < fhsize)
      return fhsize;
    zfhPtr->headerSize = (U32)fhsize;
  }
  {
    const BYTE fhdByte = ip[minInputSize - 1];
    size_t pos = minInputSize;
    const U32 dictIDSizeCode = fhdByte & 3;
    const U32 checksumFlag = (fhdByte >> 2) & 1;
    const U32 singleSegment = (fhdByte >> 5) & 1;
    const U32 fcsID = fhdByte >> 6;
    U64 windowSize = 0;
    U32 dictID = 0;
    U64 frameContentSize = (0ULL - 1);
    do {
      if ((fhdByte & 8) != 0) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("reserved bits, must be zero");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_frameParameter_unsupported);
      }
    } while (0);
    if (!singleSegment) {
      const BYTE wlByte = ip[pos++];
      const U32 windowLog = (wlByte >> 3) + 10;
      do {
        if (windowLog > ((int)((sizeof(size_t)) == 4 ? 30 : 31))) {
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
          return ((size_t)-ZSTD_error_frameParameter_windowTooLarge);
        }
      } while (0);
      windowSize = (1ULL << windowLog);
      windowSize += (windowSize >> 3) * (wlByte & 7);
    }
    switch (dictIDSizeCode) {
    default:
      ((void)0);
    ;
    ;
    case 0:
      break;
    case 1:
      dictID = ip[pos];
    pos++;
    break;
    case 2:
      dictID = MEM_readLE16(ip + pos);
    pos += 2;
    break;
    case 3:
      dictID = MEM_readLE32(ip + pos);
    pos += 4;
    break;
    }
    switch (fcsID) {
    default:
      ((void)0);
    ;
    ;
    case 0:
      if (singleSegment)
        frameContentSize = ip[pos];
    break;
    case 1:
      frameContentSize = MEM_readLE16(ip + pos) + 256;
    break;
    case 2:
      frameContentSize = MEM_readLE32(ip + pos);
    break;
    case 3:
      frameContentSize = MEM_readLE64(ip + pos);
    break;
    }
    if (singleSegment)
      windowSize = frameContentSize;
    zfhPtr->frameType = ZSTD_frame;
    zfhPtr->frameContentSize = frameContentSize;
    zfhPtr->windowSize = windowSize;
    zfhPtr->blockSizeMax = (unsigned int)((windowSize) < ((1 << 17)) ? (windowSize) : ((1 << 17)));
    zfhPtr->dictID = dictID;
    zfhPtr->checksumFlag = checksumFlag;
  }
  return 0;
}

c_fn size_t ZSTD_getFrameHeader(ZSTD_FrameHeader * zfhPtr, const void * src, size_t srcSize) {
  return ZSTD_getFrameHeader_advanced(zfhPtr, src, srcSize, ZSTD_f_zstd1);
}

c_fn unsigned long long ZSTD_getFrameContentSize(const void * src, size_t srcSize) {
  {
    ZSTD_FrameHeader zfh;
    if (ZSTD_getFrameHeader(&zfh, src, srcSize) != 0)
      return (0ULL - 2);
    if (zfh.frameType == ZSTD_skippableFrame) {
      return 0;
    } else {
      return zfh.frameContentSize;
    }
  }
}

c_fn static size_t readSkippableFrameSize(const void * src, size_t srcSize) {
  const size_t skippableHeaderSize = 8;
  U32 sizeU32;
  do {
    if (srcSize < 8) {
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
      return ((size_t)-ZSTD_error_srcSize_wrong);
    }
  } while (0);
  sizeU32 = MEM_readLE32((const BYTE *)src + 4);
  do {
    if ((U32)(sizeU32 + 8) < sizeU32) {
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
      return ((size_t)-ZSTD_error_frameParameter_unsupported);
    }
  } while (0);
  {
    const size_t skippableSize = skippableHeaderSize + sizeU32;
    do {
      if (skippableSize > srcSize) {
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
        return ((size_t)-ZSTD_error_srcSize_wrong);
      }
    } while (0);
    return skippableSize;
  }
}

c_fn size_t ZSTD_readSkippableFrame(void * dst, size_t dstCapacity, unsigned int * magicVariant, const void * src, size_t srcSize) {
  do {
    if (srcSize < 8) {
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
      return ((size_t)-ZSTD_error_srcSize_wrong);
    }
  } while (0);
  {
    const U32 magicNumber = MEM_readLE32(src);
    size_t skippableFrameSize = readSkippableFrameSize(src, srcSize);
    size_t skippableContentSize = skippableFrameSize - 8;
    do {
      if (!ZSTD_isSkippableFrame(src, srcSize)) {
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
        return ((size_t)-ZSTD_error_frameParameter_unsupported);
      }
    } while (0);
    do {
      if (skippableFrameSize < 8 || skippableFrameSize > srcSize) {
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
        return ((size_t)-ZSTD_error_srcSize_wrong);
      }
    } while (0);
    do {
      if (skippableContentSize > dstCapacity) {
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
    if (skippableContentSize > 0 && dst != 0)
      __builtin_memcpy((dst), ((const BYTE *)src + 8), (skippableContentSize));
    if (magicVariant != 0)
      *magicVariant = magicNumber - 407710288;
    return skippableContentSize;
  }
}

c_fn unsigned long long ZSTD_findDecompressedSize(const void * src, size_t srcSize) {
  unsigned long long totalDstSize = 0;
  while (srcSize >= ZSTD_startingInputLength(ZSTD_f_zstd1)) {
    const U32 magicNumber = MEM_readLE32(src);
    if ((magicNumber & 4294967280U) == 407710288) {
      const size_t skippableSize = readSkippableFrameSize(src, srcSize);
      if (ERR_isError(skippableSize))
        return (0ULL - 2);
      ((void)0);
      src = (const BYTE *)src + skippableSize;
      srcSize -= skippableSize;
      continue;
    }
    {
      const unsigned long long fcs = ZSTD_getFrameContentSize(src, srcSize);
      if (fcs >= (0ULL - 2))
        return fcs;
      if (totalDstSize + fcs < totalDstSize)
        return (0ULL - 2);
      totalDstSize += fcs;
    }
    {
      const size_t frameSrcSize = ZSTD_findFrameCompressedSize(src, srcSize);
      if (ERR_isError(frameSrcSize))
        return (0ULL - 2);
      ((void)0);
      src = (const BYTE *)src + frameSrcSize;
      srcSize -= frameSrcSize;
    }
  }
  if (srcSize)
    return (0ULL - 2);
  return totalDstSize;
}

c_fn unsigned long long ZSTD_getDecompressedSize(const void * src, size_t srcSize) {
  const unsigned long long ret = ZSTD_getFrameContentSize(src, srcSize);
  (void)(sizeof(char [1]));
  return (ret >= (0ULL - 2)) ? 0 : ret;
}

c_fn static size_t ZSTD_decodeFrameHeader(ZSTD_DCtx * dctx, const void * src, size_t headerSize) {
  const size_t result = ZSTD_getFrameHeader_advanced(&(dctx->fParams), src, headerSize, dctx->format);
  if (ERR_isError(result))
    return result;
  do {
    if (result > 0) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("headerSize too small");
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
    if (dctx->fParams.dictID && (dctx->dictID != dctx->fParams.dictID)) {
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
  dctx->validateChecksum = (dctx->fParams.checksumFlag && !dctx->forceIgnoreChecksum) ? 1 : 0;
  if (dctx->validateChecksum)
    ZSTD_XXH64_reset(&dctx->xxhState, 0);
  return 0;
}

c_fn static ZSTD_frameSizeInfo ZSTD_errorFrameSizeInfo(size_t ret) {
  ZSTD_frameSizeInfo frameSizeInfo;
  frameSizeInfo.compressedSize = ret;
  frameSizeInfo.decompressedBound = (0ULL - 2);
  return frameSizeInfo;
}

c_fn static ZSTD_frameSizeInfo ZSTD_findFrameSizeInfo(const void * src, size_t srcSize, ZSTD_format_e format) {
  ZSTD_frameSizeInfo frameSizeInfo;
  __builtin_memset((&frameSizeInfo), (0), ((sizeof(ZSTD_frameSizeInfo))));
  if (format == ZSTD_f_zstd1 && (srcSize >= 8) && (MEM_readLE32(src) & 4294967280U) == 407710288) {
    frameSizeInfo.compressedSize = readSkippableFrameSize(src, srcSize);
    ((void)0);
    return frameSizeInfo;
  } else {
    const BYTE * ip = (const BYTE *)src;
    const BYTE *const ipstart = ip;
    size_t remainingSize = srcSize;
    size_t nbBlocks = 0;
    ZSTD_FrameHeader zfh;
    {
      const size_t ret = ZSTD_getFrameHeader_advanced(&zfh, src, srcSize, format);
      if (ERR_isError(ret))
        return ZSTD_errorFrameSizeInfo(ret);
      if (ret > 0)
        return ZSTD_errorFrameSizeInfo(((size_t)-ZSTD_error_srcSize_wrong));
    }
    ip += zfh.headerSize;
    remainingSize -= zfh.headerSize;
    while (1) {
      blockProperties_t blockProperties;
      const size_t cBlockSize = ZSTD_getcBlockSize(ip, remainingSize, &blockProperties);
      if (ERR_isError(cBlockSize))
        return ZSTD_errorFrameSizeInfo(cBlockSize);
      if (ZSTD_blockHeaderSize + cBlockSize > remainingSize)
        return ZSTD_errorFrameSizeInfo(((size_t)-ZSTD_error_srcSize_wrong));
      ip += ZSTD_blockHeaderSize + cBlockSize;
      remainingSize -= ZSTD_blockHeaderSize + cBlockSize;
      nbBlocks++;
      if (blockProperties.lastBlock)
        break;
    }
    if (zfh.checksumFlag) {
      if (remainingSize < 4)
        return ZSTD_errorFrameSizeInfo(((size_t)-ZSTD_error_srcSize_wrong));
      ip += 4;
    }
    frameSizeInfo.nbBlocks = nbBlocks;
    frameSizeInfo.compressedSize = (size_t)(ip - ipstart);
    frameSizeInfo.decompressedBound = (zfh.frameContentSize != (0ULL - 1)) ? zfh.frameContentSize : (unsigned long long)nbBlocks * zfh.blockSizeMax;
    return frameSizeInfo;
  }
}

c_fn static size_t ZSTD_findFrameCompressedSize_advanced(const void * src, size_t srcSize, ZSTD_format_e format) {
  const ZSTD_frameSizeInfo frameSizeInfo = ZSTD_findFrameSizeInfo(src, srcSize, format);
  return frameSizeInfo.compressedSize;
}

c_fn size_t ZSTD_findFrameCompressedSize(const void * src, size_t srcSize) {
  return ZSTD_findFrameCompressedSize_advanced(src, srcSize, ZSTD_f_zstd1);
}

c_fn unsigned long long ZSTD_decompressBound(const void * src, size_t srcSize) {
  unsigned long long bound = 0;
  while (srcSize > 0) {
    const ZSTD_frameSizeInfo frameSizeInfo = ZSTD_findFrameSizeInfo(src, srcSize, ZSTD_f_zstd1);
    const size_t compressedSize = frameSizeInfo.compressedSize;
    const unsigned long long decompressedBound = frameSizeInfo.decompressedBound;
    if (ERR_isError(compressedSize) || decompressedBound == (0ULL - 2))
      return (0ULL - 2);
    if (decompressedBound >= (0ULL - 2) - bound)
      return (0ULL - 2);
    ((void)0);
    src = (const BYTE *)src + compressedSize;
    srcSize -= compressedSize;
    bound += decompressedBound;
  }
  return bound;
}

c_fn size_t ZSTD_decompressionMargin(const void * src, size_t srcSize) {
  size_t margin = 0;
  unsigned int maxBlockSize = 0;
  while (srcSize > 0) {
    const ZSTD_frameSizeInfo frameSizeInfo = ZSTD_findFrameSizeInfo(src, srcSize, ZSTD_f_zstd1);
    const size_t compressedSize = frameSizeInfo.compressedSize;
    const unsigned long long decompressedBound = frameSizeInfo.decompressedBound;
    ZSTD_FrameHeader zfh;
    do {
      const size_t err_code = (ZSTD_getFrameHeader(&zfh, src, srcSize));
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
    if (ERR_isError(compressedSize) || decompressedBound == (0ULL - 2))
      return ((size_t)-ZSTD_error_corruption_detected);
    if (zfh.frameType == ZSTD_frame) {
      margin += zfh.headerSize;
      margin += zfh.checksumFlag ? 4 : 0;
      margin += 3 * frameSizeInfo.nbBlocks;
      maxBlockSize = ((maxBlockSize) > (zfh.blockSizeMax) ? (maxBlockSize) : (zfh.blockSizeMax));
    } else {
      ((void)0);
      margin += compressedSize;
    }
    ((void)0);
    src = (const BYTE *)src + compressedSize;
    srcSize -= compressedSize;
  }
  margin += maxBlockSize;
  return margin;
}

c_fn size_t ZSTD_insertBlock(ZSTD_DCtx * dctx, const void * blockStart, size_t blockSize) {
  do {
  } while (0);
  ZSTD_checkContinuity(dctx, blockStart, blockSize);
  if (blockSize != 0)
    dctx->previousDstEnd = (const char *)blockStart + blockSize;
  return blockSize;
}

c_fn static size_t ZSTD_copyRawBlock(void * dst, size_t dstCapacity, const void * src, size_t srcSize) {
  do {
  } while (0);
  do {
    if (srcSize > dstCapacity) {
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
  if (dst == 0) {
    if (srcSize == 0)
      return 0;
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
      return ((size_t)-ZSTD_error_dstBuffer_null);
    } while (0);
  }
  __builtin_memmove((dst), (src), (srcSize));
  return srcSize;
}

c_fn static size_t ZSTD_setRleBlock(void * dst, size_t dstCapacity, BYTE b, size_t regenSize) {
  do {
    if (regenSize > dstCapacity) {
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
  if (dst == 0) {
    if (regenSize == 0)
      return 0;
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
      return ((size_t)-ZSTD_error_dstBuffer_null);
    } while (0);
  }
  __builtin_memset((dst), (b), (regenSize));
  return regenSize;
}

c_fn static void ZSTD_DCtx_trace_end(const ZSTD_DCtx * dctx, U64 uncompressedSize, U64 compressedSize, int streaming) {
  if (dctx->traceCtx && ZSTD_trace_decompress_end != 0) {
    ZSTD_Trace trace;
    __builtin_memset((&trace), (0), ((sizeof((trace)))));
    trace.version = (1 * 100 * 100 + 6 * 100 + 0);
    trace.streaming = streaming;
    if (dctx->traceDictSize != 0) {
      trace.dictionaryID = dctx->dictID;
      trace.dictionarySize = dctx->traceDictSize;
      trace.dictionaryIsCold = dctx->ddictIsCold;
    }
    trace.uncompressedSize = (size_t)uncompressedSize;
    trace.compressedSize = (size_t)compressedSize;
    trace.dctx = dctx;
    ZSTD_trace_decompress_end(dctx->traceCtx, &trace);
  }
}

c_fn static size_t ZSTD_decompressFrame(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, const void * * srcPtr, size_t * srcSizePtr) {
  const BYTE *const istart = (const BYTE *)(*srcPtr);
  const BYTE * ip = istart;
  BYTE *const ostart = (BYTE *)dst;
  BYTE *const oend = dstCapacity != 0 ? ostart + dstCapacity : ostart;
  BYTE * op = ostart;
  size_t remainingSrcSize = *srcSizePtr;
  do {
  } while (0);
  do {
    if (remainingSrcSize < ((dctx->format) == ZSTD_f_zstd1 ? 6 : 2) + ZSTD_blockHeaderSize) {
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
      return ((size_t)-ZSTD_error_srcSize_wrong);
    }
  } while (0);
  {
    const size_t frameHeaderSize = ZSTD_frameHeaderSize_internal(ip, ((dctx->format) == ZSTD_f_zstd1 ? 5 : 1), dctx->format);
    if (ERR_isError(frameHeaderSize))
      return frameHeaderSize;
    do {
      if (remainingSrcSize < frameHeaderSize + ZSTD_blockHeaderSize) {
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
        return ((size_t)-ZSTD_error_srcSize_wrong);
      }
    } while (0);
    do {
      const size_t err_code = (ZSTD_decodeFrameHeader(dctx, ip, frameHeaderSize));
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
    ip += frameHeaderSize;
    remainingSrcSize -= frameHeaderSize;
  }
  if (dctx->maxBlockSizeParam != 0)
    dctx->fParams.blockSizeMax = ((dctx->fParams.blockSizeMax) < ((unsigned int)dctx->maxBlockSizeParam) ? (dctx->fParams.blockSizeMax) : ((unsigned int)dctx->maxBlockSizeParam));
  while (1) {
    BYTE * oBlockEnd = oend;
    size_t decodedSize;
    blockProperties_t blockProperties;
    const size_t cBlockSize = ZSTD_getcBlockSize(ip, remainingSrcSize, &blockProperties);
    if (ERR_isError(cBlockSize))
      return cBlockSize;
    ip += ZSTD_blockHeaderSize;
    remainingSrcSize -= ZSTD_blockHeaderSize;
    do {
      if (cBlockSize > remainingSrcSize) {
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
        return ((size_t)-ZSTD_error_srcSize_wrong);
      }
    } while (0);
    if (ip >= op && ip < oBlockEnd) {
      oBlockEnd = op + (ip - op);
    }
    switch (blockProperties.blockType) {
    case bt_compressed:
      ((void)0);
    decodedSize = ZSTD_decompressBlock_internal(dctx, op, (size_t)(oBlockEnd - op), ip, cBlockSize, not_streaming);
    break;
    case bt_raw:
      decodedSize = ZSTD_copyRawBlock(op, (size_t)(oend - op), ip, cBlockSize);
    break;
    case bt_rle:
      decodedSize = ZSTD_setRleBlock(op, (size_t)(oBlockEnd - op), *ip, blockProperties.origSize);
    break;
    case bt_reserved:
    default:
      do {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("invalid block type");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_corruption_detected);
      } while (0);
    }
    do {
      const size_t err_code = (decodedSize);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Block decompression failure");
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
      if (decodedSize > dctx->fParams.blockSizeMax) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Decompressed Block Size Exceeds Maximum");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_corruption_detected);
      }
    } while (0);
    do {
    } while (0);
    if (dctx->validateChecksum) {
      ZSTD_XXH64_update(&dctx->xxhState, op, decodedSize);
    }
    if (decodedSize) {
      op += decodedSize;
    }
    ((void)0);
    ip += cBlockSize;
    remainingSrcSize -= cBlockSize;
    if (blockProperties.lastBlock)
      break;
  }
  if (dctx->fParams.frameContentSize != (0ULL - 1)) {
    do {
      if ((U64)(op - ostart) != dctx->fParams.frameContentSize) {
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
        return ((size_t)-ZSTD_error_corruption_detected);
      }
    } while (0);
  }
  if (dctx->fParams.checksumFlag) {
    do {
      if (remainingSrcSize < 4) {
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
        return ((size_t)-ZSTD_error_checksum_wrong);
      }
    } while (0);
    if (!dctx->forceIgnoreChecksum) {
      const U32 checkCalc = (U32)ZSTD_XXH64_digest(&dctx->xxhState);
      U32 checkRead;
      checkRead = MEM_readLE32(ip);
      do {
        if (checkRead != checkCalc) {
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
          return ((size_t)-ZSTD_error_checksum_wrong);
        }
      } while (0);
    }
    ip += 4;
    remainingSrcSize -= 4;
  }
  ZSTD_DCtx_trace_end(dctx, (U64)(op - ostart), (U64)(ip - istart), 0);
  do {
  } while (0);
  *srcPtr = ip;
  *srcSizePtr = remainingSrcSize;
  return (size_t)(op - ostart);
}

c_fn static size_t ZSTD_decompressMultiFrame(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const void * dict, size_t dictSize, const ZSTD_DDict * ddict, int useDDictSet) {
  void *const dststart = dst;
  int moreThan1Frame = 0;
  do {
  } while (0);
  ((void)0);
  ((void)0);
  while (srcSize >= ZSTD_startingInputLength(dctx->format)) {
    const ZSTD_DDict * frameDDict = ddict;
    if (dctx->format == ZSTD_f_zstd1 && srcSize >= 4) {
      const U32 magicNumber = MEM_readLE32(src);
      do {
      } while (0);
      if ((magicNumber & 4294967280U) == 407710288) {
        const size_t skippableSize = readSkippableFrameSize(src, srcSize);
        do {
          const size_t err_code = (skippableSize);
          if (ERR_isError(err_code)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("invalid skippable frame");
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
        src = (const BYTE *)src + skippableSize;
        srcSize -= skippableSize;
        continue;
      }
    }
    if (useDDictSet) {
      ZSTD_FrameHeader zfh;
      const size_t hSize = ZSTD_getFrameHeader_advanced(&zfh, src, srcSize, dctx->format);
      if (hSize == 0 && zfh.frameType == ZSTD_frame)
        do {
          const size_t err_code = (ZSTD_DCtx_getFrameDDict(dctx, zfh.dictID, &frameDDict));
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
    if (frameDDict) {
      do {
        const size_t err_code = (ZSTD_decompressBegin_usingDDict(dctx, frameDDict));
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
        const size_t err_code = (ZSTD_decompressBegin_usingDict(dctx, dict, dictSize));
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
    ZSTD_checkContinuity(dctx, dst, dstCapacity);
    {
      const size_t res = ZSTD_decompressFrame(dctx, dst, dstCapacity, &src, &srcSize);
      do {
        if ((ZSTD_getErrorCode(res) == ZSTD_error_prefix_unknown) && (moreThan1Frame == 1)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("At least one frame successfully completed, but following bytes are garbage: it's more likely to be a srcSize error, specifying more input bytes than size of frame(s). Note: one could be unlucky, it might be a corruption error instead, happening right at the place where we expect zstd magic bytes. But this is _much_ less likely than a srcSize field error.");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_srcSize_wrong);
        }
      } while (0);
      if (ERR_isError(res))
        return res;
      ((void)0);
      if (res != 0)
        dst = (BYTE *)dst + res;
      dstCapacity -= res;
    }
    moreThan1Frame = 1;
  }
  do {
    if (srcSize) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("input not entirely consumed");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_srcSize_wrong);
    }
  } while (0);
  return (size_t)((BYTE *)dst - (BYTE *)dststart);
}

c_fn size_t ZSTD_decompress_usingDict(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const void * dict, size_t dictSize) {
  ZSTD_DCtx_resetSession(dctx);
  return ZSTD_decompressMultiFrame(dctx, dst, dstCapacity, src, srcSize, dict, dictSize, 0, 0);
}

c_fn static const ZSTD_DDict * ZSTD_getDDict(ZSTD_DCtx * dctx) {
  ((void)0);
  switch (dctx->dictUses) {
  default:
    ((void)0);
  ;
  ;
  case ZSTD_dont_use:
    ZSTD_clearDict(dctx);
  return 0;
  case ZSTD_use_indefinitely:
    return dctx->ddict;
  case ZSTD_use_once:
    dctx->dictUses = ZSTD_dont_use;
  return dctx->ddict;
  }
}

c_fn size_t ZSTD_decompressDCtx(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize) {
  ZSTD_DCtx_resetSession(dctx);
  if (dctx->refMultipleDDicts && dctx->ddictSet)
    return ZSTD_decompressMultiFrame(dctx, dst, dstCapacity, src, srcSize, 0, 0, 0, 1);
  return ZSTD_decompressMultiFrame(dctx, dst, dstCapacity, src, srcSize, 0, 0, ZSTD_getDDict(dctx), 0);
}

c_fn size_t ZSTD_decompress(void * dst, size_t dstCapacity, const void * src, size_t srcSize) {
  size_t regenSize;
  ZSTD_DCtx *const dctx = ZSTD_createDCtx_internal(ZSTD_defaultCMem);
  do {
    if (dctx == 0) {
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
  regenSize = ZSTD_decompressDCtx(dctx, dst, dstCapacity, src, srcSize);
  ZSTD_freeDCtx(dctx);
  return regenSize;
}

c_fn size_t ZSTD_nextSrcSizeToDecompress(ZSTD_DCtx * dctx) {
  return dctx->expected;
}

c_fn static size_t ZSTD_nextSrcSizeToDecompressWithInputSize(ZSTD_DCtx * dctx, size_t inputSize) {
  if (!(dctx->stage == ZSTDds_decompressBlock || dctx->stage == ZSTDds_decompressLastBlock))
    return dctx->expected;
  if (dctx->bType != bt_raw)
    return dctx->expected;
  return (((1) > (((inputSize) < (dctx->expected) ? (inputSize) : (dctx->expected))) ? (1) : (((inputSize) < (dctx->expected) ? (inputSize) : (dctx->expected)))));
}

c_fn ZSTD_nextInputType_e ZSTD_nextInputType(ZSTD_DCtx * dctx) {
  switch (dctx->stage) {
  default:
    ((void)0);
  ;
  ;
  case ZSTDds_getFrameHeaderSize:
    ;
  ;
  case ZSTDds_decodeFrameHeader:
    return ZSTDnit_frameHeader;
  case ZSTDds_decodeBlockHeader:
    return ZSTDnit_blockHeader;
  case ZSTDds_decompressBlock:
    return ZSTDnit_block;
  case ZSTDds_decompressLastBlock:
    return ZSTDnit_lastBlock;
  case ZSTDds_checkChecksum:
    return ZSTDnit_checksum;
  case ZSTDds_decodeSkippableHeader:
    ;
  ;
  case ZSTDds_skipFrame:
    return ZSTDnit_skippableFrame;
  }
}

c_fn static int ZSTD_isSkipFrame(ZSTD_DCtx * dctx) {
  return dctx->stage == ZSTDds_skipFrame;
}

c_fn size_t ZSTD_decompressContinue(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize) {
  do {
  } while (0);
  do {
    if (dctx->stage == ZSTDds_getFrameHeaderSize && dctx->expected == 0) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("missing init (ZSTD_decompressBegin)");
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
    if (srcSize != ZSTD_nextSrcSizeToDecompressWithInputSize(dctx, srcSize)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("not allowed");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_srcSize_wrong);
    }
  } while (0);
  ZSTD_checkContinuity(dctx, dst, dstCapacity);
  dctx->processedCSize += srcSize;
  switch (dctx->stage) {
  case ZSTDds_getFrameHeaderSize:
    ((void)0);
  if (dctx->format == ZSTD_f_zstd1) {
    ((void)0);
    if ((MEM_readLE32(src) & 4294967280U) == 407710288) {
      __builtin_memcpy((dctx->headerBuffer), (src), (srcSize));
      dctx->expected = 8 - srcSize;
      dctx->stage = ZSTDds_decodeSkippableHeader;
      return 0;
    }
  }
  dctx->headerSize = ZSTD_frameHeaderSize_internal(src, srcSize, dctx->format);
  if (ERR_isError(dctx->headerSize))
    return dctx->headerSize;
  __builtin_memcpy((dctx->headerBuffer), (src), (srcSize));
  dctx->expected = dctx->headerSize - srcSize;
  dctx->stage = ZSTDds_decodeFrameHeader;
  return 0;
  case ZSTDds_decodeFrameHeader:
    ((void)0);
  __builtin_memcpy((dctx->headerBuffer + (dctx->headerSize - srcSize)), (src), (srcSize));
  do {
    const size_t err_code = (ZSTD_decodeFrameHeader(dctx, dctx->headerBuffer, dctx->headerSize));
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
  dctx->expected = ZSTD_blockHeaderSize;
  dctx->stage = ZSTDds_decodeBlockHeader;
  return 0;
  case ZSTDds_decodeBlockHeader:
    {
      blockProperties_t bp;
      const size_t cBlockSize = ZSTD_getcBlockSize(src, ZSTD_blockHeaderSize, &bp);
      if (ERR_isError(cBlockSize))
        return cBlockSize;
      do {
        if (cBlockSize > dctx->fParams.blockSizeMax) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Block Size Exceeds Maximum");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_corruption_detected);
        }
      } while (0);
      dctx->expected = cBlockSize;
      dctx->bType = bp.blockType;
      dctx->rleSize = bp.origSize;
      if (cBlockSize) {
        dctx->stage = bp.lastBlock ? ZSTDds_decompressLastBlock : ZSTDds_decompressBlock;
        return 0;
      }
      do {
        if (bp.blockType != bt_raw) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("Only raw blocks can have an empty payload");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_corruption_detected);
        }
      } while (0);
      if (bp.lastBlock) {
        do {
          if (dctx->fParams.frameContentSize != (0ULL - 1) && dctx->decodedSize != dctx->fParams.frameContentSize) {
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
            return ((size_t)-ZSTD_error_corruption_detected);
          }
        } while (0);
        if (dctx->fParams.checksumFlag) {
          dctx->expected = 4;
          dctx->stage = ZSTDds_checkChecksum;
        } else {
          ZSTD_DCtx_trace_end(dctx, dctx->decodedSize, dctx->processedCSize, 1);
          dctx->expected = 0;
          dctx->stage = ZSTDds_getFrameHeaderSize;
        }
      } else {
        dctx->expected = ZSTD_blockHeaderSize;
        dctx->stage = ZSTDds_decodeBlockHeader;
      }
      return 0;
    }
  case ZSTDds_decompressLastBlock:
  case ZSTDds_decompressBlock:
    do {
    } while (0);
  {
    size_t rSize;
    switch (dctx->bType) {
    case bt_compressed:
      do {
      } while (0);
    ((void)0);
    rSize = ZSTD_decompressBlock_internal(dctx, dst, dstCapacity, src, srcSize, is_streaming);
    dctx->expected = 0;
    break;
    case bt_raw:
      ((void)0);
    rSize = ZSTD_copyRawBlock(dst, dstCapacity, src, srcSize);
    do {
      const size_t err_code = (rSize);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("ZSTD_copyRawBlock failed");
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
    dctx->expected -= rSize;
    break;
    case bt_rle:
      rSize = ZSTD_setRleBlock(dst, dstCapacity, *(const BYTE *)src, dctx->rleSize);
    dctx->expected = 0;
    break;
    case bt_reserved:
    default:
      do {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("invalid block type");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_corruption_detected);
      } while (0);
    }
    do {
      const size_t err_code = (rSize);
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
      if (rSize > dctx->fParams.blockSizeMax) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Decompressed Block Size Exceeds Maximum");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_corruption_detected);
      }
    } while (0);
    do {
    } while (0);
    dctx->decodedSize += rSize;
    if (dctx->validateChecksum)
      ZSTD_XXH64_update(&dctx->xxhState, dst, rSize);
    if (rSize != 0)
      dctx->previousDstEnd = (char *)dst + rSize;
    if (dctx->expected > 0) {
      return rSize;
    }
    if (dctx->stage == ZSTDds_decompressLastBlock) {
      do {
      } while (0);
      do {
        if (dctx->fParams.frameContentSize != (0ULL - 1) && dctx->decodedSize != dctx->fParams.frameContentSize) {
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
          return ((size_t)-ZSTD_error_corruption_detected);
        }
      } while (0);
      if (dctx->fParams.checksumFlag) {
        dctx->expected = 4;
        dctx->stage = ZSTDds_checkChecksum;
      } else {
        ZSTD_DCtx_trace_end(dctx, dctx->decodedSize, dctx->processedCSize, 1);
        dctx->expected = 0;
        dctx->stage = ZSTDds_getFrameHeaderSize;
      }
    } else {
      dctx->stage = ZSTDds_decodeBlockHeader;
      dctx->expected = ZSTD_blockHeaderSize;
    }
    return rSize;
  }
  case ZSTDds_checkChecksum:
    ((void)0);
  {
    if (dctx->validateChecksum) {
      const U32 h32 = (U32)ZSTD_XXH64_digest(&dctx->xxhState);
      const U32 check32 = MEM_readLE32(src);
      do {
      } while (0);
      do {
        if (check32 != h32) {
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
          return ((size_t)-ZSTD_error_checksum_wrong);
        }
      } while (0);
    }
    ZSTD_DCtx_trace_end(dctx, dctx->decodedSize, dctx->processedCSize, 1);
    dctx->expected = 0;
    dctx->stage = ZSTDds_getFrameHeaderSize;
    return 0;
  }
  case ZSTDds_decodeSkippableHeader:
    ((void)0);
  ((void)0);
  ((void)0);
  __builtin_memcpy((dctx->headerBuffer + (8 - srcSize)), (src), (srcSize));
  dctx->expected = MEM_readLE32(dctx->headerBuffer + 4);
  dctx->stage = ZSTDds_skipFrame;
  return 0;
  case ZSTDds_skipFrame:
    dctx->expected = 0;
  dctx->stage = ZSTDds_getFrameHeaderSize;
  return 0;
  default:
    ((void)0);
  do {
    do {
    } while (0);
    do {
      if (0) {
        _force_has_format_string("impossible to reach");
      }
    } while (0);
    do {
    } while (0);
    do {
    } while (0);
    return ((size_t)-ZSTD_error_GENERIC);
  } while (0);
  }
}

c_fn static size_t ZSTD_refDictContent(ZSTD_DCtx * dctx, const void * dict, size_t dictSize) {
  dctx->dictEnd = dctx->previousDstEnd;
  dctx->virtualStart = (const char *)dict - ((const char *)(dctx->previousDstEnd) - (const char *)(dctx->prefixStart));
  dctx->prefixStart = dict;
  dctx->previousDstEnd = (const char *)dict + dictSize;
  return 0;
}

c_fn size_t ZSTD_loadDEntropy(ZSTD_entropyDTables_t * entropy, const void *const dict, const size_t dictSize) {
  const BYTE * dictPtr = (const BYTE *)dict;
  const BYTE *const dictEnd = dictPtr + dictSize;
  do {
    if (dictSize <= 8) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("dict is too small");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_dictionary_corrupted);
    }
  } while (0);
  ((void)0);
  dictPtr += 8;
  (void)(sizeof(char [1]));
  (void)(sizeof(char [1]));
  (void)(sizeof(char [1]));
  {
    void *const workspace = &entropy->LLTable;
    const size_t workspaceSize = (sizeof((entropy->LLTable))) + (sizeof((entropy->OFTable))) + (sizeof((entropy->MLTable)));
    const size_t hSize = HUF_readDTableX2_wksp(entropy->hufTable, dictPtr, (size_t)(dictEnd - dictPtr), workspace, workspaceSize, 0);
    do {
      if (ERR_isError(hSize)) {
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
    dictPtr += hSize;
  }
  {
    short offcodeNCount[32];
    unsigned int offcodeMaxValue = 31;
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
      if (offcodeMaxValue > 31) {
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
    ZSTD_buildFSETable(entropy->OFTable, offcodeNCount, offcodeMaxValue, OF_base, OF_bits, offcodeLog, entropy->workspace, (sizeof((entropy->workspace))), 0);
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
      if (matchlengthMaxValue > 52) {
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
    ZSTD_buildFSETable(entropy->MLTable, matchlengthNCount, matchlengthMaxValue, ML_base, ML_bits, matchlengthLog, entropy->workspace, (sizeof((entropy->workspace))), 0);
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
      if (litlengthMaxValue > 35) {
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
    ZSTD_buildFSETable(entropy->LLTable, litlengthNCount, litlengthMaxValue, LL_base, LL_bits, litlengthLog, entropy->workspace, (sizeof((entropy->workspace))), 0);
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
  {
    int i;
    const size_t dictContentSize = (size_t)(dictEnd - (dictPtr + 12));
    for (i = 0; i < 3; i++) {
      const U32 rep = MEM_readLE32(dictPtr);
      dictPtr += 4;
      do {
        if (rep == 0 || rep > dictContentSize) {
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
      entropy->rep[i] = rep;
    }
  }
  return (size_t)(dictPtr - (const BYTE *)dict);
}

c_fn static size_t ZSTD_decompress_insertDictionary(ZSTD_DCtx * dctx, const void * dict, size_t dictSize) {
  if (dictSize < 8)
    return ZSTD_refDictContent(dctx, dict, dictSize);
  {
    const U32 magic = MEM_readLE32(dict);
    if (magic != 3962610743U) {
      return ZSTD_refDictContent(dctx, dict, dictSize);
    }
  }
  dctx->dictID = MEM_readLE32((const char *)dict + 4);
  {
    const size_t eSize = ZSTD_loadDEntropy(&dctx->entropy, dict, dictSize);
    do {
      if (ERR_isError(eSize)) {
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
    dict = (const char *)dict + eSize;
    dictSize -= eSize;
  }
  dctx->litEntropy = dctx->fseEntropy = 1;
  return ZSTD_refDictContent(dctx, dict, dictSize);
}

c_fn size_t ZSTD_decompressBegin(ZSTD_DCtx * dctx) {
  ((void)0);
  dctx->traceCtx = (ZSTD_trace_decompress_begin != 0) ? ZSTD_trace_decompress_begin(dctx) : 0;
  dctx->traceDictSize = 0;
  dctx->expected = ZSTD_startingInputLength(dctx->format);
  dctx->stage = ZSTDds_getFrameHeaderSize;
  dctx->processedCSize = 0;
  dctx->decodedSize = 0;
  dctx->previousDstEnd = 0;
  dctx->prefixStart = 0;
  dctx->virtualStart = 0;
  dctx->dictEnd = 0;
  dctx->entropy.hufTable[0] = (HUF_DTable)((12) * 16777217);
  dctx->litEntropy = dctx->fseEntropy = 0;
  dctx->dictID = 0;
  dctx->bType = bt_reserved;
  dctx->isFrameDecompression = 1;
  (void)(sizeof(char [1]));
  __builtin_memcpy((dctx->entropy.rep), (repStartValue), ((sizeof((repStartValue)))));
  dctx->LLTptr = dctx->entropy.LLTable;
  dctx->MLTptr = dctx->entropy.MLTable;
  dctx->OFTptr = dctx->entropy.OFTable;
  dctx->HUFptr = dctx->entropy.hufTable;
  return 0;
}

c_fn size_t ZSTD_decompressBegin_usingDict(ZSTD_DCtx * dctx, const void * dict, size_t dictSize) {
  do {
    const size_t err_code = (ZSTD_decompressBegin(dctx));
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
  if (dict && dictSize)
    do {
      if (ERR_isError(ZSTD_decompress_insertDictionary(dctx, dict, dictSize))) {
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
  dctx->traceDictSize = dict ? dictSize : 0;
  return 0;
}

c_fn size_t ZSTD_decompressBegin_usingDDict(ZSTD_DCtx * dctx, const ZSTD_DDict * ddict) {
  do {
  } while (0);
  ((void)0);
  if (ddict) {
    const char *const dictStart = (const char *)ZSTD_DDict_dictContent(ddict);
    const size_t dictSize = ZSTD_DDict_dictSize(ddict);
    const void *const dictEnd = dictSize != 0 ? dictStart + dictSize : dictStart;
    dctx->ddictIsCold = (dctx->dictEnd != dictEnd);
    do {
    } while (0);
  }
  do {
    const size_t err_code = (ZSTD_decompressBegin(dctx));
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
  if (ddict) {
    ZSTD_copyDDictParameters(dctx, ddict);
    dctx->traceDictSize = ZSTD_DDict_dictSize(ddict);
  }
  return 0;
}

c_fn unsigned int ZSTD_getDictID_fromDict(const void * dict, size_t dictSize) {
  if (dictSize < 8)
    return 0;
  if (MEM_readLE32(dict) != 3962610743U)
    return 0;
  return MEM_readLE32((const char *)dict + 4);
}

c_fn unsigned int ZSTD_getDictID_fromFrame(const void * src, size_t srcSize) {
  ZSTD_FrameHeader zfp = {
    0, 0, 0, ZSTD_frame, 0, 0, 0, 0,
    0
  };
  const size_t hError = ZSTD_getFrameHeader(&zfp, src, srcSize);
  if (ERR_isError(hError))
    return 0;
  return zfp.dictID;
}

c_fn size_t ZSTD_decompress_usingDDict(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const ZSTD_DDict * ddict) {
  ZSTD_DCtx_resetSession(dctx);
  return ZSTD_decompressMultiFrame(dctx, dst, dstCapacity, src, srcSize, 0, 0, ddict, 0);
}

c_fn ZSTD_DStream * ZSTD_createDStream(void) {
  do {
  } while (0);
  return ZSTD_createDCtx_internal(ZSTD_defaultCMem);
}

c_fn ZSTD_DStream * ZSTD_initStaticDStream(void * workspace, size_t workspaceSize) {
  return ZSTD_initStaticDCtx(workspace, workspaceSize);
}

c_fn ZSTD_DStream * ZSTD_createDStream_advanced(ZSTD_customMem customMem) {
  return ZSTD_createDCtx_internal(customMem);
}

c_fn size_t ZSTD_freeDStream(ZSTD_DStream * zds) {
  return ZSTD_freeDCtx(zds);
}

c_fn size_t ZSTD_DStreamInSize(void) {
  return (1 << 17) + ZSTD_blockHeaderSize;
}

c_fn size_t ZSTD_DStreamOutSize(void) {
  return (1 << 17);
}

c_fn size_t ZSTD_DCtx_loadDictionary_advanced(ZSTD_DCtx * dctx, const void * dict, size_t dictSize, ZSTD_dictLoadMethod_e dictLoadMethod, ZSTD_dictContentType_e dictContentType) {
  do {
    if (dctx->streamStage != zdss_init) {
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
      return ((size_t)-ZSTD_error_stage_wrong);
    }
  } while (0);
  ZSTD_clearDict(dctx);
  ZSTD_clearDDictSet(dctx);
  if (dict && dictSize != 0) {
    do {
      if (dctx->staticSize) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("static DCtx can't allocate an internal DDict");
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
      const size_t err_code = (ZSTD_createDDict_advanced_internal(&dctx->ddictLocal, dict, dictSize, dictLoadMethod, dictContentType, dctx->customMem));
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
    dctx->ddict = dctx->ddictLocal;
    dctx->dictUses = ZSTD_use_indefinitely;
  }
  return 0;
}

c_fn size_t ZSTD_DCtx_loadDictionary_byReference(ZSTD_DCtx * dctx, const void * dict, size_t dictSize) {
  return ZSTD_DCtx_loadDictionary_advanced(dctx, dict, dictSize, ZSTD_dlm_byRef, ZSTD_dct_auto);
}

c_fn size_t ZSTD_DCtx_loadDictionary(ZSTD_DCtx * dctx, const void * dict, size_t dictSize) {
  return ZSTD_DCtx_loadDictionary_advanced(dctx, dict, dictSize, ZSTD_dlm_byCopy, ZSTD_dct_auto);
}

c_fn size_t ZSTD_DCtx_refPrefix_advanced(ZSTD_DCtx * dctx, const void * prefix, size_t prefixSize, ZSTD_dictContentType_e dictContentType) {
  do {
    const size_t err_code = (ZSTD_DCtx_loadDictionary_advanced(dctx, prefix, prefixSize, ZSTD_dlm_byRef, dictContentType));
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
  dctx->dictUses = ZSTD_use_once;
  return 0;
}

c_fn size_t ZSTD_DCtx_refPrefix(ZSTD_DCtx * dctx, const void * prefix, size_t prefixSize) {
  return ZSTD_DCtx_refPrefix_advanced(dctx, prefix, prefixSize, ZSTD_dct_rawContent);
}

c_fn size_t ZSTD_initDStream_usingDict(ZSTD_DStream * zds, const void * dict, size_t dictSize) {
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_DCtx_reset(zds, ZSTD_reset_session_only));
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
    const size_t err_code = (ZSTD_DCtx_loadDictionary(zds, dict, dictSize));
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
  return ZSTD_startingInputLength(zds->format);
}

c_fn size_t ZSTD_initDStream(ZSTD_DStream * zds) {
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_DCtx_reset(zds, ZSTD_reset_session_only));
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
    const size_t err_code = (ZSTD_DCtx_refDDict(zds, 0));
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
  return ZSTD_startingInputLength(zds->format);
}

c_fn size_t ZSTD_initDStream_usingDDict(ZSTD_DStream * dctx, const ZSTD_DDict * ddict) {
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_DCtx_reset(dctx, ZSTD_reset_session_only));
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
    const size_t err_code = (ZSTD_DCtx_refDDict(dctx, ddict));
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
  return ZSTD_startingInputLength(dctx->format);
}

c_fn size_t ZSTD_resetDStream(ZSTD_DStream * dctx) {
  do {
  } while (0);
  do {
    const size_t err_code = (ZSTD_DCtx_reset(dctx, ZSTD_reset_session_only));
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
  return ZSTD_startingInputLength(dctx->format);
}

c_fn size_t ZSTD_DCtx_refDDict(ZSTD_DCtx * dctx, const ZSTD_DDict * ddict) {
  do {
    if (dctx->streamStage != zdss_init) {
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
      return ((size_t)-ZSTD_error_stage_wrong);
    }
  } while (0);
  ZSTD_clearDict(dctx);
  if (ddict) {
    if (dctx->refMultipleDDicts == ZSTD_rmd_refMultipleDDicts) {
      if (dctx->ddictSet == 0) {
        dctx->ddictSet = ZSTD_createDDictHashSet(dctx->customMem);
        if (!dctx->ddictSet) {
          do {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Failed to allocate memory for hash set!");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_memory_allocation);
          } while (0);
        }
      }
      ((void)0);
      do {
        const size_t err_code = (ZSTD_DDictHashSet_addDDict(dctx->ddictSet, ddict, dctx->customMem));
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
      ((void)0);
      dctx->ddict = ddict;
      dctx->dictUses = ZSTD_use_indefinitely;
    }
  } else {
    ZSTD_clearDDictSet(dctx);
  }
  return 0;
}

c_fn size_t ZSTD_DCtx_setMaxWindowSize(ZSTD_DCtx * dctx, size_t maxWindowSize) {
  const ZSTD_bounds bounds = ZSTD_dParam_getBounds(ZSTD_d_windowLogMax);
  const size_t min = (size_t)1 << bounds.lowerBound;
  const size_t max = (size_t)1 << bounds.upperBound;
  do {
    if (dctx->streamStage != zdss_init) {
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
      return ((size_t)-ZSTD_error_stage_wrong);
    }
  } while (0);
  do {
    if (maxWindowSize < min) {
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
      return ((size_t)-ZSTD_error_parameter_outOfBound);
    }
  } while (0);
  do {
    if (maxWindowSize > max) {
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
      return ((size_t)-ZSTD_error_parameter_outOfBound);
    }
  } while (0);
  dctx->maxWindowSize = maxWindowSize;
  return 0;
}

c_fn size_t ZSTD_DCtx_setFormat(ZSTD_DCtx * dctx, ZSTD_format_e format) {
  return ZSTD_DCtx_setParameter(dctx, ZSTD_d_experimentalParam1, (int)format);
}

c_fn ZSTD_bounds ZSTD_dParam_getBounds(ZSTD_dParameter dParam) {
  ZSTD_bounds bounds = { 0, 0, 0 };
  switch (dParam) {
  case ZSTD_d_windowLogMax:
    bounds.lowerBound = 10;
  bounds.upperBound = ((int)((sizeof(size_t)) == 4 ? 30 : 31));
  return bounds;
  case ZSTD_d_experimentalParam1:
    bounds.lowerBound = (int)ZSTD_f_zstd1;
  bounds.upperBound = (int)ZSTD_f_zstd1_magicless;
  (void)(sizeof(char [1]));
  return bounds;
  case ZSTD_d_experimentalParam2:
    bounds.lowerBound = (int)ZSTD_bm_buffered;
  bounds.upperBound = (int)ZSTD_bm_stable;
  return bounds;
  case ZSTD_d_experimentalParam3:
    bounds.lowerBound = (int)ZSTD_d_validateChecksum;
  bounds.upperBound = (int)ZSTD_d_ignoreChecksum;
  return bounds;
  case ZSTD_d_experimentalParam4:
    bounds.lowerBound = (int)ZSTD_rmd_refSingleDDict;
  bounds.upperBound = (int)ZSTD_rmd_refMultipleDDicts;
  return bounds;
  case ZSTD_d_experimentalParam5:
    bounds.lowerBound = 0;
  bounds.upperBound = 1;
  return bounds;
  case ZSTD_d_experimentalParam6:
    bounds.lowerBound = (1 << 10);
  bounds.upperBound = (1 << 17);
  return bounds;
  default:
    ;
  }
  bounds.error = ((size_t)-ZSTD_error_parameter_unsupported);
  return bounds;
}

c_fn static int ZSTD_dParam_withinBounds(ZSTD_dParameter dParam, int value) {
  const ZSTD_bounds bounds = ZSTD_dParam_getBounds(dParam);
  if (ERR_isError(bounds.error))
    return 0;
  if (value < bounds.lowerBound)
    return 0;
  if (value > bounds.upperBound)
    return 0;
  return 1;
}

c_fn size_t ZSTD_DCtx_getParameter(ZSTD_DCtx * dctx, ZSTD_dParameter param, int * value) {
  switch (param) {
  case ZSTD_d_windowLogMax:
    *value = (int)ZSTD_highbit32((U32)dctx->maxWindowSize);
  return 0;
  case ZSTD_d_experimentalParam1:
    *value = (int)dctx->format;
  return 0;
  case ZSTD_d_experimentalParam2:
    *value = (int)dctx->outBufferMode;
  return 0;
  case ZSTD_d_experimentalParam3:
    *value = (int)dctx->forceIgnoreChecksum;
  return 0;
  case ZSTD_d_experimentalParam4:
    *value = (int)dctx->refMultipleDDicts;
  return 0;
  case ZSTD_d_experimentalParam5:
    *value = (int)dctx->disableHufAsm;
  return 0;
  case ZSTD_d_experimentalParam6:
    *value = dctx->maxBlockSizeParam;
  return 0;
  default:
    ;
  }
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
    return ((size_t)-ZSTD_error_parameter_unsupported);
  } while (0);
}

c_fn size_t ZSTD_DCtx_setParameter(ZSTD_DCtx * dctx, ZSTD_dParameter dParam, int value) {
  do {
    if (dctx->streamStage != zdss_init) {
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
      return ((size_t)-ZSTD_error_stage_wrong);
    }
  } while (0);
  switch (dParam) {
  case ZSTD_d_windowLogMax:
    if (value == 0)
      value = 27;
  {
    do {
      if (!ZSTD_dParam_withinBounds(ZSTD_d_windowLogMax, value)) {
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
        return ((size_t)-ZSTD_error_parameter_outOfBound);
      }
    } while (0);
  }
  ;
  dctx->maxWindowSize = ((size_t)1) << value;
  return 0;
  case ZSTD_d_experimentalParam1:
    {
      do {
        if (!ZSTD_dParam_withinBounds(ZSTD_d_experimentalParam1, value)) {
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
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    }
  ;
  dctx->format = (ZSTD_format_e)value;
  return 0;
  case ZSTD_d_experimentalParam2:
    {
      do {
        if (!ZSTD_dParam_withinBounds(ZSTD_d_experimentalParam2, value)) {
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
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    }
  ;
  dctx->outBufferMode = (ZSTD_bufferMode_e)value;
  return 0;
  case ZSTD_d_experimentalParam3:
    {
      do {
        if (!ZSTD_dParam_withinBounds(ZSTD_d_experimentalParam3, value)) {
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
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    }
  ;
  dctx->forceIgnoreChecksum = (ZSTD_forceIgnoreChecksum_e)value;
  return 0;
  case ZSTD_d_experimentalParam4:
    {
      do {
        if (!ZSTD_dParam_withinBounds(ZSTD_d_experimentalParam4, value)) {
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
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    }
  ;
  if (dctx->staticSize != 0) {
    do {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("Static dctx does not support multiple DDicts!");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_parameter_unsupported);
    } while (0);
  }
  if (value == ZSTD_rmd_refSingleDDict && dctx->ddictSet != 0) {
    ((void)0);
    ((void)0);
    ZSTD_clearDDictSet(dctx);
  }
  dctx->refMultipleDDicts = (ZSTD_refMultipleDDicts_e)value;
  return 0;
  case ZSTD_d_experimentalParam5:
    {
      do {
        if (!ZSTD_dParam_withinBounds(ZSTD_d_experimentalParam5, value)) {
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
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    }
  ;
  dctx->disableHufAsm = value != 0;
  return 0;
  case ZSTD_d_experimentalParam6:
    if (value != 0) {
      do {
        if (!ZSTD_dParam_withinBounds(ZSTD_d_experimentalParam6, value)) {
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
          return ((size_t)-ZSTD_error_parameter_outOfBound);
        }
      } while (0);
    }
  ;
  dctx->maxBlockSizeParam = value;
  return 0;
  default:
    ;
  }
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
    return ((size_t)-ZSTD_error_parameter_unsupported);
  } while (0);
}

c_fn size_t ZSTD_DCtx_reset(ZSTD_DCtx * dctx, ZSTD_ResetDirective reset) {
  if ((reset == ZSTD_reset_session_only) || (reset == ZSTD_reset_session_and_parameters)) {
    ZSTD_DCtx_resetSession(dctx);
  }
  if ((reset == ZSTD_reset_parameters) || (reset == ZSTD_reset_session_and_parameters)) {
    do {
      if (dctx->streamStage != zdss_init) {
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
        return ((size_t)-ZSTD_error_stage_wrong);
      }
    } while (0);
    ZSTD_clearDict(dctx);
    ZSTD_clearDDictSet(dctx);
    ZSTD_DCtx_resetParameters(dctx);
  }
  return 0;
}

c_fn size_t ZSTD_sizeof_DStream(const ZSTD_DStream * dctx) {
  return ZSTD_sizeof_DCtx(dctx);
}

c_fn static size_t ZSTD_decodingBufferSize_internal(unsigned long long windowSize, unsigned long long frameContentSize, size_t blockSizeMax) {
  const size_t blockSize = (((size_t)((windowSize) < ((1 << 17)) ? (windowSize) : ((1 << 17)))) < (blockSizeMax) ? ((size_t)((windowSize) < ((1 << 17)) ? (windowSize) : ((1 << 17)))) : (blockSizeMax));
  const unsigned long long neededRBSize = windowSize + (blockSize * 2) + (32 * 2);
  const unsigned long long neededSize = ((frameContentSize) < (neededRBSize) ? (frameContentSize) : (neededRBSize));
  const size_t minRBSize = (size_t)neededSize;
  do {
    if ((unsigned long long)minRBSize != neededSize) {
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
      return ((size_t)-ZSTD_error_frameParameter_windowTooLarge);
    }
  } while (0);
  return minRBSize;
}

c_fn size_t ZSTD_decodingBufferSize_min(unsigned long long windowSize, unsigned long long frameContentSize) {
  return ZSTD_decodingBufferSize_internal(windowSize, frameContentSize, (1 << 17));
}

c_fn size_t ZSTD_estimateDStreamSize(size_t windowSize) {
  const size_t blockSize = ((windowSize) < ((1 << 17)) ? (windowSize) : ((1 << 17)));
  const size_t inBuffSize = blockSize;
  const size_t outBuffSize = ZSTD_decodingBufferSize_min(windowSize, (0ULL - 1));
  return ZSTD_estimateDCtxSize() + inBuffSize + outBuffSize;
}

c_fn size_t ZSTD_estimateDStreamSize_fromFrame(const void * src, size_t srcSize) {
  const U32 windowSizeMax = 1U << ((int)((sizeof(size_t)) == 4 ? 30 : 31));
  ZSTD_FrameHeader zfh;
  const size_t err = ZSTD_getFrameHeader(&zfh, src, srcSize);
  if (ERR_isError(err))
    return err;
  do {
    if (err > 0) {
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
      return ((size_t)-ZSTD_error_srcSize_wrong);
    }
  } while (0);
  do {
    if (zfh.windowSize > windowSizeMax) {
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
      return ((size_t)-ZSTD_error_frameParameter_windowTooLarge);
    }
  } while (0);
  return ZSTD_estimateDStreamSize((size_t)zfh.windowSize);
}

c_fn static int ZSTD_DCtx_isOverflow(ZSTD_DStream * zds, const size_t neededInBuffSize, const size_t neededOutBuffSize) {
  return (zds->inBuffSize + zds->outBuffSize) >= (neededInBuffSize + neededOutBuffSize) * 3;
}

c_fn static void ZSTD_DCtx_updateOversizedDuration(ZSTD_DStream * zds, const size_t neededInBuffSize, const size_t neededOutBuffSize) {
  if (ZSTD_DCtx_isOverflow(zds, neededInBuffSize, neededOutBuffSize))
    zds->oversizedDuration++;
  else
    zds->oversizedDuration = 0;
}

c_fn static int ZSTD_DCtx_isOversizedTooLong(ZSTD_DStream * zds) {
  return zds->oversizedDuration >= 128;
}

c_fn static size_t ZSTD_checkOutBuffer(const ZSTD_DStream * zds, const ZSTD_outBuffer * output) {
  const ZSTD_outBuffer expect = zds->expectedOutBuffer;
  if (zds->outBufferMode != ZSTD_bm_stable)
    return 0;
  if (zds->streamStage == zdss_init)
    return 0;
  if (expect.dst == output->dst && expect.pos == output->pos && expect.size == output->size)
    return 0;
  do {
    do {
    } while (0);
    do {
      if (0) {
        _force_has_format_string("ZSTD_d_stableOutBuffer enabled but output differs!");
      }
    } while (0);
    do {
    } while (0);
    do {
    } while (0);
    return ((size_t)-ZSTD_error_dstBuffer_wrong);
  } while (0);
}

c_fn static size_t ZSTD_decompressContinueStream(ZSTD_DStream * zds, char * * op, char * oend, const void * src, size_t srcSize) {
  const int isSkipFrame = ZSTD_isSkipFrame(zds);
  if (zds->outBufferMode == ZSTD_bm_buffered) {
    const size_t dstSize = isSkipFrame ? 0 : zds->outBuffSize - zds->outStart;
    const size_t decodedSize = ZSTD_decompressContinue(zds, zds->outBuff + zds->outStart, dstSize, src, srcSize);
    do {
      const size_t err_code = (decodedSize);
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
    if (!decodedSize && !isSkipFrame) {
      zds->streamStage = zdss_read;
    } else {
      zds->outEnd = zds->outStart + decodedSize;
      zds->streamStage = zdss_flush;
    }
  } else {
    const size_t dstSize = isSkipFrame ? 0 : (size_t)(oend - *op);
    const size_t decodedSize = ZSTD_decompressContinue(zds, *op, dstSize, src, srcSize);
    do {
      const size_t err_code = (decodedSize);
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
    *op = (char *)ZSTD_maybeNullPtrAdd(*op, (ptrdiff_t)decodedSize);
    zds->streamStage = zdss_read;
    ((void)0);
    ((void)0);
  }
  return 0;
}

c_fn size_t ZSTD_decompressStream(ZSTD_DStream * zds, ZSTD_outBuffer * output, ZSTD_inBuffer * input) {
  const ZSTD_DDict * frameDDict = 0;
  const int useDDictSet = zds->refMultipleDDicts && zds->ddictSet != 0;
  const char *const src = (const char *)input->src;
  const char *const istart = input->pos != 0 ? src + input->pos : src;
  const char *const iend = input->size != 0 ? src + input->size : src;
  const char * ip = istart;
  char *const dst = (char *)output->dst;
  char *const ostart = output->pos != 0 ? dst + output->pos : dst;
  char *const oend = output->size != 0 ? dst + output->size : dst;
  char * op = ostart;
  U32 someMoreWork = 1;
  do {
  } while (0);
  ((void)0);
  do {
    if (input->pos > input->size) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("forbidden. in: pos: %u   vs size: %u", (U32)input->pos, (U32)input->size);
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
    if (output->pos > output->size) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("forbidden. out: pos: %u   vs size: %u", (U32)output->pos, (U32)output->size);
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
  do {
    const size_t err_code = (ZSTD_checkOutBuffer(zds, output));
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
  while (someMoreWork) {
    switch (zds->streamStage) {
    case zdss_init:
      do {
      } while (0);
    zds->streamStage = zdss_loadHeader;
    zds->lhSize = zds->inPos = zds->outStart = zds->outEnd = 0;
    zds->hostageByte = 0;
    zds->expectedOutBuffer = *output;
    ;
    ;
    case zdss_loadHeader:
      {
        const int headerFromThisCall = istart != 0 && (size_t)(ip - istart) == zds->lhSize;
        do {
        } while (0);
        {
          const size_t hSize = ZSTD_getFrameHeader_advanced(&zds->fParams, zds->headerBuffer, zds->lhSize, zds->format);
          if (ERR_isError(hSize)) {
            return hSize;
          }
          if (hSize != 0) {
            const size_t toLoad = hSize - zds->lhSize;
            const size_t remainingInput = (size_t)(iend - ip);
            ((void)0);
            if (toLoad > remainingInput) {
              if (remainingInput > 0) {
                __builtin_memcpy((zds->headerBuffer + zds->lhSize), (ip), (remainingInput));
                zds->lhSize += remainingInput;
              }
              input->pos = input->size;
              do {
                const size_t err_code = (ZSTD_getFrameHeader_advanced(&zds->fParams, zds->headerBuffer, zds->lhSize, zds->format));
                if (ERR_isError(err_code)) {
                  do {
                  } while (0);
                  do {
                    if (0) {
                      _force_has_format_string("First few bytes detected incorrect");
                    }
                  } while (0);
                  do {
                  } while (0);
                  do {
                  } while (0);
                  return err_code;
                }
              } while (0);
              return ((((size_t)((zds->format) == ZSTD_f_zstd1 ? 6 : 2)) > (hSize) ? ((size_t)((zds->format) == ZSTD_f_zstd1 ? 6 : 2)) : (hSize)) - zds->lhSize) + ZSTD_blockHeaderSize;
            }
            ((void)0);
            __builtin_memcpy((zds->headerBuffer + zds->lhSize), (ip), (toLoad));
            zds->lhSize = hSize;
            ip += toLoad;
            break;
          }
        }
        frameDDict = 0;
        if (useDDictSet && zds->fParams.frameType == ZSTD_frame) {
          do {
            const size_t err_code = (ZSTD_DCtx_getFrameDDict(zds, zds->fParams.dictID, &frameDDict));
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
        if (headerFromThisCall && zds->fParams.frameContentSize != (0ULL - 1) && zds->fParams.frameType != ZSTD_skippableFrame && (U64)(size_t)(oend - op) >= zds->fParams.frameContentSize) {
          const size_t cSize = ZSTD_findFrameCompressedSize_advanced(istart, (size_t)(iend - istart), zds->format);
          if (cSize <= (size_t)(iend - istart)) {
            const size_t decompressedSize = ZSTD_decompressMultiFrame(zds, op, (size_t)(oend - op), istart, cSize, 0, 0, useDDictSet ? frameDDict : ZSTD_getDDict(zds), 0);
            if (ERR_isError(decompressedSize))
              return decompressedSize;
            do {
            } while (0);
            ip = istart + cSize;
            op = op ? op + decompressedSize : op;
            zds->expected = 0;
            zds->streamStage = zdss_init;
            someMoreWork = 0;
            break;
          }
        }
        if (zds->outBufferMode == ZSTD_bm_stable && zds->fParams.frameType != ZSTD_skippableFrame && zds->fParams.frameContentSize != (0ULL - 1) && (U64)(size_t)(oend - op) < zds->fParams.frameContentSize) {
          do {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("ZSTD_obm_stable passed but ZSTD_outBuffer is too small");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_dstSize_tooSmall);
          } while (0);
        }
        do {
        } while (0);
        do {
          const size_t err_code = (ZSTD_decompressBegin_usingDDict(zds, useDDictSet ? frameDDict : ZSTD_getDDict(zds)));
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
        if (zds->format == ZSTD_f_zstd1 && (MEM_readLE32(zds->headerBuffer) & 4294967280U) == 407710288) {
          zds->expected = MEM_readLE32(zds->headerBuffer + 4);
          zds->stage = ZSTDds_skipFrame;
        } else {
          do {
            const size_t err_code = (ZSTD_decodeFrameHeader(zds, zds->headerBuffer, zds->lhSize));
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
          zds->processedCSize = zds->lhSize;
          zds->expected = ZSTD_blockHeaderSize;
          zds->stage = ZSTDds_decodeBlockHeader;
        }
        do {
        } while (0);
        zds->fParams.windowSize = ((zds->fParams.windowSize) > (1U << 10) ? (zds->fParams.windowSize) : (1U << 10));
        do {
          if (zds->fParams.windowSize > zds->maxWindowSize) {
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
            return ((size_t)-ZSTD_error_frameParameter_windowTooLarge);
          }
        } while (0);
        if (zds->maxBlockSizeParam != 0)
          zds->fParams.blockSizeMax = ((zds->fParams.blockSizeMax) < ((unsigned int)zds->maxBlockSizeParam) ? (zds->fParams.blockSizeMax) : ((unsigned int)zds->maxBlockSizeParam));
        {
          const size_t neededInBuffSize = ((zds->fParams.blockSizeMax) > (4) ? (zds->fParams.blockSizeMax) : (4));
          const size_t neededOutBuffSize = zds->outBufferMode == ZSTD_bm_buffered ? ZSTD_decodingBufferSize_internal(zds->fParams.windowSize, zds->fParams.frameContentSize, zds->fParams.blockSizeMax) : 0;
          ZSTD_DCtx_updateOversizedDuration(zds, neededInBuffSize, neededOutBuffSize);
          {
            const int tooSmall = (zds->inBuffSize < neededInBuffSize) || (zds->outBuffSize < neededOutBuffSize);
            const int tooLarge = ZSTD_DCtx_isOversizedTooLong(zds);
            if (tooSmall || tooLarge) {
              const size_t bufferSize = neededInBuffSize + neededOutBuffSize;
              do {
              } while (0);
              do {
              } while (0);
              if (zds->staticSize) {
                do {
                } while (0);
                ((void)0);
                do {
                  if (bufferSize > zds->staticSize - (sizeof(ZSTD_DCtx))) {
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
                    return ((size_t)-ZSTD_error_memory_allocation);
                  }
                } while (0);
              } else {
                ZSTD_customFree(zds->inBuff, zds->customMem);
                zds->inBuffSize = 0;
                zds->outBuffSize = 0;
                zds->inBuff = (char *)ZSTD_customMalloc(bufferSize, zds->customMem);
                do {
                  if (zds->inBuff == 0) {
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
                    return ((size_t)-ZSTD_error_memory_allocation);
                  }
                } while (0);
              }
              zds->inBuffSize = neededInBuffSize;
              zds->outBuff = zds->inBuff + zds->inBuffSize;
              zds->outBuffSize = neededOutBuffSize;
            }
          }
        }
        zds->streamStage = zdss_read;
      }
    ;
    ;
    case zdss_read:
      do {
      } while (0);
    {
      const size_t neededInSize = ZSTD_nextSrcSizeToDecompressWithInputSize(zds, (size_t)(iend - ip));
      do {
      } while (0);
      if (neededInSize == 0) {
        zds->streamStage = zdss_init;
        someMoreWork = 0;
        break;
      }
      if ((size_t)(iend - ip) >= neededInSize) {
        do {
          const size_t err_code = (ZSTD_decompressContinueStream(zds, &op, oend, ip, neededInSize));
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
        ip += neededInSize;
        break;
      }
    }
    if (ip == iend) {
      someMoreWork = 0;
      break;
    }
    zds->streamStage = zdss_load;
    ;
    ;
    case zdss_load:
      {
        const size_t neededInSize = ZSTD_nextSrcSizeToDecompress(zds);
        const size_t toLoad = neededInSize - zds->inPos;
        const int isSkipFrame = ZSTD_isSkipFrame(zds);
        size_t loadedSize;
        ((void)0);
        if (isSkipFrame) {
          loadedSize = ((toLoad) < ((size_t)(iend - ip)) ? (toLoad) : ((size_t)(iend - ip)));
        } else {
          do {
            if (toLoad > zds->inBuffSize - zds->inPos) {
              do {
              } while (0);
              do {
                if (0) {
                  _force_has_format_string("should never happen");
                }
              } while (0);
              do {
              } while (0);
              do {
              } while (0);
              return ((size_t)-ZSTD_error_corruption_detected);
            }
          } while (0);
          loadedSize = ZSTD_limitCopy(zds->inBuff + zds->inPos, toLoad, ip, (size_t)(iend - ip));
        }
        if (loadedSize != 0) {
          ip += loadedSize;
          zds->inPos += loadedSize;
        }
        if (loadedSize < toLoad) {
          someMoreWork = 0;
          break;
        }
        zds->inPos = 0;
        do {
          const size_t err_code = (ZSTD_decompressContinueStream(zds, &op, oend, zds->inBuff, neededInSize));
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
        break;
      }
    case zdss_flush:
      {
        const size_t toFlushSize = zds->outEnd - zds->outStart;
        const size_t flushedSize = ZSTD_limitCopy(op, (size_t)(oend - op), zds->outBuff + zds->outStart, toFlushSize);
        op = op ? op + flushedSize : op;
        zds->outStart += flushedSize;
        if (flushedSize == toFlushSize) {
          zds->streamStage = zdss_read;
          if ((zds->outBuffSize < zds->fParams.frameContentSize) && (zds->outStart + zds->fParams.blockSizeMax > zds->outBuffSize)) {
            do {
            } while (0);
            zds->outStart = zds->outEnd = 0;
          }
          break;
        }
      }
    someMoreWork = 0;
    break;
    default:
      ((void)0);
    do {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("impossible to reach");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_GENERIC);
    } while (0);
    }
  }
  input->pos = (size_t)(ip - (const char *)(input->src));
  output->pos = (size_t)(op - (char *)(output->dst));
  zds->expectedOutBuffer = *output;
  if ((ip == istart) && (op == ostart)) {
    zds->noForwardProgress++;
    if (zds->noForwardProgress >= 16) {
      do {
        if (op == oend) {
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
          return ((size_t)-ZSTD_error_noForwardProgress_destFull);
        }
      } while (0);
      do {
        if (ip == iend) {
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
          return ((size_t)-ZSTD_error_noForwardProgress_inputEmpty);
        }
      } while (0);
      ((void)0);
    }
  } else {
    zds->noForwardProgress = 0;
  }
  {
    size_t nextSrcSizeHint = ZSTD_nextSrcSizeToDecompress(zds);
    if (!nextSrcSizeHint) {
      if (zds->outEnd == zds->outStart) {
        if (zds->hostageByte) {
          if (input->pos >= input->size) {
            zds->streamStage = zdss_read;
            return 1;
          }
          input->pos++;
        }
        return 0;
      }
      if (!zds->hostageByte) {
        input->pos.-;
        zds->hostageByte = 1;
      }
      return 1;
    }
    nextSrcSizeHint += ZSTD_blockHeaderSize * (ZSTD_nextInputType(zds) == ZSTDnit_block);
    ((void)0);
    nextSrcSizeHint -= zds->inPos;
    return nextSrcSizeHint;
  }
}

c_fn size_t ZSTD_decompressStream_simpleArgs(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, size_t * dstPos, const void * src, size_t srcSize, size_t * srcPos) {
  ZSTD_outBuffer output;
  ZSTD_inBuffer input;
  output.dst = dst;
  output.size = dstCapacity;
  output.pos = *dstPos;
  input.src = src;
  input.size = srcSize;
  input.pos = *srcPos;
  {
    const size_t cErr = ZSTD_decompressStream(dctx, &output, &input);
    *dstPos = output.pos;
    *srcPos = input.pos;
    return cErr;
  }
}

c_tu_end sourceTU

end Zstd.ZstdDecompress
