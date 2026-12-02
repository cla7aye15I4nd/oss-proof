import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zstd.HufDecompress

open C99

c_link_alias C2L_HIDDEN := hidden

c_tu_begin sourceTU "lib/decompress/huf_decompress.c"
c_pp "#undef C99_HIDDEN"
c_pp "#define C99_HIDDEN __attribute__((visibility(\"hidden\")))"


c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __int16_t int16_t;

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

c_typedef enum { ZSTD_error_no_error = 0, ZSTD_error_GENERIC = 1, ZSTD_error_prefix_unknown = 10, ZSTD_error_version_unsupported = 12, ZSTD_error_frameParameter_unsupported = 14, ZSTD_error_frameParameter_windowTooLarge = 16, ZSTD_error_corruption_detected = 20, ZSTD_error_checksum_wrong = 22, ZSTD_error_literals_headerWrong = 24, ZSTD_error_dictionary_corrupted = 30, ZSTD_error_dictionary_wrong = 32, ZSTD_error_dictionaryCreation_failed = 34, ZSTD_error_parameter_unsupported = 40, ZSTD_error_parameter_combination_unsupported = 41, ZSTD_error_parameter_outOfBound = 42, ZSTD_error_tableLog_tooLarge = 44, ZSTD_error_maxSymbolValue_tooLarge = 46, ZSTD_error_maxSymbolValue_tooSmall = 48, ZSTD_error_cannotProduce_uncompressedBlock = 49, ZSTD_error_stabilityCondition_notRespected = 50, ZSTD_error_stage_wrong = 60, ZSTD_error_init_missing = 62, ZSTD_error_memory_allocation = 64, ZSTD_error_workSpace_tooSmall = 66, ZSTD_error_dstSize_tooSmall = 70, ZSTD_error_srcSize_wrong = 72, ZSTD_error_dstBuffer_null = 74, ZSTD_error_noForwardProgress_destFull = 80, ZSTD_error_noForwardProgress_inputEmpty = 82, ZSTD_error_frameIndex_tooLarge = 100, ZSTD_error_seekableIO = 102, ZSTD_error_dstBuffer_wrong = 104, ZSTD_error_srcBuffer_wrong = 105, ZSTD_error_sequenceProducer_failed = 106, ZSTD_error_externalSequences_invalid = 107, ZSTD_error_maxCode = 120 } ZSTD_ErrorCode;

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

c_typedef unsigned int FSE_CTable;

c_typedef unsigned int FSE_DTable;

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

c_enum {
  HUF_flags_bmi2 = (1 << 0),
  HUF_flags_optimalDepth = (1 << 1),
  HUF_flags_preferRepeat = (1 << 2),
  HUF_flags_suspectUncompressible = (1 << 3),
  HUF_flags_disableAsm = (1 << 4),
  HUF_flags_disableFast = (1 << 5)
};

c_proto size_t HUF_readStats_wksp(BYTE * huffWeight, size_t hwSize, U32 * rankStats, U32 * nbSymbolsPtr, U32 * tableLogPtr, const void * src, size_t srcSize, void * workspace, size_t wkspSize, int flags);

c_proto U32 HUF_selectDecoder(size_t dstSize, size_t cSrcSize);

c_proto size_t HUF_decompress1X_DCtx_wksp(HUF_DTable * dctx, void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, void * workSpace, size_t wkspSize, int flags);

c_proto size_t HUF_decompress1X2_DCtx_wksp(HUF_DTable * dctx, void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, void * workSpace, size_t wkspSize, int flags);

c_proto size_t HUF_decompress1X_usingDTable(void * dst, size_t maxDstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable, int flags);

c_proto size_t HUF_decompress1X1_DCtx_wksp(HUF_DTable * dctx, void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, void * workSpace, size_t wkspSize, int flags);

c_proto size_t HUF_decompress4X_usingDTable(void * dst, size_t maxDstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable, int flags);

c_proto size_t HUF_decompress4X_hufOnly_wksp(HUF_DTable * dctx, void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, void * workSpace, size_t wkspSize, int flags);

c_proto size_t HUF_readDTableX1_wksp(HUF_DTable * DTable, const void * src, size_t srcSize, void * workSpace, size_t wkspSize, int flags);

c_proto size_t HUF_readDTableX2_wksp(HUF_DTable * DTable, const void * src, size_t srcSize, void * workSpace, size_t wkspSize, int flags);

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

c_typedef void * (*ZSTD_allocFunction)(void *, size_t);

c_typedef void (*ZSTD_freeFunction)(void *, void *);

c_typedef struct {
  ZSTD_allocFunction customAlloc;
  ZSTD_freeFunction customFree;
  void * opaque;
} ZSTD_customMem;

c_pp "__attribute__((unused))"
c_global static const ZSTD_customMem ZSTD_defaultCMem = { 0, 0, 0 };

c_pp "__attribute__((unused))"
c_global static const U32 repStartValue[3] = { 1, 4, 8 };

c_pp "__attribute__((unused))"
c_global static const size_t ZSTD_fcs_fieldSize[4] = { 0, 2, 4, 8 };

c_pp "__attribute__((unused))"
c_global static const size_t ZSTD_did_fieldSize[4] = { 0, 1, 2, 4 };

c_pp "__attribute__((unused))"
c_global static const size_t ZSTD_blockHeaderSize = 3;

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

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuSupportsBmi2(void) {
  ZSTD_cpuid_t cpuid = ZSTD_cpuid();
  return ZSTD_cpuid_bmi1(cpuid) && ZSTD_cpuid_bmi2(cpuid);
}

c_typedef size_t (*HUF_DecompressUsingDTableFn)(void *, size_t, const void *, size_t, const HUF_DTable *);

c_typedef struct {
  BYTE maxTableLog;
  BYTE tableType;
  BYTE tableLog;
  BYTE reserved;
} DTableDesc;

c_fn static DTableDesc HUF_getDTableDesc(const HUF_DTable * table) {
  DTableDesc dtd;
  __builtin_memcpy((&dtd), (table), ((sizeof((dtd)))));
  return dtd;
}

c_fn static size_t HUF_initFastDStream(const BYTE * ip) {
  const BYTE lastByte = ip[7];
  const size_t bitsConsumed = lastByte ? 8 - ZSTD_highbit32(lastByte) : 0;
  const size_t value = MEM_readLEST(ip) | 1;
  ((void)0);
  ((void)0);
  return value << bitsConsumed;
}

c_typedef struct {
  const BYTE * ip[4];
  BYTE * op[4];
  U64 bits[4];
  const void * dt;
  const BYTE * ilowest;
  BYTE * oend;
  const BYTE * iend[4];
} HUF_DecompressFastArgs;

c_typedef void (*HUF_DecompressFastLoopFn)(HUF_DecompressFastArgs *);

c_fn static size_t HUF_DecompressFastArgs_init(HUF_DecompressFastArgs * args, void * dst, size_t dstSize, const void * src, size_t srcSize, const HUF_DTable * DTable) {
  const void * dt = DTable + 1;
  const U32 dtLog = HUF_getDTableDesc(DTable).tableLog;
  const BYTE *const istart = (const BYTE *)src;
  BYTE *const oend = (BYTE *)ZSTD_maybeNullPtrAdd(dst, (ptrdiff_t)dstSize);
  if (!MEM_isLittleEndian() || MEM_32bits())
    return 0;
  if (dstSize == 0)
    return 0;
  ((void)0);
  if (srcSize < 10)
    return ((size_t)-ZSTD_error_corruption_detected);
  if (dtLog != 11)
    return 0;
  {
    const size_t length1 = MEM_readLE16(istart);
    const size_t length2 = MEM_readLE16(istart + 2);
    const size_t length3 = MEM_readLE16(istart + 4);
    const size_t length4 = srcSize - (length1 + length2 + length3 + 6);
    args->iend[0] = istart + 6;
    args->iend[1] = args->iend[0] + length1;
    args->iend[2] = args->iend[1] + length2;
    args->iend[3] = args->iend[2] + length3;
    if (length1 < 8 || length2 < 8 || length3 < 8 || length4 < 8)
      return 0;
    if (length4 > srcSize)
      return ((size_t)-ZSTD_error_corruption_detected);
  }
  args->ip[0] = args->iend[1] - (sizeof(U64));
  args->ip[1] = args->iend[2] - (sizeof(U64));
  args->ip[2] = args->iend[3] - (sizeof(U64));
  args->ip[3] = (const BYTE *)src + srcSize - (sizeof(U64));
  args->op[0] = (BYTE *)dst;
  args->op[1] = args->op[0] + (dstSize + 3) / 4;
  args->op[2] = args->op[1] + (dstSize + 3) / 4;
  args->op[3] = args->op[2] + (dstSize + 3) / 4;
  if (args->op[3] >= oend)
    return 0;
  args->bits[0] = HUF_initFastDStream(args->ip[0]);
  args->bits[1] = HUF_initFastDStream(args->ip[1]);
  args->bits[2] = HUF_initFastDStream(args->ip[2]);
  args->bits[3] = HUF_initFastDStream(args->ip[3]);
  args->ilowest = istart;
  args->oend = oend;
  args->dt = dt;
  return 1;
}

c_fn static size_t HUF_initRemainingDStream(BIT_DStream_t * bit, const HUF_DecompressFastArgs * args, int stream, BYTE * segmentEnd) {
  if (args->op[stream] > segmentEnd)
    return ((size_t)-ZSTD_error_corruption_detected);
  if (args->ip[stream] < args->ilowest || (args->ip[stream] < args->iend[stream] && (size_t)(args->iend[stream] - args->ip[stream]) > 8))
    return ((size_t)-ZSTD_error_corruption_detected);
  ((void)0);
  bit->bitContainer = MEM_readLEST(args->ip[stream]);
  bit->bitsConsumed = ZSTD_countTrailingZeros64(args->bits[stream]);
  bit->start = (const char *)args->ilowest;
  bit->limitPtr = bit->start + (sizeof(size_t));
  bit->ptr = (const char *)args->ip[stream];
  return 0;
}

c_typedef struct {
  BYTE nbBits;
  BYTE byte;
} HUF_DEltX1;

c_fn static U64 HUF_DEltX1_set4(BYTE symbol, BYTE nbBits) {
  U64 D4;
  if (MEM_isLittleEndian()) {
    D4 = (U64)((symbol << 8) + nbBits);
  } else {
    D4 = (U64)(symbol + (nbBits << 8));
  }
  ((void)0);
  D4 *= 281479271743489ULL;
  return D4;
}

c_fn static U32 HUF_rescaleStats(BYTE * huffWeight, U32 * rankVal, U32 nbSymbols, U32 tableLog, U32 targetTableLog) {
  if (tableLog > targetTableLog)
    return tableLog;
  if (tableLog < targetTableLog) {
    const U32 scale = targetTableLog - tableLog;
    U32 s;
    for (s = 0; s < nbSymbols; ++s) {
      huffWeight[s] += (BYTE)((huffWeight[s] == 0) ? 0 : scale);
    }
    for (s = targetTableLog; s > scale; .-s) {
      rankVal[s] = rankVal[s - scale];
    }
    for (s = scale; s > 0; .-s) {
      rankVal[s] = 0;
    }
  }
  return targetTableLog;
}

c_typedef struct {
  U32 rankVal[13];
  U32 rankStart[13];
  U32 statsWksp[219];
  BYTE symbols[256];
  BYTE huffWeight[256];
} HUF_ReadDTableX1_Workspace;

c_fn size_t HUF_readDTableX1_wksp(HUF_DTable * DTable, const void * src, size_t srcSize, void * workSpace, size_t wkspSize, int flags) {
  U32 tableLog = 0;
  U32 nbSymbols = 0;
  size_t iSize;
  void *const dtPtr = DTable + 1;
  HUF_DEltX1 *const dt = (HUF_DEltX1 *)dtPtr;
  HUF_ReadDTableX1_Workspace * wksp = (HUF_ReadDTableX1_Workspace *)workSpace;
  (void)(sizeof(char [1]));
  if ((sizeof((*wksp))) > wkspSize)
    return ((size_t)-ZSTD_error_tableLog_tooLarge);
  (void)(sizeof(char [1]));
  iSize = HUF_readStats_wksp(wksp->huffWeight, 255 + 1, wksp->rankVal, &nbSymbols, &tableLog, src, srcSize, wksp->statsWksp, (sizeof((wksp->statsWksp))), flags);
  if (ERR_isError(iSize))
    return iSize;
  {
    DTableDesc dtd = HUF_getDTableDesc(DTable);
    const U32 maxTableLog = dtd.maxTableLog + 1;
    const U32 targetTableLog = ((maxTableLog) < (11) ? (maxTableLog) : (11));
    tableLog = HUF_rescaleStats(wksp->huffWeight, wksp->rankVal, nbSymbols, tableLog, targetTableLog);
    if (tableLog > (U32)(dtd.maxTableLog + 1))
      return ((size_t)-ZSTD_error_tableLog_tooLarge);
    dtd.tableType = 0;
    dtd.tableLog = (BYTE)tableLog;
    __builtin_memcpy((DTable), (&dtd), ((sizeof((dtd)))));
  }
  {
    int n;
    U32 nextRankStart = 0;
    const int unroll = 4;
    const int nLimit = (int)nbSymbols - unroll + 1;
    for (n = 0; n < (int)tableLog + 1; n++) {
      const U32 curr = nextRankStart;
      nextRankStart += wksp->rankVal[n];
      wksp->rankStart[n] = curr;
    }
    for (n = 0; n < nLimit; n += unroll) {
      int u;
      for (u = 0; u < unroll; ++u) {
        const size_t w = wksp->huffWeight[n + u];
        wksp->symbols[wksp->rankStart[w]++] = (BYTE)(n + u);
      }
    }
    for (; n < (int)nbSymbols; ++n) {
      const size_t w = wksp->huffWeight[n];
      wksp->symbols[wksp->rankStart[w]++] = (BYTE)n;
    }
  }
  {
    U32 w;
    int symbol = wksp->rankVal[0];
    int rankStart = 0;
    for (w = 1; w < tableLog + 1; ++w) {
      const int symbolCount = wksp->rankVal[w];
      const int length = (1 << w) >> 1;
      int uStart = rankStart;
      const BYTE nbBits = (BYTE)(tableLog + 1 - w);
      int s;
      int u;
      switch (length) {
      case 1:
        for (s = 0; s < symbolCount; ++s) {
          HUF_DEltX1 D;
          D.byte = wksp->symbols[symbol + s];
          D.nbBits = nbBits;
          dt[uStart] = D;
          uStart += 1;
        }
      break;
      case 2:
        for (s = 0; s < symbolCount; ++s) {
          HUF_DEltX1 D;
          D.byte = wksp->symbols[symbol + s];
          D.nbBits = nbBits;
          dt[uStart + 0] = D;
          dt[uStart + 1] = D;
          uStart += 2;
        }
      break;
      case 4:
        for (s = 0; s < symbolCount; ++s) {
          const U64 D4 = HUF_DEltX1_set4(wksp->symbols[symbol + s], nbBits);
          MEM_write64(dt + uStart, D4);
          uStart += 4;
        }
      break;
      case 8:
        for (s = 0; s < symbolCount; ++s) {
          const U64 D4 = HUF_DEltX1_set4(wksp->symbols[symbol + s], nbBits);
          MEM_write64(dt + uStart, D4);
          MEM_write64(dt + uStart + 4, D4);
          uStart += 8;
        }
      break;
      default:
        for (s = 0; s < symbolCount; ++s) {
          const U64 D4 = HUF_DEltX1_set4(wksp->symbols[symbol + s], nbBits);
          for (u = 0; u < length; u += 16) {
            MEM_write64(dt + uStart + u + 0, D4);
            MEM_write64(dt + uStart + u + 4, D4);
            MEM_write64(dt + uStart + u + 8, D4);
            MEM_write64(dt + uStart + u + 12, D4);
          }
          ((void)0);
          uStart += length;
        }
      break;
      }
      symbol += symbolCount;
      rankStart += symbolCount * length;
    }
  }
  return iSize;
}

c_pp "static inline BYTE HUF_decodeSymbolX1(BIT_DStream_t *, const HUF_DEltX1 *, const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline BYTE HUF_decodeSymbolX1(BIT_DStream_t * Dstream, const HUF_DEltX1 * dt, const U32 dtLog) {
  const size_t val = BIT_lookBitsFast(Dstream, dtLog);
  const BYTE c = dt[val].byte;
  BIT_skipBits(Dstream, dt[val].nbBits);
  return c;
}

c_pp "static inline size_t HUF_decodeStreamX1(BYTE *, BIT_DStream_t *const, BYTE *const, const HUF_DEltX1 *const, const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t HUF_decodeStreamX1(BYTE * p, BIT_DStream_t *const bitDPtr, BYTE *const pEnd, const HUF_DEltX1 *const dt, const U32 dtLog) {
  BYTE *const pStart = p;
  if ((pEnd - p) > 3) {
    while ((BIT_reloadDStream(bitDPtr) == BIT_DStream_unfinished) & (p < pEnd - 3)) {
      do {
        if (MEM_64bits())
          do {
            *p++ = HUF_decodeSymbolX1(bitDPtr, dt, dtLog);
          } while (0);
      } while (0);
      do {
        if (MEM_64bits() || (12 <= 12))
          do {
            *p++ = HUF_decodeSymbolX1(bitDPtr, dt, dtLog);
          } while (0);
      } while (0);
      do {
        if (MEM_64bits())
          do {
            *p++ = HUF_decodeSymbolX1(bitDPtr, dt, dtLog);
          } while (0);
      } while (0);
      do {
        *p++ = HUF_decodeSymbolX1(bitDPtr, dt, dtLog);
      } while (0);
    }
  } else {
    BIT_reloadDStream(bitDPtr);
  }
  if (MEM_32bits())
    while ((BIT_reloadDStream(bitDPtr) == BIT_DStream_unfinished) & (p < pEnd))
      do {
        *p++ = HUF_decodeSymbolX1(bitDPtr, dt, dtLog);
      } while (0);
  while (p < pEnd)
    do {
      *p++ = HUF_decodeSymbolX1(bitDPtr, dt, dtLog);
    } while (0);
  return (size_t)(pEnd - pStart);
}

c_pp "static inline size_t HUF_decompress1X1_usingDTable_internal_body(void *, size_t, const void *, size_t, const HUF_DTable *) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t HUF_decompress1X1_usingDTable_internal_body(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable) {
  BYTE * op = (BYTE *)dst;
  BYTE *const oend = (BYTE *)ZSTD_maybeNullPtrAdd(op, (ptrdiff_t)dstSize);
  const void * dtPtr = DTable + 1;
  const HUF_DEltX1 *const dt = (const HUF_DEltX1 *)dtPtr;
  BIT_DStream_t bitD;
  const DTableDesc dtd = HUF_getDTableDesc(DTable);
  const U32 dtLog = dtd.tableLog;
  do {
    const size_t _var_err__ = BIT_initDStream(&bitD, cSrc, cSrcSize);
    do {
      if (ERR_isError(_var_err__))
        return _var_err__;
    } while (0);
  } while (0);
  HUF_decodeStreamX1(op, &bitD, oend, dt, dtLog);
  if (!BIT_endOfDStream(&bitD))
    return ((size_t)-ZSTD_error_corruption_detected);
  return dstSize;
}

c_pp "static inline size_t HUF_decompress4X1_usingDTable_internal_body(void *, size_t, const void *, size_t, const HUF_DTable *) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t HUF_decompress4X1_usingDTable_internal_body(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable) {
  if (cSrcSize < 10)
    return ((size_t)-ZSTD_error_corruption_detected);
  if (dstSize < 6)
    return ((size_t)-ZSTD_error_corruption_detected);
  {
    const BYTE *const istart = (const BYTE *)cSrc;
    BYTE *const ostart = (BYTE *)dst;
    BYTE *const oend = ostart + dstSize;
    BYTE *const olimit = oend - 3;
    const void *const dtPtr = DTable + 1;
    const HUF_DEltX1 *const dt = (const HUF_DEltX1 *)dtPtr;
    BIT_DStream_t bitD1;
    BIT_DStream_t bitD2;
    BIT_DStream_t bitD3;
    BIT_DStream_t bitD4;
    const size_t length1 = MEM_readLE16(istart);
    const size_t length2 = MEM_readLE16(istart + 2);
    const size_t length3 = MEM_readLE16(istart + 4);
    const size_t length4 = cSrcSize - (length1 + length2 + length3 + 6);
    const BYTE *const istart1 = istart + 6;
    const BYTE *const istart2 = istart1 + length1;
    const BYTE *const istart3 = istart2 + length2;
    const BYTE *const istart4 = istart3 + length3;
    const size_t segmentSize = (dstSize + 3) / 4;
    BYTE *const opStart2 = ostart + segmentSize;
    BYTE *const opStart3 = opStart2 + segmentSize;
    BYTE *const opStart4 = opStart3 + segmentSize;
    BYTE * op1 = ostart;
    BYTE * op2 = opStart2;
    BYTE * op3 = opStart3;
    BYTE * op4 = opStart4;
    const DTableDesc dtd = HUF_getDTableDesc(DTable);
    const U32 dtLog = dtd.tableLog;
    U32 endSignal = 1;
    if (length4 > cSrcSize)
      return ((size_t)-ZSTD_error_corruption_detected);
    if (opStart4 > oend)
      return ((size_t)-ZSTD_error_corruption_detected);
    ((void)0);
    do {
      const size_t _var_err__ = BIT_initDStream(&bitD1, istart1, length1);
      do {
        if (ERR_isError(_var_err__))
          return _var_err__;
      } while (0);
    } while (0);
    do {
      const size_t _var_err__ = BIT_initDStream(&bitD2, istart2, length2);
      do {
        if (ERR_isError(_var_err__))
          return _var_err__;
      } while (0);
    } while (0);
    do {
      const size_t _var_err__ = BIT_initDStream(&bitD3, istart3, length3);
      do {
        if (ERR_isError(_var_err__))
          return _var_err__;
      } while (0);
    } while (0);
    do {
      const size_t _var_err__ = BIT_initDStream(&bitD4, istart4, length4);
      do {
        if (ERR_isError(_var_err__))
          return _var_err__;
      } while (0);
    } while (0);
    if ((size_t)(oend - op4) >= (sizeof(size_t))) {
      for (; (endSignal) & (op4 < olimit); ) {
        do {
          if (MEM_64bits())
            do {
              *op1++ = HUF_decodeSymbolX1(&bitD1, dt, dtLog);
            } while (0);
        } while (0);
        do {
          if (MEM_64bits())
            do {
              *op2++ = HUF_decodeSymbolX1(&bitD2, dt, dtLog);
            } while (0);
        } while (0);
        do {
          if (MEM_64bits())
            do {
              *op3++ = HUF_decodeSymbolX1(&bitD3, dt, dtLog);
            } while (0);
        } while (0);
        do {
          if (MEM_64bits())
            do {
              *op4++ = HUF_decodeSymbolX1(&bitD4, dt, dtLog);
            } while (0);
        } while (0);
        do {
          if (MEM_64bits() || (12 <= 12))
            do {
              *op1++ = HUF_decodeSymbolX1(&bitD1, dt, dtLog);
            } while (0);
        } while (0);
        do {
          if (MEM_64bits() || (12 <= 12))
            do {
              *op2++ = HUF_decodeSymbolX1(&bitD2, dt, dtLog);
            } while (0);
        } while (0);
        do {
          if (MEM_64bits() || (12 <= 12))
            do {
              *op3++ = HUF_decodeSymbolX1(&bitD3, dt, dtLog);
            } while (0);
        } while (0);
        do {
          if (MEM_64bits() || (12 <= 12))
            do {
              *op4++ = HUF_decodeSymbolX1(&bitD4, dt, dtLog);
            } while (0);
        } while (0);
        do {
          if (MEM_64bits())
            do {
              *op1++ = HUF_decodeSymbolX1(&bitD1, dt, dtLog);
            } while (0);
        } while (0);
        do {
          if (MEM_64bits())
            do {
              *op2++ = HUF_decodeSymbolX1(&bitD2, dt, dtLog);
            } while (0);
        } while (0);
        do {
          if (MEM_64bits())
            do {
              *op3++ = HUF_decodeSymbolX1(&bitD3, dt, dtLog);
            } while (0);
        } while (0);
        do {
          if (MEM_64bits())
            do {
              *op4++ = HUF_decodeSymbolX1(&bitD4, dt, dtLog);
            } while (0);
        } while (0);
        do {
          *op1++ = HUF_decodeSymbolX1(&bitD1, dt, dtLog);
        } while (0);
        do {
          *op2++ = HUF_decodeSymbolX1(&bitD2, dt, dtLog);
        } while (0);
        do {
          *op3++ = HUF_decodeSymbolX1(&bitD3, dt, dtLog);
        } while (0);
        do {
          *op4++ = HUF_decodeSymbolX1(&bitD4, dt, dtLog);
        } while (0);
        endSignal &= BIT_reloadDStreamFast(&bitD1) == BIT_DStream_unfinished;
        endSignal &= BIT_reloadDStreamFast(&bitD2) == BIT_DStream_unfinished;
        endSignal &= BIT_reloadDStreamFast(&bitD3) == BIT_DStream_unfinished;
        endSignal &= BIT_reloadDStreamFast(&bitD4) == BIT_DStream_unfinished;
      }
    }
    if (op1 > opStart2)
      return ((size_t)-ZSTD_error_corruption_detected);
    if (op2 > opStart3)
      return ((size_t)-ZSTD_error_corruption_detected);
    if (op3 > opStart4)
      return ((size_t)-ZSTD_error_corruption_detected);
    HUF_decodeStreamX1(op1, &bitD1, opStart2, dt, dtLog);
    HUF_decodeStreamX1(op2, &bitD2, opStart3, dt, dtLog);
    HUF_decodeStreamX1(op3, &bitD3, opStart4, dt, dtLog);
    HUF_decodeStreamX1(op4, &bitD4, oend, dt, dtLog);
    {
      const U32 endCheck = BIT_endOfDStream(&bitD1) & BIT_endOfDStream(&bitD2) & BIT_endOfDStream(&bitD3) & BIT_endOfDStream(&bitD4);
      if (!endCheck)
        return ((size_t)-ZSTD_error_corruption_detected);
    }
    return dstSize;
  }
}

c_pp "static size_t HUF_decompress4X1_usingDTable_internal_bmi2(void *, size_t, const void *, size_t, const HUF_DTable *) __attribute__((target(\"lzcnt,bmi,bmi2\")));"
c_fn static size_t HUF_decompress4X1_usingDTable_internal_bmi2(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable) {
  return HUF_decompress4X1_usingDTable_internal_body(dst, dstSize, cSrc, cSrcSize, DTable);
}

c_fn static size_t HUF_decompress4X1_usingDTable_internal_default(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable) {
  return HUF_decompress4X1_usingDTable_internal_body(dst, dstSize, cSrc, cSrcSize, DTable);
}

c_proto void C2L_HIDDEN HUF_decompress4X1_usingDTable_internal_fast_asm_loop(HUF_DecompressFastArgs * args);

c_pp "static void HUF_decompress4X1_usingDTable_internal_fast_c_loop(HUF_DecompressFastArgs *) __attribute__((target(\"lzcnt,bmi,bmi2\")));"
c_fn static void HUF_decompress4X1_usingDTable_internal_fast_c_loop(HUF_DecompressFastArgs * args) {
  U64 bits[4];
  const BYTE * ip[4];
  BYTE * op[4];
  const U16 *const dtable = (const U16 *)args->dt;
  BYTE *const oend = args->oend;
  const BYTE *const ilowest = args->ilowest;
  __builtin_memcpy((&bits), (&args->bits), ((sizeof((bits)))));
  __builtin_memcpy(((void *)(&ip)), (&args->ip), ((sizeof((ip)))));
  __builtin_memcpy((&op), (&args->op), ((sizeof((op)))));
  ((void)0);
  ((void)0);
  for (; ; ) {
    BYTE * olimit;
    int stream;
    {
      const size_t oiters = (size_t)(oend - op[3]) / 5;
      const size_t iiters = (size_t)(ip[0] - ilowest) / 7;
      const size_t iters = ((oiters) < (iiters) ? (oiters) : (iiters));
      const size_t symbols = iters * 5;
      olimit = op[3] + symbols;
      if (op[3] == olimit)
        break;
      for (stream = 1; stream < 4; ++stream) {
        if (ip[stream] < ip[stream - 1])
          goto _out;
      }
    }
    do {
      do {
        do {
          const U64 index = bits[(0)] >> 53;
          const U16 entry = dtable[index];
          bits[(0)] <<= entry & 63;
          op[(0)][((0))] = (BYTE)(entry >> 8);
        } while (0);
        do {
          const U64 index = bits[(1)] >> 53;
          const U16 entry = dtable[index];
          bits[(1)] <<= entry & 63;
          op[(1)][((0))] = (BYTE)(entry >> 8);
        } while (0);
        do {
          const U64 index = bits[(2)] >> 53;
          const U16 entry = dtable[index];
          bits[(2)] <<= entry & 63;
          op[(2)][((0))] = (BYTE)(entry >> 8);
        } while (0);
        do {
          const U64 index = bits[(3)] >> 53;
          const U16 entry = dtable[index];
          bits[(3)] <<= entry & 63;
          op[(3)][((0))] = (BYTE)(entry >> 8);
        } while (0);
      } while (0);
      do {
        do {
          const U64 index = bits[(0)] >> 53;
          const U16 entry = dtable[index];
          bits[(0)] <<= entry & 63;
          op[(0)][((1))] = (BYTE)(entry >> 8);
        } while (0);
        do {
          const U64 index = bits[(1)] >> 53;
          const U16 entry = dtable[index];
          bits[(1)] <<= entry & 63;
          op[(1)][((1))] = (BYTE)(entry >> 8);
        } while (0);
        do {
          const U64 index = bits[(2)] >> 53;
          const U16 entry = dtable[index];
          bits[(2)] <<= entry & 63;
          op[(2)][((1))] = (BYTE)(entry >> 8);
        } while (0);
        do {
          const U64 index = bits[(3)] >> 53;
          const U16 entry = dtable[index];
          bits[(3)] <<= entry & 63;
          op[(3)][((1))] = (BYTE)(entry >> 8);
        } while (0);
      } while (0);
      do {
        do {
          const U64 index = bits[(0)] >> 53;
          const U16 entry = dtable[index];
          bits[(0)] <<= entry & 63;
          op[(0)][((2))] = (BYTE)(entry >> 8);
        } while (0);
        do {
          const U64 index = bits[(1)] >> 53;
          const U16 entry = dtable[index];
          bits[(1)] <<= entry & 63;
          op[(1)][((2))] = (BYTE)(entry >> 8);
        } while (0);
        do {
          const U64 index = bits[(2)] >> 53;
          const U16 entry = dtable[index];
          bits[(2)] <<= entry & 63;
          op[(2)][((2))] = (BYTE)(entry >> 8);
        } while (0);
        do {
          const U64 index = bits[(3)] >> 53;
          const U16 entry = dtable[index];
          bits[(3)] <<= entry & 63;
          op[(3)][((2))] = (BYTE)(entry >> 8);
        } while (0);
      } while (0);
      do {
        do {
          const U64 index = bits[(0)] >> 53;
          const U16 entry = dtable[index];
          bits[(0)] <<= entry & 63;
          op[(0)][((3))] = (BYTE)(entry >> 8);
        } while (0);
        do {
          const U64 index = bits[(1)] >> 53;
          const U16 entry = dtable[index];
          bits[(1)] <<= entry & 63;
          op[(1)][((3))] = (BYTE)(entry >> 8);
        } while (0);
        do {
          const U64 index = bits[(2)] >> 53;
          const U16 entry = dtable[index];
          bits[(2)] <<= entry & 63;
          op[(2)][((3))] = (BYTE)(entry >> 8);
        } while (0);
        do {
          const U64 index = bits[(3)] >> 53;
          const U16 entry = dtable[index];
          bits[(3)] <<= entry & 63;
          op[(3)][((3))] = (BYTE)(entry >> 8);
        } while (0);
      } while (0);
      do {
        do {
          const U64 index = bits[(0)] >> 53;
          const U16 entry = dtable[index];
          bits[(0)] <<= entry & 63;
          op[(0)][((4))] = (BYTE)(entry >> 8);
        } while (0);
        do {
          const U64 index = bits[(1)] >> 53;
          const U16 entry = dtable[index];
          bits[(1)] <<= entry & 63;
          op[(1)][((4))] = (BYTE)(entry >> 8);
        } while (0);
        do {
          const U64 index = bits[(2)] >> 53;
          const U16 entry = dtable[index];
          bits[(2)] <<= entry & 63;
          op[(2)][((4))] = (BYTE)(entry >> 8);
        } while (0);
        do {
          const U64 index = bits[(3)] >> 53;
          const U16 entry = dtable[index];
          bits[(3)] <<= entry & 63;
          op[(3)][((4))] = (BYTE)(entry >> 8);
        } while (0);
      } while (0);
      do {
        do {
          const U64 ctz = ZSTD_countTrailingZeros64(bits[(0)]);
          const U64 nbBits = ctz & 7;
          const U64 nbBytes = ctz >> 3;
          op[(0)] += 5;
          ip[(0)] -= nbBytes;
          bits[(0)] = MEM_read64(ip[(0)]) | 1;
          bits[(0)] <<= nbBits;
        } while (0);
        do {
          const U64 ctz = ZSTD_countTrailingZeros64(bits[(1)]);
          const U64 nbBits = ctz & 7;
          const U64 nbBytes = ctz >> 3;
          op[(1)] += 5;
          ip[(1)] -= nbBytes;
          bits[(1)] = MEM_read64(ip[(1)]) | 1;
          bits[(1)] <<= nbBits;
        } while (0);
        do {
          const U64 ctz = ZSTD_countTrailingZeros64(bits[(2)]);
          const U64 nbBits = ctz & 7;
          const U64 nbBytes = ctz >> 3;
          op[(2)] += 5;
          ip[(2)] -= nbBytes;
          bits[(2)] = MEM_read64(ip[(2)]) | 1;
          bits[(2)] <<= nbBits;
        } while (0);
        do {
          const U64 ctz = ZSTD_countTrailingZeros64(bits[(3)]);
          const U64 nbBits = ctz & 7;
          const U64 nbBytes = ctz >> 3;
          op[(3)] += 5;
          ip[(3)] -= nbBytes;
          bits[(3)] = MEM_read64(ip[(3)]) | 1;
          bits[(3)] <<= nbBits;
        } while (0);
      } while (0);
    } while (op[3] < olimit);
  }
  _out:
  __builtin_memcpy((&args->bits), (&bits), ((sizeof((bits)))));
  __builtin_memcpy(((void *)(&args->ip)), (&ip), ((sizeof((ip)))));
  __builtin_memcpy((&args->op), (&op), ((sizeof((op)))));
}

c_pp "static size_t HUF_decompress4X1_usingDTable_internal_fast(void *, size_t, const void *, size_t, const HUF_DTable *, HUF_DecompressFastLoopFn) __attribute__((target(\"lzcnt,bmi,bmi2\")));"
c_fn static size_t HUF_decompress4X1_usingDTable_internal_fast(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable, HUF_DecompressFastLoopFn loopFn) {
  const void * dt = DTable + 1;
  const BYTE *const ilowest = (const BYTE *)cSrc;
  BYTE *const oend = (BYTE *)ZSTD_maybeNullPtrAdd(dst, (ptrdiff_t)dstSize);
  HUF_DecompressFastArgs args;
  {
    const size_t ret = HUF_DecompressFastArgs_init(&args, dst, dstSize, cSrc, cSrcSize, DTable);
    do {
      const size_t err_code = (ret);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Failed to init fast loop args");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    if (ret == 0)
      return 0;
  }
  ((void)0);
  loopFn(&args);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  (void)ilowest;
  {
    const size_t segmentSize = (dstSize + 3) / 4;
    BYTE * segmentEnd = (BYTE *)dst;
    int i;
    for (i = 0; i < 4; ++i) {
      BIT_DStream_t bit;
      if (segmentSize <= (size_t)(oend - segmentEnd))
        segmentEnd += segmentSize;
      else
        segmentEnd = oend;
      do {
        const size_t err_code = (HUF_initRemainingDStream(&bit, &args, i, segmentEnd));
        if (ERR_isError(err_code)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("corruption");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return err_code;
        }
      } while (0);
      args.op[i] += HUF_decodeStreamX1(args.op[i], &bit, segmentEnd, (const HUF_DEltX1 *)dt, 11);
      if (args.op[i] != segmentEnd)
        return ((size_t)-ZSTD_error_corruption_detected);
    }
  }
  ((void)0);
  return dstSize;
}

c_fn static size_t HUF_decompress1X1_usingDTable_internal_default(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable) {
  return HUF_decompress1X1_usingDTable_internal_body(dst, dstSize, cSrc, cSrcSize, DTable);
}

c_pp "static size_t HUF_decompress1X1_usingDTable_internal_bmi2(void *, size_t, const void *, size_t, const HUF_DTable *) __attribute__((target(\"lzcnt,bmi,bmi2\")));"
c_fn static size_t HUF_decompress1X1_usingDTable_internal_bmi2(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable) {
  return HUF_decompress1X1_usingDTable_internal_body(dst, dstSize, cSrc, cSrcSize, DTable);
}

c_fn static size_t HUF_decompress1X1_usingDTable_internal(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable, int flags) {
  if ((flags & HUF_flags_bmi2)) {
    return HUF_decompress1X1_usingDTable_internal_bmi2(dst, dstSize, cSrc, cSrcSize, DTable);
  }
  (void)flags;
  return HUF_decompress1X1_usingDTable_internal_default(dst, dstSize, cSrc, cSrcSize, DTable);
}

c_fn static size_t HUF_decompress4X1_usingDTable_internal(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable, int flags) {
  HUF_DecompressUsingDTableFn fallbackFn = HUF_decompress4X1_usingDTable_internal_default;
  HUF_DecompressFastLoopFn loopFn = HUF_decompress4X1_usingDTable_internal_fast_c_loop;
  if ((flags & HUF_flags_bmi2)) {
    fallbackFn = HUF_decompress4X1_usingDTable_internal_bmi2;
    if (!(flags & HUF_flags_disableAsm)) {
      loopFn = HUF_decompress4X1_usingDTable_internal_fast_asm_loop;
    }
  } else
    if (1) {
      return fallbackFn(dst, dstSize, cSrc, cSrcSize, DTable);
    }
  if (1 && !(flags & HUF_flags_disableFast)) {
    const size_t ret = HUF_decompress4X1_usingDTable_internal_fast(dst, dstSize, cSrc, cSrcSize, DTable, loopFn);
    if (ret != 0)
      return ret;
  }
  return fallbackFn(dst, dstSize, cSrc, cSrcSize, DTable);
}

c_fn static size_t HUF_decompress4X1_DCtx_wksp(HUF_DTable * dctx, void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, void * workSpace, size_t wkspSize, int flags) {
  const BYTE * ip = (const BYTE *)cSrc;
  const size_t hSize = HUF_readDTableX1_wksp(dctx, cSrc, cSrcSize, workSpace, wkspSize, flags);
  if (ERR_isError(hSize))
    return hSize;
  if (hSize >= cSrcSize)
    return ((size_t)-ZSTD_error_srcSize_wrong);
  ip += hSize;
  cSrcSize -= hSize;
  return HUF_decompress4X1_usingDTable_internal(dst, dstSize, ip, cSrcSize, dctx, flags);
}

c_typedef struct {
  U16 sequence;
  BYTE nbBits;
  BYTE length;
} HUF_DEltX2;

c_typedef struct {
  BYTE symbol;
} sortedSymbol_t;

c_typedef U32 rankValCol_t[13];

c_typedef rankValCol_t rankVal_t[12];

c_fn static U32 HUF_buildDEltX2U32(U32 symbol, U32 nbBits, U32 baseSeq, int level) {
  U32 seq;
  (void)(sizeof(char [1]));
  (void)(sizeof(char [1]));
  (void)(sizeof(char [1]));
  (void)(sizeof(char [1]));
  if (MEM_isLittleEndian()) {
    seq = level == 1 ? symbol : (baseSeq + (symbol << 8));
    return seq + (nbBits << 16) + ((U32)level << 24);
  } else {
    seq = level == 1 ? (symbol << 8) : ((baseSeq << 8) + symbol);
    return (seq << 16) + (nbBits << 8) + (U32)level;
  }
}

c_fn static HUF_DEltX2 HUF_buildDEltX2(U32 symbol, U32 nbBits, U32 baseSeq, int level) {
  HUF_DEltX2 DElt;
  const U32 val = HUF_buildDEltX2U32(symbol, nbBits, baseSeq, level);
  (void)(sizeof(char [1]));
  __builtin_memcpy((&DElt), (&val), ((sizeof((val)))));
  return DElt;
}

c_fn static U64 HUF_buildDEltX2U64(U32 symbol, U32 nbBits, U16 baseSeq, int level) {
  U32 DElt = HUF_buildDEltX2U32(symbol, nbBits, baseSeq, level);
  return (U64)DElt + ((U64)DElt << 32);
}

c_fn static void HUF_fillDTableX2ForWeight(HUF_DEltX2 * DTableRank, const sortedSymbol_t * begin, const sortedSymbol_t * end, U32 nbBits, U32 tableLog, U16 baseSeq, const int level) {
  const U32 length = 1U << ((tableLog - nbBits) & 31);
  const sortedSymbol_t * ptr;
  ((void)0);
  switch (length) {
  case 1:
    for (ptr = begin; ptr != end; ++ptr) {
      const HUF_DEltX2 DElt = HUF_buildDEltX2(ptr->symbol, nbBits, baseSeq, level);
      *DTableRank++ = DElt;
    }
  break;
  case 2:
    for (ptr = begin; ptr != end; ++ptr) {
      const HUF_DEltX2 DElt = HUF_buildDEltX2(ptr->symbol, nbBits, baseSeq, level);
      DTableRank[0] = DElt;
      DTableRank[1] = DElt;
      DTableRank += 2;
    }
  break;
  case 4:
    for (ptr = begin; ptr != end; ++ptr) {
      const U64 DEltX2 = HUF_buildDEltX2U64(ptr->symbol, nbBits, baseSeq, level);
      __builtin_memcpy((DTableRank + 0), (&DEltX2), ((sizeof((DEltX2)))));
      __builtin_memcpy((DTableRank + 2), (&DEltX2), ((sizeof((DEltX2)))));
      DTableRank += 4;
    }
  break;
  case 8:
    for (ptr = begin; ptr != end; ++ptr) {
      const U64 DEltX2 = HUF_buildDEltX2U64(ptr->symbol, nbBits, baseSeq, level);
      __builtin_memcpy((DTableRank + 0), (&DEltX2), ((sizeof((DEltX2)))));
      __builtin_memcpy((DTableRank + 2), (&DEltX2), ((sizeof((DEltX2)))));
      __builtin_memcpy((DTableRank + 4), (&DEltX2), ((sizeof((DEltX2)))));
      __builtin_memcpy((DTableRank + 6), (&DEltX2), ((sizeof((DEltX2)))));
      DTableRank += 8;
    }
  break;
  default:
    for (ptr = begin; ptr != end; ++ptr) {
      const U64 DEltX2 = HUF_buildDEltX2U64(ptr->symbol, nbBits, baseSeq, level);
      HUF_DEltX2 *const DTableRankEnd = DTableRank + length;
      for (; DTableRank != DTableRankEnd; DTableRank += 8) {
        __builtin_memcpy((DTableRank + 0), (&DEltX2), ((sizeof((DEltX2)))));
        __builtin_memcpy((DTableRank + 2), (&DEltX2), ((sizeof((DEltX2)))));
        __builtin_memcpy((DTableRank + 4), (&DEltX2), ((sizeof((DEltX2)))));
        __builtin_memcpy((DTableRank + 6), (&DEltX2), ((sizeof((DEltX2)))));
      }
    }
  break;
  }
}

c_fn static void HUF_fillDTableX2Level2(HUF_DEltX2 * DTable, U32 targetLog, const U32 consumedBits, const U32 * rankVal, const int minWeight, const int maxWeight1, const sortedSymbol_t * sortedSymbols, const U32 * rankStart, U32 nbBitsBaseline, U16 baseSeq) {
  if (minWeight > 1) {
    const U32 length = 1U << ((targetLog - consumedBits) & 31);
    const U64 DEltX2 = HUF_buildDEltX2U64(baseSeq, consumedBits, 0, 1);
    const int skipSize = rankVal[minWeight];
    ((void)0);
    ((void)0);
    switch (length) {
    case 2:
      ((void)0);
    __builtin_memcpy((DTable), (&DEltX2), ((sizeof((DEltX2)))));
    break;
    case 4:
      ((void)0);
    __builtin_memcpy((DTable + 0), (&DEltX2), ((sizeof((DEltX2)))));
    __builtin_memcpy((DTable + 2), (&DEltX2), ((sizeof((DEltX2)))));
    break;
    default:
      {
        int i;
        for (i = 0; i < skipSize; i += 8) {
          __builtin_memcpy((DTable + i + 0), (&DEltX2), ((sizeof((DEltX2)))));
          __builtin_memcpy((DTable + i + 2), (&DEltX2), ((sizeof((DEltX2)))));
          __builtin_memcpy((DTable + i + 4), (&DEltX2), ((sizeof((DEltX2)))));
          __builtin_memcpy((DTable + i + 6), (&DEltX2), ((sizeof((DEltX2)))));
        }
      }
    }
  }
  {
    int w;
    for (w = minWeight; w < maxWeight1; ++w) {
      const int begin = rankStart[w];
      const int end = rankStart[w + 1];
      const U32 nbBits = nbBitsBaseline - w;
      const U32 totalBits = nbBits + consumedBits;
      HUF_fillDTableX2ForWeight(DTable + rankVal[w], sortedSymbols + begin, sortedSymbols + end, totalBits, targetLog, baseSeq, 2);
    }
  }
}

c_fn static void HUF_fillDTableX2(HUF_DEltX2 * DTable, const U32 targetLog, const sortedSymbol_t * sortedList, const U32 * rankStart, rankValCol_t * rankValOrigin, const U32 maxWeight, const U32 nbBitsBaseline) {
  U32 *const rankVal = rankValOrigin[0];
  const int scaleLog = nbBitsBaseline - targetLog;
  const U32 minBits = nbBitsBaseline - maxWeight;
  int w;
  const int wEnd = (int)maxWeight + 1;
  for (w = 1; w < wEnd; ++w) {
    const int begin = (int)rankStart[w];
    const int end = (int)rankStart[w + 1];
    const U32 nbBits = nbBitsBaseline - w;
    if (targetLog - nbBits >= minBits) {
      int start = rankVal[w];
      const U32 length = 1U << ((targetLog - nbBits) & 31);
      int minWeight = nbBits + scaleLog;
      int s;
      if (minWeight < 1)
        minWeight = 1;
      for (s = begin; s != end; ++s) {
        HUF_fillDTableX2Level2(DTable + start, targetLog, nbBits, rankValOrigin[nbBits], minWeight, wEnd, sortedList, rankStart, nbBitsBaseline, sortedList[s].symbol);
        start += length;
      }
    } else {
      HUF_fillDTableX2ForWeight(DTable + rankVal[w], sortedList + begin, sortedList + end, nbBits, targetLog, 0, 1);
    }
  }
}

c_typedef struct {
  rankValCol_t rankVal[12];
  U32 rankStats[13];
  U32 rankStart0[15];
  sortedSymbol_t sortedSymbol[256];
  BYTE weightList[256];
  U32 calleeWksp[219];
} HUF_ReadDTableX2_Workspace;

c_fn size_t HUF_readDTableX2_wksp(HUF_DTable * DTable, const void * src, size_t srcSize, void * workSpace, size_t wkspSize, int flags) {
  U32 tableLog;
  U32 maxW;
  U32 nbSymbols;
  DTableDesc dtd = HUF_getDTableDesc(DTable);
  U32 maxTableLog = dtd.maxTableLog;
  size_t iSize;
  void * dtPtr = DTable + 1;
  HUF_DEltX2 *const dt = (HUF_DEltX2 *)dtPtr;
  U32 * rankStart;
  HUF_ReadDTableX2_Workspace *const wksp = (HUF_ReadDTableX2_Workspace *)workSpace;
  if ((sizeof((*wksp))) > wkspSize)
    return ((size_t)-ZSTD_error_GENERIC);
  rankStart = wksp->rankStart0 + 1;
  __builtin_memset((wksp->rankStats), (0), ((sizeof((wksp->rankStats)))));
  __builtin_memset((wksp->rankStart0), (0), ((sizeof((wksp->rankStart0)))));
  (void)(sizeof(char [1]));
  if (maxTableLog > 12)
    return ((size_t)-ZSTD_error_tableLog_tooLarge);
  iSize = HUF_readStats_wksp(wksp->weightList, 255 + 1, wksp->rankStats, &nbSymbols, &tableLog, src, srcSize, wksp->calleeWksp, (sizeof((wksp->calleeWksp))), flags);
  if (ERR_isError(iSize))
    return iSize;
  if (tableLog > maxTableLog)
    return ((size_t)-ZSTD_error_tableLog_tooLarge);
  if (tableLog <= 11 && maxTableLog > 11)
    maxTableLog = 11;
  for (maxW = tableLog; wksp->rankStats[maxW] == 0; maxW.-) {
  }
  {
    U32 w;
    U32 nextRankStart = 0;
    for (w = 1; w < maxW + 1; w++) {
      U32 curr = nextRankStart;
      nextRankStart += wksp->rankStats[w];
      rankStart[w] = curr;
    }
    rankStart[0] = nextRankStart;
    rankStart[maxW + 1] = nextRankStart;
  }
  {
    U32 s;
    for (s = 0; s < nbSymbols; s++) {
      const U32 w = wksp->weightList[s];
      const U32 r = rankStart[w]++;
      wksp->sortedSymbol[r].symbol = (BYTE)s;
    }
    rankStart[0] = 0;
  }
  {
    U32 *const rankVal0 = wksp->rankVal[0];
    {
      const int rescale = (maxTableLog - tableLog) - 1;
      U32 nextRankVal = 0;
      U32 w;
      for (w = 1; w < maxW + 1; w++) {
        U32 curr = nextRankVal;
        nextRankVal += wksp->rankStats[w] << (w + rescale);
        rankVal0[w] = curr;
      }
    }
    {
      const U32 minBits = tableLog + 1 - maxW;
      U32 consumed;
      for (consumed = minBits; consumed < maxTableLog - minBits + 1; consumed++) {
        U32 *const rankValPtr = wksp->rankVal[consumed];
        U32 w;
        for (w = 1; w < maxW + 1; w++) {
          rankValPtr[w] = rankVal0[w] >> consumed;
        }
      }
    }
  }
  HUF_fillDTableX2(dt, maxTableLog, wksp->sortedSymbol, wksp->rankStart0, wksp->rankVal, maxW, tableLog + 1);
  dtd.tableLog = (BYTE)maxTableLog;
  dtd.tableType = 1;
  __builtin_memcpy((DTable), (&dtd), ((sizeof((dtd)))));
  return iSize;
}

c_pp "static inline U32 HUF_decodeSymbolX2(void *, BIT_DStream_t *, const HUF_DEltX2 *, const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline U32 HUF_decodeSymbolX2(void * op, BIT_DStream_t * DStream, const HUF_DEltX2 * dt, const U32 dtLog) {
  const size_t val = BIT_lookBitsFast(DStream, dtLog);
  __builtin_memcpy((op), (&dt[val].sequence), (2));
  BIT_skipBits(DStream, dt[val].nbBits);
  return dt[val].length;
}

c_pp "static inline U32 HUF_decodeLastSymbolX2(void *, BIT_DStream_t *, const HUF_DEltX2 *, const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline U32 HUF_decodeLastSymbolX2(void * op, BIT_DStream_t * DStream, const HUF_DEltX2 * dt, const U32 dtLog) {
  const size_t val = BIT_lookBitsFast(DStream, dtLog);
  __builtin_memcpy((op), (&dt[val].sequence), (1));
  if (dt[val].length == 1) {
    BIT_skipBits(DStream, dt[val].nbBits);
  } else {
    if (DStream->bitsConsumed < ((sizeof((DStream->bitContainer))) * 8)) {
      BIT_skipBits(DStream, dt[val].nbBits);
      if (DStream->bitsConsumed > ((sizeof((DStream->bitContainer))) * 8))
        DStream->bitsConsumed = ((sizeof((DStream->bitContainer))) * 8);
    }
  }
  return 1;
}

c_pp "static inline size_t HUF_decodeStreamX2(BYTE *, BIT_DStream_t *, BYTE *const, const HUF_DEltX2 *const, const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t HUF_decodeStreamX2(BYTE * p, BIT_DStream_t * bitDPtr, BYTE *const pEnd, const HUF_DEltX2 *const dt, const U32 dtLog) {
  BYTE *const pStart = p;
  if ((size_t)(pEnd - p) >= (sizeof((bitDPtr->bitContainer)))) {
    if (dtLog <= 11 && MEM_64bits()) {
      BYTE *const pLimit = (size_t)(pEnd - p) >= 10 ? pEnd - 9 : p;
      while ((BIT_reloadDStream(bitDPtr) == BIT_DStream_unfinished) & (p < pLimit)) {
        do {
          p += HUF_decodeSymbolX2(p, bitDPtr, dt, dtLog);
        } while (0);
        do {
          p += HUF_decodeSymbolX2(p, bitDPtr, dt, dtLog);
        } while (0);
        do {
          p += HUF_decodeSymbolX2(p, bitDPtr, dt, dtLog);
        } while (0);
        do {
          p += HUF_decodeSymbolX2(p, bitDPtr, dt, dtLog);
        } while (0);
        do {
          p += HUF_decodeSymbolX2(p, bitDPtr, dt, dtLog);
        } while (0);
      }
    } else {
      while ((BIT_reloadDStream(bitDPtr) == BIT_DStream_unfinished) & (p < pEnd - ((sizeof((bitDPtr->bitContainer))) - 1))) {
        do {
          if (MEM_64bits())
            p += HUF_decodeSymbolX2(p, bitDPtr, dt, dtLog);
        } while (0);
        do {
          if (MEM_64bits() || (12 <= 12))
            p += HUF_decodeSymbolX2(p, bitDPtr, dt, dtLog);
        } while (0);
        do {
          if (MEM_64bits())
            p += HUF_decodeSymbolX2(p, bitDPtr, dt, dtLog);
        } while (0);
        do {
          p += HUF_decodeSymbolX2(p, bitDPtr, dt, dtLog);
        } while (0);
      }
    }
  } else {
    BIT_reloadDStream(bitDPtr);
  }
  if ((size_t)(pEnd - p) >= 2) {
    while ((BIT_reloadDStream(bitDPtr) == BIT_DStream_unfinished) & (p <= pEnd - 2))
      do {
        p += HUF_decodeSymbolX2(p, bitDPtr, dt, dtLog);
      } while (0);
    while (p <= pEnd - 2)
      do {
        p += HUF_decodeSymbolX2(p, bitDPtr, dt, dtLog);
      } while (0);
  }
  if (p < pEnd)
    p += HUF_decodeLastSymbolX2(p, bitDPtr, dt, dtLog);
  return p - pStart;
}

c_pp "static inline size_t HUF_decompress1X2_usingDTable_internal_body(void *, size_t, const void *, size_t, const HUF_DTable *) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t HUF_decompress1X2_usingDTable_internal_body(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable) {
  BIT_DStream_t bitD;
  do {
    const size_t _var_err__ = BIT_initDStream(&bitD, cSrc, cSrcSize);
    do {
      if (ERR_isError(_var_err__))
        return _var_err__;
    } while (0);
  } while (0);
  {
    BYTE *const ostart = (BYTE *)dst;
    BYTE *const oend = (BYTE *)ZSTD_maybeNullPtrAdd(ostart, (ptrdiff_t)dstSize);
    const void *const dtPtr = DTable + 1;
    const HUF_DEltX2 *const dt = (const HUF_DEltX2 *)dtPtr;
    const DTableDesc dtd = HUF_getDTableDesc(DTable);
    HUF_decodeStreamX2(ostart, &bitD, oend, dt, dtd.tableLog);
  }
  if (!BIT_endOfDStream(&bitD))
    return ((size_t)-ZSTD_error_corruption_detected);
  return dstSize;
}

c_pp "static inline size_t HUF_decompress4X2_usingDTable_internal_body(void *, size_t, const void *, size_t, const HUF_DTable *) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t HUF_decompress4X2_usingDTable_internal_body(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable) {
  if (cSrcSize < 10)
    return ((size_t)-ZSTD_error_corruption_detected);
  if (dstSize < 6)
    return ((size_t)-ZSTD_error_corruption_detected);
  {
    const BYTE *const istart = (const BYTE *)cSrc;
    BYTE *const ostart = (BYTE *)dst;
    BYTE *const oend = ostart + dstSize;
    BYTE *const olimit = oend - ((sizeof(size_t)) - 1);
    const void *const dtPtr = DTable + 1;
    const HUF_DEltX2 *const dt = (const HUF_DEltX2 *)dtPtr;
    BIT_DStream_t bitD1;
    BIT_DStream_t bitD2;
    BIT_DStream_t bitD3;
    BIT_DStream_t bitD4;
    const size_t length1 = MEM_readLE16(istart);
    const size_t length2 = MEM_readLE16(istart + 2);
    const size_t length3 = MEM_readLE16(istart + 4);
    const size_t length4 = cSrcSize - (length1 + length2 + length3 + 6);
    const BYTE *const istart1 = istart + 6;
    const BYTE *const istart2 = istart1 + length1;
    const BYTE *const istart3 = istart2 + length2;
    const BYTE *const istart4 = istart3 + length3;
    const size_t segmentSize = (dstSize + 3) / 4;
    BYTE *const opStart2 = ostart + segmentSize;
    BYTE *const opStart3 = opStart2 + segmentSize;
    BYTE *const opStart4 = opStart3 + segmentSize;
    BYTE * op1 = ostart;
    BYTE * op2 = opStart2;
    BYTE * op3 = opStart3;
    BYTE * op4 = opStart4;
    U32 endSignal = 1;
    const DTableDesc dtd = HUF_getDTableDesc(DTable);
    const U32 dtLog = dtd.tableLog;
    if (length4 > cSrcSize)
      return ((size_t)-ZSTD_error_corruption_detected);
    if (opStart4 > oend)
      return ((size_t)-ZSTD_error_corruption_detected);
    ((void)0);
    do {
      const size_t _var_err__ = BIT_initDStream(&bitD1, istart1, length1);
      do {
        if (ERR_isError(_var_err__))
          return _var_err__;
      } while (0);
    } while (0);
    do {
      const size_t _var_err__ = BIT_initDStream(&bitD2, istart2, length2);
      do {
        if (ERR_isError(_var_err__))
          return _var_err__;
      } while (0);
    } while (0);
    do {
      const size_t _var_err__ = BIT_initDStream(&bitD3, istart3, length3);
      do {
        if (ERR_isError(_var_err__))
          return _var_err__;
      } while (0);
    } while (0);
    do {
      const size_t _var_err__ = BIT_initDStream(&bitD4, istart4, length4);
      do {
        if (ERR_isError(_var_err__))
          return _var_err__;
      } while (0);
    } while (0);
    if ((size_t)(oend - op4) >= (sizeof(size_t))) {
      for (; (endSignal) & (op4 < olimit); ) {
        do {
          if (MEM_64bits())
            op1 += HUF_decodeSymbolX2(op1, &bitD1, dt, dtLog);
        } while (0);
        do {
          if (MEM_64bits() || (12 <= 12))
            op1 += HUF_decodeSymbolX2(op1, &bitD1, dt, dtLog);
        } while (0);
        do {
          if (MEM_64bits())
            op1 += HUF_decodeSymbolX2(op1, &bitD1, dt, dtLog);
        } while (0);
        do {
          op1 += HUF_decodeSymbolX2(op1, &bitD1, dt, dtLog);
        } while (0);
        do {
          if (MEM_64bits())
            op2 += HUF_decodeSymbolX2(op2, &bitD2, dt, dtLog);
        } while (0);
        do {
          if (MEM_64bits() || (12 <= 12))
            op2 += HUF_decodeSymbolX2(op2, &bitD2, dt, dtLog);
        } while (0);
        do {
          if (MEM_64bits())
            op2 += HUF_decodeSymbolX2(op2, &bitD2, dt, dtLog);
        } while (0);
        do {
          op2 += HUF_decodeSymbolX2(op2, &bitD2, dt, dtLog);
        } while (0);
        endSignal &= BIT_reloadDStreamFast(&bitD1) == BIT_DStream_unfinished;
        endSignal &= BIT_reloadDStreamFast(&bitD2) == BIT_DStream_unfinished;
        do {
          if (MEM_64bits())
            op3 += HUF_decodeSymbolX2(op3, &bitD3, dt, dtLog);
        } while (0);
        do {
          if (MEM_64bits() || (12 <= 12))
            op3 += HUF_decodeSymbolX2(op3, &bitD3, dt, dtLog);
        } while (0);
        do {
          if (MEM_64bits())
            op3 += HUF_decodeSymbolX2(op3, &bitD3, dt, dtLog);
        } while (0);
        do {
          op3 += HUF_decodeSymbolX2(op3, &bitD3, dt, dtLog);
        } while (0);
        do {
          if (MEM_64bits())
            op4 += HUF_decodeSymbolX2(op4, &bitD4, dt, dtLog);
        } while (0);
        do {
          if (MEM_64bits() || (12 <= 12))
            op4 += HUF_decodeSymbolX2(op4, &bitD4, dt, dtLog);
        } while (0);
        do {
          if (MEM_64bits())
            op4 += HUF_decodeSymbolX2(op4, &bitD4, dt, dtLog);
        } while (0);
        do {
          op4 += HUF_decodeSymbolX2(op4, &bitD4, dt, dtLog);
        } while (0);
        endSignal &= BIT_reloadDStreamFast(&bitD3) == BIT_DStream_unfinished;
        endSignal &= BIT_reloadDStreamFast(&bitD4) == BIT_DStream_unfinished;
      }
    }
    if (op1 > opStart2)
      return ((size_t)-ZSTD_error_corruption_detected);
    if (op2 > opStart3)
      return ((size_t)-ZSTD_error_corruption_detected);
    if (op3 > opStart4)
      return ((size_t)-ZSTD_error_corruption_detected);
    HUF_decodeStreamX2(op1, &bitD1, opStart2, dt, dtLog);
    HUF_decodeStreamX2(op2, &bitD2, opStart3, dt, dtLog);
    HUF_decodeStreamX2(op3, &bitD3, opStart4, dt, dtLog);
    HUF_decodeStreamX2(op4, &bitD4, oend, dt, dtLog);
    {
      const U32 endCheck = BIT_endOfDStream(&bitD1) & BIT_endOfDStream(&bitD2) & BIT_endOfDStream(&bitD3) & BIT_endOfDStream(&bitD4);
      if (!endCheck)
        return ((size_t)-ZSTD_error_corruption_detected);
    }
    return dstSize;
  }
}

c_pp "static size_t HUF_decompress4X2_usingDTable_internal_bmi2(void *, size_t, const void *, size_t, const HUF_DTable *) __attribute__((target(\"lzcnt,bmi,bmi2\")));"
c_fn static size_t HUF_decompress4X2_usingDTable_internal_bmi2(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable) {
  return HUF_decompress4X2_usingDTable_internal_body(dst, dstSize, cSrc, cSrcSize, DTable);
}

c_fn static size_t HUF_decompress4X2_usingDTable_internal_default(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable) {
  return HUF_decompress4X2_usingDTable_internal_body(dst, dstSize, cSrc, cSrcSize, DTable);
}

c_proto void C2L_HIDDEN HUF_decompress4X2_usingDTable_internal_fast_asm_loop(HUF_DecompressFastArgs * args);

c_pp "static void HUF_decompress4X2_usingDTable_internal_fast_c_loop(HUF_DecompressFastArgs *) __attribute__((target(\"lzcnt,bmi,bmi2\")));"
c_fn static void HUF_decompress4X2_usingDTable_internal_fast_c_loop(HUF_DecompressFastArgs * args) {
  U64 bits[4];
  const BYTE * ip[4];
  BYTE * op[4];
  BYTE * oend[4];
  const HUF_DEltX2 *const dtable = (const HUF_DEltX2 *)args->dt;
  const BYTE *const ilowest = args->ilowest;
  __builtin_memcpy((&bits), (&args->bits), ((sizeof((bits)))));
  __builtin_memcpy(((void *)(&ip)), (&args->ip), ((sizeof((ip)))));
  __builtin_memcpy((&op), (&args->op), ((sizeof((op)))));
  oend[0] = op[1];
  oend[1] = op[2];
  oend[2] = op[3];
  oend[3] = args->oend;
  ((void)0);
  ((void)0);
  for (; ; ) {
    BYTE * olimit;
    int stream;
    {
      size_t iters = (size_t)(ip[0] - ilowest) / 7;
      for (stream = 0; stream < 4; ++stream) {
        const size_t oiters = (size_t)(oend[stream] - op[stream]) / 10;
        iters = ((iters) < (oiters) ? (iters) : (oiters));
      }
      olimit = op[3] + (iters * 5);
      if (op[3] == olimit)
        break;
      for (stream = 1; stream < 4; ++stream) {
        if (ip[stream] < ip[stream - 1])
          goto _out;
      }
    }
    do {
      do {
        do {
          if (((0)) || (0) != 3) {
            const U64 index = bits[(0)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(0)], (U16)entry);
            bits[(0)] <<= (entry >> 16) & 63;
            op[(0)] += entry >> 24;
          }
        } while (0);
        do {
          if (((0)) || (1) != 3) {
            const U64 index = bits[(1)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(1)], (U16)entry);
            bits[(1)] <<= (entry >> 16) & 63;
            op[(1)] += entry >> 24;
          }
        } while (0);
        do {
          if (((0)) || (2) != 3) {
            const U64 index = bits[(2)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(2)], (U16)entry);
            bits[(2)] <<= (entry >> 16) & 63;
            op[(2)] += entry >> 24;
          }
        } while (0);
        do {
          if (((0)) || (3) != 3) {
            const U64 index = bits[(3)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(3)], (U16)entry);
            bits[(3)] <<= (entry >> 16) & 63;
            op[(3)] += entry >> 24;
          }
        } while (0);
      } while (0);
      do {
        do {
          if (((0)) || (0) != 3) {
            const U64 index = bits[(0)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(0)], (U16)entry);
            bits[(0)] <<= (entry >> 16) & 63;
            op[(0)] += entry >> 24;
          }
        } while (0);
        do {
          if (((0)) || (1) != 3) {
            const U64 index = bits[(1)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(1)], (U16)entry);
            bits[(1)] <<= (entry >> 16) & 63;
            op[(1)] += entry >> 24;
          }
        } while (0);
        do {
          if (((0)) || (2) != 3) {
            const U64 index = bits[(2)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(2)], (U16)entry);
            bits[(2)] <<= (entry >> 16) & 63;
            op[(2)] += entry >> 24;
          }
        } while (0);
        do {
          if (((0)) || (3) != 3) {
            const U64 index = bits[(3)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(3)], (U16)entry);
            bits[(3)] <<= (entry >> 16) & 63;
            op[(3)] += entry >> 24;
          }
        } while (0);
      } while (0);
      do {
        do {
          if (((0)) || (0) != 3) {
            const U64 index = bits[(0)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(0)], (U16)entry);
            bits[(0)] <<= (entry >> 16) & 63;
            op[(0)] += entry >> 24;
          }
        } while (0);
        do {
          if (((0)) || (1) != 3) {
            const U64 index = bits[(1)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(1)], (U16)entry);
            bits[(1)] <<= (entry >> 16) & 63;
            op[(1)] += entry >> 24;
          }
        } while (0);
        do {
          if (((0)) || (2) != 3) {
            const U64 index = bits[(2)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(2)], (U16)entry);
            bits[(2)] <<= (entry >> 16) & 63;
            op[(2)] += entry >> 24;
          }
        } while (0);
        do {
          if (((0)) || (3) != 3) {
            const U64 index = bits[(3)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(3)], (U16)entry);
            bits[(3)] <<= (entry >> 16) & 63;
            op[(3)] += entry >> 24;
          }
        } while (0);
      } while (0);
      do {
        do {
          if (((0)) || (0) != 3) {
            const U64 index = bits[(0)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(0)], (U16)entry);
            bits[(0)] <<= (entry >> 16) & 63;
            op[(0)] += entry >> 24;
          }
        } while (0);
        do {
          if (((0)) || (1) != 3) {
            const U64 index = bits[(1)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(1)], (U16)entry);
            bits[(1)] <<= (entry >> 16) & 63;
            op[(1)] += entry >> 24;
          }
        } while (0);
        do {
          if (((0)) || (2) != 3) {
            const U64 index = bits[(2)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(2)], (U16)entry);
            bits[(2)] <<= (entry >> 16) & 63;
            op[(2)] += entry >> 24;
          }
        } while (0);
        do {
          if (((0)) || (3) != 3) {
            const U64 index = bits[(3)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(3)], (U16)entry);
            bits[(3)] <<= (entry >> 16) & 63;
            op[(3)] += entry >> 24;
          }
        } while (0);
      } while (0);
      do {
        do {
          if (((0)) || (0) != 3) {
            const U64 index = bits[(0)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(0)], (U16)entry);
            bits[(0)] <<= (entry >> 16) & 63;
            op[(0)] += entry >> 24;
          }
        } while (0);
        do {
          if (((0)) || (1) != 3) {
            const U64 index = bits[(1)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(1)], (U16)entry);
            bits[(1)] <<= (entry >> 16) & 63;
            op[(1)] += entry >> 24;
          }
        } while (0);
        do {
          if (((0)) || (2) != 3) {
            const U64 index = bits[(2)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(2)], (U16)entry);
            bits[(2)] <<= (entry >> 16) & 63;
            op[(2)] += entry >> 24;
          }
        } while (0);
        do {
          if (((0)) || (3) != 3) {
            const U64 index = bits[(3)] >> 53;
            const size_t entry = MEM_readLE32(&dtable[index]);
            MEM_write16(op[(3)], (U16)entry);
            bits[(3)] <<= (entry >> 16) & 63;
            op[(3)] += entry >> 24;
          }
        } while (0);
      } while (0);
      do {
        if ((!0) || (3) != 3) {
          const U64 index = bits[(3)] >> 53;
          const size_t entry = MEM_readLE32(&dtable[index]);
          MEM_write16(op[(3)], (U16)entry);
          bits[(3)] <<= (entry >> 16) & 63;
          op[(3)] += entry >> 24;
        }
      } while (0);
      do {
        do {
          if ((!0))
            do {
              if ((1) || (3) != 3) {
                const U64 index = bits[(3)] >> 53;
                const size_t entry = MEM_readLE32(&dtable[index]);
                MEM_write16(op[(3)], (U16)entry);
                bits[(3)] <<= (entry >> 16) & 63;
                op[(3)] += entry >> 24;
              }
            } while (0);
          {
            const U64 ctz = ZSTD_countTrailingZeros64(bits[(0)]);
            const U64 nbBits = ctz & 7;
            const U64 nbBytes = ctz >> 3;
            ip[(0)] -= nbBytes;
            bits[(0)] = MEM_read64(ip[(0)]) | 1;
            bits[(0)] <<= nbBits;
          }
        } while (0);
        do {
          if ((!0))
            do {
              if ((1) || (3) != 3) {
                const U64 index = bits[(3)] >> 53;
                const size_t entry = MEM_readLE32(&dtable[index]);
                MEM_write16(op[(3)], (U16)entry);
                bits[(3)] <<= (entry >> 16) & 63;
                op[(3)] += entry >> 24;
              }
            } while (0);
          {
            const U64 ctz = ZSTD_countTrailingZeros64(bits[(1)]);
            const U64 nbBits = ctz & 7;
            const U64 nbBytes = ctz >> 3;
            ip[(1)] -= nbBytes;
            bits[(1)] = MEM_read64(ip[(1)]) | 1;
            bits[(1)] <<= nbBits;
          }
        } while (0);
        do {
          if ((!0))
            do {
              if ((1) || (3) != 3) {
                const U64 index = bits[(3)] >> 53;
                const size_t entry = MEM_readLE32(&dtable[index]);
                MEM_write16(op[(3)], (U16)entry);
                bits[(3)] <<= (entry >> 16) & 63;
                op[(3)] += entry >> 24;
              }
            } while (0);
          {
            const U64 ctz = ZSTD_countTrailingZeros64(bits[(2)]);
            const U64 nbBits = ctz & 7;
            const U64 nbBytes = ctz >> 3;
            ip[(2)] -= nbBytes;
            bits[(2)] = MEM_read64(ip[(2)]) | 1;
            bits[(2)] <<= nbBits;
          }
        } while (0);
        do {
          if ((!0))
            do {
              if ((1) || (3) != 3) {
                const U64 index = bits[(3)] >> 53;
                const size_t entry = MEM_readLE32(&dtable[index]);
                MEM_write16(op[(3)], (U16)entry);
                bits[(3)] <<= (entry >> 16) & 63;
                op[(3)] += entry >> 24;
              }
            } while (0);
          {
            const U64 ctz = ZSTD_countTrailingZeros64(bits[(3)]);
            const U64 nbBits = ctz & 7;
            const U64 nbBytes = ctz >> 3;
            ip[(3)] -= nbBytes;
            bits[(3)] = MEM_read64(ip[(3)]) | 1;
            bits[(3)] <<= nbBits;
          }
        } while (0);
      } while (0);
    } while (op[3] < olimit);
  }
  _out:
  __builtin_memcpy((&args->bits), (&bits), ((sizeof((bits)))));
  __builtin_memcpy(((void *)(&args->ip)), (&ip), ((sizeof((ip)))));
  __builtin_memcpy((&args->op), (&op), ((sizeof((op)))));
}

c_pp "static size_t HUF_decompress4X2_usingDTable_internal_fast(void *, size_t, const void *, size_t, const HUF_DTable *, HUF_DecompressFastLoopFn) __attribute__((target(\"lzcnt,bmi,bmi2\")));"
c_fn static size_t HUF_decompress4X2_usingDTable_internal_fast(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable, HUF_DecompressFastLoopFn loopFn) {
  const void * dt = DTable + 1;
  const BYTE *const ilowest = (const BYTE *)cSrc;
  BYTE *const oend = (BYTE *)ZSTD_maybeNullPtrAdd(dst, (ptrdiff_t)dstSize);
  HUF_DecompressFastArgs args;
  {
    const size_t ret = HUF_DecompressFastArgs_init(&args, dst, dstSize, cSrc, cSrcSize, DTable);
    do {
      const size_t err_code = (ret);
      if (ERR_isError(err_code)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("Failed to init asm args");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return err_code;
      }
    } while (0);
    if (ret == 0)
      return 0;
  }
  ((void)0);
  loopFn(&args);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  (void)ilowest;
  {
    const size_t segmentSize = (dstSize + 3) / 4;
    BYTE * segmentEnd = (BYTE *)dst;
    int i;
    for (i = 0; i < 4; ++i) {
      BIT_DStream_t bit;
      if (segmentSize <= (size_t)(oend - segmentEnd))
        segmentEnd += segmentSize;
      else
        segmentEnd = oend;
      do {
        const size_t err_code = (HUF_initRemainingDStream(&bit, &args, i, segmentEnd));
        if (ERR_isError(err_code)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("corruption");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return err_code;
        }
      } while (0);
      args.op[i] += HUF_decodeStreamX2(args.op[i], &bit, segmentEnd, (const HUF_DEltX2 *)dt, 11);
      if (args.op[i] != segmentEnd)
        return ((size_t)-ZSTD_error_corruption_detected);
    }
  }
  return dstSize;
}

c_fn static size_t HUF_decompress4X2_usingDTable_internal(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable, int flags) {
  HUF_DecompressUsingDTableFn fallbackFn = HUF_decompress4X2_usingDTable_internal_default;
  HUF_DecompressFastLoopFn loopFn = HUF_decompress4X2_usingDTable_internal_fast_c_loop;
  if ((flags & HUF_flags_bmi2)) {
    fallbackFn = HUF_decompress4X2_usingDTable_internal_bmi2;
    if (!(flags & HUF_flags_disableAsm)) {
      loopFn = HUF_decompress4X2_usingDTable_internal_fast_asm_loop;
    }
  } else
    if (1) {
      return fallbackFn(dst, dstSize, cSrc, cSrcSize, DTable);
    }
  if (1 && !(flags & HUF_flags_disableFast)) {
    const size_t ret = HUF_decompress4X2_usingDTable_internal_fast(dst, dstSize, cSrc, cSrcSize, DTable, loopFn);
    if (ret != 0)
      return ret;
  }
  return fallbackFn(dst, dstSize, cSrc, cSrcSize, DTable);
}

c_fn static size_t HUF_decompress1X2_usingDTable_internal_default(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable) {
  return HUF_decompress1X2_usingDTable_internal_body(dst, dstSize, cSrc, cSrcSize, DTable);
}

c_pp "static size_t HUF_decompress1X2_usingDTable_internal_bmi2(void *, size_t, const void *, size_t, const HUF_DTable *) __attribute__((target(\"lzcnt,bmi,bmi2\")));"
c_fn static size_t HUF_decompress1X2_usingDTable_internal_bmi2(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable) {
  return HUF_decompress1X2_usingDTable_internal_body(dst, dstSize, cSrc, cSrcSize, DTable);
}

c_fn static size_t HUF_decompress1X2_usingDTable_internal(void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable, int flags) {
  if ((flags & HUF_flags_bmi2)) {
    return HUF_decompress1X2_usingDTable_internal_bmi2(dst, dstSize, cSrc, cSrcSize, DTable);
  }
  (void)flags;
  return HUF_decompress1X2_usingDTable_internal_default(dst, dstSize, cSrc, cSrcSize, DTable);
}

c_fn size_t HUF_decompress1X2_DCtx_wksp(HUF_DTable * DCtx, void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, void * workSpace, size_t wkspSize, int flags) {
  const BYTE * ip = (const BYTE *)cSrc;
  const size_t hSize = HUF_readDTableX2_wksp(DCtx, cSrc, cSrcSize, workSpace, wkspSize, flags);
  if (ERR_isError(hSize))
    return hSize;
  if (hSize >= cSrcSize)
    return ((size_t)-ZSTD_error_srcSize_wrong);
  ip += hSize;
  cSrcSize -= hSize;
  return HUF_decompress1X2_usingDTable_internal(dst, dstSize, ip, cSrcSize, DCtx, flags);
}

c_fn static size_t HUF_decompress4X2_DCtx_wksp(HUF_DTable * dctx, void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, void * workSpace, size_t wkspSize, int flags) {
  const BYTE * ip = (const BYTE *)cSrc;
  size_t hSize = HUF_readDTableX2_wksp(dctx, cSrc, cSrcSize, workSpace, wkspSize, flags);
  if (ERR_isError(hSize))
    return hSize;
  if (hSize >= cSrcSize)
    return ((size_t)-ZSTD_error_srcSize_wrong);
  ip += hSize;
  cSrcSize -= hSize;
  return HUF_decompress4X2_usingDTable_internal(dst, dstSize, ip, cSrcSize, dctx, flags);
}

c_typedef struct {
  U32 tableTime;
  U32 decode256Time;
} algo_time_t;

c_global static const algo_time_t algoTime[16][2] = {
  { { 0, 0 }, { 1, 1 } }, { { 0, 0 }, { 1, 1 } }, { { 150, 216 }, { 381, 119 } }, { { 170, 205 }, { 514, 112 } }, { { 177, 199 }, { 539, 110 } }, { { 197, 194 }, { 644, 107 } }, { { 221, 192 }, { 735, 107 } }, { { 256, 189 }, { 881, 106 } },
  { { 359, 188 }, { 1167, 109 } }, { { 582, 187 }, { 1570, 114 } }, { { 688, 187 }, { 1712, 122 } }, { { 825, 186 }, { 1965, 136 } }, { { 976, 185 }, { 2131, 150 } }, { { 1180, 186 }, { 2070, 175 } }, { { 1377, 185 }, { 1731, 202 } }, { { 1412, 185 }, { 1695, 202 } }
};

c_fn U32 HUF_selectDecoder(size_t dstSize, size_t cSrcSize) {
  ((void)0);
  ((void)0);
  {
    const U32 Q = (cSrcSize >= dstSize) ? 15 : (U32)(cSrcSize * 16 / dstSize);
    const U32 D256 = (U32)(dstSize >> 8);
    const U32 DTime0 = algoTime[Q][0].tableTime + (algoTime[Q][0].decode256Time * D256);
    U32 DTime1 = algoTime[Q][1].tableTime + (algoTime[Q][1].decode256Time * D256);
    DTime1 += DTime1 >> 5;
    return DTime1 < DTime0;
  }
}

c_fn size_t HUF_decompress1X_DCtx_wksp(HUF_DTable * dctx, void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, void * workSpace, size_t wkspSize, int flags) {
  if (dstSize == 0)
    return ((size_t)-ZSTD_error_dstSize_tooSmall);
  if (cSrcSize > dstSize)
    return ((size_t)-ZSTD_error_corruption_detected);
  if (cSrcSize == dstSize) {
    __builtin_memcpy((dst), (cSrc), (dstSize));
    return dstSize;
  }
  if (cSrcSize == 1) {
    __builtin_memset((dst), (*(const BYTE *)cSrc), (dstSize));
    return dstSize;
  }
  {
    const U32 algoNb = HUF_selectDecoder(dstSize, cSrcSize);
    return algoNb ? HUF_decompress1X2_DCtx_wksp(dctx, dst, dstSize, cSrc, cSrcSize, workSpace, wkspSize, flags) : HUF_decompress1X1_DCtx_wksp(dctx, dst, dstSize, cSrc, cSrcSize, workSpace, wkspSize, flags);
  }
}

c_fn size_t HUF_decompress1X_usingDTable(void * dst, size_t maxDstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable, int flags) {
  const DTableDesc dtd = HUF_getDTableDesc(DTable);
  return dtd.tableType ? HUF_decompress1X2_usingDTable_internal(dst, maxDstSize, cSrc, cSrcSize, DTable, flags) : HUF_decompress1X1_usingDTable_internal(dst, maxDstSize, cSrc, cSrcSize, DTable, flags);
}

c_fn size_t HUF_decompress1X1_DCtx_wksp(HUF_DTable * dctx, void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, void * workSpace, size_t wkspSize, int flags) {
  const BYTE * ip = (const BYTE *)cSrc;
  const size_t hSize = HUF_readDTableX1_wksp(dctx, cSrc, cSrcSize, workSpace, wkspSize, flags);
  if (ERR_isError(hSize))
    return hSize;
  if (hSize >= cSrcSize)
    return ((size_t)-ZSTD_error_srcSize_wrong);
  ip += hSize;
  cSrcSize -= hSize;
  return HUF_decompress1X1_usingDTable_internal(dst, dstSize, ip, cSrcSize, dctx, flags);
}

c_fn size_t HUF_decompress4X_usingDTable(void * dst, size_t maxDstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable, int flags) {
  const DTableDesc dtd = HUF_getDTableDesc(DTable);
  return dtd.tableType ? HUF_decompress4X2_usingDTable_internal(dst, maxDstSize, cSrc, cSrcSize, DTable, flags) : HUF_decompress4X1_usingDTable_internal(dst, maxDstSize, cSrc, cSrcSize, DTable, flags);
}

c_fn size_t HUF_decompress4X_hufOnly_wksp(HUF_DTable * dctx, void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, void * workSpace, size_t wkspSize, int flags) {
  if (dstSize == 0)
    return ((size_t)-ZSTD_error_dstSize_tooSmall);
  if (cSrcSize == 0)
    return ((size_t)-ZSTD_error_corruption_detected);
  {
    const U32 algoNb = HUF_selectDecoder(dstSize, cSrcSize);
    return algoNb ? HUF_decompress4X2_DCtx_wksp(dctx, dst, dstSize, cSrc, cSrcSize, workSpace, wkspSize, flags) : HUF_decompress4X1_DCtx_wksp(dctx, dst, dstSize, cSrc, cSrcSize, workSpace, wkspSize, flags);
  }
}

c_tu_end sourceTU

end Zstd.HufDecompress
