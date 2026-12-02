import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zstd.ZstdDecompressBlock

open C99

c_tu_begin sourceTU "lib/decompress/zstd_decompress_block.c"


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

c_typedef unsigned int FSE_CTable;

c_proto size_t FSE_readNCount(short * normalizedCounter, unsigned int * maxSymbolValuePtr, unsigned int * tableLogPtr, const void * rBuffer, size_t rBuffSize);

c_typedef unsigned int FSE_DTable;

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

c_proto size_t HUF_decompress1X_usingDTable(void * dst, size_t maxDstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable, int flags);

c_proto size_t HUF_decompress1X1_DCtx_wksp(HUF_DTable * dctx, void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, void * workSpace, size_t wkspSize, int flags);

c_proto size_t HUF_decompress4X_usingDTable(void * dst, size_t maxDstSize, const void * cSrc, size_t cSrcSize, const HUF_DTable * DTable, int flags);

c_proto size_t HUF_decompress4X_hufOnly_wksp(HUF_DTable * dctx, void * dst, size_t dstSize, const void * cSrc, size_t cSrcSize, void * workSpace, size_t wkspSize, int flags);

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

c_fwd struct ZSTD_DCtx_s;

c_typedef struct ZSTD_DCtx_s ZSTD_DCtx;

c_struct ZSTD_outBuffer_s {
  void * dst;
  size_t size;
  size_t pos;
};

c_typedef struct ZSTD_outBuffer_s ZSTD_outBuffer;

c_fwd struct ZSTD_DDict_s;

c_typedef struct ZSTD_DDict_s ZSTD_DDict;

c_typedef enum { ZSTD_f_zstd1 = 0, ZSTD_f_zstd1_magicless = 1 } ZSTD_format_e;

c_typedef enum { ZSTD_d_validateChecksum = 0, ZSTD_d_ignoreChecksum = 1 } ZSTD_forceIgnoreChecksum_e;

c_typedef enum { ZSTD_rmd_refSingleDDict = 0, ZSTD_rmd_refMultipleDDicts = 1 } ZSTD_refMultipleDDicts_e;

c_typedef void * (*ZSTD_allocFunction)(void *, size_t);

c_typedef void (*ZSTD_freeFunction)(void *, void *);

c_typedef struct {
  ZSTD_allocFunction customAlloc;
  ZSTD_freeFunction customFree;
  void * opaque;
} ZSTD_customMem;

c_pp "__attribute__((unused))"
c_global static const ZSTD_customMem ZSTD_defaultCMem = { 0, 0, 0 };

c_pp "size_t ZSTD_decompressBlock(ZSTD_DCtx *, void *, size_t, const void *, size_t) __attribute__((visibility(\"default\")));"
c_proto size_t ZSTD_decompressBlock(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize);

c_typedef uint32_t XXH32_hash_t;

c_typedef uint64_t XXH64_hash_t;

c_fwd struct XXH64_state_s;

c_typedef struct XXH64_state_s XXH64_state_t;

c_struct XXH64_state_s {
  XXH64_hash_t total_len;
  XXH64_hash_t v[4];
  XXH64_hash_t mem64[4];
  XXH32_hash_t memsize;
  XXH32_hash_t reserved32;
  XXH64_hash_t reserved64;
};

c_fwd struct ZSTD_DCtx_s;

c_typedef unsigned long long ZSTD_TraceCtx;

c_pp "__attribute__((unused))"
c_global static const U32 repStartValue[3] = { 1, 4, 8 };

c_pp "__attribute__((unused))"
c_global static const size_t ZSTD_fcs_fieldSize[4] = { 0, 2, 4, 8 };

c_pp "__attribute__((unused))"
c_global static const size_t ZSTD_did_fieldSize[4] = { 0, 1, 2, 4 };

c_pp "__attribute__((unused))"
c_global static const size_t ZSTD_blockHeaderSize = 3;

c_typedef enum { bt_raw, bt_rle, bt_compressed, bt_reserved } blockType_e;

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

c_typedef struct {
  blockType_e blockType;
  U32 lastBlock;
  U32 origSize;
} blockProperties_t;

c_proto size_t ZSTD_getcBlockSize(const void * src, size_t srcSize, blockProperties_t * bpPtr);

c_proto size_t ZSTD_decodeSeqHeaders(ZSTD_DCtx * dctx, int * nbSeqPtr, const void * src, size_t srcSize);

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
  U32 fastMode;
  U32 tableLog;
} ZSTD_seqSymbol_header;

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

c_proto void ZSTD_checkContinuity(ZSTD_DCtx * dctx, const void * dst, size_t dstSize);

c_typedef enum { not_streaming = 0, is_streaming = 1 } streaming_operation;

c_proto size_t ZSTD_decompressBlock_internal(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const streaming_operation streaming);

c_proto void ZSTD_buildFSETable(ZSTD_seqSymbol * dt, const short * normalizedCounter, unsigned int maxSymbolValue, const U32 * baseValue, const U8 * nbAdditionalBits, unsigned int tableLog, void * wksp, size_t wkspSize, int bmi2);

c_proto size_t ZSTD_decompressBlock_deprecated(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize);

c_fn static void ZSTD_copy4(void * dst, const void * src) {
  __builtin_memcpy((dst), (src), (4));
}

c_fn static size_t ZSTD_blockSizeMax(const ZSTD_DCtx * dctx) {
  const size_t blockSizeMax = dctx->isFrameDecompression ? dctx->fParams.blockSizeMax : (1 << 17);
  ((void)0);
  return blockSizeMax;
}

c_fn size_t ZSTD_getcBlockSize(const void * src, size_t srcSize, blockProperties_t * bpPtr) {
  do {
    if (srcSize < ZSTD_blockHeaderSize) {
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
    const U32 cBlockHeader = MEM_readLE24(src);
    const U32 cSize = cBlockHeader >> 3;
    bpPtr->lastBlock = cBlockHeader & 1;
    bpPtr->blockType = (blockType_e)((cBlockHeader >> 1) & 3);
    bpPtr->origSize = cSize;
    if (bpPtr->blockType == bt_rle)
      return 1;
    do {
      if (bpPtr->blockType == bt_reserved) {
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
    return cSize;
  }
}

c_fn static void ZSTD_allocateLiteralsBuffer(ZSTD_DCtx * dctx, void *const dst, const size_t dstCapacity, const size_t litSize, const streaming_operation streaming, const size_t expectedWriteSize, const unsigned int splitImmediately) {
  const size_t blockSizeMax = ZSTD_blockSizeMax(dctx);
  ((void)0);
  ((void)0);
  ((void)0);
  if (streaming == not_streaming && dstCapacity > blockSizeMax + 32 + litSize + 32) {
    dctx->litBuffer = (BYTE *)dst + blockSizeMax + 32;
    dctx->litBufferEnd = dctx->litBuffer + litSize;
    dctx->litBufferLocation = ZSTD_in_dst;
  } else
    if (litSize <= (((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10))))))) {
      dctx->litBuffer = dctx->litExtraBuffer;
      dctx->litBufferEnd = dctx->litBuffer + litSize;
      dctx->litBufferLocation = ZSTD_not_in_dst;
    } else {
      ((void)0);
      if (splitImmediately) {
        dctx->litBuffer = (BYTE *)dst + expectedWriteSize - litSize + (((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))))) - 32;
        dctx->litBufferEnd = dctx->litBuffer + litSize - (((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10))))));
      } else {
        dctx->litBuffer = (BYTE *)dst + expectedWriteSize - litSize;
        dctx->litBufferEnd = (BYTE *)dst + expectedWriteSize;
      }
      dctx->litBufferLocation = ZSTD_split;
      ((void)0);
    }
}

c_fn static void ZSTD_zeroLiteralsBufferPadding(ZSTD_DCtx * dctx, size_t litSize) {
  if (dctx->litBufferLocation == ZSTD_split) {
    BYTE *const litBufferEnd = dctx->litBuffer + litSize - (((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10))))));
    ((void)0);
    __builtin_memset((litBufferEnd), (0), (32));
    __builtin_memset((dctx->litExtraBuffer + (((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10))))))), (0), (32));
  } else {
    BYTE *const litBufferEnd = dctx->litBuffer + litSize;
    ((void)0);
    __builtin_memset((litBufferEnd), (0), (32));
  }
}

c_fn static size_t ZSTD_decodeLiteralsBlock(ZSTD_DCtx * dctx, const void * src, size_t srcSize, void * dst, size_t dstCapacity, const streaming_operation streaming) {
  do {
  } while (0);
  do {
    if (srcSize < (1 + 1)) {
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
  {
    const BYTE *const istart = (const BYTE *)src;
    const SymbolEncodingType_e litEncType = (SymbolEncodingType_e)(istart[0] & 3);
    const size_t blockSizeMax = ZSTD_blockSizeMax(dctx);
    switch (litEncType) {
    case set_repeat:
      do {
      } while (0);
    do {
      if (dctx->litEntropy == 0) {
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
    ;
    ;
    case set_compressed:
      do {
        if (srcSize < 5) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("srcSize >= MIN_CBLOCK_SIZE == 2; here we need up to 5 for case 3");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_corruption_detected);
        }
      } while (0);
    {
      size_t lhSize;
      size_t litSize;
      size_t litCSize;
      U32 singleStream = 0;
      const U32 lhlCode = (istart[0] >> 2) & 3;
      const U32 lhc = MEM_readLE32(istart);
      size_t hufSuccess;
      size_t expectedWriteSize = ((blockSizeMax) < (dstCapacity) ? (blockSizeMax) : (dstCapacity));
      const int flags = 0 | (ZSTD_DCtx_get_bmi2(dctx) ? HUF_flags_bmi2 : 0) | (dctx->disableHufAsm ? HUF_flags_disableAsm : 0);
      switch (lhlCode) {
      case 0:
      case 1:
      default:
        singleStream = !lhlCode;
      lhSize = 3;
      litSize = (lhc >> 4) & 1023;
      litCSize = (lhc >> 14) & 1023;
      break;
      case 2:
        lhSize = 4;
      litSize = (lhc >> 4) & 16383;
      litCSize = lhc >> 18;
      break;
      case 3:
        lhSize = 5;
      litSize = (lhc >> 4) & 262143;
      litCSize = (lhc >> 22) + ((size_t)istart[4] << 10);
      break;
      }
      do {
        if (litSize > 0 && dst == 0) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("NULL not handled");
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
        if (litSize > blockSizeMax) {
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
      if (!singleStream)
        do {
          if (litSize < 6) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("Not enough literals (%zu) for the 4-streams mode (min %u)", litSize, 6);
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_literals_headerWrong);
          }
        } while (0);
      do {
        if (litCSize + lhSize > srcSize) {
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
      do {
        if (expectedWriteSize < litSize) {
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
      ZSTD_allocateLiteralsBuffer(dctx, dst, dstCapacity, litSize, streaming, expectedWriteSize, 0);
      if (dctx->ddictIsCold && (litSize > 768)) {
        do {
          const char *const _ptr = (const char *)(dctx->HUFptr);
          const size_t _size = (size_t)((sizeof((dctx->entropy.hufTable))));
          size_t _pos;
          for (_pos = 0; _pos < _size; _pos += 64) {
            __builtin_prefetch((_ptr + _pos), 0, 2);
          }
        } while (0);
      }
      if (litEncType == set_repeat) {
        if (singleStream) {
          hufSuccess = HUF_decompress1X_usingDTable(dctx->litBuffer, litSize, istart + lhSize, litCSize, dctx->HUFptr, flags);
        } else {
          ((void)0);
          hufSuccess = HUF_decompress4X_usingDTable(dctx->litBuffer, litSize, istart + lhSize, litCSize, dctx->HUFptr, flags);
        }
      } else {
        if (singleStream) {
          hufSuccess = HUF_decompress1X1_DCtx_wksp(dctx->entropy.hufTable, dctx->litBuffer, litSize, istart + lhSize, litCSize, dctx->workspace, (sizeof((dctx->workspace))), flags);
        } else {
          hufSuccess = HUF_decompress4X_hufOnly_wksp(dctx->entropy.hufTable, dctx->litBuffer, litSize, istart + lhSize, litCSize, dctx->workspace, (sizeof((dctx->workspace))), flags);
        }
      }
      if (dctx->litBufferLocation == ZSTD_split) {
        ((void)0);
        __builtin_memcpy((dctx->litExtraBuffer), (dctx->litBufferEnd - (((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10))))))), ((((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10))))))));
        __builtin_memmove((dctx->litBuffer + (((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))))) - 32), (dctx->litBuffer), (litSize - (((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10))))))));
        dctx->litBuffer += (((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))))) - 32;
        dctx->litBufferEnd -= 32;
        ((void)0);
      }
      do {
        if (ERR_isError(hufSuccess)) {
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
      ZSTD_zeroLiteralsBufferPadding(dctx, litSize);
      dctx->litPtr = dctx->litBuffer;
      dctx->litSize = litSize;
      dctx->litEntropy = 1;
      if (litEncType == set_compressed)
        dctx->HUFptr = dctx->entropy.hufTable;
      return litCSize + lhSize;
    }
    case set_basic:
      {
        size_t litSize;
        size_t lhSize;
        const U32 lhlCode = ((istart[0]) >> 2) & 3;
        size_t expectedWriteSize = ((blockSizeMax) < (dstCapacity) ? (blockSizeMax) : (dstCapacity));
        switch (lhlCode) {
        case 0:
        case 2:
        default:
          lhSize = 1;
        litSize = istart[0] >> 3;
        break;
        case 1:
          lhSize = 2;
        litSize = MEM_readLE16(istart) >> 4;
        break;
        case 3:
          lhSize = 3;
        do {
          if (srcSize < 3) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("srcSize >= MIN_CBLOCK_SIZE == 2; here we need lhSize = 3");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_corruption_detected);
          }
        } while (0);
        litSize = MEM_readLE24(istart) >> 4;
        break;
        }
        do {
          if (litSize > 0 && dst == 0) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("NULL not handled");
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
          if (litSize > blockSizeMax) {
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
        do {
          if (expectedWriteSize < litSize) {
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
        ZSTD_allocateLiteralsBuffer(dctx, dst, dstCapacity, litSize, streaming, expectedWriteSize, 1);
        if (lhSize + litSize + 32 > srcSize) {
          do {
            if (litSize + lhSize > srcSize) {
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
          if (dctx->litBufferLocation == ZSTD_split) {
            __builtin_memcpy((dctx->litBuffer), (istart + lhSize), (litSize - (((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10))))))));
            __builtin_memcpy((dctx->litExtraBuffer), (istart + lhSize + litSize - (((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10))))))), ((((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10))))))));
          } else {
            __builtin_memcpy((dctx->litBuffer), (istart + lhSize), (litSize));
          }
          ZSTD_zeroLiteralsBufferPadding(dctx, litSize);
          dctx->litPtr = dctx->litBuffer;
          dctx->litSize = litSize;
          return lhSize + litSize;
        }
        dctx->litPtr = istart + lhSize;
        dctx->litSize = litSize;
        dctx->litBufferEnd = dctx->litPtr + litSize;
        dctx->litBufferLocation = ZSTD_not_in_dst;
        return lhSize + litSize;
      }
    case set_rle:
      {
        const U32 lhlCode = ((istart[0]) >> 2) & 3;
        size_t litSize;
        size_t lhSize;
        size_t expectedWriteSize = ((blockSizeMax) < (dstCapacity) ? (blockSizeMax) : (dstCapacity));
        switch (lhlCode) {
        case 0:
        case 2:
        default:
          lhSize = 1;
        litSize = istart[0] >> 3;
        break;
        case 1:
          lhSize = 2;
        do {
          if (srcSize < 3) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("srcSize >= MIN_CBLOCK_SIZE == 2; here we need lhSize+1 = 3");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_corruption_detected);
          }
        } while (0);
        litSize = MEM_readLE16(istart) >> 4;
        break;
        case 3:
          lhSize = 3;
        do {
          if (srcSize < 4) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("srcSize >= MIN_CBLOCK_SIZE == 2; here we need lhSize+1 = 4");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return ((size_t)-ZSTD_error_corruption_detected);
          }
        } while (0);
        litSize = MEM_readLE24(istart) >> 4;
        break;
        }
        do {
          if (litSize > 0 && dst == 0) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("NULL not handled");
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
          if (litSize > blockSizeMax) {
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
        do {
          if (expectedWriteSize < litSize) {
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
        ZSTD_allocateLiteralsBuffer(dctx, dst, dstCapacity, litSize, streaming, expectedWriteSize, 1);
        if (dctx->litBufferLocation == ZSTD_split) {
          __builtin_memset((dctx->litBuffer), (istart[lhSize]), (litSize - (((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10))))))));
          __builtin_memset((dctx->litExtraBuffer), (istart[lhSize]), ((((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10))))))));
        } else {
          __builtin_memset((dctx->litBuffer), (istart[lhSize]), (litSize));
        }
        ZSTD_zeroLiteralsBufferPadding(dctx, litSize);
        dctx->litPtr = dctx->litBuffer;
        dctx->litSize = litSize;
        return lhSize + 1;
      }
    default:
      do {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("impossible");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_corruption_detected);
      } while (0);
    }
  }
}

c_proto size_t ZSTD_decodeLiteralsBlock_wrapper(ZSTD_DCtx * dctx, const void * src, size_t srcSize, void * dst, size_t dstCapacity);

c_fn size_t ZSTD_decodeLiteralsBlock_wrapper(ZSTD_DCtx * dctx, const void * src, size_t srcSize, void * dst, size_t dstCapacity) {
  dctx->isFrameDecompression = 0;
  return ZSTD_decodeLiteralsBlock(dctx, src, srcSize, dst, dstCapacity, not_streaming);
}

c_global static const ZSTD_seqSymbol LL_defaultDTable[65] = {
  { 1, 1, 1, 6 }, { 0, 0, 4, 0 }, { 16, 0, 4, 0 }, { 32, 0, 5, 1 }, { 0, 0, 5, 3 }, { 0, 0, 5, 4 }, { 0, 0, 5, 6 }, { 0, 0, 5, 7 },
  { 0, 0, 5, 9 }, { 0, 0, 5, 10 }, { 0, 0, 5, 12 }, { 0, 0, 6, 14 }, { 0, 1, 5, 16 }, { 0, 1, 5, 20 }, { 0, 1, 5, 22 }, { 0, 2, 5, 28 },
  { 0, 3, 5, 32 }, { 0, 4, 5, 48 }, { 32, 6, 5, 64 }, { 0, 7, 5, 128 }, { 0, 8, 6, 256 }, { 0, 10, 6, 1024 }, { 0, 12, 6, 4096 }, { 32, 0, 4, 0 },
  { 0, 0, 4, 1 }, { 0, 0, 5, 2 }, { 32, 0, 5, 4 }, { 0, 0, 5, 5 }, { 32, 0, 5, 7 }, { 0, 0, 5, 8 }, { 32, 0, 5, 10 }, { 0, 0, 5, 11 },
  { 0, 0, 6, 13 }, { 32, 1, 5, 16 }, { 0, 1, 5, 18 }, { 32, 1, 5, 22 }, { 0, 2, 5, 24 }, { 32, 3, 5, 32 }, { 0, 3, 5, 40 }, { 0, 6, 4, 64 },
  { 16, 6, 4, 64 }, { 32, 7, 5, 128 }, { 0, 9, 6, 512 }, { 0, 11, 6, 2048 }, { 48, 0, 4, 0 }, { 16, 0, 4, 1 }, { 32, 0, 5, 2 }, { 32, 0, 5, 3 },
  { 32, 0, 5, 5 }, { 32, 0, 5, 6 }, { 32, 0, 5, 8 }, { 32, 0, 5, 9 }, { 32, 0, 5, 11 }, { 32, 0, 5, 12 }, { 0, 0, 6, 15 }, { 32, 1, 5, 18 },
  { 32, 1, 5, 20 }, { 32, 2, 5, 24 }, { 32, 2, 5, 28 }, { 32, 3, 5, 40 }, { 32, 4, 5, 48 }, { 0, 16, 6, 65536 }, { 0, 15, 6, 32768 }, { 0, 14, 6, 16384 },
  { 0, 13, 6, 8192 }
};

c_global static const ZSTD_seqSymbol OF_defaultDTable[33] = {
  { 1, 1, 1, 5 }, { 0, 0, 5, 0 }, { 0, 6, 4, 61 }, { 0, 9, 5, 509 }, { 0, 15, 5, 32765 }, { 0, 21, 5, 2097149 }, { 0, 3, 5, 5 }, { 0, 7, 4, 125 },
  { 0, 12, 5, 4093 }, { 0, 18, 5, 262141 }, { 0, 23, 5, 8388605 }, { 0, 5, 5, 29 }, { 0, 8, 4, 253 }, { 0, 14, 5, 16381 }, { 0, 20, 5, 1048573 }, { 0, 2, 5, 1 },
  { 16, 7, 4, 125 }, { 0, 11, 5, 2045 }, { 0, 17, 5, 131069 }, { 0, 22, 5, 4194301 }, { 0, 4, 5, 13 }, { 16, 8, 4, 253 }, { 0, 13, 5, 8189 }, { 0, 19, 5, 524285 },
  { 0, 1, 5, 1 }, { 16, 6, 4, 61 }, { 0, 10, 5, 1021 }, { 0, 16, 5, 65533 }, { 0, 28, 5, 268435453 }, { 0, 27, 5, 134217725 }, { 0, 26, 5, 67108861 }, { 0, 25, 5, 33554429 },
  { 0, 24, 5, 16777213 }
};

c_global static const ZSTD_seqSymbol ML_defaultDTable[65] = {
  { 1, 1, 1, 6 }, { 0, 0, 6, 3 }, { 0, 0, 4, 4 }, { 32, 0, 5, 5 }, { 0, 0, 5, 6 }, { 0, 0, 5, 8 }, { 0, 0, 5, 9 }, { 0, 0, 5, 11 },
  { 0, 0, 6, 13 }, { 0, 0, 6, 16 }, { 0, 0, 6, 19 }, { 0, 0, 6, 22 }, { 0, 0, 6, 25 }, { 0, 0, 6, 28 }, { 0, 0, 6, 31 }, { 0, 0, 6, 34 },
  { 0, 1, 6, 37 }, { 0, 1, 6, 41 }, { 0, 2, 6, 47 }, { 0, 3, 6, 59 }, { 0, 4, 6, 83 }, { 0, 7, 6, 131 }, { 0, 9, 6, 515 }, { 16, 0, 4, 4 },
  { 0, 0, 4, 5 }, { 32, 0, 5, 6 }, { 0, 0, 5, 7 }, { 32, 0, 5, 9 }, { 0, 0, 5, 10 }, { 0, 0, 6, 12 }, { 0, 0, 6, 15 }, { 0, 0, 6, 18 },
  { 0, 0, 6, 21 }, { 0, 0, 6, 24 }, { 0, 0, 6, 27 }, { 0, 0, 6, 30 }, { 0, 0, 6, 33 }, { 0, 1, 6, 35 }, { 0, 1, 6, 39 }, { 0, 2, 6, 43 },
  { 0, 3, 6, 51 }, { 0, 4, 6, 67 }, { 0, 5, 6, 99 }, { 0, 8, 6, 259 }, { 32, 0, 4, 4 }, { 48, 0, 4, 4 }, { 16, 0, 4, 5 }, { 32, 0, 5, 7 },
  { 32, 0, 5, 8 }, { 32, 0, 5, 10 }, { 32, 0, 5, 11 }, { 0, 0, 6, 14 }, { 0, 0, 6, 17 }, { 0, 0, 6, 20 }, { 0, 0, 6, 23 }, { 0, 0, 6, 26 },
  { 0, 0, 6, 29 }, { 0, 0, 6, 32 }, { 0, 16, 6, 65539 }, { 0, 15, 6, 32771 }, { 0, 14, 6, 16387 }, { 0, 13, 6, 8195 }, { 0, 12, 6, 4099 }, { 0, 11, 6, 2051 },
  { 0, 10, 6, 1027 }
};

c_fn static void ZSTD_buildSeqTable_rle(ZSTD_seqSymbol * dt, U32 baseValue, U8 nbAddBits) {
  void * ptr = dt;
  ZSTD_seqSymbol_header *const DTableH = (ZSTD_seqSymbol_header *)ptr;
  ZSTD_seqSymbol *const cell = dt + 1;
  DTableH->tableLog = 0;
  DTableH->fastMode = 0;
  cell->nbBits = 0;
  cell->nextState = 0;
  ((void)0);
  cell->nbAdditionalBits = nbAddBits;
  cell->baseValue = baseValue;
}

c_pp "static inline void ZSTD_buildFSETable_body(ZSTD_seqSymbol *, const short *, unsigned int, const U32 *, const U8 *, unsigned int, void *, size_t) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_buildFSETable_body(ZSTD_seqSymbol * dt, const short * normalizedCounter, unsigned int maxSymbolValue, const U32 * baseValue, const U8 * nbAdditionalBits, unsigned int tableLog, void * wksp, size_t wkspSize) {
  ZSTD_seqSymbol *const tableDecode = dt + 1;
  const U32 maxSV1 = maxSymbolValue + 1;
  const U32 tableSize = 1 << tableLog;
  U16 * symbolNext = (U16 *)wksp;
  BYTE * spread = (BYTE *)(symbolNext + ((35) > (52) ? (35) : (52)) + 1);
  U32 highThreshold = tableSize - 1;
  ((void)0);
  ((void)0);
  ((void)0);
  (void)wkspSize;
  {
    ZSTD_seqSymbol_header DTableH;
    DTableH.tableLog = tableLog;
    DTableH.fastMode = 1;
    {
      const S16 largeLimit = (S16)(1 << (tableLog - 1));
      U32 s;
      for (s = 0; s < maxSV1; s++) {
        if (normalizedCounter[s] == -1) {
          tableDecode[highThreshold.-].baseValue = s;
          symbolNext[s] = 1;
        } else {
          if (normalizedCounter[s] >= largeLimit)
            DTableH.fastMode = 0;
          ((void)0);
          symbolNext[s] = (U16)normalizedCounter[s];
        }
      }
    }
    __builtin_memcpy((dt), (&DTableH), ((sizeof((DTableH)))));
  }
  ((void)0);
  if (highThreshold == tableSize - 1) {
    const size_t tableMask = tableSize - 1;
    const size_t step = (((tableSize) >> 1) + ((tableSize) >> 3) + 3);
    {
      const U64 add = 72340172838076673ULL;
      size_t pos = 0;
      U64 sv = 0;
      U32 s;
      for (s = 0; s < maxSV1; ++s, sv += add) {
        int i;
        const int n = normalizedCounter[s];
        MEM_write64(spread + pos, sv);
        for (i = 8; i < n; i += 8) {
          MEM_write64(spread + pos + i, sv);
        }
        ((void)0);
        pos += (size_t)n;
      }
    }
    {
      size_t position = 0;
      size_t s;
      const size_t unroll = 2;
      ((void)0);
      for (s = 0; s < (size_t)tableSize; s += unroll) {
        size_t u;
        for (u = 0; u < unroll; ++u) {
          const size_t uPosition = (position + (u * step)) & tableMask;
          tableDecode[uPosition].baseValue = spread[s + u];
        }
        position = (position + (unroll * step)) & tableMask;
      }
      ((void)0);
    }
  } else {
    const U32 tableMask = tableSize - 1;
    const U32 step = (((tableSize) >> 1) + ((tableSize) >> 3) + 3);
    U32 s;
    U32 position = 0;
    for (s = 0; s < maxSV1; s++) {
      int i;
      const int n = normalizedCounter[s];
      for (i = 0; i < n; i++) {
        tableDecode[position].baseValue = s;
        position = (position + step) & tableMask;
        while ((__builtin_expect((position > highThreshold), 0)))
          position = (position + step) & tableMask;
      }
    }
    ((void)0);
  }
  {
    U32 u;
    for (u = 0; u < tableSize; u++) {
      const U32 symbol = tableDecode[u].baseValue;
      const U32 nextState = symbolNext[symbol]++;
      tableDecode[u].nbBits = (BYTE)(tableLog - ZSTD_highbit32(nextState));
      tableDecode[u].nextState = (U16)((nextState << tableDecode[u].nbBits) - tableSize);
      ((void)0);
      tableDecode[u].nbAdditionalBits = nbAdditionalBits[symbol];
      tableDecode[u].baseValue = baseValue[symbol];
    }
  }
}

c_fn static void ZSTD_buildFSETable_body_default(ZSTD_seqSymbol * dt, const short * normalizedCounter, unsigned int maxSymbolValue, const U32 * baseValue, const U8 * nbAdditionalBits, unsigned int tableLog, void * wksp, size_t wkspSize) {
  ZSTD_buildFSETable_body(dt, normalizedCounter, maxSymbolValue, baseValue, nbAdditionalBits, tableLog, wksp, wkspSize);
}

c_pp "static void ZSTD_buildFSETable_body_bmi2(ZSTD_seqSymbol *, const short *, unsigned int, const U32 *, const U8 *, unsigned int, void *, size_t) __attribute__((target(\"lzcnt,bmi,bmi2\")));"
c_fn static void ZSTD_buildFSETable_body_bmi2(ZSTD_seqSymbol * dt, const short * normalizedCounter, unsigned int maxSymbolValue, const U32 * baseValue, const U8 * nbAdditionalBits, unsigned int tableLog, void * wksp, size_t wkspSize) {
  ZSTD_buildFSETable_body(dt, normalizedCounter, maxSymbolValue, baseValue, nbAdditionalBits, tableLog, wksp, wkspSize);
}

c_fn void ZSTD_buildFSETable(ZSTD_seqSymbol * dt, const short * normalizedCounter, unsigned int maxSymbolValue, const U32 * baseValue, const U8 * nbAdditionalBits, unsigned int tableLog, void * wksp, size_t wkspSize, int bmi2) {
  if ((bmi2)) {
    ZSTD_buildFSETable_body_bmi2(dt, normalizedCounter, maxSymbolValue, baseValue, nbAdditionalBits, tableLog, wksp, wkspSize);
    return;
  }
  (void)bmi2;
  ZSTD_buildFSETable_body_default(dt, normalizedCounter, maxSymbolValue, baseValue, nbAdditionalBits, tableLog, wksp, wkspSize);
}

c_fn static size_t ZSTD_buildSeqTable(ZSTD_seqSymbol * DTableSpace, const ZSTD_seqSymbol * * DTablePtr, SymbolEncodingType_e type, unsigned int max, U32 maxLog, const void * src, size_t srcSize, const U32 * baseValue, const U8 * nbAdditionalBits, const ZSTD_seqSymbol * defaultTable, U32 flagRepeatTable, int ddictIsCold, int nbSeq, U32 * wksp, size_t wkspSize, int bmi2) {
  switch (type) {
  case set_rle:
    do {
      if (!srcSize) {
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
    if ((*(const BYTE *)src) > max) {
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
  {
    const U32 symbol = *(const BYTE *)src;
    const U32 baseline = baseValue[symbol];
    const U8 nbBits = nbAdditionalBits[symbol];
    ZSTD_buildSeqTable_rle(DTableSpace, baseline, nbBits);
  }
  *DTablePtr = DTableSpace;
  return 1;
  case set_basic:
    *DTablePtr = defaultTable;
  return 0;
  case set_repeat:
    do {
      if (!flagRepeatTable) {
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
  if (ddictIsCold && (nbSeq > 24)) {
    const void *const pStart = *DTablePtr;
    const size_t pSize = (sizeof(ZSTD_seqSymbol)) * ((1 + (1 << (maxLog))));
    do {
      const char *const _ptr = (const char *)(pStart);
      const size_t _size = (size_t)(pSize);
      size_t _pos;
      for (_pos = 0; _pos < _size; _pos += 64) {
        __builtin_prefetch((_ptr + _pos), 0, 2);
      }
    } while (0);
  }
  return 0;
  case set_compressed:
    {
      unsigned int tableLog;
      S16 norm[53];
      const size_t headerSize = FSE_readNCount(norm, &max, &tableLog, src, srcSize);
      do {
        if (ERR_isError(headerSize)) {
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
      do {
        if (tableLog > maxLog) {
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
      ZSTD_buildFSETable(DTableSpace, norm, max, baseValue, nbAdditionalBits, tableLog, wksp, wkspSize, bmi2);
      *DTablePtr = DTableSpace;
      return headerSize;
    }
  default:
    ((void)0);
  do {
    do {
    } while (0);
    do {
      if (0) {
        _force_has_format_string("impossible");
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

c_fn size_t ZSTD_decodeSeqHeaders(ZSTD_DCtx * dctx, int * nbSeqPtr, const void * src, size_t srcSize) {
  const BYTE *const istart = (const BYTE *)src;
  const BYTE *const iend = istart + srcSize;
  const BYTE * ip = istart;
  int nbSeq;
  do {
  } while (0);
  do {
    if (srcSize < 1) {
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
  nbSeq = *ip++;
  if (nbSeq > 127) {
    if (nbSeq == 255) {
      do {
        if (ip + 2 > iend) {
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
      nbSeq = MEM_readLE16(ip) + 32512;
      ip += 2;
    } else {
      do {
        if (ip >= iend) {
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
      nbSeq = ((nbSeq - 128) << 8) + *ip++;
    }
  }
  *nbSeqPtr = nbSeq;
  if (nbSeq == 0) {
    do {
      if (ip != iend) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("extraneous data present in the Sequences section");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_corruption_detected);
      }
    } while (0);
    return (size_t)(ip - istart);
  }
  do {
    if (ip + 1 > iend) {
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
    if (*ip & 3) {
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
  {
    const SymbolEncodingType_e LLtype = (SymbolEncodingType_e)(*ip >> 6);
    const SymbolEncodingType_e OFtype = (SymbolEncodingType_e)((*ip >> 4) & 3);
    const SymbolEncodingType_e MLtype = (SymbolEncodingType_e)((*ip >> 2) & 3);
    ip++;
    ((void)0);
    {
      const size_t llhSize = ZSTD_buildSeqTable(dctx->entropy.LLTable, &dctx->LLTptr, LLtype, 35, 9, ip, (size_t)(iend - ip), LL_base, LL_bits, LL_defaultDTable, dctx->fseEntropy, dctx->ddictIsCold, nbSeq, dctx->workspace, (sizeof((dctx->workspace))), ZSTD_DCtx_get_bmi2(dctx));
      do {
        if (ERR_isError(llhSize)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("ZSTD_buildSeqTable failed");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_corruption_detected);
        }
      } while (0);
      ip += llhSize;
    }
    ((void)0);
    {
      const size_t ofhSize = ZSTD_buildSeqTable(dctx->entropy.OFTable, &dctx->OFTptr, OFtype, 31, 8, ip, (size_t)(iend - ip), OF_base, OF_bits, OF_defaultDTable, dctx->fseEntropy, dctx->ddictIsCold, nbSeq, dctx->workspace, (sizeof((dctx->workspace))), ZSTD_DCtx_get_bmi2(dctx));
      do {
        if (ERR_isError(ofhSize)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("ZSTD_buildSeqTable failed");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_corruption_detected);
        }
      } while (0);
      ip += ofhSize;
    }
    ((void)0);
    {
      const size_t mlhSize = ZSTD_buildSeqTable(dctx->entropy.MLTable, &dctx->MLTptr, MLtype, 52, 9, ip, (size_t)(iend - ip), ML_base, ML_bits, ML_defaultDTable, dctx->fseEntropy, dctx->ddictIsCold, nbSeq, dctx->workspace, (sizeof((dctx->workspace))), ZSTD_DCtx_get_bmi2(dctx));
      do {
        if (ERR_isError(mlhSize)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("ZSTD_buildSeqTable failed");
            }
          } while (0);
          do {
          } while (0);
          do {
          } while (0);
          return ((size_t)-ZSTD_error_corruption_detected);
        }
      } while (0);
      ip += mlhSize;
    }
  }
  return (size_t)(ip - istart);
}

c_typedef struct {
  size_t litLength;
  size_t matchLength;
  size_t offset;
} seq_t;

c_typedef struct {
  const ZSTD_seqSymbol * statePtr;
  const ZSTD_seqSymbol * table;
} ZSTD_fseState;

c_typedef struct {
  BIT_DStream_t DStream;
  ZSTD_fseState stateLL;
  ZSTD_fseState stateOffb;
  ZSTD_fseState stateML;
  size_t prevOffset[3];
} seqState_t;

c_pp "static inline void ZSTD_overlapCopy8(BYTE **, const BYTE **, size_t) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_overlapCopy8(BYTE * * op, const BYTE * * ip, size_t offset) {
  ((void)0);
  if (offset < 8) {
    static const U32 dec32table[8] = { 0, 1, 2, 1, 4, 4, 4, 4 };
    static const int dec64table[8] = { 8, 8, 8, 7, 8, 9, 10, 11 };
    const int sub2 = dec64table[offset];
    (*op)[0] = (*ip)[0];
    (*op)[1] = (*ip)[1];
    (*op)[2] = (*ip)[2];
    (*op)[3] = (*ip)[3];
    *ip += dec32table[offset];
    ZSTD_copy4(*op + 4, *ip);
    *ip += 8 - sub2;
  } else {
    ZSTD_copy8(*op, *ip);
    *ip += 8;
  }
  *op += 8;
  ((void)0);
}

c_fn static void ZSTD_safecopy(BYTE * op, const BYTE *const oend_w, const BYTE * ip, size_t length, ZSTD_overlap_e ovtype) {
  const ptrdiff_t diff = op - ip;
  BYTE *const oend = op + length;
  ((void)0);
  if (length < 8) {
    while (op < oend)
      *op++ = *ip++;
    return;
  }
  if (ovtype == ZSTD_overlap_src_before_dst) {
    ((void)0);
    ((void)0);
    ZSTD_overlapCopy8(&op, &ip, (size_t)diff);
    length -= 8;
    ((void)0);
    ((void)0);
  }
  if (oend <= oend_w) {
    ZSTD_wildcopy(op, ip, length, ovtype);
    return;
  }
  if (op <= oend_w) {
    ((void)0);
    ZSTD_wildcopy(op, ip, (size_t)(oend_w - op), ovtype);
    ip += oend_w - op;
    op += oend_w - op;
  }
  while (op < oend)
    *op++ = *ip++;
}

c_fn static void ZSTD_safecopyDstBeforeSrc(BYTE * op, const BYTE * ip, size_t length) {
  const ptrdiff_t diff = op - ip;
  BYTE *const oend = op + length;
  if (length < 8 || diff > -8) {
    while (op < oend)
      *op++ = *ip++;
    return;
  }
  if (op <= oend - 32 && diff <= -32) {
    ZSTD_wildcopy(op, ip, (size_t)(oend - 32 - op), ZSTD_no_overlap);
    ip += oend - 32 - op;
    op += oend - 32 - op;
  }
  while (op < oend)
    *op++ = *ip++;
}

c_pp "static size_t ZSTD_execSequenceEnd(BYTE *, BYTE *const, seq_t, const BYTE **, const BYTE *const, const BYTE *const, const BYTE *const, const BYTE *const) __attribute__((noinline));"
c_fn static size_t ZSTD_execSequenceEnd(BYTE * op, BYTE *const oend, seq_t sequence, const BYTE * * litPtr, const BYTE *const litLimit, const BYTE *const prefixStart, const BYTE *const virtualStart, const BYTE *const dictEnd) {
  BYTE *const oLitEnd = op + sequence.litLength;
  const size_t sequenceLength = sequence.litLength + sequence.matchLength;
  const BYTE *const iLitEnd = *litPtr + sequence.litLength;
  const BYTE * match = oLitEnd - sequence.offset;
  BYTE *const oend_w = oend - 32;
  do {
    if (sequenceLength > (size_t)(oend - op)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("last match must fit within dstBuffer");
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
    if (sequence.litLength > (size_t)(litLimit - *litPtr)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("try to read beyond literal buffer");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_corruption_detected);
    }
  } while (0);
  ((void)0);
  ((void)0);
  ZSTD_safecopy(op, oend_w, *litPtr, sequence.litLength, ZSTD_no_overlap);
  op = oLitEnd;
  *litPtr = iLitEnd;
  if (sequence.offset > (size_t)(oLitEnd - prefixStart)) {
    do {
      if (sequence.offset > (size_t)(oLitEnd - virtualStart)) {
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
    match = dictEnd - (prefixStart - match);
    if (match + sequence.matchLength <= dictEnd) {
      __builtin_memmove((oLitEnd), (match), (sequence.matchLength));
      return sequenceLength;
    }
    {
      const size_t length1 = (size_t)(dictEnd - match);
      __builtin_memmove((oLitEnd), (match), (length1));
      op = oLitEnd + length1;
      sequence.matchLength -= length1;
      match = prefixStart;
    }
  }
  ZSTD_safecopy(op, oend_w, match, sequence.matchLength, ZSTD_overlap_src_before_dst);
  return sequenceLength;
}

c_pp "static size_t ZSTD_execSequenceEndSplitLitBuffer(BYTE *, BYTE *const, const BYTE *const, seq_t, const BYTE **, const BYTE *const, const BYTE *const, const BYTE *const, const BYTE *const) __attribute__((noinline));"
c_fn static size_t ZSTD_execSequenceEndSplitLitBuffer(BYTE * op, BYTE *const oend, const BYTE *const oend_w, seq_t sequence, const BYTE * * litPtr, const BYTE *const litLimit, const BYTE *const prefixStart, const BYTE *const virtualStart, const BYTE *const dictEnd) {
  BYTE *const oLitEnd = op + sequence.litLength;
  const size_t sequenceLength = sequence.litLength + sequence.matchLength;
  const BYTE *const iLitEnd = *litPtr + sequence.litLength;
  const BYTE * match = oLitEnd - sequence.offset;
  do {
    if (sequenceLength > (size_t)(oend - op)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("last match must fit within dstBuffer");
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
    if (sequence.litLength > (size_t)(litLimit - *litPtr)) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("try to read beyond literal buffer");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_corruption_detected);
    }
  } while (0);
  ((void)0);
  ((void)0);
  do {
    if (op + sequenceLength > iLitEnd) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("output should not catch up to and overwrite literal buffer");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_dstSize_tooSmall);
    }
  } while (0);
  ZSTD_safecopyDstBeforeSrc(op, *litPtr, sequence.litLength);
  op = oLitEnd;
  *litPtr = iLitEnd;
  if (sequence.offset > (size_t)(oLitEnd - prefixStart)) {
    do {
      if (sequence.offset > (size_t)(oLitEnd - virtualStart)) {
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
    match = dictEnd - (prefixStart - match);
    if (match + sequence.matchLength <= dictEnd) {
      __builtin_memmove((oLitEnd), (match), (sequence.matchLength));
      return sequenceLength;
    }
    {
      const size_t length1 = (size_t)(dictEnd - match);
      __builtin_memmove((oLitEnd), (match), (length1));
      op = oLitEnd + length1;
      sequence.matchLength -= length1;
      match = prefixStart;
    }
  }
  ZSTD_safecopy(op, oend_w, match, sequence.matchLength, ZSTD_overlap_src_before_dst);
  return sequenceLength;
}

c_pp "static inline size_t ZSTD_execSequence(BYTE *, BYTE *const, seq_t, const BYTE **, const BYTE *const, const BYTE *const, const BYTE *const, const BYTE *const) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_execSequence(BYTE * op, BYTE *const oend, seq_t sequence, const BYTE * * litPtr, const BYTE *const litLimit, const BYTE *const prefixStart, const BYTE *const virtualStart, const BYTE *const dictEnd) {
  BYTE *const oLitEnd = op + sequence.litLength;
  const size_t sequenceLength = sequence.litLength + sequence.matchLength;
  BYTE *const oMatchEnd = op + sequenceLength;
  BYTE *const oend_w = oend - 32;
  const BYTE *const iLitEnd = *litPtr + sequence.litLength;
  const BYTE * match = oLitEnd - sequence.offset;
  ((void)0);
  ((void)0);
  if ((__builtin_expect((iLitEnd > litLimit || oMatchEnd > oend_w || (MEM_32bits() && (size_t)(oend - op) < sequenceLength + 32)), 0)))
    return ZSTD_execSequenceEnd(op, oend, sequence, litPtr, litLimit, prefixStart, virtualStart, dictEnd);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ZSTD_copy16(op, (*litPtr));
  if ((__builtin_expect((sequence.litLength > 16), 0))) {
    ZSTD_wildcopy(op + 16, (*litPtr) + 16, sequence.litLength - 16, ZSTD_no_overlap);
  }
  op = oLitEnd;
  *litPtr = iLitEnd;
  if (sequence.offset > (size_t)(oLitEnd - prefixStart)) {
    do {
      if ((__builtin_expect((sequence.offset > (size_t)(oLitEnd - virtualStart)), 0))) {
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
    match = dictEnd + (match - prefixStart);
    if (match + sequence.matchLength <= dictEnd) {
      __builtin_memmove((oLitEnd), (match), (sequence.matchLength));
      return sequenceLength;
    }
    {
      const size_t length1 = (size_t)(dictEnd - match);
      __builtin_memmove((oLitEnd), (match), (length1));
      op = oLitEnd + length1;
      sequence.matchLength -= length1;
      match = prefixStart;
    }
  }
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  if ((__builtin_expect((sequence.offset >= 16), 1))) {
    ZSTD_wildcopy(op, match, sequence.matchLength, ZSTD_no_overlap);
    return sequenceLength;
  }
  ((void)0);
  ZSTD_overlapCopy8(&op, &match, sequence.offset);
  if (sequence.matchLength > 8) {
    ((void)0);
    ZSTD_wildcopy(op, match, sequence.matchLength - 8, ZSTD_overlap_src_before_dst);
  }
  return sequenceLength;
}

c_pp "static inline size_t ZSTD_execSequenceSplitLitBuffer(BYTE *, BYTE *const, const BYTE *const, seq_t, const BYTE **, const BYTE *const, const BYTE *const, const BYTE *const, const BYTE *const) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_execSequenceSplitLitBuffer(BYTE * op, BYTE *const oend, const BYTE *const oend_w, seq_t sequence, const BYTE * * litPtr, const BYTE *const litLimit, const BYTE *const prefixStart, const BYTE *const virtualStart, const BYTE *const dictEnd) {
  BYTE *const oLitEnd = op + sequence.litLength;
  const size_t sequenceLength = sequence.litLength + sequence.matchLength;
  BYTE *const oMatchEnd = op + sequenceLength;
  const BYTE *const iLitEnd = *litPtr + sequence.litLength;
  const BYTE * match = oLitEnd - sequence.offset;
  ((void)0);
  ((void)0);
  if ((__builtin_expect((iLitEnd > litLimit || oMatchEnd > oend_w || (MEM_32bits() && (size_t)(oend - op) < sequenceLength + 32)), 0)))
    return ZSTD_execSequenceEndSplitLitBuffer(op, oend, oend_w, sequence, litPtr, litLimit, prefixStart, virtualStart, dictEnd);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ZSTD_copy16(op, (*litPtr));
  if ((__builtin_expect((sequence.litLength > 16), 0))) {
    ZSTD_wildcopy(op + 16, (*litPtr) + 16, sequence.litLength - 16, ZSTD_no_overlap);
  }
  op = oLitEnd;
  *litPtr = iLitEnd;
  if (sequence.offset > (size_t)(oLitEnd - prefixStart)) {
    do {
      if ((__builtin_expect((sequence.offset > (size_t)(oLitEnd - virtualStart)), 0))) {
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
    match = dictEnd + (match - prefixStart);
    if (match + sequence.matchLength <= dictEnd) {
      __builtin_memmove((oLitEnd), (match), (sequence.matchLength));
      return sequenceLength;
    }
    {
      const size_t length1 = (size_t)(dictEnd - match);
      __builtin_memmove((oLitEnd), (match), (length1));
      op = oLitEnd + length1;
      sequence.matchLength -= length1;
      match = prefixStart;
    }
  }
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  if ((__builtin_expect((sequence.offset >= 16), 1))) {
    ZSTD_wildcopy(op, match, sequence.matchLength, ZSTD_no_overlap);
    return sequenceLength;
  }
  ((void)0);
  ZSTD_overlapCopy8(&op, &match, sequence.offset);
  if (sequence.matchLength > 8) {
    ((void)0);
    ZSTD_wildcopy(op, match, sequence.matchLength - 8, ZSTD_overlap_src_before_dst);
  }
  return sequenceLength;
}

c_pp "static inline void ZSTD_initFseState(ZSTD_fseState *, BIT_DStream_t *, const ZSTD_seqSymbol *) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_initFseState(ZSTD_fseState * DStatePtr, BIT_DStream_t * bitD, const ZSTD_seqSymbol * dt) {
  const void * ptr = dt;
  const ZSTD_seqSymbol_header *const DTableH = (const ZSTD_seqSymbol_header *)ptr;
  const size_t state = BIT_readBits(bitD, DTableH->tableLog);
  do {
  } while (0);
  BIT_reloadDStream(bitD);
  DStatePtr->table = dt + 1;
  DStatePtr->statePtr = DStatePtr->table + state;
}

c_pp "static inline void ZSTD_updateFseStateWithDInfo(ZSTD_fseState *, BIT_DStream_t *, U16, U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_updateFseStateWithDInfo(ZSTD_fseState * DStatePtr, BIT_DStream_t * bitD, U16 nextState, U32 nbBits) {
  const size_t lowBits = BIT_readBits(bitD, nbBits);
  DStatePtr->statePtr = DStatePtr->table + nextState + lowBits;
}

c_typedef enum { ZSTD_lo_isRegularOffset, ZSTD_lo_isLongOffset = 1 } ZSTD_longOffset_e;

c_pp "static inline seq_t ZSTD_decodeSequence(seqState_t *, const ZSTD_longOffset_e, const int) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline seq_t ZSTD_decodeSequence(seqState_t * seqState, const ZSTD_longOffset_e longOffsets, const int isLastSeq) {
  seq_t seq;
  const ZSTD_seqSymbol *const llDInfo = seqState->stateLL.statePtr;
  const ZSTD_seqSymbol *const mlDInfo = seqState->stateML.statePtr;
  const ZSTD_seqSymbol *const ofDInfo = seqState->stateOffb.statePtr;
  seq.matchLength = mlDInfo->baseValue;
  seq.litLength = llDInfo->baseValue;
  {
    const U32 ofBase = ofDInfo->baseValue;
    const BYTE llBits = llDInfo->nbAdditionalBits;
    const BYTE mlBits = mlDInfo->nbAdditionalBits;
    const BYTE ofBits = ofDInfo->nbAdditionalBits;
    const BYTE totalBits = llBits + mlBits + ofBits;
    ((void)0);
    ((void)0);
    ((void)0);
    {
      size_t offset;
      if (ofBits > 1) {
        (void)(sizeof(char [1]));
        (void)(sizeof(char [1]));
        (void)(sizeof(char [1]));
        (void)(sizeof(char [1]));
        if (MEM_32bits() && longOffsets && (ofBits >= 25)) {
          const U32 extraBits = (30 > 25 ? 30 - 25 : 0);
          offset = ofBase + (BIT_readBitsFast(&seqState->DStream, ofBits - extraBits) << extraBits);
          BIT_reloadDStream(&seqState->DStream);
          offset += BIT_readBitsFast(&seqState->DStream, extraBits);
        } else {
          offset = ofBase + BIT_readBitsFast(&seqState->DStream, ofBits);
          if (MEM_32bits())
            BIT_reloadDStream(&seqState->DStream);
        }
        seqState->prevOffset[2] = seqState->prevOffset[1];
        seqState->prevOffset[1] = seqState->prevOffset[0];
        seqState->prevOffset[0] = offset;
      } else {
        const U32 ll0 = (llDInfo->baseValue == 0);
        if ((__builtin_expect(((ofBits == 0)), 1))) {
          offset = seqState->prevOffset[ll0];
          seqState->prevOffset[1] = seqState->prevOffset[!ll0];
          seqState->prevOffset[0] = offset;
        } else {
          offset = ofBase + ll0 + BIT_readBitsFast(&seqState->DStream, 1);
          {
            size_t temp = (offset == 3) ? seqState->prevOffset[0] - 1 : seqState->prevOffset[offset];
            temp -= !temp;
            if (offset != 1)
              seqState->prevOffset[2] = seqState->prevOffset[1];
            seqState->prevOffset[1] = seqState->prevOffset[0];
            seqState->prevOffset[0] = offset = temp;
          }
        }
      }
      seq.offset = offset;
    }
    if (mlBits > 0)
      seq.matchLength += BIT_readBitsFast(&seqState->DStream, mlBits);
    if (MEM_32bits() && (mlBits + llBits >= 25 - (30 > 25 ? 30 - 25 : 0)))
      BIT_reloadDStream(&seqState->DStream);
    if (MEM_64bits() && (__builtin_expect((totalBits >= 57 - (9 + 9 + 8)), 0)))
      BIT_reloadDStream(&seqState->DStream);
    (void)(sizeof(char [1]));
    if (llBits > 0)
      seq.litLength += BIT_readBitsFast(&seqState->DStream, llBits);
    if (MEM_32bits())
      BIT_reloadDStream(&seqState->DStream);
    do {
    } while (0);
    if (!isLastSeq) {
      ZSTD_updateFseStateWithDInfo(&seqState->stateLL, &seqState->DStream, llDInfo->nextState, llDInfo->nbBits);
      ZSTD_updateFseStateWithDInfo(&seqState->stateML, &seqState->DStream, mlDInfo->nextState, mlDInfo->nbBits);
      if (MEM_32bits())
        BIT_reloadDStream(&seqState->DStream);
      ZSTD_updateFseStateWithDInfo(&seqState->stateOffb, &seqState->DStream, ofDInfo->nextState, ofDInfo->nbBits);
      BIT_reloadDStream(&seqState->DStream);
    }
  }
  return seq;
}

c_pp "static inline size_t ZSTD_decompressSequences_bodySplitLitBuffer(ZSTD_DCtx *, void *, size_t, const void *, size_t, int, const ZSTD_longOffset_e) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_decompressSequences_bodySplitLitBuffer(ZSTD_DCtx * dctx, void * dst, size_t maxDstSize, const void * seqStart, size_t seqSize, int nbSeq, const ZSTD_longOffset_e isLongOffset) {
  BYTE *const ostart = (BYTE *)dst;
  BYTE *const oend = (BYTE *)ZSTD_maybeNullPtrAdd(ostart, (ptrdiff_t)maxDstSize);
  BYTE * op = ostart;
  const BYTE * litPtr = dctx->litPtr;
  const BYTE * litBufferEnd = dctx->litBufferEnd;
  const BYTE *const prefixStart = (const BYTE *)(dctx->prefixStart);
  const BYTE *const vBase = (const BYTE *)(dctx->virtualStart);
  const BYTE *const dictEnd = (const BYTE *)(dctx->dictEnd);
  do {
  } while (0);
  if (nbSeq) {
    seqState_t seqState;
    dctx->fseEntropy = 1;
    {
      U32 i;
      for (i = 0; i < 3; i++)
        seqState.prevOffset[i] = dctx->entropy.rep[i];
    }
    do {
      if (ERR_isError(BIT_initDStream(&seqState.DStream, seqStart, seqSize))) {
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
    ZSTD_initFseState(&seqState.stateLL, &seqState.DStream, dctx->LLTptr);
    ZSTD_initFseState(&seqState.stateOffb, &seqState.DStream, dctx->OFTptr);
    ZSTD_initFseState(&seqState.stateML, &seqState.DStream, dctx->MLTptr);
    ((void)0);
    (void)(sizeof(char [1]));
    {
      seq_t sequence = { 0, 0, 0 };
      __asm__(".p2align 6" :  : );
      for (; nbSeq; nbSeq.-) {
        sequence = ZSTD_decodeSequence(&seqState, isLongOffset, nbSeq == 1);
        if (litPtr + sequence.litLength > dctx->litBufferEnd)
          break;
        {
          const size_t oneSeqSize = ZSTD_execSequenceSplitLitBuffer(op, oend, litPtr + sequence.litLength - 32, sequence, &litPtr, litBufferEnd, prefixStart, vBase, dictEnd);
          if ((__builtin_expect((ERR_isError(oneSeqSize)), 0)))
            return oneSeqSize;
          do {
          } while (0);
          op += oneSeqSize;
        }
      }
      do {
      } while (0);
      if (nbSeq > 0) {
        const size_t leftoverLit = (size_t)(dctx->litBufferEnd - litPtr);
        ((void)0);
        do {
        } while (0);
        if (leftoverLit) {
          do {
            if (leftoverLit > (size_t)(oend - op)) {
              do {
              } while (0);
              do {
                if (0) {
                  _force_has_format_string("remaining lit must fit within dstBuffer");
                }
              } while (0);
              do {
              } while (0);
              do {
              } while (0);
              return ((size_t)-ZSTD_error_dstSize_tooSmall);
            }
          } while (0);
          ZSTD_safecopyDstBeforeSrc(op, litPtr, leftoverLit);
          sequence.litLength -= leftoverLit;
          op += leftoverLit;
        }
        litPtr = dctx->litExtraBuffer;
        litBufferEnd = dctx->litExtraBuffer + (((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10))))));
        dctx->litBufferLocation = ZSTD_not_in_dst;
        {
          const size_t oneSeqSize = ZSTD_execSequence(op, oend, sequence, &litPtr, litBufferEnd, prefixStart, vBase, dictEnd);
          if ((__builtin_expect((ERR_isError(oneSeqSize)), 0)))
            return oneSeqSize;
          do {
          } while (0);
          op += oneSeqSize;
        }
        nbSeq.-;
      }
    }
    if (nbSeq > 0) {
      __asm__(".p2align 6" :  : );
      __asm__("nop" :  : );
      __asm__(".p2align 4" :  : );
      __asm__("nop" :  : );
      __asm__(".p2align 3" :  : );
      for (; nbSeq; nbSeq.-) {
        const seq_t sequence = ZSTD_decodeSequence(&seqState, isLongOffset, nbSeq == 1);
        const size_t oneSeqSize = ZSTD_execSequence(op, oend, sequence, &litPtr, litBufferEnd, prefixStart, vBase, dictEnd);
        if ((__builtin_expect((ERR_isError(oneSeqSize)), 0)))
          return oneSeqSize;
        do {
        } while (0);
        op += oneSeqSize;
      }
    }
    do {
    } while (0);
    do {
      if (nbSeq) {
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
    do {
    } while (0);
    do {
      if (!BIT_endOfDStream(&seqState.DStream)) {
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
    {
      U32 i;
      for (i = 0; i < 3; i++)
        dctx->entropy.rep[i] = (U32)(seqState.prevOffset[i]);
    }
  }
  if (dctx->litBufferLocation == ZSTD_split) {
    const size_t lastLLSize = (size_t)(litBufferEnd - litPtr);
    do {
    } while (0);
    do {
      if (lastLLSize > (size_t)(oend - op)) {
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
    if (op != 0) {
      __builtin_memmove((op), (litPtr), (lastLLSize));
      op += lastLLSize;
    }
    litPtr = dctx->litExtraBuffer;
    litBufferEnd = dctx->litExtraBuffer + (((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10))))));
    dctx->litBufferLocation = ZSTD_not_in_dst;
  }
  {
    const size_t lastLLSize = (size_t)(litBufferEnd - litPtr);
    do {
    } while (0);
    do {
      if (lastLLSize > (size_t)(oend - op)) {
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
    if (op != 0) {
      __builtin_memcpy((op), (litPtr), (lastLLSize));
      op += lastLLSize;
    }
  }
  do {
  } while (0);
  return (size_t)(op - ostart);
}

c_pp "static inline size_t ZSTD_decompressSequences_body(ZSTD_DCtx *, void *, size_t, const void *, size_t, int, const ZSTD_longOffset_e) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_decompressSequences_body(ZSTD_DCtx * dctx, void * dst, size_t maxDstSize, const void * seqStart, size_t seqSize, int nbSeq, const ZSTD_longOffset_e isLongOffset) {
  BYTE *const ostart = (BYTE *)dst;
  BYTE *const oend = (dctx->litBufferLocation == ZSTD_not_in_dst) ? (BYTE *)ZSTD_maybeNullPtrAdd(ostart, (ptrdiff_t)maxDstSize) : dctx->litBuffer;
  BYTE * op = ostart;
  const BYTE * litPtr = dctx->litPtr;
  const BYTE *const litEnd = litPtr + dctx->litSize;
  const BYTE *const prefixStart = (const BYTE *)(dctx->prefixStart);
  const BYTE *const vBase = (const BYTE *)(dctx->virtualStart);
  const BYTE *const dictEnd = (const BYTE *)(dctx->dictEnd);
  do {
  } while (0);
  if (nbSeq) {
    seqState_t seqState;
    dctx->fseEntropy = 1;
    {
      U32 i;
      for (i = 0; i < 3; i++)
        seqState.prevOffset[i] = dctx->entropy.rep[i];
    }
    do {
      if (ERR_isError(BIT_initDStream(&seqState.DStream, seqStart, seqSize))) {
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
    ZSTD_initFseState(&seqState.stateLL, &seqState.DStream, dctx->LLTptr);
    ZSTD_initFseState(&seqState.stateOffb, &seqState.DStream, dctx->OFTptr);
    ZSTD_initFseState(&seqState.stateML, &seqState.DStream, dctx->MLTptr);
    ((void)0);
    __asm__(".p2align 6" :  : );
    __asm__("nop" :  : );
    __asm__(".p2align 4" :  : );
    __asm__("nop" :  : );
    __asm__(".p2align 3" :  : );
    for (; nbSeq; nbSeq.-) {
      const seq_t sequence = ZSTD_decodeSequence(&seqState, isLongOffset, nbSeq == 1);
      const size_t oneSeqSize = ZSTD_execSequence(op, oend, sequence, &litPtr, litEnd, prefixStart, vBase, dictEnd);
      if ((__builtin_expect((ERR_isError(oneSeqSize)), 0)))
        return oneSeqSize;
      do {
      } while (0);
      op += oneSeqSize;
    }
    ((void)0);
    do {
      if (!BIT_endOfDStream(&seqState.DStream)) {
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
    {
      U32 i;
      for (i = 0; i < 3; i++)
        dctx->entropy.rep[i] = (U32)(seqState.prevOffset[i]);
    }
  }
  {
    const size_t lastLLSize = (size_t)(litEnd - litPtr);
    do {
    } while (0);
    do {
      if (lastLLSize > (size_t)(oend - op)) {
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
    if (op != 0) {
      __builtin_memcpy((op), (litPtr), (lastLLSize));
      op += lastLLSize;
    }
  }
  do {
  } while (0);
  return (size_t)(op - ostart);
}

c_fn static size_t ZSTD_decompressSequences_default(ZSTD_DCtx * dctx, void * dst, size_t maxDstSize, const void * seqStart, size_t seqSize, int nbSeq, const ZSTD_longOffset_e isLongOffset) {
  return ZSTD_decompressSequences_body(dctx, dst, maxDstSize, seqStart, seqSize, nbSeq, isLongOffset);
}

c_fn static size_t ZSTD_decompressSequencesSplitLitBuffer_default(ZSTD_DCtx * dctx, void * dst, size_t maxDstSize, const void * seqStart, size_t seqSize, int nbSeq, const ZSTD_longOffset_e isLongOffset) {
  return ZSTD_decompressSequences_bodySplitLitBuffer(dctx, dst, maxDstSize, seqStart, seqSize, nbSeq, isLongOffset);
}

c_pp "static inline size_t ZSTD_prefetchMatch(size_t, const seq_t, const BYTE *const, const BYTE *const) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_prefetchMatch(size_t prefetchPos, const seq_t sequence, const BYTE *const prefixStart, const BYTE *const dictEnd) {
  prefetchPos += sequence.litLength;
  {
    const BYTE *const matchBase = (sequence.offset > prefetchPos) ? dictEnd : prefixStart;
    const BYTE *const match = (const BYTE *)ZSTD_wrappedPtrSub(ZSTD_wrappedPtrAdd(matchBase, (ptrdiff_t)prefetchPos), (ptrdiff_t)sequence.offset);
    __builtin_prefetch((match), 0, 3);
    __builtin_prefetch((ZSTD_wrappedPtrAdd(match, 64)), 0, 3);
  }
  return prefetchPos + sequence.matchLength;
}

c_pp "static inline size_t ZSTD_decompressSequencesLong_body(ZSTD_DCtx *, void *, size_t, const void *, size_t, int, const ZSTD_longOffset_e) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_decompressSequencesLong_body(ZSTD_DCtx * dctx, void * dst, size_t maxDstSize, const void * seqStart, size_t seqSize, int nbSeq, const ZSTD_longOffset_e isLongOffset) {
  BYTE *const ostart = (BYTE *)dst;
  BYTE *const oend = (dctx->litBufferLocation == ZSTD_in_dst) ? dctx->litBuffer : (BYTE *)ZSTD_maybeNullPtrAdd(ostart, (ptrdiff_t)maxDstSize);
  BYTE * op = ostart;
  const BYTE * litPtr = dctx->litPtr;
  const BYTE * litBufferEnd = dctx->litBufferEnd;
  const BYTE *const prefixStart = (const BYTE *)(dctx->prefixStart);
  const BYTE *const dictStart = (const BYTE *)(dctx->virtualStart);
  const BYTE *const dictEnd = (const BYTE *)(dctx->dictEnd);
  if (nbSeq) {
    seq_t sequences[8];
    const int seqAdvance = ((nbSeq) < (8) ? (nbSeq) : (8));
    seqState_t seqState;
    int seqNb;
    size_t prefetchPos = (size_t)(op - prefixStart);
    dctx->fseEntropy = 1;
    {
      int i;
      for (i = 0; i < 3; i++)
        seqState.prevOffset[i] = dctx->entropy.rep[i];
    }
    ((void)0);
    do {
      if (ERR_isError(BIT_initDStream(&seqState.DStream, seqStart, seqSize))) {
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
    ZSTD_initFseState(&seqState.stateLL, &seqState.DStream, dctx->LLTptr);
    ZSTD_initFseState(&seqState.stateOffb, &seqState.DStream, dctx->OFTptr);
    ZSTD_initFseState(&seqState.stateML, &seqState.DStream, dctx->MLTptr);
    for (seqNb = 0; seqNb < seqAdvance; seqNb++) {
      const seq_t sequence = ZSTD_decodeSequence(&seqState, isLongOffset, seqNb == nbSeq - 1);
      prefetchPos = ZSTD_prefetchMatch(prefetchPos, sequence, prefixStart, dictEnd);
      sequences[seqNb] = sequence;
    }
    for (; seqNb < nbSeq; seqNb++) {
      seq_t sequence = ZSTD_decodeSequence(&seqState, isLongOffset, seqNb == nbSeq - 1);
      if (dctx->litBufferLocation == ZSTD_split && litPtr + sequences[(seqNb - 8) & (8 - 1)].litLength > dctx->litBufferEnd) {
        const size_t leftoverLit = (size_t)(dctx->litBufferEnd - litPtr);
        ((void)0);
        if (leftoverLit) {
          do {
            if (leftoverLit > (size_t)(oend - op)) {
              do {
              } while (0);
              do {
                if (0) {
                  _force_has_format_string("remaining lit must fit within dstBuffer");
                }
              } while (0);
              do {
              } while (0);
              do {
              } while (0);
              return ((size_t)-ZSTD_error_dstSize_tooSmall);
            }
          } while (0);
          ZSTD_safecopyDstBeforeSrc(op, litPtr, leftoverLit);
          sequences[(seqNb - 8) & (8 - 1)].litLength -= leftoverLit;
          op += leftoverLit;
        }
        litPtr = dctx->litExtraBuffer;
        litBufferEnd = dctx->litExtraBuffer + (((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10))))));
        dctx->litBufferLocation = ZSTD_not_in_dst;
        {
          const size_t oneSeqSize = ZSTD_execSequence(op, oend, sequences[(seqNb - 8) & (8 - 1)], &litPtr, litBufferEnd, prefixStart, dictStart, dictEnd);
          if (ERR_isError(oneSeqSize))
            return oneSeqSize;
          prefetchPos = ZSTD_prefetchMatch(prefetchPos, sequence, prefixStart, dictEnd);
          sequences[seqNb & (8 - 1)] = sequence;
          op += oneSeqSize;
        }
      } else {
        const size_t oneSeqSize = dctx->litBufferLocation == ZSTD_split ? ZSTD_execSequenceSplitLitBuffer(op, oend, litPtr + sequences[(seqNb - 8) & (8 - 1)].litLength - 32, sequences[(seqNb - 8) & (8 - 1)], &litPtr, litBufferEnd, prefixStart, dictStart, dictEnd) : ZSTD_execSequence(op, oend, sequences[(seqNb - 8) & (8 - 1)], &litPtr, litBufferEnd, prefixStart, dictStart, dictEnd);
        if (ERR_isError(oneSeqSize))
          return oneSeqSize;
        prefetchPos = ZSTD_prefetchMatch(prefetchPos, sequence, prefixStart, dictEnd);
        sequences[seqNb & (8 - 1)] = sequence;
        op += oneSeqSize;
      }
    }
    do {
      if (!BIT_endOfDStream(&seqState.DStream)) {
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
    seqNb -= seqAdvance;
    for (; seqNb < nbSeq; seqNb++) {
      seq_t * sequence = &(sequences[seqNb & (8 - 1)]);
      if (dctx->litBufferLocation == ZSTD_split && litPtr + sequence->litLength > dctx->litBufferEnd) {
        const size_t leftoverLit = (size_t)(dctx->litBufferEnd - litPtr);
        ((void)0);
        if (leftoverLit) {
          do {
            if (leftoverLit > (size_t)(oend - op)) {
              do {
              } while (0);
              do {
                if (0) {
                  _force_has_format_string("remaining lit must fit within dstBuffer");
                }
              } while (0);
              do {
              } while (0);
              do {
              } while (0);
              return ((size_t)-ZSTD_error_dstSize_tooSmall);
            }
          } while (0);
          ZSTD_safecopyDstBeforeSrc(op, litPtr, leftoverLit);
          sequence->litLength -= leftoverLit;
          op += leftoverLit;
        }
        litPtr = dctx->litExtraBuffer;
        litBufferEnd = dctx->litExtraBuffer + (((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10))))));
        dctx->litBufferLocation = ZSTD_not_in_dst;
        {
          const size_t oneSeqSize = ZSTD_execSequence(op, oend, *sequence, &litPtr, litBufferEnd, prefixStart, dictStart, dictEnd);
          if (ERR_isError(oneSeqSize))
            return oneSeqSize;
          op += oneSeqSize;
        }
      } else {
        const size_t oneSeqSize = dctx->litBufferLocation == ZSTD_split ? ZSTD_execSequenceSplitLitBuffer(op, oend, litPtr + sequence->litLength - 32, *sequence, &litPtr, litBufferEnd, prefixStart, dictStart, dictEnd) : ZSTD_execSequence(op, oend, *sequence, &litPtr, litBufferEnd, prefixStart, dictStart, dictEnd);
        if (ERR_isError(oneSeqSize))
          return oneSeqSize;
        op += oneSeqSize;
      }
    }
    {
      U32 i;
      for (i = 0; i < 3; i++)
        dctx->entropy.rep[i] = (U32)(seqState.prevOffset[i]);
    }
  }
  if (dctx->litBufferLocation == ZSTD_split) {
    const size_t lastLLSize = (size_t)(litBufferEnd - litPtr);
    ((void)0);
    do {
      if (lastLLSize > (size_t)(oend - op)) {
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
    if (op != 0) {
      __builtin_memmove((op), (litPtr), (lastLLSize));
      op += lastLLSize;
    }
    litPtr = dctx->litExtraBuffer;
    litBufferEnd = dctx->litExtraBuffer + (((64) > ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10)))) ? (64) : ((((1 << 16)) < ((128 << 10)) ? ((1 << 16)) : ((128 << 10))))));
  }
  {
    const size_t lastLLSize = (size_t)(litBufferEnd - litPtr);
    ((void)0);
    do {
      if (lastLLSize > (size_t)(oend - op)) {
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
    if (op != 0) {
      __builtin_memmove((op), (litPtr), (lastLLSize));
      op += lastLLSize;
    }
  }
  return (size_t)(op - ostart);
}

c_fn static size_t ZSTD_decompressSequencesLong_default(ZSTD_DCtx * dctx, void * dst, size_t maxDstSize, const void * seqStart, size_t seqSize, int nbSeq, const ZSTD_longOffset_e isLongOffset) {
  return ZSTD_decompressSequencesLong_body(dctx, dst, maxDstSize, seqStart, seqSize, nbSeq, isLongOffset);
}

c_pp "static size_t ZSTD_decompressSequences_bmi2(ZSTD_DCtx *, void *, size_t, const void *, size_t, int, const ZSTD_longOffset_e) __attribute__((target(\"lzcnt,bmi,bmi2\")));"
c_fn static size_t ZSTD_decompressSequences_bmi2(ZSTD_DCtx * dctx, void * dst, size_t maxDstSize, const void * seqStart, size_t seqSize, int nbSeq, const ZSTD_longOffset_e isLongOffset) {
  return ZSTD_decompressSequences_body(dctx, dst, maxDstSize, seqStart, seqSize, nbSeq, isLongOffset);
}

c_pp "static size_t ZSTD_decompressSequencesSplitLitBuffer_bmi2(ZSTD_DCtx *, void *, size_t, const void *, size_t, int, const ZSTD_longOffset_e) __attribute__((target(\"lzcnt,bmi,bmi2\")));"
c_fn static size_t ZSTD_decompressSequencesSplitLitBuffer_bmi2(ZSTD_DCtx * dctx, void * dst, size_t maxDstSize, const void * seqStart, size_t seqSize, int nbSeq, const ZSTD_longOffset_e isLongOffset) {
  return ZSTD_decompressSequences_bodySplitLitBuffer(dctx, dst, maxDstSize, seqStart, seqSize, nbSeq, isLongOffset);
}

c_pp "static size_t ZSTD_decompressSequencesLong_bmi2(ZSTD_DCtx *, void *, size_t, const void *, size_t, int, const ZSTD_longOffset_e) __attribute__((target(\"lzcnt,bmi,bmi2\")));"
c_fn static size_t ZSTD_decompressSequencesLong_bmi2(ZSTD_DCtx * dctx, void * dst, size_t maxDstSize, const void * seqStart, size_t seqSize, int nbSeq, const ZSTD_longOffset_e isLongOffset) {
  return ZSTD_decompressSequencesLong_body(dctx, dst, maxDstSize, seqStart, seqSize, nbSeq, isLongOffset);
}

c_fn static size_t ZSTD_decompressSequences(ZSTD_DCtx * dctx, void * dst, size_t maxDstSize, const void * seqStart, size_t seqSize, int nbSeq, const ZSTD_longOffset_e isLongOffset) {
  do {
  } while (0);
  if ((ZSTD_DCtx_get_bmi2(dctx))) {
    return ZSTD_decompressSequences_bmi2(dctx, dst, maxDstSize, seqStart, seqSize, nbSeq, isLongOffset);
  }
  return ZSTD_decompressSequences_default(dctx, dst, maxDstSize, seqStart, seqSize, nbSeq, isLongOffset);
}

c_fn static size_t ZSTD_decompressSequencesSplitLitBuffer(ZSTD_DCtx * dctx, void * dst, size_t maxDstSize, const void * seqStart, size_t seqSize, int nbSeq, const ZSTD_longOffset_e isLongOffset) {
  do {
  } while (0);
  if ((ZSTD_DCtx_get_bmi2(dctx))) {
    return ZSTD_decompressSequencesSplitLitBuffer_bmi2(dctx, dst, maxDstSize, seqStart, seqSize, nbSeq, isLongOffset);
  }
  return ZSTD_decompressSequencesSplitLitBuffer_default(dctx, dst, maxDstSize, seqStart, seqSize, nbSeq, isLongOffset);
}

c_fn static size_t ZSTD_decompressSequencesLong(ZSTD_DCtx * dctx, void * dst, size_t maxDstSize, const void * seqStart, size_t seqSize, int nbSeq, const ZSTD_longOffset_e isLongOffset) {
  do {
  } while (0);
  if ((ZSTD_DCtx_get_bmi2(dctx))) {
    return ZSTD_decompressSequencesLong_bmi2(dctx, dst, maxDstSize, seqStart, seqSize, nbSeq, isLongOffset);
  }
  return ZSTD_decompressSequencesLong_default(dctx, dst, maxDstSize, seqStart, seqSize, nbSeq, isLongOffset);
}

c_fn static size_t ZSTD_totalHistorySize(void * curPtr, const void * virtualStart) {
  return (size_t)ZSTD_wrappedPtrDiff((const BYTE *)curPtr, (const BYTE *)virtualStart);
}

c_typedef struct {
  unsigned int longOffsetShare;
  unsigned int maxNbAdditionalBits;
} ZSTD_OffsetInfo;

c_fn static ZSTD_OffsetInfo ZSTD_getOffsetInfo(const ZSTD_seqSymbol * offTable, int nbSeq) {
  ZSTD_OffsetInfo info = { 0, 0 };
  if (nbSeq != 0) {
    const void * ptr = offTable;
    const U32 tableLog = ((const ZSTD_seqSymbol_header *)ptr)[0].tableLog;
    const ZSTD_seqSymbol * table = offTable + 1;
    const U32 max = 1 << tableLog;
    U32 u;
    do {
    } while (0);
    ((void)0);
    for (u = 0; u < max; u++) {
      info.maxNbAdditionalBits = ((info.maxNbAdditionalBits) > (table[u].nbAdditionalBits) ? (info.maxNbAdditionalBits) : (table[u].nbAdditionalBits));
      if (table[u].nbAdditionalBits > 22)
        info.longOffsetShare += 1;
    }
    ((void)0);
    info.longOffsetShare <<= (8 - tableLog);
  }
  return info;
}

c_fn static size_t ZSTD_maxShortOffset(void) {
  if (MEM_64bits()) {
    (void)(sizeof(char [1]));
    return (size_t)-1;
  } else {
    const size_t maxOffbase = ((size_t)1 << (((U32)(MEM_32bits() ? 25 : 57)) + 1)) - 1;
    const size_t maxOffset = maxOffbase - 3;
    ((void)0);
    return maxOffset;
  }
}

c_fn size_t ZSTD_decompressBlock_internal(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize, const streaming_operation streaming) {
  const BYTE * ip = (const BYTE *)src;
  do {
  } while (0);
  do {
    if (srcSize > ZSTD_blockSizeMax(dctx)) {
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
    const size_t litCSize = ZSTD_decodeLiteralsBlock(dctx, src, srcSize, dst, dstCapacity, streaming);
    do {
    } while (0);
    if (ERR_isError(litCSize))
      return litCSize;
    ip += litCSize;
    srcSize -= litCSize;
  }
  {
    const size_t blockSizeMax = ((dstCapacity) < (ZSTD_blockSizeMax(dctx)) ? (dstCapacity) : (ZSTD_blockSizeMax(dctx)));
    const size_t totalHistorySize = ZSTD_totalHistorySize(ZSTD_maybeNullPtrAdd(dst, (ptrdiff_t)blockSizeMax), (const BYTE *)dctx->virtualStart);
    ZSTD_longOffset_e isLongOffset = (ZSTD_longOffset_e)(MEM_32bits() && (totalHistorySize > ZSTD_maxShortOffset()));
    int usePrefetchDecoder = dctx->ddictIsCold;
    int nbSeq;
    const size_t seqHSize = ZSTD_decodeSeqHeaders(dctx, &nbSeq, ip, srcSize);
    if (ERR_isError(seqHSize))
      return seqHSize;
    ip += seqHSize;
    srcSize -= seqHSize;
    do {
      if ((dst == 0 || dstCapacity == 0) && nbSeq > 0) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("NULL not handled");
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
      if (MEM_64bits() && (sizeof(size_t)) == (sizeof(void *)) && (size_t)(-1) - (size_t)dst < (size_t)(1 << 20)) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("invalid dst");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dstSize_tooSmall);
      }
    } while (0);
    if (isLongOffset || (!usePrefetchDecoder && (totalHistorySize > (1U << 24)) && (nbSeq > 8))) {
      const ZSTD_OffsetInfo info = ZSTD_getOffsetInfo(dctx->OFTptr, nbSeq);
      if (isLongOffset && info.maxNbAdditionalBits <= ((U32)(MEM_32bits() ? 25 : 57))) {
        isLongOffset = ZSTD_lo_isRegularOffset;
      }
      if (!usePrefetchDecoder) {
        const U32 minShare = MEM_64bits() ? 7 : 20;
        usePrefetchDecoder = (info.longOffsetShare >= minShare);
      }
    }
    dctx->ddictIsCold = 0;
    if (usePrefetchDecoder) {
      return ZSTD_decompressSequencesLong(dctx, dst, dstCapacity, ip, srcSize, nbSeq, isLongOffset);
    }
    if (dctx->litBufferLocation == ZSTD_split)
      return ZSTD_decompressSequencesSplitLitBuffer(dctx, dst, dstCapacity, ip, srcSize, nbSeq, isLongOffset);
    else
      return ZSTD_decompressSequences(dctx, dst, dstCapacity, ip, srcSize, nbSeq, isLongOffset);
  }
}

c_fn void ZSTD_checkContinuity(ZSTD_DCtx * dctx, const void * dst, size_t dstSize) {
  if (dst != dctx->previousDstEnd && dstSize > 0) {
    dctx->dictEnd = dctx->previousDstEnd;
    dctx->virtualStart = (const char *)dst - ((const char *)(dctx->previousDstEnd) - (const char *)(dctx->prefixStart));
    dctx->prefixStart = dst;
    dctx->previousDstEnd = dst;
  }
  if (dstSize > 0 && dctx->isFrameDecompression && dctx->decodedSize > 0 && dctx->decodedSize >= dctx->fParams.windowSize) {
    const size_t prefixSize = (size_t)((const char *)dctx->previousDstEnd - (const char *)dctx->prefixStart);
    const size_t extDictSize = (size_t)((const char *)dctx->prefixStart - (const char *)dctx->virtualStart);
    const U64 maxExtDictSize = prefixSize < dctx->fParams.windowSize ? dctx->fParams.windowSize - prefixSize : 0;
    dctx->virtualStart = (const char *)dctx->prefixStart - (size_t)(((U64)extDictSize) < (maxExtDictSize) ? ((U64)extDictSize) : (maxExtDictSize));
  }
}

c_fn size_t ZSTD_decompressBlock_deprecated(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize) {
  size_t dSize;
  dctx->isFrameDecompression = 0;
  ZSTD_checkContinuity(dctx, dst, dstCapacity);
  dSize = ZSTD_decompressBlock_internal(dctx, dst, dstCapacity, src, srcSize, not_streaming);
  do {
    const size_t err_code = (dSize);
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
  if (dSize != 0)
    dctx->previousDstEnd = (char *)dst + dSize;
  return dSize;
}

c_fn size_t ZSTD_decompressBlock(ZSTD_DCtx * dctx, void * dst, size_t dstCapacity, const void * src, size_t srcSize) {
  return ZSTD_decompressBlock_deprecated(dctx, dst, dstCapacity, src, srcSize);
}

c_tu_end sourceTU

end Zstd.ZstdDecompressBlock
