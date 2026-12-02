import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zstd.HufCompress

open C99

c_tu_begin sourceTU "lib/compress/huf_compress.c"


c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __int16_t int16_t;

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

c_proto size_t HIST_count_wksp(unsigned int * count, unsigned int * maxSymbolValuePtr, const void * src, size_t srcSize, void * workSpace, size_t workSpaceSize);

c_proto unsigned int HIST_count_simple(unsigned int * count, unsigned int * maxSymbolValuePtr, const void * src, size_t srcSize);

c_proto unsigned int FSE_optimalTableLog(unsigned int maxTableLog, size_t srcSize, unsigned int maxSymbolValue);

c_proto size_t FSE_normalizeCount(short * normalizedCounter, unsigned int tableLog, const unsigned int * count, size_t srcSize, unsigned int maxSymbolValue, unsigned int useLowProbCount);

c_proto size_t FSE_writeNCount(void * buffer, size_t bufferSize, const short * normalizedCounter, unsigned int maxSymbolValue, unsigned int tableLog);

c_typedef unsigned int FSE_CTable;

c_proto size_t FSE_compress_usingCTable(void * dst, size_t dstCapacity, const void * src, size_t srcSize, const FSE_CTable * ct);

c_typedef unsigned int FSE_DTable;

c_proto unsigned int FSE_optimalTableLog_internal(unsigned int maxTableLog, size_t srcSize, unsigned int maxSymbolValue, unsigned int minus);

c_proto size_t FSE_buildCTable_wksp(FSE_CTable * ct, const short * normalizedCounter, unsigned int maxSymbolValue, unsigned int tableLog, void * workSpace, size_t wkspSize);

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

c_proto size_t HUF_compressBound(size_t size);

c_typedef size_t HUF_CElt;

c_enum {
  HUF_flags_bmi2 = (1 << 0),
  HUF_flags_optimalDepth = (1 << 1),
  HUF_flags_preferRepeat = (1 << 2),
  HUF_flags_suspectUncompressible = (1 << 3),
  HUF_flags_disableAsm = (1 << 4),
  HUF_flags_disableFast = (1 << 5)
};

c_proto unsigned int HUF_minTableLog(unsigned int symbolCardinality);

c_proto unsigned int HUF_cardinality(const unsigned int * count, unsigned int maxSymbolValue);

c_proto unsigned int HUF_optimalTableLog(unsigned int maxTableLog, size_t srcSize, unsigned int maxSymbolValue, void * workSpace, size_t wkspSize, HUF_CElt * table, const unsigned int * count, int flags);

c_proto size_t HUF_writeCTable_wksp(void * dst, size_t maxDstSize, const HUF_CElt * CTable, unsigned int maxSymbolValue, unsigned int huffLog, void * workspace, size_t workspaceSize);

c_proto size_t HUF_compress4X_usingCTable(void * dst, size_t dstSize, const void * src, size_t srcSize, const HUF_CElt * CTable, int flags);

c_proto size_t HUF_estimateCompressedSize(const HUF_CElt * CTable, const unsigned int * count, unsigned int maxSymbolValue);

c_proto int HUF_validateCTable(const HUF_CElt * CTable, const unsigned int * count, unsigned int maxSymbolValue);

c_typedef enum { HUF_repeat_none, HUF_repeat_check, HUF_repeat_valid } HUF_repeat;

c_proto size_t HUF_compress4X_repeat(void * dst, size_t dstSize, const void * src, size_t srcSize, unsigned int maxSymbolValue, unsigned int tableLog, void * workSpace, size_t wkspSize, HUF_CElt * hufTable, HUF_repeat * repeat, int flags);

c_proto size_t HUF_buildCTable_wksp(HUF_CElt * tree, const unsigned int * count, U32 maxSymbolValue, U32 maxNbBits, void * workSpace, size_t wkspSize);

c_proto size_t HUF_readStats(BYTE * huffWeight, size_t hwSize, U32 * rankStats, U32 * nbSymbolsPtr, U32 * tableLogPtr, const void * src, size_t srcSize);

c_proto size_t HUF_readCTable(HUF_CElt * CTable, unsigned int * maxSymbolValuePtr, const void * src, size_t srcSize, unsigned int * hasZeroWeights);

c_proto U32 HUF_getNbBitsFromCTable(const HUF_CElt * symbolTable, U32 symbolValue);

c_typedef struct {
  BYTE tableLog;
  BYTE maxSymbolValue;
  BYTE unused[6];
} HUF_CTableHeader;

c_proto HUF_CTableHeader HUF_readCTableHeader(const HUF_CElt * ctable);

c_proto size_t HUF_compress1X_usingCTable(void * dst, size_t dstSize, const void * src, size_t srcSize, const HUF_CElt * CTable, int flags);

c_proto size_t HUF_compress1X_repeat(void * dst, size_t dstSize, const void * src, size_t srcSize, unsigned int maxSymbolValue, unsigned int tableLog, void * workSpace, size_t wkspSize, HUF_CElt * hufTable, HUF_repeat * repeat, int flags);

c_struct nodeElt_s {
  U32 count;
  U16 parent;
  BYTE byte;
  BYTE nbBits;
};

c_typedef struct nodeElt_s nodeElt;

c_fn static void * HUF_alignUpWorkspace(void * workspace, size_t * workspaceSizePtr, size_t align) {
  const size_t mask = align - 1;
  const size_t rem = (size_t)workspace & mask;
  const size_t add = (align - rem) & mask;
  BYTE *const aligned = (BYTE *)workspace + add;
  ((void)0);
  ((void)0);
  if (*workspaceSizePtr >= add) {
    ((void)0);
    ((void)0);
    *workspaceSizePtr -= add;
    return aligned;
  } else {
    *workspaceSizePtr = 0;
    return 0;
  }
}

c_typedef struct {
  FSE_CTable CTable[59];
  U32 scratchBuffer[41];
  unsigned int count[13];
  S16 norm[13];
} HUF_CompressWeightsWksp;

c_fn static size_t HUF_compressWeights(void * dst, size_t dstSize, const void * weightTable, size_t wtSize, void * workspace, size_t workspaceSize) {
  BYTE *const ostart = (BYTE *)dst;
  BYTE * op = ostart;
  BYTE *const oend = ostart + dstSize;
  unsigned int maxSymbolValue = 12;
  U32 tableLog = 6;
  HUF_CompressWeightsWksp * wksp = (HUF_CompressWeightsWksp *)HUF_alignUpWorkspace(workspace, &workspaceSize, (__alignof(U32)));
  if (workspaceSize < (sizeof(HUF_CompressWeightsWksp)))
    return ((size_t)-ZSTD_error_GENERIC);
  if (wtSize <= 1)
    return 0;
  {
    const unsigned int maxCount = HIST_count_simple(wksp->count, &maxSymbolValue, weightTable, wtSize);
    if (maxCount == wtSize)
      return 1;
    if (maxCount == 1)
      return 0;
  }
  tableLog = FSE_optimalTableLog(tableLog, wtSize, maxSymbolValue);
  do {
    const size_t _var_err__ = FSE_normalizeCount(wksp->norm, tableLog, wksp->count, wtSize, maxSymbolValue, 0);
    do {
      if (ERR_isError(_var_err__))
        return _var_err__;
    } while (0);
  } while (0);
  {
    const size_t hSize = FSE_writeNCount(op, (size_t)(oend - op), wksp->norm, maxSymbolValue, tableLog);
    do {
      if (ERR_isError(hSize))
        return hSize;
    } while (0);
    op += hSize;
  }
  do {
    const size_t _var_err__ = FSE_buildCTable_wksp(wksp->CTable, wksp->norm, maxSymbolValue, tableLog, wksp->scratchBuffer, (sizeof((wksp->scratchBuffer))));
    do {
      if (ERR_isError(_var_err__))
        return _var_err__;
    } while (0);
  } while (0);
  {
    const size_t cSize = FSE_compress_usingCTable(op, (size_t)(oend - op), weightTable, wtSize, wksp->CTable);
    do {
      if (ERR_isError(cSize))
        return cSize;
    } while (0);
    if (cSize == 0)
      return 0;
    op += cSize;
  }
  return (size_t)(op - ostart);
}

c_fn static size_t HUF_getNbBits(HUF_CElt elt) {
  return elt & 255;
}

c_fn static size_t HUF_getNbBitsFast(HUF_CElt elt) {
  return elt;
}

c_fn static size_t HUF_getValue(HUF_CElt elt) {
  return elt & ~(size_t)255;
}

c_fn static size_t HUF_getValueFast(HUF_CElt elt) {
  return elt;
}

c_fn static void HUF_setNbBits(HUF_CElt * elt, size_t nbBits) {
  ((void)0);
  *elt = nbBits;
}

c_fn static void HUF_setValue(HUF_CElt * elt, size_t value) {
  const size_t nbBits = HUF_getNbBits(*elt);
  if (nbBits > 0) {
    ((void)0);
    *elt |= value << ((sizeof(HUF_CElt)) * 8 - nbBits);
  }
}

c_fn HUF_CTableHeader HUF_readCTableHeader(const HUF_CElt * ctable) {
  HUF_CTableHeader header;
  __builtin_memcpy((&header), (ctable), ((sizeof((header)))));
  return header;
}

c_fn static void HUF_writeCTableHeader(HUF_CElt * ctable, U32 tableLog, U32 maxSymbolValue) {
  HUF_CTableHeader header;
  (void)(sizeof(char [1]));
  __builtin_memset((&header), (0), ((sizeof((header)))));
  ((void)0);
  header.tableLog = (BYTE)tableLog;
  ((void)0);
  header.maxSymbolValue = (BYTE)maxSymbolValue;
  __builtin_memcpy((ctable), (&header), ((sizeof((header)))));
}

c_typedef struct {
  HUF_CompressWeightsWksp wksp;
  BYTE bitsToWeight[13];
  BYTE huffWeight[255];
} HUF_WriteCTableWksp;

c_fn size_t HUF_writeCTable_wksp(void * dst, size_t maxDstSize, const HUF_CElt * CTable, unsigned int maxSymbolValue, unsigned int huffLog, void * workspace, size_t workspaceSize) {
  const HUF_CElt *const ct = CTable + 1;
  BYTE * op = (BYTE *)dst;
  U32 n;
  HUF_WriteCTableWksp * wksp = (HUF_WriteCTableWksp *)HUF_alignUpWorkspace(workspace, &workspaceSize, (__alignof(U32)));
  (void)(sizeof(char [1]));
  ((void)0);
  ((void)0);
  if (workspaceSize < (sizeof(HUF_WriteCTableWksp)))
    return ((size_t)-ZSTD_error_GENERIC);
  if (maxSymbolValue > 255)
    return ((size_t)-ZSTD_error_maxSymbolValue_tooLarge);
  wksp->bitsToWeight[0] = 0;
  for (n = 1; n < huffLog + 1; n++)
    wksp->bitsToWeight[n] = (BYTE)(huffLog + 1 - n);
  for (n = 0; n < maxSymbolValue; n++)
    wksp->huffWeight[n] = wksp->bitsToWeight[HUF_getNbBits(ct[n])];
  if (maxDstSize < 1)
    return ((size_t)-ZSTD_error_dstSize_tooSmall);
  {
    const size_t hSize = HUF_compressWeights(op + 1, maxDstSize - 1, wksp->huffWeight, maxSymbolValue, &wksp->wksp, (sizeof((wksp->wksp))));
    do {
      if (ERR_isError(hSize))
        return hSize;
    } while (0);
    if ((hSize > 1) & (hSize < maxSymbolValue / 2)) {
      op[0] = (BYTE)hSize;
      return hSize + 1;
    }
  }
  if (maxSymbolValue > (256 - 128))
    return ((size_t)-ZSTD_error_GENERIC);
  if (((maxSymbolValue + 1) / 2) + 1 > maxDstSize)
    return ((size_t)-ZSTD_error_dstSize_tooSmall);
  op[0] = (BYTE)(128 + (maxSymbolValue - 1));
  wksp->huffWeight[maxSymbolValue] = 0;
  for (n = 0; n < maxSymbolValue; n += 2)
    op[(n / 2) + 1] = (BYTE)((wksp->huffWeight[n] << 4) + wksp->huffWeight[n + 1]);
  return ((maxSymbolValue + 1) / 2) + 1;
}

c_fn size_t HUF_readCTable(HUF_CElt * CTable, unsigned int * maxSymbolValuePtr, const void * src, size_t srcSize, unsigned int * hasZeroWeights) {
  BYTE huffWeight[256];
  U32 rankVal[13];
  U32 tableLog = 0;
  U32 nbSymbols = 0;
  HUF_CElt *const ct = CTable + 1;
  const size_t readSize = HUF_readStats(huffWeight, 255 + 1, rankVal, &nbSymbols, &tableLog, src, srcSize);
  do {
    if (ERR_isError(readSize))
      return readSize;
  } while (0);
  *hasZeroWeights = (rankVal[0] > 0);
  if (tableLog > 12)
    return ((size_t)-ZSTD_error_tableLog_tooLarge);
  if (nbSymbols > *maxSymbolValuePtr + 1)
    return ((size_t)-ZSTD_error_maxSymbolValue_tooSmall);
  *maxSymbolValuePtr = nbSymbols - 1;
  HUF_writeCTableHeader(CTable, tableLog, *maxSymbolValuePtr);
  {
    U32 n;
    U32 nextRankStart = 0;
    for (n = 1; n <= tableLog; n++) {
      U32 curr = nextRankStart;
      nextRankStart += (rankVal[n] << (n - 1));
      rankVal[n] = curr;
    }
  }
  {
    U32 n;
    for (n = 0; n < nbSymbols; n++) {
      const U32 w = huffWeight[n];
      HUF_setNbBits(ct + n, (BYTE)(tableLog + 1 - w) & -(w != 0));
    }
  }
  {
    U16 nbPerRank[14] = { 0 };
    U16 valPerRank[14] = { 0 };
    {
      U32 n;
      for (n = 0; n < nbSymbols; n++)
        nbPerRank[HUF_getNbBits(ct[n])]++;
    }
    valPerRank[tableLog + 1] = 0;
    {
      U16 min = 0;
      U32 n;
      for (n = tableLog; n > 0; n.-) {
        valPerRank[n] = min;
        min += nbPerRank[n];
        min >>= 1;
      }
    }
    {
      U32 n;
      for (n = 0; n < nbSymbols; n++)
        HUF_setValue(ct + n, valPerRank[HUF_getNbBits(ct[n])]++);
    }
  }
  return readSize;
}

c_fn U32 HUF_getNbBitsFromCTable(const HUF_CElt * CTable, U32 symbolValue) {
  const HUF_CElt *const ct = CTable + 1;
  ((void)0);
  if (symbolValue > HUF_readCTableHeader(CTable).maxSymbolValue)
    return 0;
  return (U32)HUF_getNbBits(ct[symbolValue]);
}

c_fn static U32 HUF_setMaxHeight(nodeElt * huffNode, U32 lastNonNull, U32 targetNbBits) {
  const U32 largestBits = huffNode[lastNonNull].nbBits;
  if (largestBits <= targetNbBits)
    return largestBits;
  do {
  } while (0);
  {
    int totalCost = 0;
    const U32 baseCost = 1 << (largestBits - targetNbBits);
    int n = (int)lastNonNull;
    while (huffNode[n].nbBits > targetNbBits) {
      totalCost += baseCost - (1 << (largestBits - huffNode[n].nbBits));
      huffNode[n].nbBits = (BYTE)targetNbBits;
      n.-;
    }
    ((void)0);
    while (huffNode[n].nbBits == targetNbBits)
      .-n;
    ((void)0);
    totalCost >>= (largestBits - targetNbBits);
    ((void)0);
    {
      const U32 noSymbol = 4042322160U;
      U32 rankLast[14];
      __builtin_memset((rankLast), (240), ((sizeof((rankLast)))));
      {
        U32 currentNbBits = targetNbBits;
        int pos;
        for (pos = n; pos >= 0; pos.-) {
          if (huffNode[pos].nbBits >= currentNbBits)
            continue;
          currentNbBits = huffNode[pos].nbBits;
          rankLast[targetNbBits - currentNbBits] = (U32)pos;
        }
      }
      while (totalCost > 0) {
        U32 nBitsToDecrease = ZSTD_highbit32((U32)totalCost) + 1;
        ((void)0);
        for (; nBitsToDecrease > 1; nBitsToDecrease.-) {
          const U32 highPos = rankLast[nBitsToDecrease];
          const U32 lowPos = rankLast[nBitsToDecrease - 1];
          if (highPos == noSymbol)
            continue;
          if (lowPos == noSymbol)
            break;
          {
            const U32 highTotal = huffNode[highPos].count;
            const U32 lowTotal = 2 * huffNode[lowPos].count;
            if (highTotal <= lowTotal)
              break;
          }
        }
        ((void)0);
        while ((nBitsToDecrease <= 12) && (rankLast[nBitsToDecrease] == noSymbol))
          nBitsToDecrease++;
        ((void)0);
        totalCost -= 1 << (nBitsToDecrease - 1);
        huffNode[rankLast[nBitsToDecrease]].nbBits++;
        if (rankLast[nBitsToDecrease - 1] == noSymbol)
          rankLast[nBitsToDecrease - 1] = rankLast[nBitsToDecrease];
        if (rankLast[nBitsToDecrease] == 0)
          rankLast[nBitsToDecrease] = noSymbol;
        else {
          rankLast[nBitsToDecrease].-;
          if (huffNode[rankLast[nBitsToDecrease]].nbBits != targetNbBits - nBitsToDecrease)
            rankLast[nBitsToDecrease] = noSymbol;
        }
      }
      while (totalCost < 0) {
        if (rankLast[1] == noSymbol) {
          while (huffNode[n].nbBits == targetNbBits)
            n.-;
          huffNode[n + 1].nbBits.-;
          ((void)0);
          rankLast[1] = (U32)(n + 1);
          totalCost++;
          continue;
        }
        huffNode[rankLast[1] + 1].nbBits.-;
        rankLast[1]++;
        totalCost++;
      }
    }
  }
  return targetNbBits;
}

c_typedef struct {
  U16 base;
  U16 curr;
} rankPos;

c_typedef nodeElt huffNodeTable[512];

c_typedef struct {
  huffNodeTable huffNodeTbl;
  rankPos rankPosition[192];
} HUF_buildCTable_wksp_tables;

c_fn static U32 HUF_getIndex(const U32 count) {
  return (count < (((192 - 1) - 32 - 1) + ZSTD_highbit32(((192 - 1) - 32 - 1)))) ? count : ZSTD_highbit32(count) + ((192 - 1) - 32 - 1);
}

c_fn static void HUF_swapNodes(nodeElt * a, nodeElt * b) {
  nodeElt tmp = *a;
  *a = *b;
  *b = tmp;
}

c_pp "__attribute__((unused))"
c_fn static inline int HUF_isSorted(nodeElt * huffNode, const U32 maxSymbolValue1) {
  U32 i;
  for (i = 1; i < maxSymbolValue1; ++i) {
    if (huffNode[i].count > huffNode[i - 1].count) {
      return 0;
    }
  }
  return 1;
}

c_pp "static inline void HUF_insertionSort(nodeElt *, const int, const int) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void HUF_insertionSort(nodeElt * huffNode, const int low, const int high) {
  int i;
  const int size = high - low + 1;
  huffNode += low;
  for (i = 1; i < size; ++i) {
    const nodeElt key = huffNode[i];
    int j = i - 1;
    while (j >= 0 && huffNode[j].count < key.count) {
      huffNode[j + 1] = huffNode[j];
      j.-;
    }
    huffNode[j + 1] = key;
  }
}

c_fn static int HUF_quickSortPartition(nodeElt * arr, const int low, const int high) {
  const U32 pivot = arr[high].count;
  int i = low - 1;
  int j = low;
  for (; j < high; j++) {
    if (arr[j].count > pivot) {
      i++;
      HUF_swapNodes(&arr[i], &arr[j]);
    }
  }
  HUF_swapNodes(&arr[i + 1], &arr[high]);
  return i + 1;
}

c_fn static void HUF_simpleQuickSort(nodeElt * arr, int low, int high) {
  const int kInsertionSortThreshold = 8;
  if (high - low < kInsertionSortThreshold) {
    HUF_insertionSort(arr, low, high);
    return;
  }
  while (low < high) {
    const int idx = HUF_quickSortPartition(arr, low, high);
    if (idx - low < high - idx) {
      HUF_simpleQuickSort(arr, low, idx - 1);
      low = idx + 1;
    } else {
      HUF_simpleQuickSort(arr, idx + 1, high);
      high = idx - 1;
    }
  }
}

c_fn static void HUF_sort(nodeElt * huffNode, const unsigned int * count, const U32 maxSymbolValue, rankPos * rankPosition) {
  U32 n;
  const U32 maxSymbolValue1 = maxSymbolValue + 1;
  __builtin_memset((rankPosition), (0), ((sizeof((*rankPosition))) * 192));
  for (n = 0; n < maxSymbolValue1; ++n) {
    U32 lowerRank = HUF_getIndex(count[n]);
    ((void)0);
    rankPosition[lowerRank].base++;
  }
  ((void)0);
  for (n = 192 - 1; n > 0; .-n) {
    rankPosition[n - 1].base += rankPosition[n].base;
    rankPosition[n - 1].curr = rankPosition[n - 1].base;
  }
  for (n = 0; n < maxSymbolValue1; ++n) {
    const U32 c = count[n];
    const U32 r = HUF_getIndex(c) + 1;
    const U32 pos = rankPosition[r].curr++;
    ((void)0);
    huffNode[pos].count = c;
    huffNode[pos].byte = (BYTE)n;
  }
  for (n = (((192 - 1) - 32 - 1) + ZSTD_highbit32(((192 - 1) - 32 - 1))); n < 192 - 1; ++n) {
    const int bucketSize = rankPosition[n].curr - rankPosition[n].base;
    const U32 bucketStartIdx = rankPosition[n].base;
    if (bucketSize > 1) {
      ((void)0);
      HUF_simpleQuickSort(huffNode + bucketStartIdx, 0, bucketSize - 1);
    }
  }
  ((void)0);
}

c_fn static int HUF_buildTree(nodeElt * huffNode, U32 maxSymbolValue) {
  nodeElt *const huffNode0 = huffNode - 1;
  int nonNullRank;
  int lowS;
  int lowN;
  int nodeNb = (255 + 1);
  int n;
  int nodeRoot;
  do {
  } while (0);
  nonNullRank = (int)maxSymbolValue;
  while (huffNode[nonNullRank].count == 0)
    nonNullRank.-;
  lowS = nonNullRank;
  nodeRoot = nodeNb + lowS - 1;
  lowN = nodeNb;
  huffNode[nodeNb].count = huffNode[lowS].count + huffNode[lowS - 1].count;
  huffNode[lowS].parent = huffNode[lowS - 1].parent = (U16)nodeNb;
  nodeNb++;
  lowS -= 2;
  for (n = nodeNb; n <= nodeRoot; n++)
    huffNode[n].count = (U32)(1U << 30);
  huffNode0[0].count = (U32)(1U << 31);
  while (nodeNb <= nodeRoot) {
    const int n1 = (huffNode[lowS].count < huffNode[lowN].count) ? lowS.- : lowN++;
    const int n2 = (huffNode[lowS].count < huffNode[lowN].count) ? lowS.- : lowN++;
    huffNode[nodeNb].count = huffNode[n1].count + huffNode[n2].count;
    huffNode[n1].parent = huffNode[n2].parent = (U16)nodeNb;
    nodeNb++;
  }
  huffNode[nodeRoot].nbBits = 0;
  for (n = nodeRoot - 1; n >= (255 + 1); n.-)
    huffNode[n].nbBits = huffNode[huffNode[n].parent].nbBits + 1;
  for (n = 0; n <= nonNullRank; n++)
    huffNode[n].nbBits = huffNode[huffNode[n].parent].nbBits + 1;
  do {
  } while (0);
  return nonNullRank;
}

c_fn static void HUF_buildCTableFromTree(HUF_CElt * CTable, const nodeElt * huffNode, int nonNullRank, U32 maxSymbolValue, U32 maxNbBits) {
  HUF_CElt *const ct = CTable + 1;
  int n;
  U16 nbPerRank[13] = { 0 };
  U16 valPerRank[13] = { 0 };
  const int alphabetSize = (int)(maxSymbolValue + 1);
  for (n = 0; n <= nonNullRank; n++)
    nbPerRank[huffNode[n].nbBits]++;
  {
    U16 min = 0;
    for (n = (int)maxNbBits; n > 0; n.-) {
      valPerRank[n] = min;
      min += nbPerRank[n];
      min >>= 1;
    }
  }
  for (n = 0; n < alphabetSize; n++)
    HUF_setNbBits(ct + huffNode[n].byte, huffNode[n].nbBits);
  for (n = 0; n < alphabetSize; n++)
    HUF_setValue(ct + n, valPerRank[HUF_getNbBits(ct[n])]++);
  HUF_writeCTableHeader(CTable, maxNbBits, maxSymbolValue);
}

c_fn size_t HUF_buildCTable_wksp(HUF_CElt * CTable, const unsigned int * count, U32 maxSymbolValue, U32 maxNbBits, void * workSpace, size_t wkspSize) {
  HUF_buildCTable_wksp_tables *const wksp_tables = (HUF_buildCTable_wksp_tables *)HUF_alignUpWorkspace(workSpace, &wkspSize, (__alignof(U32)));
  nodeElt *const huffNode0 = wksp_tables->huffNodeTbl;
  nodeElt *const huffNode = huffNode0 + 1;
  int nonNullRank;
  (void)(sizeof(char [1]));
  do {
  } while (0);
  if (wkspSize < (sizeof(HUF_buildCTable_wksp_tables)))
    return ((size_t)-ZSTD_error_workSpace_tooSmall);
  if (maxNbBits == 0)
    maxNbBits = 11;
  if (maxSymbolValue > 255)
    return ((size_t)-ZSTD_error_maxSymbolValue_tooLarge);
  __builtin_memset((huffNode0), (0), ((sizeof(huffNodeTable))));
  HUF_sort(huffNode, count, maxSymbolValue, wksp_tables->rankPosition);
  do {
  } while (0);
  nonNullRank = HUF_buildTree(huffNode, maxSymbolValue);
  maxNbBits = HUF_setMaxHeight(huffNode, (U32)nonNullRank, maxNbBits);
  if (maxNbBits > 12)
    return ((size_t)-ZSTD_error_GENERIC);
  HUF_buildCTableFromTree(CTable, huffNode, nonNullRank, maxSymbolValue, maxNbBits);
  return maxNbBits;
}

c_fn size_t HUF_estimateCompressedSize(const HUF_CElt * CTable, const unsigned int * count, unsigned int maxSymbolValue) {
  const HUF_CElt * ct = CTable + 1;
  size_t nbBits = 0;
  int s;
  for (s = 0; s <= (int)maxSymbolValue; ++s) {
    nbBits += HUF_getNbBits(ct[s]) * count[s];
  }
  return nbBits >> 3;
}

c_fn int HUF_validateCTable(const HUF_CElt * CTable, const unsigned int * count, unsigned int maxSymbolValue) {
  HUF_CTableHeader header = HUF_readCTableHeader(CTable);
  const HUF_CElt * ct = CTable + 1;
  int bad = 0;
  int s;
  ((void)0);
  if (header.maxSymbolValue < maxSymbolValue)
    return 0;
  for (s = 0; s <= (int)maxSymbolValue; ++s) {
    bad |= (count[s] != 0) & (HUF_getNbBits(ct[s]) == 0);
  }
  return !bad;
}

c_fn size_t HUF_compressBound(size_t size) {
  return (129 + (size + (size >> 8) + 8));
}

c_typedef struct {
  size_t bitContainer[2];
  size_t bitPos[2];
  BYTE * startPtr;
  BYTE * ptr;
  BYTE * endPtr;
} HUF_CStream_t;

c_fn static size_t HUF_initCStream(HUF_CStream_t * bitC, void * startPtr, size_t dstCapacity) {
  __builtin_memset((bitC), (0), ((sizeof((*bitC)))));
  bitC->startPtr = (BYTE *)startPtr;
  bitC->ptr = bitC->startPtr;
  bitC->endPtr = bitC->startPtr + dstCapacity - (sizeof((bitC->bitContainer[0])));
  if (dstCapacity <= (sizeof((bitC->bitContainer[0]))))
    return ((size_t)-ZSTD_error_dstSize_tooSmall);
  return 0;
}

c_pp "static inline void HUF_addBits(HUF_CStream_t *, HUF_CElt, int, int) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void HUF_addBits(HUF_CStream_t * bitC, HUF_CElt elt, int idx, int kFast) {
  ((void)0);
  ((void)0);
  bitC->bitContainer[idx] >>= HUF_getNbBits(elt);
  bitC->bitContainer[idx] |= kFast ? HUF_getValueFast(elt) : HUF_getValue(elt);
  bitC->bitPos[idx] += HUF_getNbBitsFast(elt);
  ((void)0);
}

c_pp "static inline void HUF_zeroIndex1(HUF_CStream_t *) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void HUF_zeroIndex1(HUF_CStream_t * bitC) {
  bitC->bitContainer[1] = 0;
  bitC->bitPos[1] = 0;
}

c_pp "static inline void HUF_mergeIndex1(HUF_CStream_t *) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void HUF_mergeIndex1(HUF_CStream_t * bitC) {
  ((void)0);
  bitC->bitContainer[0] >>= (bitC->bitPos[1] & 255);
  bitC->bitContainer[0] |= bitC->bitContainer[1];
  bitC->bitPos[0] += bitC->bitPos[1];
  ((void)0);
}

c_pp "static inline void HUF_flushBits(HUF_CStream_t *, int) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void HUF_flushBits(HUF_CStream_t * bitC, int kFast) {
  const size_t nbBits = bitC->bitPos[0] & 255;
  const size_t nbBytes = nbBits >> 3;
  const size_t bitContainer = bitC->bitContainer[0] >> (((sizeof(size_t)) * 8) - nbBits);
  bitC->bitPos[0] &= 7;
  ((void)0);
  ((void)0);
  ((void)0);
  MEM_writeLEST(bitC->ptr, bitContainer);
  bitC->ptr += nbBytes;
  ((void)0);
  if (!kFast && bitC->ptr > bitC->endPtr)
    bitC->ptr = bitC->endPtr;
}

c_fn static HUF_CElt HUF_endMark(void) {
  HUF_CElt endMark;
  HUF_setNbBits(&endMark, 1);
  HUF_setValue(&endMark, 1);
  return endMark;
}

c_fn static size_t HUF_closeCStream(HUF_CStream_t * bitC) {
  HUF_addBits(bitC, HUF_endMark(), 0, 0);
  HUF_flushBits(bitC, 0);
  {
    const size_t nbBits = bitC->bitPos[0] & 255;
    if (bitC->ptr >= bitC->endPtr)
      return 0;
    return (size_t)(bitC->ptr - bitC->startPtr) + (nbBits > 0);
  }
}

c_pp "static inline void HUF_encodeSymbol(HUF_CStream_t *, U32, const HUF_CElt *, int, int) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void HUF_encodeSymbol(HUF_CStream_t * bitCPtr, U32 symbol, const HUF_CElt * CTable, int idx, int fast) {
  HUF_addBits(bitCPtr, CTable[symbol], idx, fast);
}

c_pp "static inline void HUF_compress1X_usingCTable_internal_body_loop(HUF_CStream_t *, const BYTE *, size_t, const HUF_CElt *, int, int, int) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void HUF_compress1X_usingCTable_internal_body_loop(HUF_CStream_t * bitC, const BYTE * ip, size_t srcSize, const HUF_CElt * ct, int kUnroll, int kFastFlush, int kLastFast) {
  int n = (int)srcSize;
  int rem = n % kUnroll;
  if (rem > 0) {
    for (; rem > 0; .-rem) {
      HUF_encodeSymbol(bitC, ip[.-n], ct, 0, 0);
    }
    HUF_flushBits(bitC, kFastFlush);
  }
  ((void)0);
  if (n % (2 * kUnroll)) {
    int u;
    for (u = 1; u < kUnroll; ++u) {
      HUF_encodeSymbol(bitC, ip[n - u], ct, 0, 1);
    }
    HUF_encodeSymbol(bitC, ip[n - kUnroll], ct, 0, kLastFast);
    HUF_flushBits(bitC, kFastFlush);
    n -= kUnroll;
  }
  ((void)0);
  for (; n > 0; n -= 2 * kUnroll) {
    int u;
    for (u = 1; u < kUnroll; ++u) {
      HUF_encodeSymbol(bitC, ip[n - u], ct, 0, 1);
    }
    HUF_encodeSymbol(bitC, ip[n - kUnroll], ct, 0, kLastFast);
    HUF_flushBits(bitC, kFastFlush);
    HUF_zeroIndex1(bitC);
    for (u = 1; u < kUnroll; ++u) {
      HUF_encodeSymbol(bitC, ip[n - kUnroll - u], ct, 1, 1);
    }
    HUF_encodeSymbol(bitC, ip[n - kUnroll - kUnroll], ct, 1, kLastFast);
    HUF_mergeIndex1(bitC);
    HUF_flushBits(bitC, kFastFlush);
  }
  ((void)0);
}

c_fn static size_t HUF_tightCompressBound(size_t srcSize, size_t tableLog) {
  return ((srcSize * tableLog) >> 3) + 8;
}

c_pp "static inline size_t HUF_compress1X_usingCTable_internal_body(void *, size_t, const void *, size_t, const HUF_CElt *) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t HUF_compress1X_usingCTable_internal_body(void * dst, size_t dstSize, const void * src, size_t srcSize, const HUF_CElt * CTable) {
  const U32 tableLog = HUF_readCTableHeader(CTable).tableLog;
  const HUF_CElt * ct = CTable + 1;
  const BYTE * ip = (const BYTE *)src;
  BYTE *const ostart = (BYTE *)dst;
  BYTE *const oend = ostart + dstSize;
  HUF_CStream_t bitC;
  if (dstSize < 8)
    return 0;
  {
    BYTE * op = ostart;
    const size_t initErr = HUF_initCStream(&bitC, op, (size_t)(oend - op));
    if (ERR_isError(initErr))
      return 0;
  }
  if (dstSize < HUF_tightCompressBound(srcSize, (size_t)tableLog) || tableLog > 11)
    HUF_compress1X_usingCTable_internal_body_loop(&bitC, ip, srcSize, ct, MEM_32bits() ? 2 : 4, 0, 0);
  else {
    if (MEM_32bits()) {
      switch (tableLog) {
      case 11:
        HUF_compress1X_usingCTable_internal_body_loop(&bitC, ip, srcSize, ct, 2, 1, 0);
      break;
      case 10:
        ;
      ;
      case 9:
        ;
      ;
      case 8:
        HUF_compress1X_usingCTable_internal_body_loop(&bitC, ip, srcSize, ct, 2, 1, 1);
      break;
      case 7:
        ;
      ;
      default:
        HUF_compress1X_usingCTable_internal_body_loop(&bitC, ip, srcSize, ct, 3, 1, 1);
      break;
      }
    } else {
      switch (tableLog) {
      case 11:
        HUF_compress1X_usingCTable_internal_body_loop(&bitC, ip, srcSize, ct, 5, 1, 0);
      break;
      case 10:
        HUF_compress1X_usingCTable_internal_body_loop(&bitC, ip, srcSize, ct, 5, 1, 1);
      break;
      case 9:
        HUF_compress1X_usingCTable_internal_body_loop(&bitC, ip, srcSize, ct, 6, 1, 0);
      break;
      case 8:
        HUF_compress1X_usingCTable_internal_body_loop(&bitC, ip, srcSize, ct, 7, 1, 0);
      break;
      case 7:
        HUF_compress1X_usingCTable_internal_body_loop(&bitC, ip, srcSize, ct, 8, 1, 0);
      break;
      case 6:
        ;
      ;
      default:
        HUF_compress1X_usingCTable_internal_body_loop(&bitC, ip, srcSize, ct, 9, 1, 1);
      break;
      }
    }
  }
  ((void)0);
  return HUF_closeCStream(&bitC);
}

c_pp "static size_t HUF_compress1X_usingCTable_internal_bmi2(void *, size_t, const void *, size_t, const HUF_CElt *) __attribute__((target(\"lzcnt,bmi,bmi2\")));"
c_fn static size_t HUF_compress1X_usingCTable_internal_bmi2(void * dst, size_t dstSize, const void * src, size_t srcSize, const HUF_CElt * CTable) {
  return HUF_compress1X_usingCTable_internal_body(dst, dstSize, src, srcSize, CTable);
}

c_fn static size_t HUF_compress1X_usingCTable_internal_default(void * dst, size_t dstSize, const void * src, size_t srcSize, const HUF_CElt * CTable) {
  return HUF_compress1X_usingCTable_internal_body(dst, dstSize, src, srcSize, CTable);
}

c_fn static size_t HUF_compress1X_usingCTable_internal(void * dst, size_t dstSize, const void * src, size_t srcSize, const HUF_CElt * CTable, const int flags) {
  if ((flags & HUF_flags_bmi2)) {
    return HUF_compress1X_usingCTable_internal_bmi2(dst, dstSize, src, srcSize, CTable);
  }
  (void)flags;
  return HUF_compress1X_usingCTable_internal_default(dst, dstSize, src, srcSize, CTable);
}

c_fn size_t HUF_compress1X_usingCTable(void * dst, size_t dstSize, const void * src, size_t srcSize, const HUF_CElt * CTable, int flags) {
  return HUF_compress1X_usingCTable_internal(dst, dstSize, src, srcSize, CTable, flags);
}

c_fn static size_t HUF_compress4X_usingCTable_internal(void * dst, size_t dstSize, const void * src, size_t srcSize, const HUF_CElt * CTable, int flags) {
  const size_t segmentSize = (srcSize + 3) / 4;
  const BYTE * ip = (const BYTE *)src;
  const BYTE *const iend = ip + srcSize;
  BYTE *const ostart = (BYTE *)dst;
  BYTE *const oend = ostart + dstSize;
  BYTE * op = ostart;
  if (dstSize < 6 + 1 + 1 + 1 + 8)
    return 0;
  if (srcSize < 12)
    return 0;
  op += 6;
  ((void)0);
  {
    const size_t cSize = HUF_compress1X_usingCTable_internal(op, (size_t)(oend - op), ip, segmentSize, CTable, flags);
    do {
      if (ERR_isError(cSize))
        return cSize;
    } while (0);
    if (cSize == 0 || cSize > 65535)
      return 0;
    MEM_writeLE16(ostart, (U16)cSize);
    op += cSize;
  }
  ip += segmentSize;
  ((void)0);
  {
    const size_t cSize = HUF_compress1X_usingCTable_internal(op, (size_t)(oend - op), ip, segmentSize, CTable, flags);
    do {
      if (ERR_isError(cSize))
        return cSize;
    } while (0);
    if (cSize == 0 || cSize > 65535)
      return 0;
    MEM_writeLE16(ostart + 2, (U16)cSize);
    op += cSize;
  }
  ip += segmentSize;
  ((void)0);
  {
    const size_t cSize = HUF_compress1X_usingCTable_internal(op, (size_t)(oend - op), ip, segmentSize, CTable, flags);
    do {
      if (ERR_isError(cSize))
        return cSize;
    } while (0);
    if (cSize == 0 || cSize > 65535)
      return 0;
    MEM_writeLE16(ostart + 4, (U16)cSize);
    op += cSize;
  }
  ip += segmentSize;
  ((void)0);
  ((void)0);
  {
    const size_t cSize = HUF_compress1X_usingCTable_internal(op, (size_t)(oend - op), ip, (size_t)(iend - ip), CTable, flags);
    do {
      if (ERR_isError(cSize))
        return cSize;
    } while (0);
    if (cSize == 0 || cSize > 65535)
      return 0;
    op += cSize;
  }
  return (size_t)(op - ostart);
}

c_fn size_t HUF_compress4X_usingCTable(void * dst, size_t dstSize, const void * src, size_t srcSize, const HUF_CElt * CTable, int flags) {
  return HUF_compress4X_usingCTable_internal(dst, dstSize, src, srcSize, CTable, flags);
}

c_typedef enum { HUF_singleStream, HUF_fourStreams } HUF_nbStreams_e;

c_fn static size_t HUF_compressCTable_internal(BYTE *const ostart, BYTE * op, BYTE *const oend, const void * src, size_t srcSize, HUF_nbStreams_e nbStreams, const HUF_CElt * CTable, const int flags) {
  const size_t cSize = (nbStreams == HUF_singleStream) ? HUF_compress1X_usingCTable_internal(op, (size_t)(oend - op), src, srcSize, CTable, flags) : HUF_compress4X_usingCTable_internal(op, (size_t)(oend - op), src, srcSize, CTable, flags);
  if (ERR_isError(cSize)) {
    return cSize;
  }
  if (cSize == 0) {
    return 0;
  }
  op += cSize;
  ((void)0);
  if ((size_t)(op - ostart) >= srcSize - 1) {
    return 0;
  }
  return (size_t)(op - ostart);
}

c_typedef struct {
  unsigned int count[256];
  HUF_CElt CTable[257];
  union {
    HUF_buildCTable_wksp_tables buildCTable_wksp;
    HUF_WriteCTableWksp writeCTable_wksp;
    U32 hist_wksp[1024];
  } wksps;
} HUF_compress_tables_t;

c_fn unsigned int HUF_cardinality(const unsigned int * count, unsigned int maxSymbolValue) {
  unsigned int cardinality = 0;
  unsigned int i;
  for (i = 0; i < maxSymbolValue + 1; i++) {
    if (count[i] != 0)
      cardinality += 1;
  }
  return cardinality;
}

c_fn unsigned int HUF_minTableLog(unsigned int symbolCardinality) {
  U32 minBitsSymbols = ZSTD_highbit32(symbolCardinality) + 1;
  return minBitsSymbols;
}

c_fn unsigned int HUF_optimalTableLog(unsigned int maxTableLog, size_t srcSize, unsigned int maxSymbolValue, void * workSpace, size_t wkspSize, HUF_CElt * table, const unsigned int * count, int flags) {
  ((void)0);
  ((void)0);
  if (!(flags & HUF_flags_optimalDepth)) {
    return FSE_optimalTableLog_internal(maxTableLog, srcSize, maxSymbolValue, 1);
  }
  {
    BYTE * dst = (BYTE *)workSpace + (sizeof(HUF_WriteCTableWksp));
    size_t dstSize = wkspSize - (sizeof(HUF_WriteCTableWksp));
    size_t hSize;
    size_t newSize;
    const unsigned int symbolCardinality = HUF_cardinality(count, maxSymbolValue);
    const unsigned int minTableLog = HUF_minTableLog(symbolCardinality);
    size_t optSize = ((size_t)~0) - 1;
    unsigned int optLog = maxTableLog;
    unsigned int optLogGuess;
    do {
    } while (0);
    for (optLogGuess = minTableLog; optLogGuess <= maxTableLog; optLogGuess++) {
      do {
      } while (0);
      {
        size_t maxBits = HUF_buildCTable_wksp(table, count, maxSymbolValue, optLogGuess, workSpace, wkspSize);
        if (ERR_isError(maxBits))
          continue;
        if (maxBits < optLogGuess && optLogGuess > minTableLog)
          break;
        hSize = HUF_writeCTable_wksp(dst, dstSize, table, maxSymbolValue, (U32)maxBits, workSpace, wkspSize);
      }
      if (ERR_isError(hSize))
        continue;
      newSize = HUF_estimateCompressedSize(table, count, maxSymbolValue) + hSize;
      if (newSize > optSize + 1) {
        break;
      }
      if (newSize < optSize) {
        optSize = newSize;
        optLog = optLogGuess;
      }
    }
    ((void)0);
    return optLog;
  }
}

c_fn static size_t HUF_compress_internal(void * dst, size_t dstSize, const void * src, size_t srcSize, unsigned int maxSymbolValue, unsigned int huffLog, HUF_nbStreams_e nbStreams, void * workSpace, size_t wkspSize, HUF_CElt * oldHufTable, HUF_repeat * repeat, int flags) {
  HUF_compress_tables_t *const table = (HUF_compress_tables_t *)HUF_alignUpWorkspace(workSpace, &wkspSize, (__alignof(size_t)));
  BYTE *const ostart = (BYTE *)dst;
  BYTE *const oend = ostart + dstSize;
  BYTE * op = ostart;
  do {
  } while (0);
  (void)(sizeof(char [1]));
  if (wkspSize < (sizeof((*table))))
    return ((size_t)-ZSTD_error_workSpace_tooSmall);
  if (!srcSize)
    return 0;
  if (!dstSize)
    return 0;
  if (srcSize > (128 * 1024))
    return ((size_t)-ZSTD_error_srcSize_wrong);
  if (huffLog > 12)
    return ((size_t)-ZSTD_error_tableLog_tooLarge);
  if (maxSymbolValue > 255)
    return ((size_t)-ZSTD_error_maxSymbolValue_tooLarge);
  if (!maxSymbolValue)
    maxSymbolValue = 255;
  if (!huffLog)
    huffLog = 11;
  if ((flags & HUF_flags_preferRepeat) && repeat && *repeat == HUF_repeat_valid) {
    return HUF_compressCTable_internal(ostart, op, oend, src, srcSize, nbStreams, oldHufTable, flags);
  }
  (void)(sizeof(char [1]));
  if ((flags & HUF_flags_suspectUncompressible) && srcSize >= (4096 * 10)) {
    size_t largestTotal = 0;
    do {
    } while (0);
    {
      unsigned int maxSymbolValueBegin = maxSymbolValue;
      const size_t largestBegin = HIST_count_simple(table->count, &maxSymbolValueBegin, (const BYTE *)src, 4096);
      do {
        if (ERR_isError(largestBegin))
          return largestBegin;
      } while (0);
      largestTotal += largestBegin;
    }
    {
      unsigned int maxSymbolValueEnd = maxSymbolValue;
      const size_t largestEnd = HIST_count_simple(table->count, &maxSymbolValueEnd, (const BYTE *)src + srcSize - 4096, 4096);
      do {
        if (ERR_isError(largestEnd))
          return largestEnd;
      } while (0);
      largestTotal += largestEnd;
    }
    if (largestTotal <= ((2 * 4096) >> 7) + 4)
      return 0;
  }
  {
    const size_t largest = HIST_count_wksp(table->count, &maxSymbolValue, (const BYTE *)src, srcSize, table->wksps.hist_wksp, (sizeof((table->wksps.hist_wksp))));
    do {
      if (ERR_isError(largest))
        return largest;
    } while (0);
    if (largest == srcSize) {
      *ostart = ((const BYTE *)src)[0];
      return 1;
    }
    if (largest <= (srcSize >> 7) + 4)
      return 0;
  }
  do {
  } while (0);
  if (repeat && *repeat == HUF_repeat_check && !HUF_validateCTable(oldHufTable, table->count, maxSymbolValue)) {
    *repeat = HUF_repeat_none;
  }
  if ((flags & HUF_flags_preferRepeat) && repeat && *repeat != HUF_repeat_none) {
    return HUF_compressCTable_internal(ostart, op, oend, src, srcSize, nbStreams, oldHufTable, flags);
  }
  huffLog = HUF_optimalTableLog(huffLog, srcSize, maxSymbolValue, &table->wksps, (sizeof((table->wksps))), table->CTable, table->count, flags);
  {
    const size_t maxBits = HUF_buildCTable_wksp(table->CTable, table->count, maxSymbolValue, huffLog, &table->wksps.buildCTable_wksp, (sizeof((table->wksps.buildCTable_wksp))));
    do {
      const size_t _var_err__ = maxBits;
      do {
        if (ERR_isError(_var_err__))
          return _var_err__;
      } while (0);
    } while (0);
    huffLog = (U32)maxBits;
    do {
    } while (0);
  }
  {
    const size_t hSize = HUF_writeCTable_wksp(op, dstSize, table->CTable, maxSymbolValue, huffLog, &table->wksps.writeCTable_wksp, (sizeof((table->wksps.writeCTable_wksp))));
    do {
      if (ERR_isError(hSize))
        return hSize;
    } while (0);
    if (repeat && *repeat != HUF_repeat_none) {
      const size_t oldSize = HUF_estimateCompressedSize(oldHufTable, table->count, maxSymbolValue);
      const size_t newSize = HUF_estimateCompressedSize(table->CTable, table->count, maxSymbolValue);
      if (oldSize <= hSize + newSize || hSize + 12 >= srcSize) {
        return HUF_compressCTable_internal(ostart, op, oend, src, srcSize, nbStreams, oldHufTable, flags);
      }
    }
    if (hSize + 12UL >= srcSize) {
      return 0;
    }
    op += hSize;
    if (repeat) {
      *repeat = HUF_repeat_none;
    }
    if (oldHufTable)
      __builtin_memcpy((oldHufTable), (table->CTable), ((sizeof((table->CTable)))));
  }
  return HUF_compressCTable_internal(ostart, op, oend, src, srcSize, nbStreams, table->CTable, flags);
}

c_fn size_t HUF_compress1X_repeat(void * dst, size_t dstSize, const void * src, size_t srcSize, unsigned int maxSymbolValue, unsigned int huffLog, void * workSpace, size_t wkspSize, HUF_CElt * hufTable, HUF_repeat * repeat, int flags) {
  do {
  } while (0);
  return HUF_compress_internal(dst, dstSize, src, srcSize, maxSymbolValue, huffLog, HUF_singleStream, workSpace, wkspSize, hufTable, repeat, flags);
}

c_fn size_t HUF_compress4X_repeat(void * dst, size_t dstSize, const void * src, size_t srcSize, unsigned int maxSymbolValue, unsigned int huffLog, void * workSpace, size_t wkspSize, HUF_CElt * hufTable, HUF_repeat * repeat, int flags) {
  do {
  } while (0);
  return HUF_compress_internal(dst, dstSize, src, srcSize, maxSymbolValue, huffLog, HUF_fourStreams, workSpace, wkspSize, hufTable, repeat, flags);
}

c_tu_end sourceTU

end Zstd.HufCompress
