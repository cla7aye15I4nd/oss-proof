import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zstd.FseCompress

open C99

c_tu_begin sourceTU "lib/compress/fse_compress.c"


c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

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

c_proto size_t FSE_compressBound(size_t size);

c_proto unsigned int FSE_optimalTableLog(unsigned int maxTableLog, size_t srcSize, unsigned int maxSymbolValue);

c_proto size_t FSE_normalizeCount(short * normalizedCounter, unsigned int tableLog, const unsigned int * count, size_t srcSize, unsigned int maxSymbolValue, unsigned int useLowProbCount);

c_proto size_t FSE_NCountWriteBound(unsigned int maxSymbolValue, unsigned int tableLog);

c_proto size_t FSE_writeNCount(void * buffer, size_t bufferSize, const short * normalizedCounter, unsigned int maxSymbolValue, unsigned int tableLog);

c_typedef unsigned int FSE_CTable;

c_proto size_t FSE_compress_usingCTable(void * dst, size_t dstCapacity, const void * src, size_t srcSize, const FSE_CTable * ct);

c_typedef unsigned int FSE_DTable;

c_proto unsigned int FSE_optimalTableLog_internal(unsigned int maxTableLog, size_t srcSize, unsigned int maxSymbolValue, unsigned int minus);

c_proto size_t FSE_buildCTable_rle(FSE_CTable * ct, unsigned char symbolValue);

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

c_fn size_t FSE_buildCTable_wksp(FSE_CTable * ct, const short * normalizedCounter, unsigned int maxSymbolValue, unsigned int tableLog, void * workSpace, size_t wkspSize) {
  U32 tableSize;
  U32 tableMask;
  void *const ptr = ct;
  U16 *const tableU16 = ((U16 *)ptr) + 2;
  void * FSCT;
  FSE_symbolCompressionTransform * symbolTT;
  U32 step;
  const U32 maxSV1 = maxSymbolValue + 1;
  U16 * cumul = (U16 *)workSpace;
  BYTE * tableSymbol;
  U32 highThreshold;
  ((void)0);
  if (maxSymbolValue > 255)
    return ((size_t)-ZSTD_error_maxSymbolValue_tooLarge);
  if (tableLog > (14 - 2))
    return ((size_t)-ZSTD_error_tableLog_tooLarge);
  if (((sizeof(unsigned int)) * (((maxSymbolValue + 2) + (1ULL << (tableLog))) / 2 + (sizeof(U64)) / (sizeof(U32)))) > wkspSize)
    return ((size_t)-ZSTD_error_tableLog_tooLarge);
  tableSize = 1U << tableLog;
  tableMask = tableSize - 1;
  FSCT = ((U32 *)ptr) + 1 + (tableLog ? tableSize >> 1 : 1);
  symbolTT = (FSE_symbolCompressionTransform *)(FSCT);
  step = (((tableSize) >> 1) + ((tableSize) >> 3) + 3);
  tableSymbol = (BYTE *)(cumul + (maxSV1 + 1));
  highThreshold = tableSize - 1;
  tableU16[-2] = (U16)tableLog;
  tableU16[-1] = (U16)maxSymbolValue;
  ((void)0);
  {
    U32 u;
    cumul[0] = 0;
    for (u = 1; u <= maxSV1; u++) {
      if (normalizedCounter[u - 1] == -1) {
        cumul[u] = cumul[u - 1] + 1;
        tableSymbol[highThreshold.-] = (BYTE)(u - 1);
      } else {
        ((void)0);
        cumul[u] = cumul[u - 1] + (U16)normalizedCounter[u - 1];
        ((void)0);
      }
    }
    cumul[maxSV1] = (U16)(tableSize + 1);
  }
  if (highThreshold == tableSize - 1) {
    BYTE *const spread = tableSymbol + tableSize;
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
          tableSymbol[uPosition] = spread[s + u];
        }
        position = (position + (unroll * step)) & tableMask;
      }
      ((void)0);
    }
  } else {
    U32 position = 0;
    U32 symbol;
    for (symbol = 0; symbol < maxSV1; symbol++) {
      int nbOccurrences;
      const int freq = normalizedCounter[symbol];
      for (nbOccurrences = 0; nbOccurrences < freq; nbOccurrences++) {
        tableSymbol[position] = (BYTE)symbol;
        position = (position + step) & tableMask;
        while (position > highThreshold)
          position = (position + step) & tableMask;
      }
    }
    ((void)0);
  }
  {
    U32 u;
    for (u = 0; u < tableSize; u++) {
      BYTE s = tableSymbol[u];
      tableU16[cumul[s]++] = (U16)(tableSize + u);
    }
  }
  {
    unsigned int total = 0;
    unsigned int s;
    for (s = 0; s <= maxSymbolValue; s++) {
      switch (normalizedCounter[s]) {
      case 0:
        symbolTT[s].deltaNbBits = ((tableLog + 1) << 16) - (1 << tableLog);
      break;
      case -1:
      case 1:
        symbolTT[s].deltaNbBits = (tableLog << 16) - (1 << tableLog);
      ((void)0);
      symbolTT[s].deltaFindState = (int)(total - 1);
      total++;
      break;
      default:
        ((void)0);
      {
        const U32 maxBitsOut = tableLog - ZSTD_highbit32((U32)normalizedCounter[s] - 1);
        const U32 minStatePlus = (U32)normalizedCounter[s] << maxBitsOut;
        symbolTT[s].deltaNbBits = (maxBitsOut << 16) - minStatePlus;
        symbolTT[s].deltaFindState = (int)(total - (unsigned int)normalizedCounter[s]);
        total += (unsigned int)normalizedCounter[s];
      }
      }
    }
  }
  return 0;
}

c_fn size_t FSE_NCountWriteBound(unsigned int maxSymbolValue, unsigned int tableLog) {
  const size_t maxHeaderSize = (((maxSymbolValue + 1) * tableLog + 4 + 2) / 8) + 1 + 2;
  return maxSymbolValue ? maxHeaderSize : 512;
}

c_fn static size_t FSE_writeNCount_generic(void * header, size_t headerBufferSize, const short * normalizedCounter, unsigned int maxSymbolValue, unsigned int tableLog, unsigned int writeIsSafe) {
  BYTE *const ostart = (BYTE *)header;
  BYTE * out = ostart;
  BYTE *const oend = ostart + headerBufferSize;
  int nbBits;
  const int tableSize = 1 << tableLog;
  int remaining;
  int threshold;
  U32 bitStream = 0;
  int bitCount = 0;
  unsigned int symbol = 0;
  const unsigned int alphabetSize = maxSymbolValue + 1;
  int previousIs0 = 0;
  bitStream += (tableLog - 5) << bitCount;
  bitCount += 4;
  remaining = tableSize + 1;
  threshold = tableSize;
  nbBits = (int)tableLog + 1;
  while ((symbol < alphabetSize) && (remaining > 1)) {
    if (previousIs0) {
      unsigned int start = symbol;
      while ((symbol < alphabetSize) && !normalizedCounter[symbol])
        symbol++;
      if (symbol == alphabetSize)
        break;
      while (symbol >= start + 24) {
        start += 24;
        bitStream += 65535U << bitCount;
        if ((!writeIsSafe) && (out > oend - 2))
          return ((size_t)-ZSTD_error_dstSize_tooSmall);
        out[0] = (BYTE)bitStream;
        out[1] = (BYTE)(bitStream >> 8);
        out += 2;
        bitStream >>= 16;
      }
      while (symbol >= start + 3) {
        start += 3;
        bitStream += 3U << bitCount;
        bitCount += 2;
      }
      bitStream += (symbol - start) << bitCount;
      bitCount += 2;
      if (bitCount > 16) {
        if ((!writeIsSafe) && (out > oend - 2))
          return ((size_t)-ZSTD_error_dstSize_tooSmall);
        out[0] = (BYTE)bitStream;
        out[1] = (BYTE)(bitStream >> 8);
        out += 2;
        bitStream >>= 16;
        bitCount -= 16;
      }
    }
    {
      int count = normalizedCounter[symbol++];
      const int max = (2 * threshold - 1) - remaining;
      remaining -= count < 0 ? -count : count;
      count++;
      if (count >= threshold)
        count += max;
      bitStream += (U32)count << bitCount;
      bitCount += nbBits;
      bitCount -= (count < max);
      previousIs0 = (count == 1);
      if (remaining < 1)
        return ((size_t)-ZSTD_error_GENERIC);
      while (remaining < threshold) {
        nbBits.-;
        threshold >>= 1;
      }
    }
    if (bitCount > 16) {
      if ((!writeIsSafe) && (out > oend - 2))
        return ((size_t)-ZSTD_error_dstSize_tooSmall);
      out[0] = (BYTE)bitStream;
      out[1] = (BYTE)(bitStream >> 8);
      out += 2;
      bitStream >>= 16;
      bitCount -= 16;
    }
  }
  if (remaining != 1)
    return ((size_t)-ZSTD_error_GENERIC);
  ((void)0);
  if ((!writeIsSafe) && (out > oend - 2))
    return ((size_t)-ZSTD_error_dstSize_tooSmall);
  out[0] = (BYTE)bitStream;
  out[1] = (BYTE)(bitStream >> 8);
  out += (bitCount + 7) / 8;
  ((void)0);
  return (size_t)(out - ostart);
}

c_fn size_t FSE_writeNCount(void * buffer, size_t bufferSize, const short * normalizedCounter, unsigned int maxSymbolValue, unsigned int tableLog) {
  if (tableLog > (14 - 2))
    return ((size_t)-ZSTD_error_tableLog_tooLarge);
  if (tableLog < 5)
    return ((size_t)-ZSTD_error_GENERIC);
  if (bufferSize < FSE_NCountWriteBound(maxSymbolValue, tableLog))
    return FSE_writeNCount_generic(buffer, bufferSize, normalizedCounter, maxSymbolValue, tableLog, 0);
  return FSE_writeNCount_generic(buffer, bufferSize, normalizedCounter, maxSymbolValue, tableLog, 1);
}

c_fn static unsigned int FSE_minTableLog(size_t srcSize, unsigned int maxSymbolValue) {
  U32 minBitsSrc = ZSTD_highbit32((U32)(srcSize)) + 1;
  U32 minBitsSymbols = ZSTD_highbit32(maxSymbolValue) + 2;
  U32 minBits = minBitsSrc < minBitsSymbols ? minBitsSrc : minBitsSymbols;
  ((void)0);
  return minBits;
}

c_fn unsigned int FSE_optimalTableLog_internal(unsigned int maxTableLog, size_t srcSize, unsigned int maxSymbolValue, unsigned int minus) {
  U32 maxBitsSrc = ZSTD_highbit32((U32)(srcSize - 1)) - minus;
  U32 tableLog = maxTableLog;
  U32 minBits = FSE_minTableLog(srcSize, maxSymbolValue);
  ((void)0);
  if (tableLog == 0)
    tableLog = (13 - 2);
  if (maxBitsSrc < tableLog)
    tableLog = maxBitsSrc;
  if (minBits > tableLog)
    tableLog = minBits;
  if (tableLog < 5)
    tableLog = 5;
  if (tableLog > (14 - 2))
    tableLog = (14 - 2);
  return tableLog;
}

c_fn unsigned int FSE_optimalTableLog(unsigned int maxTableLog, size_t srcSize, unsigned int maxSymbolValue) {
  return FSE_optimalTableLog_internal(maxTableLog, srcSize, maxSymbolValue, 2);
}

c_fn static size_t FSE_normalizeM2(short * norm, U32 tableLog, const unsigned int * count, size_t total, U32 maxSymbolValue, short lowProbCount) {
  const short NOT_YET_ASSIGNED = -2;
  U32 s;
  U32 distributed = 0;
  U32 ToDistribute;
  const U32 lowThreshold = (U32)(total >> tableLog);
  U32 lowOne = (U32)((total * 3) >> (tableLog + 1));
  for (s = 0; s <= maxSymbolValue; s++) {
    if (count[s] == 0) {
      norm[s] = 0;
      continue;
    }
    if (count[s] <= lowThreshold) {
      norm[s] = lowProbCount;
      distributed++;
      total -= count[s];
      continue;
    }
    if (count[s] <= lowOne) {
      norm[s] = 1;
      distributed++;
      total -= count[s];
      continue;
    }
    norm[s] = NOT_YET_ASSIGNED;
  }
  ToDistribute = (1 << tableLog) - distributed;
  if (ToDistribute == 0)
    return 0;
  if ((total / ToDistribute) > lowOne) {
    lowOne = (U32)((total * 3) / (ToDistribute * 2));
    for (s = 0; s <= maxSymbolValue; s++) {
      if ((norm[s] == NOT_YET_ASSIGNED) && (count[s] <= lowOne)) {
        norm[s] = 1;
        distributed++;
        total -= count[s];
        continue;
      }
    }
    ToDistribute = (1 << tableLog) - distributed;
  }
  if (distributed == maxSymbolValue + 1) {
    U32 maxV = 0;
    U32 maxC = 0;
    for (s = 0; s <= maxSymbolValue; s++)
      if (count[s] > maxC) {
        maxV = s;
        maxC = count[s];
      }
    norm[maxV] += (short)ToDistribute;
    return 0;
  }
  if (total == 0) {
    for (s = 0; ToDistribute > 0; s = (s + 1) % (maxSymbolValue + 1))
      if (norm[s] > 0) {
        ToDistribute.-;
        norm[s]++;
      }
    return 0;
  }
  {
    const U64 vStepLog = 62 - tableLog;
    const U64 mid = (1ULL << (vStepLog - 1)) - 1;
    const U64 rStep = (((((U64)1 << vStepLog) * ToDistribute) + mid) / ((U32)total));
    U64 tmpTotal = mid;
    for (s = 0; s <= maxSymbolValue; s++) {
      if (norm[s] == NOT_YET_ASSIGNED) {
        const U64 end = tmpTotal + (count[s] * rStep);
        const U32 sStart = (U32)(tmpTotal >> vStepLog);
        const U32 sEnd = (U32)(end >> vStepLog);
        const U32 weight = sEnd - sStart;
        if (weight < 1)
          return ((size_t)-ZSTD_error_GENERIC);
        norm[s] = (short)weight;
        tmpTotal = end;
      }
    }
  }
  return 0;
}

c_fn size_t FSE_normalizeCount(short * normalizedCounter, unsigned int tableLog, const unsigned int * count, size_t total, unsigned int maxSymbolValue, unsigned int useLowProbCount) {
  if (tableLog == 0)
    tableLog = (13 - 2);
  if (tableLog < 5)
    return ((size_t)-ZSTD_error_GENERIC);
  if (tableLog > (14 - 2))
    return ((size_t)-ZSTD_error_tableLog_tooLarge);
  if (tableLog < FSE_minTableLog(total, maxSymbolValue))
    return ((size_t)-ZSTD_error_GENERIC);
  {
    static const U32 rtbTable[8] = { 0, 473195, 504333, 520860, 550000, 700000, 750000, 830000 };
    const short lowProbCount = useLowProbCount ? -1 : 1;
    const U64 scale = 62 - tableLog;
    const U64 step = (((U64)1 << 62) / ((U32)total));
    const U64 vStep = 1ULL << (scale - 20);
    int stillToDistribute = 1 << tableLog;
    unsigned int s;
    unsigned int largest = 0;
    short largestP = 0;
    U32 lowThreshold = (U32)(total >> tableLog);
    for (s = 0; s <= maxSymbolValue; s++) {
      if (count[s] == total)
        return 0;
      if (count[s] == 0) {
        normalizedCounter[s] = 0;
        continue;
      }
      if (count[s] <= lowThreshold) {
        normalizedCounter[s] = lowProbCount;
        stillToDistribute.-;
      } else {
        short proba = (short)((count[s] * step) >> scale);
        if (proba < 8) {
          U64 restToBeat = vStep * rtbTable[proba];
          proba += (count[s] * step) - ((U64)proba << scale) > restToBeat;
        }
        if (proba > largestP) {
          largestP = proba;
          largest = s;
        }
        normalizedCounter[s] = proba;
        stillToDistribute -= proba;
      }
    }
    if (-stillToDistribute >= (normalizedCounter[largest] >> 1)) {
      const size_t errorCode = FSE_normalizeM2(normalizedCounter, tableLog, count, total, maxSymbolValue, lowProbCount);
      if (ERR_isError(errorCode))
        return errorCode;
    } else
      normalizedCounter[largest] += (short)stillToDistribute;
  }
  return tableLog;
}

c_fn size_t FSE_buildCTable_rle(FSE_CTable * ct, BYTE symbolValue) {
  void * ptr = ct;
  U16 * tableU16 = ((U16 *)ptr) + 2;
  void * FSCTptr = (U32 *)ptr + 2;
  FSE_symbolCompressionTransform * symbolTT = (FSE_symbolCompressionTransform *)FSCTptr;
  tableU16[-2] = (U16)0;
  tableU16[-1] = (U16)symbolValue;
  tableU16[0] = 0;
  tableU16[1] = 0;
  symbolTT[symbolValue].deltaNbBits = 0;
  symbolTT[symbolValue].deltaFindState = 0;
  return 0;
}

c_fn static size_t FSE_compress_usingCTable_generic(void * dst, size_t dstSize, const void * src, size_t srcSize, const FSE_CTable * ct, const unsigned int fast) {
  const BYTE *const istart = (const BYTE *)src;
  const BYTE *const iend = istart + srcSize;
  const BYTE * ip = iend;
  BIT_CStream_t bitC;
  FSE_CState_t CState1;
  FSE_CState_t CState2;
  if (srcSize <= 2)
    return 0;
  {
    const size_t initError = BIT_initCStream(&bitC, dst, dstSize);
    if (ERR_isError(initError))
      return 0;
  }
  if (srcSize & 1) {
    FSE_initCState2(&CState1, ct, *.-ip);
    FSE_initCState2(&CState2, ct, *.-ip);
    FSE_encodeSymbol(&bitC, &CState1, *.-ip);
    (fast ? BIT_flushBitsFast(&bitC) : BIT_flushBits(&bitC));
  } else {
    FSE_initCState2(&CState2, ct, *.-ip);
    FSE_initCState2(&CState1, ct, *.-ip);
  }
  srcSize -= 2;
  if (((sizeof((bitC.bitContainer))) * 8 > (14 - 2) * 4 + 7) && (srcSize & 2)) {
    FSE_encodeSymbol(&bitC, &CState2, *.-ip);
    FSE_encodeSymbol(&bitC, &CState1, *.-ip);
    (fast ? BIT_flushBitsFast(&bitC) : BIT_flushBits(&bitC));
  }
  while (ip > istart) {
    FSE_encodeSymbol(&bitC, &CState2, *.-ip);
    if ((sizeof((bitC.bitContainer))) * 8 < (14 - 2) * 2 + 7)
      (fast ? BIT_flushBitsFast(&bitC) : BIT_flushBits(&bitC));
    FSE_encodeSymbol(&bitC, &CState1, *.-ip);
    if ((sizeof((bitC.bitContainer))) * 8 > (14 - 2) * 4 + 7) {
      FSE_encodeSymbol(&bitC, &CState2, *.-ip);
      FSE_encodeSymbol(&bitC, &CState1, *.-ip);
    }
    (fast ? BIT_flushBitsFast(&bitC) : BIT_flushBits(&bitC));
  }
  FSE_flushCState(&bitC, &CState2);
  FSE_flushCState(&bitC, &CState1);
  return BIT_closeCStream(&bitC);
}

c_fn size_t FSE_compress_usingCTable(void * dst, size_t dstSize, const void * src, size_t srcSize, const FSE_CTable * ct) {
  const unsigned int fast = (dstSize >= ((srcSize) + ((srcSize) >> 7) + 4 + (sizeof(size_t))));
  if (fast)
    return FSE_compress_usingCTable_generic(dst, dstSize, src, srcSize, ct, 1);
  else
    return FSE_compress_usingCTable_generic(dst, dstSize, src, srcSize, ct, 0);
}

c_fn size_t FSE_compressBound(size_t size) {
  return (512 + ((size) + ((size) >> 7) + 4 + (sizeof(size_t))));
}

c_tu_end sourceTU

end Zstd.FseCompress
