import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zstd.Hist

open C99

c_tu_begin sourceTU "lib/compress/hist.c"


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

c_proto size_t HIST_count(unsigned int * count, unsigned int * maxSymbolValuePtr, const void * src, size_t srcSize);

c_proto unsigned int HIST_isError(size_t code);

c_proto size_t HIST_count_wksp(unsigned int * count, unsigned int * maxSymbolValuePtr, const void * src, size_t srcSize, void * workSpace, size_t workSpaceSize);

c_proto size_t HIST_countFast(unsigned int * count, unsigned int * maxSymbolValuePtr, const void * src, size_t srcSize);

c_proto size_t HIST_countFast_wksp(unsigned int * count, unsigned int * maxSymbolValuePtr, const void * src, size_t srcSize, void * workSpace, size_t workSpaceSize);

c_proto unsigned int HIST_count_simple(unsigned int * count, unsigned int * maxSymbolValuePtr, const void * src, size_t srcSize);

c_proto void HIST_add(unsigned int * count, const void * src, size_t srcSize);

c_fn unsigned int HIST_isError(size_t code) {
  return ERR_isError(code);
}

c_fn void HIST_add(unsigned int * count, const void * src, size_t srcSize) {
  const BYTE * ip = (const BYTE *)src;
  const BYTE *const end = ip + srcSize;
  while (ip < end) {
    count[*ip++]++;
  }
}

c_fn unsigned int HIST_count_simple(unsigned int * count, unsigned int * maxSymbolValuePtr, const void * src, size_t srcSize) {
  const BYTE * ip = (const BYTE *)src;
  const BYTE *const end = ip + srcSize;
  unsigned int maxSymbolValue = *maxSymbolValuePtr;
  unsigned int largestCount = 0;
  __builtin_memset((count), (0), ((maxSymbolValue + 1) * (sizeof((*count)))));
  if (srcSize == 0) {
    *maxSymbolValuePtr = 0;
    return 0;
  }
  while (ip < end) {
    ((void)0);
    count[*ip++]++;
  }
  while (!count[maxSymbolValue])
    maxSymbolValue.-;
  *maxSymbolValuePtr = maxSymbolValue;
  {
    U32 s;
    for (s = 0; s <= maxSymbolValue; s++)
      if (count[s] > largestCount)
        largestCount = count[s];
  }
  return largestCount;
}

c_typedef enum { trustInput, checkMaxSymbolValue } HIST_checkInput_e;

c_pp "__attribute__((unused))"
c_fn static size_t HIST_count_parallel_wksp(unsigned int * count, unsigned int * maxSymbolValuePtr, const void * source, size_t sourceSize, HIST_checkInput_e check, U32 *const workSpace) {
  const BYTE * ip = (const BYTE *)source;
  const BYTE *const iend = ip + sourceSize;
  const size_t countSize = (*maxSymbolValuePtr + 1) * (sizeof((*count)));
  unsigned int max = 0;
  U32 *const Counting1 = workSpace;
  U32 *const Counting2 = Counting1 + 256;
  U32 *const Counting3 = Counting2 + 256;
  U32 *const Counting4 = Counting3 + 256;
  ((void)0);
  if (!sourceSize) {
    __builtin_memset((count), (0), (countSize));
    *maxSymbolValuePtr = 0;
    return 0;
  }
  __builtin_memset((workSpace), (0), (4 * 256 * (sizeof(unsigned int))));
  {
    U32 cached = MEM_read32(ip);
    ip += 4;
    while (ip < iend - 15) {
      U32 c = cached;
      cached = MEM_read32(ip);
      ip += 4;
      Counting1[(BYTE)c]++;
      Counting2[(BYTE)(c >> 8)]++;
      Counting3[(BYTE)(c >> 16)]++;
      Counting4[c >> 24]++;
      c = cached;
      cached = MEM_read32(ip);
      ip += 4;
      Counting1[(BYTE)c]++;
      Counting2[(BYTE)(c >> 8)]++;
      Counting3[(BYTE)(c >> 16)]++;
      Counting4[c >> 24]++;
      c = cached;
      cached = MEM_read32(ip);
      ip += 4;
      Counting1[(BYTE)c]++;
      Counting2[(BYTE)(c >> 8)]++;
      Counting3[(BYTE)(c >> 16)]++;
      Counting4[c >> 24]++;
      c = cached;
      cached = MEM_read32(ip);
      ip += 4;
      Counting1[(BYTE)c]++;
      Counting2[(BYTE)(c >> 8)]++;
      Counting3[(BYTE)(c >> 16)]++;
      Counting4[c >> 24]++;
    }
    ip -= 4;
  }
  while (ip < iend)
    Counting1[*ip++]++;
  {
    U32 s;
    for (s = 0; s < 256; s++) {
      Counting1[s] += Counting2[s] + Counting3[s] + Counting4[s];
      if (Counting1[s] > max)
        max = Counting1[s];
    }
  }
  {
    unsigned int maxSymbolValue = 255;
    while (!Counting1[maxSymbolValue])
      maxSymbolValue.-;
    if (check && maxSymbolValue > *maxSymbolValuePtr)
      return ((size_t)-ZSTD_error_maxSymbolValue_tooSmall);
    *maxSymbolValuePtr = maxSymbolValue;
    __builtin_memmove((count), (Counting1), (countSize));
  }
  return (size_t)max;
}

c_fn size_t HIST_countFast_wksp(unsigned int * count, unsigned int * maxSymbolValuePtr, const void * source, size_t sourceSize, void * workSpace, size_t workSpaceSize) {
  if (sourceSize < 1500)
    return HIST_count_simple(count, maxSymbolValuePtr, source, sourceSize);
  if ((size_t)workSpace & 3)
    return ((size_t)-ZSTD_error_GENERIC);
  if (workSpaceSize < (1024 * (sizeof(unsigned int))))
    return ((size_t)-ZSTD_error_workSpace_tooSmall);
  return HIST_count_parallel_wksp(count, maxSymbolValuePtr, source, sourceSize, trustInput, (U32 *)workSpace);
}

c_fn size_t HIST_count_wksp(unsigned int * count, unsigned int * maxSymbolValuePtr, const void * source, size_t sourceSize, void * workSpace, size_t workSpaceSize) {
  if ((size_t)workSpace & 3)
    return ((size_t)-ZSTD_error_GENERIC);
  if (workSpaceSize < (1024 * (sizeof(unsigned int))))
    return ((size_t)-ZSTD_error_workSpace_tooSmall);
  if (*maxSymbolValuePtr < 255)
    return HIST_count_parallel_wksp(count, maxSymbolValuePtr, source, sourceSize, checkMaxSymbolValue, (U32 *)workSpace);
  *maxSymbolValuePtr = 255;
  return HIST_countFast_wksp(count, maxSymbolValuePtr, source, sourceSize, workSpace, workSpaceSize);
}

c_fn size_t HIST_countFast(unsigned int * count, unsigned int * maxSymbolValuePtr, const void * source, size_t sourceSize) {
  unsigned int tmpCounters[1024];
  return HIST_countFast_wksp(count, maxSymbolValuePtr, source, sourceSize, tmpCounters, (sizeof((tmpCounters))));
}

c_fn size_t HIST_count(unsigned int * count, unsigned int * maxSymbolValuePtr, const void * src, size_t srcSize) {
  unsigned int tmpCounters[1024];
  return HIST_count_wksp(count, maxSymbolValuePtr, src, srcSize, tmpCounters, (sizeof((tmpCounters))));
}

c_tu_end sourceTU

end Zstd.Hist
