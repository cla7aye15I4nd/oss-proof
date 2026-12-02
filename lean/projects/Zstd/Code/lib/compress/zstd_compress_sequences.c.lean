import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zstd.ZstdCompressSequences

open C99

c_tu_begin sourceTU "lib/compress/zstd_compress_sequences.c"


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

c_fwd struct ZSTD_CCtx_s;

c_typedef enum { ZSTD_fast = 1, ZSTD_dfast = 2, ZSTD_greedy = 3, ZSTD_lazy = 4, ZSTD_lazy2 = 5, ZSTD_btlazy2 = 6, ZSTD_btopt = 7, ZSTD_btultra = 8, ZSTD_btultra2 = 9 } ZSTD_strategy;

c_typedef enum { ZSTD_c_compressionLevel = 100, ZSTD_c_windowLog = 101, ZSTD_c_hashLog = 102, ZSTD_c_chainLog = 103, ZSTD_c_searchLog = 104, ZSTD_c_minMatch = 105, ZSTD_c_targetLength = 106, ZSTD_c_strategy = 107, ZSTD_c_targetCBlockSize = 130, ZSTD_c_enableLongDistanceMatching = 160, ZSTD_c_ldmHashLog = 161, ZSTD_c_ldmMinMatch = 162, ZSTD_c_ldmBucketSizeLog = 163, ZSTD_c_ldmHashRateLog = 164, ZSTD_c_contentSizeFlag = 200, ZSTD_c_checksumFlag = 201, ZSTD_c_dictIDFlag = 202, ZSTD_c_nbWorkers = 400, ZSTD_c_jobSize = 401, ZSTD_c_overlapLog = 402, ZSTD_c_experimentalParam1 = 500, ZSTD_c_experimentalParam2 = 10, ZSTD_c_experimentalParam3 = 1000, ZSTD_c_experimentalParam4 = 1001, ZSTD_c_experimentalParam5 = 1002, ZSTD_c_experimentalParam7 = 1004, ZSTD_c_experimentalParam8 = 1005, ZSTD_c_experimentalParam9 = 1006, ZSTD_c_experimentalParam10 = 1007, ZSTD_c_experimentalParam11 = 1008, ZSTD_c_experimentalParam12 = 1009, ZSTD_c_experimentalParam13 = 1010, ZSTD_c_experimentalParam14 = 1011, ZSTD_c_experimentalParam15 = 1012, ZSTD_c_experimentalParam16 = 1013, ZSTD_c_experimentalParam17 = 1014, ZSTD_c_experimentalParam18 = 1015, ZSTD_c_experimentalParam19 = 1016, ZSTD_c_experimentalParam20 = 1017 } ZSTD_cParameter;

c_typedef struct {
  size_t error;
  int lowerBound;
  int upperBound;
} ZSTD_bounds;

c_pp "ZSTD_bounds ZSTD_cParam_getBounds(ZSTD_cParameter) __attribute__((visibility(\"default\")));"
c_proto ZSTD_bounds ZSTD_cParam_getBounds(ZSTD_cParameter cParam);

c_struct ZSTD_inBuffer_s {
  const void * src;
  size_t size;
  size_t pos;
};

c_typedef struct ZSTD_inBuffer_s ZSTD_inBuffer;

c_fwd struct ZSTD_CDict_s;

c_typedef struct ZSTD_CDict_s ZSTD_CDict;

c_typedef enum { ZSTD_dct_auto = 0, ZSTD_dct_rawContent = 1, ZSTD_dct_fullDict = 2 } ZSTD_dictContentType_e;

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

c_typedef enum { ZSTD_f_zstd1 = 0, ZSTD_f_zstd1_magicless = 1 } ZSTD_format_e;

c_typedef enum { ZSTD_dictDefaultAttach = 0, ZSTD_dictForceAttach = 1, ZSTD_dictForceCopy = 2, ZSTD_dictForceLoad = 3 } ZSTD_dictAttachPref_e;

c_typedef enum { ZSTD_ps_auto = 0, ZSTD_ps_enable = 1, ZSTD_ps_disable = 2 } ZSTD_ParamSwitch_e;

c_typedef enum { ZSTD_sf_noBlockDelimiters = 0, ZSTD_sf_explicitBlockDelimiters = 1 } ZSTD_SequenceFormat_e;

c_typedef void * (*ZSTD_allocFunction)(void *, size_t);

c_typedef void (*ZSTD_freeFunction)(void *, void *);

c_typedef struct {
  ZSTD_allocFunction customAlloc;
  ZSTD_freeFunction customFree;
  void * opaque;
} ZSTD_customMem;

c_pp "__attribute__((unused))"
c_global static const ZSTD_customMem ZSTD_defaultCMem = { 0, 0, 0 };

c_fwd struct POOL_ctx_s;

c_typedef struct POOL_ctx_s ZSTD_threadPool;

c_typedef size_t (*ZSTD_sequenceProducer_F)(void *, ZSTD_Sequence *, size_t, const void *, size_t, const void *, size_t, int, size_t);

c_proto unsigned int FSE_optimalTableLog(unsigned int maxTableLog, size_t srcSize, unsigned int maxSymbolValue);

c_proto size_t FSE_normalizeCount(short * normalizedCounter, unsigned int tableLog, const unsigned int * count, size_t srcSize, unsigned int maxSymbolValue, unsigned int useLowProbCount);

c_proto size_t FSE_writeNCount(void * buffer, size_t bufferSize, const short * normalizedCounter, unsigned int maxSymbolValue, unsigned int tableLog);

c_typedef unsigned int FSE_CTable;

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

c_proto size_t FSE_buildCTable_rle(FSE_CTable * ct, unsigned char symbolValue);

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

c_typedef enum { HUF_repeat_none, HUF_repeat_check, HUF_repeat_valid } HUF_repeat;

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

c_fwd struct ZSTD_CCtx_s;

c_fwd struct ZSTD_CCtx_params_s;

c_typedef unsigned long long ZSTD_TraceCtx;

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

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_cpuSupportsBmi2(void) {
  ZSTD_cpuid_t cpuid = ZSTD_cpuid();
  return ZSTD_cpuid_bmi1(cpuid) && ZSTD_cpuid_bmi2(cpuid);
}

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

c_typedef enum { ZSTD_noDict = 0, ZSTD_extDict = 1, ZSTD_dictMatchState = 2, ZSTD_dedicatedDictSearch = 3 } ZSTD_dictMode_e;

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

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_hasExtSeqProd(const ZSTD_CCtx_params * params) {
  return params->extSeqProdFunc != 0;
}

c_typedef enum { ZSTD_defaultDisallowed = 0, ZSTD_defaultAllowed = 1 } ZSTD_DefaultPolicy_e;

c_proto SymbolEncodingType_e ZSTD_selectEncodingType(FSE_repeat * repeatMode, const unsigned int * count, const unsigned int max, const size_t mostFrequent, size_t nbSeq, const unsigned int FSELog, const FSE_CTable * prevCTable, const short * defaultNorm, U32 defaultNormLog, const ZSTD_DefaultPolicy_e isDefaultAllowed, const ZSTD_strategy strategy);

c_proto size_t ZSTD_buildCTable(void * dst, size_t dstCapacity, FSE_CTable * nextCTable, U32 FSELog, SymbolEncodingType_e type, unsigned int * count, U32 max, const BYTE * codeTable, size_t nbSeq, const S16 * defaultNorm, U32 defaultNormLog, U32 defaultMax, const FSE_CTable * prevCTable, size_t prevCTableSize, void * entropyWorkspace, size_t entropyWorkspaceSize);

c_proto size_t ZSTD_encodeSequences(void * dst, size_t dstCapacity, const FSE_CTable * CTable_MatchLength, const BYTE * mlCodeTable, const FSE_CTable * CTable_OffsetBits, const BYTE * ofCodeTable, const FSE_CTable * CTable_LitLength, const BYTE * llCodeTable, const SeqDef * sequences, size_t nbSeq, int longOffsets, int bmi2);

c_proto size_t ZSTD_fseBitCost(const FSE_CTable * ctable, const unsigned int * count, const unsigned int max);

c_proto size_t ZSTD_crossEntropyCost(const short * norm, unsigned int accuracyLog, const unsigned int * count, const unsigned int max);

c_global static const unsigned int kInverseProbabilityLog256[256] = {
  0, 2048, 1792, 1642, 1536, 1453, 1386, 1329,
  1280, 1236, 1197, 1162, 1130, 1100, 1073, 1047,
  1024, 1001, 980, 960, 941, 923, 906, 889,
  874, 859, 844, 830, 817, 804, 791, 779,
  768, 756, 745, 734, 724, 714, 704, 694,
  685, 676, 667, 658, 650, 642, 633, 626,
  618, 610, 603, 595, 588, 581, 574, 567,
  561, 554, 548, 542, 535, 529, 523, 517,
  512, 506, 500, 495, 489, 484, 478, 473,
  468, 463, 458, 453, 448, 443, 438, 434,
  429, 424, 420, 415, 411, 407, 402, 398,
  394, 390, 386, 382, 377, 373, 370, 366,
  362, 358, 354, 350, 347, 343, 339, 336,
  332, 329, 325, 322, 318, 315, 311, 308,
  305, 302, 298, 295, 292, 289, 286, 282,
  279, 276, 273, 270, 267, 264, 261, 258,
  256, 253, 250, 247, 244, 241, 239, 236,
  233, 230, 228, 225, 222, 220, 217, 215,
  212, 209, 207, 204, 202, 199, 197, 194,
  192, 190, 187, 185, 182, 180, 178, 175,
  173, 171, 168, 166, 164, 162, 159, 157,
  155, 153, 151, 149, 146, 144, 142, 140,
  138, 136, 134, 132, 130, 128, 126, 123,
  121, 119, 117, 115, 114, 112, 110, 108,
  106, 104, 102, 100, 98, 96, 94, 93,
  91, 89, 87, 85, 83, 82, 80, 78,
  76, 74, 73, 71, 69, 67, 66, 64,
  62, 61, 59, 57, 55, 54, 52, 50,
  49, 47, 46, 44, 42, 41, 39, 37,
  36, 34, 33, 31, 30, 28, 26, 25,
  23, 22, 20, 19, 17, 16, 14, 13,
  11, 10, 8, 7, 5, 4, 2, 1
};

c_fn static unsigned int ZSTD_getFSEMaxSymbolValue(const FSE_CTable * ctable) {
  const void * ptr = ctable;
  const U16 * u16ptr = (const U16 *)ptr;
  const U32 maxSymbolValue = MEM_read16(u16ptr + 1);
  return maxSymbolValue;
}

c_fn static unsigned int ZSTD_useLowProbCount(const size_t nbSeq) {
  return nbSeq >= 2048;
}

c_fn static size_t ZSTD_NCountCost(const unsigned int * count, const unsigned int max, const size_t nbSeq, const unsigned int FSELog) {
  BYTE wksp[512];
  S16 norm[53];
  const U32 tableLog = FSE_optimalTableLog(FSELog, nbSeq, max);
  do {
    const size_t err_code = (FSE_normalizeCount(norm, tableLog, count, nbSeq, max, ZSTD_useLowProbCount(nbSeq)));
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
  return FSE_writeNCount(wksp, (sizeof((wksp))), norm, max, tableLog);
}

c_fn static size_t ZSTD_entropyCost(const unsigned int * count, const unsigned int max, const size_t total) {
  unsigned int cost = 0;
  unsigned int s;
  ((void)0);
  for (s = 0; s <= max; ++s) {
    unsigned int norm = (unsigned int)((256 * count[s]) / total);
    if (count[s] != 0 && norm == 0)
      norm = 1;
    ((void)0);
    cost += count[s] * kInverseProbabilityLog256[norm];
  }
  return cost >> 8;
}

c_fn size_t ZSTD_fseBitCost(const FSE_CTable * ctable, const unsigned int * count, const unsigned int max) {
  const unsigned int kAccuracyLog = 8;
  size_t cost = 0;
  unsigned int s;
  FSE_CState_t cstate;
  FSE_initCState(&cstate, ctable);
  if (ZSTD_getFSEMaxSymbolValue(ctable) < max) {
    do {
    } while (0);
    return ((size_t)-ZSTD_error_GENERIC);
  }
  for (s = 0; s <= max; ++s) {
    const unsigned int tableLog = cstate.stateLog;
    const unsigned int badCost = (tableLog + 1) << kAccuracyLog;
    const unsigned int bitCost = FSE_bitCost(cstate.symbolTT, tableLog, s, kAccuracyLog);
    if (count[s] == 0)
      continue;
    if (bitCost >= badCost) {
      do {
      } while (0);
      return ((size_t)-ZSTD_error_GENERIC);
    }
    cost += (size_t)count[s] * bitCost;
  }
  return cost >> kAccuracyLog;
}

c_fn size_t ZSTD_crossEntropyCost(const short * norm, unsigned int accuracyLog, const unsigned int * count, const unsigned int max) {
  const unsigned int shift = 8 - accuracyLog;
  size_t cost = 0;
  unsigned int s;
  ((void)0);
  for (s = 0; s <= max; ++s) {
    const unsigned int normAcc = (norm[s] != -1) ? (unsigned int)norm[s] : 1;
    const unsigned int norm256 = normAcc << shift;
    ((void)0);
    ((void)0);
    cost += count[s] * kInverseProbabilityLog256[norm256];
  }
  return cost >> 8;
}

c_fn SymbolEncodingType_e ZSTD_selectEncodingType(FSE_repeat * repeatMode, const unsigned int * count, const unsigned int max, const size_t mostFrequent, size_t nbSeq, const unsigned int FSELog, const FSE_CTable * prevCTable, const short * defaultNorm, U32 defaultNormLog, const ZSTD_DefaultPolicy_e isDefaultAllowed, const ZSTD_strategy strategy) {
  (void)(sizeof(char [1]));
  if (mostFrequent == nbSeq) {
    *repeatMode = FSE_repeat_none;
    if (isDefaultAllowed && nbSeq <= 2) {
      do {
      } while (0);
      return set_basic;
    }
    do {
    } while (0);
    return set_rle;
  }
  if (strategy < ZSTD_lazy) {
    if (isDefaultAllowed) {
      const size_t staticFse_nbSeq_max = 1000;
      const size_t mult = 10 - strategy;
      const size_t baseLog = 3;
      const size_t dynamicFse_nbSeq_min = (((size_t)1 << defaultNormLog) * mult) >> baseLog;
      ((void)0);
      ((void)0);
      if ((*repeatMode == FSE_repeat_valid) && (nbSeq < staticFse_nbSeq_max)) {
        do {
        } while (0);
        return set_repeat;
      }
      if ((nbSeq < dynamicFse_nbSeq_min) || (mostFrequent < (nbSeq >> (defaultNormLog - 1)))) {
        do {
        } while (0);
        *repeatMode = FSE_repeat_none;
        return set_basic;
      }
    }
  } else {
    const size_t basicCost = isDefaultAllowed ? ZSTD_crossEntropyCost(defaultNorm, defaultNormLog, count, max) : ((size_t)-ZSTD_error_GENERIC);
    const size_t repeatCost = *repeatMode != FSE_repeat_none ? ZSTD_fseBitCost(prevCTable, count, max) : ((size_t)-ZSTD_error_GENERIC);
    const size_t NCountCost = ZSTD_NCountCost(count, max, nbSeq, FSELog);
    const size_t compressedCost = (NCountCost << 3) + ZSTD_entropyCost(count, max, nbSeq);
    if (isDefaultAllowed) {
      ((void)0);
      ((void)0);
    }
    ((void)0);
    ((void)0);
    do {
    } while (0);
    if (basicCost <= repeatCost && basicCost <= compressedCost) {
      do {
      } while (0);
      ((void)0);
      *repeatMode = FSE_repeat_none;
      return set_basic;
    }
    if (repeatCost <= compressedCost) {
      do {
      } while (0);
      ((void)0);
      return set_repeat;
    }
    ((void)0);
  }
  do {
  } while (0);
  *repeatMode = FSE_repeat_check;
  return set_compressed;
}

c_typedef struct {
  S16 norm[53];
  U32 wksp[285];
} ZSTD_BuildCTableWksp;

c_fn size_t ZSTD_buildCTable(void * dst, size_t dstCapacity, FSE_CTable * nextCTable, U32 FSELog, SymbolEncodingType_e type, unsigned int * count, U32 max, const BYTE * codeTable, size_t nbSeq, const S16 * defaultNorm, U32 defaultNormLog, U32 defaultMax, const FSE_CTable * prevCTable, size_t prevCTableSize, void * entropyWorkspace, size_t entropyWorkspaceSize) {
  BYTE * op = (BYTE *)dst;
  const BYTE *const oend = op + dstCapacity;
  do {
  } while (0);
  switch (type) {
  case set_rle:
    do {
      const size_t err_code = (FSE_buildCTable_rle(nextCTable, (BYTE)max));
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
    if (dstCapacity == 0) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("not enough space");
        }
      } while (0);
      do {
      } while (0);
      do {
      } while (0);
      return ((size_t)-ZSTD_error_dstSize_tooSmall);
    }
  } while (0);
  *op = codeTable[0];
  return 1;
  case set_repeat:
    __builtin_memcpy((nextCTable), (prevCTable), (prevCTableSize));
  return 0;
  case set_basic:
    do {
      const size_t err_code = (FSE_buildCTable_wksp(nextCTable, defaultNorm, defaultMax, defaultNormLog, entropyWorkspace, entropyWorkspaceSize));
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
  case set_compressed:
    {
      ZSTD_BuildCTableWksp * wksp = (ZSTD_BuildCTableWksp *)entropyWorkspace;
      size_t nbSeq_1 = nbSeq;
      const U32 tableLog = FSE_optimalTableLog(FSELog, nbSeq, max);
      if (count[codeTable[nbSeq - 1]] > 1) {
        count[codeTable[nbSeq - 1]].-;
        nbSeq_1.-;
      }
      ((void)0);
      ((void)0);
      (void)entropyWorkspaceSize;
      do {
        const size_t err_code = (FSE_normalizeCount(wksp->norm, tableLog, count, nbSeq_1, max, ZSTD_useLowProbCount(nbSeq_1)));
        if (ERR_isError(err_code)) {
          do {
          } while (0);
          do {
            if (0) {
              _force_has_format_string("FSE_normalizeCount failed");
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
      {
        const size_t NCountSize = FSE_writeNCount(op, (size_t)(oend - op), wksp->norm, max, tableLog);
        do {
          const size_t err_code = (NCountSize);
          if (ERR_isError(err_code)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("FSE_writeNCount failed");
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
          const size_t err_code = (FSE_buildCTable_wksp(nextCTable, wksp->norm, max, tableLog, wksp->wksp, (sizeof((wksp->wksp)))));
          if (ERR_isError(err_code)) {
            do {
            } while (0);
            do {
              if (0) {
                _force_has_format_string("FSE_buildCTable_wksp failed");
              }
            } while (0);
            do {
            } while (0);
            do {
            } while (0);
            return err_code;
          }
        } while (0);
        return NCountSize;
      }
    }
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

c_pp "static inline size_t ZSTD_encodeSequences_body(void *, size_t, const FSE_CTable *, const BYTE *, const FSE_CTable *, const BYTE *, const FSE_CTable *, const BYTE *, const SeqDef *, size_t, int) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_encodeSequences_body(void * dst, size_t dstCapacity, const FSE_CTable * CTable_MatchLength, const BYTE * mlCodeTable, const FSE_CTable * CTable_OffsetBits, const BYTE * ofCodeTable, const FSE_CTable * CTable_LitLength, const BYTE * llCodeTable, const SeqDef * sequences, size_t nbSeq, int longOffsets) {
  BIT_CStream_t blockStream;
  FSE_CState_t stateMatchLength;
  FSE_CState_t stateOffsetBits;
  FSE_CState_t stateLitLength;
  ((void)0);
  do {
    if (ERR_isError(BIT_initCStream(&blockStream, dst, dstCapacity))) {
      do {
      } while (0);
      do {
        if (0) {
          _force_has_format_string("not enough space remaining");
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
  FSE_initCState2(&stateMatchLength, CTable_MatchLength, mlCodeTable[nbSeq - 1]);
  FSE_initCState2(&stateOffsetBits, CTable_OffsetBits, ofCodeTable[nbSeq - 1]);
  FSE_initCState2(&stateLitLength, CTable_LitLength, llCodeTable[nbSeq - 1]);
  BIT_addBits(&blockStream, sequences[nbSeq - 1].litLength, LL_bits[llCodeTable[nbSeq - 1]]);
  if (MEM_32bits())
    BIT_flushBits(&blockStream);
  BIT_addBits(&blockStream, sequences[nbSeq - 1].mlBase, ML_bits[mlCodeTable[nbSeq - 1]]);
  if (MEM_32bits())
    BIT_flushBits(&blockStream);
  if (MEM_32bits() && longOffsets) {
    const U32 ofBits = ofCodeTable[nbSeq - 1];
    const unsigned int extraBits = ofBits - ((ofBits) < (((U32)(MEM_32bits() ? 25 : 57)) - 1) ? (ofBits) : (((U32)(MEM_32bits() ? 25 : 57)) - 1));
    if (extraBits) {
      BIT_addBits(&blockStream, sequences[nbSeq - 1].offBase, extraBits);
      BIT_flushBits(&blockStream);
    }
    BIT_addBits(&blockStream, sequences[nbSeq - 1].offBase >> extraBits, ofBits - extraBits);
  } else {
    BIT_addBits(&blockStream, sequences[nbSeq - 1].offBase, ofCodeTable[nbSeq - 1]);
  }
  BIT_flushBits(&blockStream);
  {
    size_t n;
    for (n = nbSeq - 2; n < nbSeq; n.-) {
      const BYTE llCode = llCodeTable[n];
      const BYTE ofCode = ofCodeTable[n];
      const BYTE mlCode = mlCodeTable[n];
      const U32 llBits = LL_bits[llCode];
      const U32 ofBits = ofCode;
      const U32 mlBits = ML_bits[mlCode];
      do {
      } while (0);
      FSE_encodeSymbol(&blockStream, &stateOffsetBits, ofCode);
      FSE_encodeSymbol(&blockStream, &stateMatchLength, mlCode);
      if (MEM_32bits())
        BIT_flushBits(&blockStream);
      FSE_encodeSymbol(&blockStream, &stateLitLength, llCode);
      if (MEM_32bits() || (ofBits + mlBits + llBits >= 64 - 7 - (9 + 9 + 8)))
        BIT_flushBits(&blockStream);
      BIT_addBits(&blockStream, sequences[n].litLength, llBits);
      if (MEM_32bits() && ((llBits + mlBits) > 24))
        BIT_flushBits(&blockStream);
      BIT_addBits(&blockStream, sequences[n].mlBase, mlBits);
      if (MEM_32bits() || (ofBits + mlBits + llBits > 56))
        BIT_flushBits(&blockStream);
      if (MEM_32bits() && longOffsets) {
        const unsigned int extraBits = ofBits - ((ofBits) < (((U32)(MEM_32bits() ? 25 : 57)) - 1) ? (ofBits) : (((U32)(MEM_32bits() ? 25 : 57)) - 1));
        if (extraBits) {
          BIT_addBits(&blockStream, sequences[n].offBase, extraBits);
          BIT_flushBits(&blockStream);
        }
        BIT_addBits(&blockStream, sequences[n].offBase >> extraBits, ofBits - extraBits);
      } else {
        BIT_addBits(&blockStream, sequences[n].offBase, ofBits);
      }
      BIT_flushBits(&blockStream);
      do {
      } while (0);
    }
  }
  do {
  } while (0);
  FSE_flushCState(&blockStream, &stateMatchLength);
  do {
  } while (0);
  FSE_flushCState(&blockStream, &stateOffsetBits);
  do {
  } while (0);
  FSE_flushCState(&blockStream, &stateLitLength);
  {
    const size_t streamSize = BIT_closeCStream(&blockStream);
    do {
      if (streamSize == 0) {
        do {
        } while (0);
        do {
          if (0) {
            _force_has_format_string("not enough space");
          }
        } while (0);
        do {
        } while (0);
        do {
        } while (0);
        return ((size_t)-ZSTD_error_dstSize_tooSmall);
      }
    } while (0);
    return streamSize;
  }
}

c_fn static size_t ZSTD_encodeSequences_default(void * dst, size_t dstCapacity, const FSE_CTable * CTable_MatchLength, const BYTE * mlCodeTable, const FSE_CTable * CTable_OffsetBits, const BYTE * ofCodeTable, const FSE_CTable * CTable_LitLength, const BYTE * llCodeTable, const SeqDef * sequences, size_t nbSeq, int longOffsets) {
  return ZSTD_encodeSequences_body(dst, dstCapacity, CTable_MatchLength, mlCodeTable, CTable_OffsetBits, ofCodeTable, CTable_LitLength, llCodeTable, sequences, nbSeq, longOffsets);
}

c_pp "static size_t ZSTD_encodeSequences_bmi2(void *, size_t, const FSE_CTable *, const BYTE *, const FSE_CTable *, const BYTE *, const FSE_CTable *, const BYTE *, const SeqDef *, size_t, int) __attribute__((target(\"lzcnt,bmi,bmi2\")));"
c_fn static size_t ZSTD_encodeSequences_bmi2(void * dst, size_t dstCapacity, const FSE_CTable * CTable_MatchLength, const BYTE * mlCodeTable, const FSE_CTable * CTable_OffsetBits, const BYTE * ofCodeTable, const FSE_CTable * CTable_LitLength, const BYTE * llCodeTable, const SeqDef * sequences, size_t nbSeq, int longOffsets) {
  return ZSTD_encodeSequences_body(dst, dstCapacity, CTable_MatchLength, mlCodeTable, CTable_OffsetBits, ofCodeTable, CTable_LitLength, llCodeTable, sequences, nbSeq, longOffsets);
}

c_fn size_t ZSTD_encodeSequences(void * dst, size_t dstCapacity, const FSE_CTable * CTable_MatchLength, const BYTE * mlCodeTable, const FSE_CTable * CTable_OffsetBits, const BYTE * ofCodeTable, const FSE_CTable * CTable_LitLength, const BYTE * llCodeTable, const SeqDef * sequences, size_t nbSeq, int longOffsets, int bmi2) {
  do {
  } while (0);
  if ((bmi2)) {
    return ZSTD_encodeSequences_bmi2(dst, dstCapacity, CTable_MatchLength, mlCodeTable, CTable_OffsetBits, ofCodeTable, CTable_LitLength, llCodeTable, sequences, nbSeq, longOffsets);
  }
  (void)bmi2;
  return ZSTD_encodeSequences_default(dst, dstCapacity, CTable_MatchLength, mlCodeTable, CTable_OffsetBits, ofCodeTable, CTable_LitLength, llCodeTable, sequences, nbSeq, longOffsets);
}

c_tu_end sourceTU

end Zstd.ZstdCompressSequences
