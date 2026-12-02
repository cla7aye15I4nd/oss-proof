import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zstd.ZstdLazy

open C99

c_tu_begin sourceTU "lib/compress/zstd_lazy.c"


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

c_typedef __c_vector(16) char __v16qi;

c_pp "static inline __m128i _mm_cmpeq_epi8(__m128i, __m128i) __attribute__((always_inline, target(\"sse2,no-evex512\")));"
c_fn static inline __m128i _mm_cmpeq_epi8(__m128i __a, __m128i __b) {
  return (__m128i)((__v16qi)__a == (__v16qi)__b);
}

c_fwd struct __loadu_si128;

c_pp "struct __attribute__((may_alias)) __loadu_si128;"
c_struct __loadu_si128 {
  __m128i_u __v;
} c_packed;

c_pp "static inline __m128i _mm_loadu_si128(const __m128i_u *) __attribute__((always_inline, target(\"sse2,no-evex512\")));"
c_fn static inline __m128i _mm_loadu_si128(const __m128i_u * __p) {
  return ((const struct __loadu_si128 *)__p)->__v;
}

c_pp "static inline __m128i _mm_set_epi8(char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char) __attribute__((always_inline, target(\"sse2,no-evex512\")));"
c_fn static inline __m128i _mm_set_epi8(char __b15, char __b14, char __b13, char __b12, char __b11, char __b10, char __b9, char __b8, char __b7, char __b6, char __b5, char __b4, char __b3, char __b2, char __b1, char __b0) {
  return (__m128i)(__v16qi){
  __b0, __b1, __b2, __b3, __b4, __b5, __b6, __b7,
  __b8, __b9, __b10, __b11, __b12, __b13, __b14, __b15
};
}

c_pp "static inline __m128i _mm_set1_epi8(char) __attribute__((always_inline, target(\"sse2,no-evex512\")));"
c_fn static inline __m128i _mm_set1_epi8(char __b) {
  return _mm_set_epi8(__b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b);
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

c_pp "static inline int _mm_movemask_epi8(__m128i) __attribute__((always_inline, target(\"sse2,no-evex512\")));"
c_fn static inline int _mm_movemask_epi8(__m128i __a) {
  return __builtin_ia32_pmovmskb128((__v16qi)__a);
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

c_fn static void ZSTD_updateDUBT(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE * iend, U32 mls) {
  const ZSTD_compressionParameters *const cParams = &ms->cParams;
  U32 *const hashTable = ms->hashTable;
  const U32 hashLog = cParams->hashLog;
  U32 *const bt = ms->chainTable;
  const U32 btLog = cParams->chainLog - 1;
  const U32 btMask = (1 << btLog) - 1;
  const BYTE *const base = ms->window.base;
  const U32 target = (U32)(ip - base);
  U32 idx = ms->nextToUpdate;
  if (idx != target)
    do {
    } while (0);
  ((void)0);
  (void)iend;
  ((void)0);
  for (; idx < target; idx++) {
    const size_t h = ZSTD_hashPtr(base + idx, hashLog, mls);
    const U32 matchIndex = hashTable[h];
    U32 *const nextCandidatePtr = bt + 2 * (idx & btMask);
    U32 *const sortMarkPtr = nextCandidatePtr + 1;
    do {
    } while (0);
    hashTable[h] = idx;
    *nextCandidatePtr = matchIndex;
    *sortMarkPtr = 1;
  }
  ms->nextToUpdate = target;
}

c_fn static void ZSTD_insertDUBT1(const ZSTD_MatchState_t * ms, U32 curr, const BYTE * inputEnd, U32 nbCompares, U32 btLow, const ZSTD_dictMode_e dictMode) {
  const ZSTD_compressionParameters *const cParams = &ms->cParams;
  U32 *const bt = ms->chainTable;
  const U32 btLog = cParams->chainLog - 1;
  const U32 btMask = (1 << btLog) - 1;
  size_t commonLengthSmaller = 0;
  size_t commonLengthLarger = 0;
  const BYTE *const base = ms->window.base;
  const BYTE *const dictBase = ms->window.dictBase;
  const U32 dictLimit = ms->window.dictLimit;
  const BYTE *const ip = (curr >= dictLimit) ? base + curr : dictBase + curr;
  const BYTE *const iend = (curr >= dictLimit) ? inputEnd : dictBase + dictLimit;
  const BYTE *const dictEnd = dictBase + dictLimit;
  const BYTE *const prefixStart = base + dictLimit;
  const BYTE * match;
  U32 * smallerPtr = bt + 2 * (curr & btMask);
  U32 * largerPtr = smallerPtr + 1;
  U32 matchIndex = *smallerPtr;
  U32 dummy32;
  const U32 windowValid = ms->window.lowLimit;
  const U32 maxDistance = 1U << cParams->windowLog;
  const U32 windowLow = (curr - windowValid > maxDistance) ? curr - maxDistance : windowValid;
  do {
  } while (0);
  ((void)0);
  ((void)0);
  for (; nbCompares && (matchIndex > windowLow); .-nbCompares) {
    U32 *const nextPtr = bt + 2 * (matchIndex & btMask);
    size_t matchLength = ((commonLengthSmaller) < (commonLengthLarger) ? (commonLengthSmaller) : (commonLengthLarger));
    ((void)0);
    if ((dictMode != ZSTD_extDict) || (matchIndex + matchLength >= dictLimit) || (curr < dictLimit)) {
      const BYTE *const mBase = ((dictMode != ZSTD_extDict) || (matchIndex + matchLength >= dictLimit)) ? base : dictBase;
      ((void)0);
      match = mBase + matchIndex;
      matchLength += ZSTD_count(ip + matchLength, match + matchLength, iend);
    } else {
      match = dictBase + matchIndex;
      matchLength += ZSTD_count_2segments(ip + matchLength, match + matchLength, iend, dictEnd, prefixStart);
      if (matchIndex + matchLength >= dictLimit)
        match = base + matchIndex;
    }
    do {
    } while (0);
    if (ip + matchLength == iend) {
      break;
    }
    if (match[matchLength] < ip[matchLength]) {
      *smallerPtr = matchIndex;
      commonLengthSmaller = matchLength;
      if (matchIndex <= btLow) {
        smallerPtr = &dummy32;
        break;
      }
      do {
      } while (0);
      smallerPtr = nextPtr + 1;
      matchIndex = nextPtr[1];
    } else {
      *largerPtr = matchIndex;
      commonLengthLarger = matchLength;
      if (matchIndex <= btLow) {
        largerPtr = &dummy32;
        break;
      }
      do {
      } while (0);
      largerPtr = nextPtr;
      matchIndex = nextPtr[0];
    }
  }
  *smallerPtr = *largerPtr = 0;
}

c_fn static size_t ZSTD_DUBT_findBetterDictMatch(const ZSTD_MatchState_t * ms, const BYTE *const ip, const BYTE *const iend, size_t * offsetPtr, size_t bestLength, U32 nbCompares, const U32 mls, const ZSTD_dictMode_e dictMode) {
  const ZSTD_MatchState_t *const dms = ms->dictMatchState;
  const ZSTD_compressionParameters *const dmsCParams = &dms->cParams;
  const U32 *const dictHashTable = dms->hashTable;
  const U32 hashLog = dmsCParams->hashLog;
  const size_t h = ZSTD_hashPtr(ip, hashLog, mls);
  U32 dictMatchIndex = dictHashTable[h];
  const BYTE *const base = ms->window.base;
  const BYTE *const prefixStart = base + ms->window.dictLimit;
  const U32 curr = (U32)(ip - base);
  const BYTE *const dictBase = dms->window.base;
  const BYTE *const dictEnd = dms->window.nextSrc;
  const U32 dictHighLimit = (U32)(dms->window.nextSrc - dms->window.base);
  const U32 dictLowLimit = dms->window.lowLimit;
  const U32 dictIndexDelta = ms->window.lowLimit - dictHighLimit;
  U32 *const dictBt = dms->chainTable;
  const U32 btLog = dmsCParams->chainLog - 1;
  const U32 btMask = (1 << btLog) - 1;
  const U32 btLow = (btMask >= dictHighLimit - dictLowLimit) ? dictLowLimit : dictHighLimit - btMask;
  size_t commonLengthSmaller = 0;
  size_t commonLengthLarger = 0;
  (void)dictMode;
  ((void)0);
  for (; nbCompares && (dictMatchIndex > dictLowLimit); .-nbCompares) {
    U32 *const nextPtr = dictBt + 2 * (dictMatchIndex & btMask);
    size_t matchLength = ((commonLengthSmaller) < (commonLengthLarger) ? (commonLengthSmaller) : (commonLengthLarger));
    const BYTE * match = dictBase + dictMatchIndex;
    matchLength += ZSTD_count_2segments(ip + matchLength, match + matchLength, iend, dictEnd, prefixStart);
    if (dictMatchIndex + matchLength >= dictHighLimit)
      match = base + dictMatchIndex + dictIndexDelta;
    if (matchLength > bestLength) {
      U32 matchIndex = dictMatchIndex + dictIndexDelta;
      if ((4 * (int)(matchLength - bestLength)) > (int)(ZSTD_highbit32(curr - matchIndex + 1) - ZSTD_highbit32((U32)offsetPtr[0] + 1))) {
        do {
        } while (0);
        bestLength = matchLength, *offsetPtr = (((void)0), curr - matchIndex + 3);
      }
      if (ip + matchLength == iend) {
        break;
      }
    }
    if (match[matchLength] < ip[matchLength]) {
      if (dictMatchIndex <= btLow) {
        break;
      }
      commonLengthSmaller = matchLength;
      dictMatchIndex = nextPtr[1];
    } else {
      if (dictMatchIndex <= btLow) {
        break;
      }
      commonLengthLarger = matchLength;
      dictMatchIndex = nextPtr[0];
    }
  }
  if (bestLength >= 3) {
    const U32 mIndex = curr - (U32)(((void)0), (*offsetPtr) - 3);
    (void)mIndex;
    do {
    } while (0);
  }
  return bestLength;
}

c_fn static size_t ZSTD_DUBT_findBestMatch(ZSTD_MatchState_t * ms, const BYTE *const ip, const BYTE *const iend, size_t * offBasePtr, const U32 mls, const ZSTD_dictMode_e dictMode) {
  const ZSTD_compressionParameters *const cParams = &ms->cParams;
  U32 *const hashTable = ms->hashTable;
  const U32 hashLog = cParams->hashLog;
  const size_t h = ZSTD_hashPtr(ip, hashLog, mls);
  U32 matchIndex = hashTable[h];
  const BYTE *const base = ms->window.base;
  const U32 curr = (U32)(ip - base);
  const U32 windowLow = ZSTD_getLowestMatchIndex(ms, curr, cParams->windowLog);
  U32 *const bt = ms->chainTable;
  const U32 btLog = cParams->chainLog - 1;
  const U32 btMask = (1 << btLog) - 1;
  const U32 btLow = (btMask >= curr) ? 0 : curr - btMask;
  const U32 unsortLimit = ((btLow) > (windowLow) ? (btLow) : (windowLow));
  U32 * nextCandidate = bt + 2 * (matchIndex & btMask);
  U32 * unsortedMark = bt + 2 * (matchIndex & btMask) + 1;
  U32 nbCompares = 1U << cParams->searchLog;
  U32 nbCandidates = nbCompares;
  U32 previousCandidate = 0;
  do {
  } while (0);
  ((void)0);
  ((void)0);
  while ((matchIndex > unsortLimit) && (*unsortedMark == 1) && (nbCandidates > 1)) {
    do {
    } while (0);
    *unsortedMark = previousCandidate;
    previousCandidate = matchIndex;
    matchIndex = *nextCandidate;
    nextCandidate = bt + 2 * (matchIndex & btMask);
    unsortedMark = bt + 2 * (matchIndex & btMask) + 1;
    nbCandidates.-;
  }
  if ((matchIndex > unsortLimit) && (*unsortedMark == 1)) {
    do {
    } while (0);
    *nextCandidate = *unsortedMark = 0;
  }
  matchIndex = previousCandidate;
  while (matchIndex) {
    U32 *const nextCandidateIdxPtr = bt + 2 * (matchIndex & btMask) + 1;
    const U32 nextCandidateIdx = *nextCandidateIdxPtr;
    ZSTD_insertDUBT1(ms, matchIndex, iend, nbCandidates, unsortLimit, dictMode);
    matchIndex = nextCandidateIdx;
    nbCandidates++;
  }
  {
    size_t commonLengthSmaller = 0;
    size_t commonLengthLarger = 0;
    const BYTE *const dictBase = ms->window.dictBase;
    const U32 dictLimit = ms->window.dictLimit;
    const BYTE *const dictEnd = dictBase + dictLimit;
    const BYTE *const prefixStart = base + dictLimit;
    U32 * smallerPtr = bt + 2 * (curr & btMask);
    U32 * largerPtr = bt + 2 * (curr & btMask) + 1;
    U32 matchEndIdx = curr + 8 + 1;
    U32 dummy32;
    size_t bestLength = 0;
    matchIndex = hashTable[h];
    hashTable[h] = curr;
    for (; nbCompares && (matchIndex > windowLow); .-nbCompares) {
      U32 *const nextPtr = bt + 2 * (matchIndex & btMask);
      size_t matchLength = ((commonLengthSmaller) < (commonLengthLarger) ? (commonLengthSmaller) : (commonLengthLarger));
      const BYTE * match;
      if ((dictMode != ZSTD_extDict) || (matchIndex + matchLength >= dictLimit)) {
        match = base + matchIndex;
        matchLength += ZSTD_count(ip + matchLength, match + matchLength, iend);
      } else {
        match = dictBase + matchIndex;
        matchLength += ZSTD_count_2segments(ip + matchLength, match + matchLength, iend, dictEnd, prefixStart);
        if (matchIndex + matchLength >= dictLimit)
          match = base + matchIndex;
      }
      if (matchLength > bestLength) {
        if (matchLength > matchEndIdx - matchIndex)
          matchEndIdx = matchIndex + (U32)matchLength;
        if ((4 * (int)(matchLength - bestLength)) > (int)(ZSTD_highbit32(curr - matchIndex + 1) - ZSTD_highbit32((U32)*offBasePtr)))
          bestLength = matchLength, *offBasePtr = (((void)0), curr - matchIndex + 3);
        if (ip + matchLength == iend) {
          if (dictMode == ZSTD_dictMatchState) {
            nbCompares = 0;
          }
          break;
        }
      }
      if (match[matchLength] < ip[matchLength]) {
        *smallerPtr = matchIndex;
        commonLengthSmaller = matchLength;
        if (matchIndex <= btLow) {
          smallerPtr = &dummy32;
          break;
        }
        smallerPtr = nextPtr + 1;
        matchIndex = nextPtr[1];
      } else {
        *largerPtr = matchIndex;
        commonLengthLarger = matchLength;
        if (matchIndex <= btLow) {
          largerPtr = &dummy32;
          break;
        }
        largerPtr = nextPtr;
        matchIndex = nextPtr[0];
      }
    }
    *smallerPtr = *largerPtr = 0;
    ((void)0);
    if (dictMode == ZSTD_dictMatchState && nbCompares) {
      bestLength = ZSTD_DUBT_findBetterDictMatch(ms, ip, iend, offBasePtr, bestLength, nbCompares, mls, dictMode);
    }
    ((void)0);
    ms->nextToUpdate = matchEndIdx - 8;
    if (bestLength >= 3) {
      const U32 mIndex = curr - (U32)(((void)0), (*offBasePtr) - 3);
      (void)mIndex;
      do {
      } while (0);
    }
    return bestLength;
  }
}

c_pp "static inline size_t ZSTD_BtFindBestMatch(ZSTD_MatchState_t *, const BYTE *const, const BYTE *const, size_t *, const U32, const ZSTD_dictMode_e) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_BtFindBestMatch(ZSTD_MatchState_t * ms, const BYTE *const ip, const BYTE *const iLimit, size_t * offBasePtr, const U32 mls, const ZSTD_dictMode_e dictMode) {
  do {
  } while (0);
  if (ip < ms->window.base + ms->nextToUpdate)
    return 0;
  ZSTD_updateDUBT(ms, ip, iLimit, mls);
  return ZSTD_DUBT_findBestMatch(ms, ip, iLimit, offBasePtr, mls, dictMode);
}

c_fn void ZSTD_dedicatedDictSearch_lazy_loadDictionary(ZSTD_MatchState_t * ms, const BYTE *const ip) {
  const BYTE *const base = ms->window.base;
  const U32 target = (U32)(ip - base);
  U32 *const hashTable = ms->hashTable;
  U32 *const chainTable = ms->chainTable;
  const U32 chainSize = 1 << ms->cParams.chainLog;
  U32 idx = ms->nextToUpdate;
  const U32 minChain = chainSize < target - idx ? target - chainSize : idx;
  const U32 bucketSize = 1 << 2;
  const U32 cacheSize = bucketSize - 1;
  const U32 chainAttempts = (1 << ms->cParams.searchLog) - cacheSize;
  const U32 chainLimit = chainAttempts > 255 ? 255 : chainAttempts;
  const U32 hashLog = ms->cParams.hashLog - 2;
  U32 *const tmpHashTable = hashTable;
  U32 *const tmpChainTable = hashTable + ((size_t)1 << hashLog);
  const U32 tmpChainSize = (U32)((1 << 2) - 1) << hashLog;
  const U32 tmpMinChain = tmpChainSize < target ? target - tmpChainSize : idx;
  U32 hashIdx;
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  for (; idx < target; idx++) {
    const U32 h = (U32)ZSTD_hashPtr(base + idx, hashLog, ms->cParams.minMatch);
    if (idx >= tmpMinChain) {
      tmpChainTable[idx - tmpMinChain] = hashTable[h];
    }
    tmpHashTable[h] = idx;
  }
  {
    U32 chainPos = 0;
    for (hashIdx = 0; hashIdx < (1U << hashLog); hashIdx++) {
      U32 count;
      U32 countBeyondMinChain = 0;
      U32 i = tmpHashTable[hashIdx];
      for (count = 0; i >= tmpMinChain && count < cacheSize; count++) {
        if (i < minChain) {
          countBeyondMinChain++;
        }
        i = tmpChainTable[i - tmpMinChain];
      }
      if (count == cacheSize) {
        for (count = 0; count < chainLimit; ) {
          if (i < minChain) {
            if (!i || ++countBeyondMinChain > cacheSize) {
              break;
            }
          }
          chainTable[chainPos++] = i;
          count++;
          if (i < tmpMinChain) {
            break;
          }
          i = tmpChainTable[i - tmpMinChain];
        }
      } else {
        count = 0;
      }
      if (count) {
        tmpHashTable[hashIdx] = ((chainPos - count) << 8) + count;
      } else {
        tmpHashTable[hashIdx] = 0;
      }
    }
    ((void)0);
  }
  for (hashIdx = (1 << hashLog); hashIdx; ) {
    const U32 bucketIdx = .-hashIdx << 2;
    const U32 chainPackedPointer = tmpHashTable[hashIdx];
    U32 i;
    for (i = 0; i < cacheSize; i++) {
      hashTable[bucketIdx + i] = 0;
    }
    hashTable[bucketIdx + bucketSize - 1] = chainPackedPointer;
  }
  for (idx = ms->nextToUpdate; idx < target; idx++) {
    const U32 h = (U32)ZSTD_hashPtr(base + idx, hashLog, ms->cParams.minMatch) << 2;
    U32 i;
    for (i = cacheSize - 1; i; i.-)
      hashTable[h + i] = hashTable[h + i - 1];
    hashTable[h] = idx;
  }
  ms->nextToUpdate = target;
}

c_pp "static inline size_t ZSTD_dedicatedDictSearch_lazy_search(size_t *, size_t, U32, const ZSTD_MatchState_t *const, const BYTE *const, const BYTE *const, const BYTE *const, const U32, const U32, const size_t) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_dedicatedDictSearch_lazy_search(size_t * offsetPtr, size_t ml, U32 nbAttempts, const ZSTD_MatchState_t *const dms, const BYTE *const ip, const BYTE *const iLimit, const BYTE *const prefixStart, const U32 curr, const U32 dictLimit, const size_t ddsIdx) {
  const U32 ddsLowestIndex = dms->window.dictLimit;
  const BYTE *const ddsBase = dms->window.base;
  const BYTE *const ddsEnd = dms->window.nextSrc;
  const U32 ddsSize = (U32)(ddsEnd - ddsBase);
  const U32 ddsIndexDelta = dictLimit - ddsSize;
  const U32 bucketSize = (1 << 2);
  const U32 bucketLimit = nbAttempts < bucketSize - 1 ? nbAttempts : bucketSize - 1;
  U32 ddsAttempt;
  U32 matchIndex;
  for (ddsAttempt = 0; ddsAttempt < bucketSize - 1; ddsAttempt++) {
    __builtin_prefetch((ddsBase + dms->hashTable[ddsIdx + ddsAttempt]), 0, 3);
  }
  {
    const U32 chainPackedPointer = dms->hashTable[ddsIdx + bucketSize - 1];
    const U32 chainIndex = chainPackedPointer >> 8;
    __builtin_prefetch((&dms->chainTable[chainIndex]), 0, 3);
  }
  for (ddsAttempt = 0; ddsAttempt < bucketLimit; ddsAttempt++) {
    size_t currentMl = 0;
    const BYTE * match;
    matchIndex = dms->hashTable[ddsIdx + ddsAttempt];
    match = ddsBase + matchIndex;
    if (!matchIndex) {
      return ml;
    }
    (void)ddsLowestIndex;
    ((void)0);
    ((void)0);
    if (MEM_read32(match) == MEM_read32(ip)) {
      currentMl = ZSTD_count_2segments(ip + 4, match + 4, iLimit, ddsEnd, prefixStart) + 4;
    }
    if (currentMl > ml) {
      ml = currentMl;
      *offsetPtr = (((void)0), curr - (matchIndex + ddsIndexDelta) + 3);
      if (ip + currentMl == iLimit) {
        return ml;
      }
    }
  }
  {
    const U32 chainPackedPointer = dms->hashTable[ddsIdx + bucketSize - 1];
    U32 chainIndex = chainPackedPointer >> 8;
    const U32 chainLength = chainPackedPointer & 255;
    const U32 chainAttempts = nbAttempts - ddsAttempt;
    const U32 chainLimit = chainAttempts > chainLength ? chainLength : chainAttempts;
    U32 chainAttempt;
    for (chainAttempt = 0; chainAttempt < chainLimit; chainAttempt++) {
      __builtin_prefetch((ddsBase + dms->chainTable[chainIndex + chainAttempt]), 0, 3);
    }
    for (chainAttempt = 0; chainAttempt < chainLimit; chainAttempt++, chainIndex++) {
      size_t currentMl = 0;
      const BYTE * match;
      matchIndex = dms->chainTable[chainIndex];
      match = ddsBase + matchIndex;
      ((void)0);
      ((void)0);
      if (MEM_read32(match) == MEM_read32(ip)) {
        currentMl = ZSTD_count_2segments(ip + 4, match + 4, iLimit, ddsEnd, prefixStart) + 4;
      }
      if (currentMl > ml) {
        ml = currentMl;
        *offsetPtr = (((void)0), curr - (matchIndex + ddsIndexDelta) + 3);
        if (ip + currentMl == iLimit)
          break;
      }
    }
  }
  return ml;
}

c_pp "static inline U32 ZSTD_insertAndFindFirstIndex_internal(ZSTD_MatchState_t *, const ZSTD_compressionParameters *const, const BYTE *, const U32, const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline U32 ZSTD_insertAndFindFirstIndex_internal(ZSTD_MatchState_t * ms, const ZSTD_compressionParameters *const cParams, const BYTE * ip, const U32 mls, const U32 lazySkipping) {
  U32 *const hashTable = ms->hashTable;
  const U32 hashLog = cParams->hashLog;
  U32 *const chainTable = ms->chainTable;
  const U32 chainMask = (1 << cParams->chainLog) - 1;
  const BYTE *const base = ms->window.base;
  const U32 target = (U32)(ip - base);
  U32 idx = ms->nextToUpdate;
  while (idx < target) {
    const size_t h = ZSTD_hashPtr(base + idx, hashLog, mls);
    chainTable[(idx) & (chainMask)] = hashTable[h];
    hashTable[h] = idx;
    idx++;
    if (lazySkipping)
      break;
  }
  ms->nextToUpdate = target;
  return hashTable[ZSTD_hashPtr(ip, hashLog, mls)];
}

c_fn U32 ZSTD_insertAndFindFirstIndex(ZSTD_MatchState_t * ms, const BYTE * ip) {
  const ZSTD_compressionParameters *const cParams = &ms->cParams;
  return ZSTD_insertAndFindFirstIndex_internal(ms, cParams, ip, ms->cParams.minMatch, 0);
}

c_pp "static inline size_t ZSTD_HcFindBestMatch(ZSTD_MatchState_t *, const BYTE *const, const BYTE *const, size_t *, const U32, const ZSTD_dictMode_e) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_HcFindBestMatch(ZSTD_MatchState_t * ms, const BYTE *const ip, const BYTE *const iLimit, size_t * offsetPtr, const U32 mls, const ZSTD_dictMode_e dictMode) {
  const ZSTD_compressionParameters *const cParams = &ms->cParams;
  U32 *const chainTable = ms->chainTable;
  const U32 chainSize = (1 << cParams->chainLog);
  const U32 chainMask = chainSize - 1;
  const BYTE *const base = ms->window.base;
  const BYTE *const dictBase = ms->window.dictBase;
  const U32 dictLimit = ms->window.dictLimit;
  const BYTE *const prefixStart = base + dictLimit;
  const BYTE *const dictEnd = dictBase + dictLimit;
  const U32 curr = (U32)(ip - base);
  const U32 maxDistance = 1U << cParams->windowLog;
  const U32 lowestValid = ms->window.lowLimit;
  const U32 withinMaxDistance = (curr - lowestValid > maxDistance) ? curr - maxDistance : lowestValid;
  const U32 isDictionary = (ms->loadedDictEnd != 0);
  const U32 lowLimit = isDictionary ? lowestValid : withinMaxDistance;
  const U32 minChain = curr > chainSize ? curr - chainSize : 0;
  U32 nbAttempts = 1U << cParams->searchLog;
  size_t ml = 4 - 1;
  const ZSTD_MatchState_t *const dms = ms->dictMatchState;
  const U32 ddsHashLog = dictMode == ZSTD_dedicatedDictSearch ? dms->cParams.hashLog - 2 : 0;
  const size_t ddsIdx = dictMode == ZSTD_dedicatedDictSearch ? ZSTD_hashPtr(ip, ddsHashLog, mls) << 2 : 0;
  U32 matchIndex;
  if (dictMode == ZSTD_dedicatedDictSearch) {
    const U32 * entry = &dms->hashTable[ddsIdx];
    __builtin_prefetch((entry), 0, 3);
  }
  matchIndex = ZSTD_insertAndFindFirstIndex_internal(ms, cParams, ip, mls, ms->lazySkipping);
  for (; (matchIndex >= lowLimit) & (nbAttempts > 0); nbAttempts.-) {
    size_t currentMl = 0;
    if ((dictMode != ZSTD_extDict) || matchIndex >= dictLimit) {
      const BYTE *const match = base + matchIndex;
      ((void)0);
      if (MEM_read32(match + ml - 3) == MEM_read32(ip + ml - 3))
        currentMl = ZSTD_count(ip, match, iLimit);
    } else {
      const BYTE *const match = dictBase + matchIndex;
      ((void)0);
      if (MEM_read32(match) == MEM_read32(ip))
        currentMl = ZSTD_count_2segments(ip + 4, match + 4, iLimit, dictEnd, prefixStart) + 4;
    }
    if (currentMl > ml) {
      ml = currentMl;
      *offsetPtr = (((void)0), curr - matchIndex + 3);
      if (ip + currentMl == iLimit)
        break;
    }
    if (matchIndex <= minChain)
      break;
    matchIndex = chainTable[(matchIndex) & (chainMask)];
  }
  ((void)0);
  if (dictMode == ZSTD_dedicatedDictSearch) {
    ml = ZSTD_dedicatedDictSearch_lazy_search(offsetPtr, ml, nbAttempts, dms, ip, iLimit, prefixStart, curr, dictLimit, ddsIdx);
  } else
    if (dictMode == ZSTD_dictMatchState) {
      const U32 *const dmsChainTable = dms->chainTable;
      const U32 dmsChainSize = (1 << dms->cParams.chainLog);
      const U32 dmsChainMask = dmsChainSize - 1;
      const U32 dmsLowestIndex = dms->window.dictLimit;
      const BYTE *const dmsBase = dms->window.base;
      const BYTE *const dmsEnd = dms->window.nextSrc;
      const U32 dmsSize = (U32)(dmsEnd - dmsBase);
      const U32 dmsIndexDelta = dictLimit - dmsSize;
      const U32 dmsMinChain = dmsSize > dmsChainSize ? dmsSize - dmsChainSize : 0;
      matchIndex = dms->hashTable[ZSTD_hashPtr(ip, dms->cParams.hashLog, mls)];
      for (; (matchIndex >= dmsLowestIndex) & (nbAttempts > 0); nbAttempts.-) {
        size_t currentMl = 0;
        const BYTE *const match = dmsBase + matchIndex;
        ((void)0);
        if (MEM_read32(match) == MEM_read32(ip))
          currentMl = ZSTD_count_2segments(ip + 4, match + 4, iLimit, dmsEnd, prefixStart) + 4;
        if (currentMl > ml) {
          ml = currentMl;
          ((void)0);
          *offsetPtr = (((void)0), curr - (matchIndex + dmsIndexDelta) + 3);
          if (ip + currentMl == iLimit)
            break;
        }
        if (matchIndex <= dmsMinChain)
          break;
        matchIndex = dmsChainTable[matchIndex & dmsChainMask];
      }
    }
  return ml;
}

c_typedef U64 ZSTD_VecMask;

c_pp "__attribute__((unused))"
c_fn static inline U32 ZSTD_VecMask_next(ZSTD_VecMask val) {
  return ZSTD_countTrailingZeros64(val);
}

c_pp "static inline U32 ZSTD_row_nextIndex(BYTE *const, const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline U32 ZSTD_row_nextIndex(BYTE *const tagRow, const U32 rowMask) {
  U32 next = (*tagRow - 1) & rowMask;
  next += (next == 0) ? rowMask : 0;
  *tagRow = (BYTE)next;
  return next;
}

c_pp "__attribute__((unused))"
c_fn static inline int ZSTD_isAligned(const void * ptr, size_t align) {
  ((void)0);
  return (((size_t)ptr) & (align - 1)) == 0;
}

c_pp "static inline void ZSTD_row_prefetch(const U32 *, const BYTE *, const U32, const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_row_prefetch(const U32 * hashTable, const BYTE * tagTable, const U32 relRow, const U32 rowLog) {
  __builtin_prefetch((hashTable + relRow), 0, 3);
  if (rowLog >= 5) {
    __builtin_prefetch((hashTable + relRow + 16), 0, 3);
  }
  __builtin_prefetch((tagTable + relRow), 0, 3);
  if (rowLog == 6) {
    __builtin_prefetch((tagTable + relRow + 32), 0, 3);
  }
  ((void)0);
  ((void)0);
  ((void)0);
}

c_pp "static inline void ZSTD_row_fillHashCache(ZSTD_MatchState_t *, const BYTE *, const U32, const U32, U32, const BYTE *const) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_row_fillHashCache(ZSTD_MatchState_t * ms, const BYTE * base, const U32 rowLog, const U32 mls, U32 idx, const BYTE *const iLimit) {
  const U32 *const hashTable = ms->hashTable;
  const BYTE *const tagTable = ms->tagTable;
  const U32 hashLog = ms->rowHashLog;
  const U32 maxElemsToPrefetch = (base + idx) > iLimit ? 0 : (U32)(iLimit - (base + idx) + 1);
  const U32 lim = idx + ((8) < (maxElemsToPrefetch) ? (8) : (maxElemsToPrefetch));
  for (; idx < lim; ++idx) {
    const U32 hash = (U32)ZSTD_hashPtrSalted(base + idx, hashLog + 8, mls, ms->hashSalt);
    const U32 row = (hash >> 8) << rowLog;
    ZSTD_row_prefetch(hashTable, tagTable, row, rowLog);
    ms->hashCache[idx & (8 - 1)] = hash;
  }
  do {
  } while (0);
}

c_pp "static inline U32 ZSTD_row_nextCachedHash(U32 *, const U32 *, const BYTE *, const BYTE *, U32, const U32, const U32, const U32, const U64) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline U32 ZSTD_row_nextCachedHash(U32 * cache, const U32 * hashTable, const BYTE * tagTable, const BYTE * base, U32 idx, const U32 hashLog, const U32 rowLog, const U32 mls, const U64 hashSalt) {
  const U32 newHash = (U32)ZSTD_hashPtrSalted(base + idx + 8, hashLog + 8, mls, hashSalt);
  const U32 row = (newHash >> 8) << rowLog;
  ZSTD_row_prefetch(hashTable, tagTable, row, rowLog);
  {
    const U32 hash = cache[idx & (8 - 1)];
    cache[idx & (8 - 1)] = newHash;
    return hash;
  }
}

c_pp "static inline void ZSTD_row_update_internalImpl(ZSTD_MatchState_t *, U32, const U32, const U32, const U32, const U32, const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_row_update_internalImpl(ZSTD_MatchState_t * ms, U32 updateStartIdx, const U32 updateEndIdx, const U32 mls, const U32 rowLog, const U32 rowMask, const U32 useCache) {
  U32 *const hashTable = ms->hashTable;
  BYTE *const tagTable = ms->tagTable;
  const U32 hashLog = ms->rowHashLog;
  const BYTE *const base = ms->window.base;
  do {
  } while (0);
  for (; updateStartIdx < updateEndIdx; ++updateStartIdx) {
    const U32 hash = useCache ? ZSTD_row_nextCachedHash(ms->hashCache, hashTable, tagTable, base, updateStartIdx, hashLog, rowLog, mls, ms->hashSalt) : (U32)ZSTD_hashPtrSalted(base + updateStartIdx, hashLog + 8, mls, ms->hashSalt);
    const U32 relRow = (hash >> 8) << rowLog;
    U32 *const row = hashTable + relRow;
    BYTE * tagRow = tagTable + relRow;
    const U32 pos = ZSTD_row_nextIndex(tagRow, rowMask);
    ((void)0);
    tagRow[pos] = hash & ((1U << 8) - 1);
    row[pos] = updateStartIdx;
  }
}

c_pp "static inline void ZSTD_row_update_internal(ZSTD_MatchState_t *, const BYTE *, const U32, const U32, const U32, const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void ZSTD_row_update_internal(ZSTD_MatchState_t * ms, const BYTE * ip, const U32 mls, const U32 rowLog, const U32 rowMask, const U32 useCache) {
  U32 idx = ms->nextToUpdate;
  const BYTE *const base = ms->window.base;
  const U32 target = (U32)(ip - base);
  const U32 kSkipThreshold = 384;
  const U32 kMaxMatchStartPositionsToUpdate = 96;
  const U32 kMaxMatchEndPositionsToUpdate = 32;
  if (useCache) {
    if ((__builtin_expect((target - idx > kSkipThreshold), 0))) {
      const U32 bound = idx + kMaxMatchStartPositionsToUpdate;
      ZSTD_row_update_internalImpl(ms, idx, bound, mls, rowLog, rowMask, useCache);
      idx = target - kMaxMatchEndPositionsToUpdate;
      ZSTD_row_fillHashCache(ms, base, rowLog, mls, idx, ip + 1);
    }
  }
  ((void)0);
  ZSTD_row_update_internalImpl(ms, idx, target, mls, rowLog, rowMask, useCache);
  ms->nextToUpdate = target;
}

c_fn void ZSTD_row_update(ZSTD_MatchState_t *const ms, const BYTE * ip) {
  const U32 rowLog = (((4) > (((ms->cParams.searchLog) < (6) ? (ms->cParams.searchLog) : (6))) ? (4) : (((ms->cParams.searchLog) < (6) ? (ms->cParams.searchLog) : (6)))));
  const U32 rowMask = (1U << rowLog) - 1;
  const U32 mls = ((ms->cParams.minMatch) < (6) ? (ms->cParams.minMatch) : (6));
  do {
  } while (0);
  ZSTD_row_update_internal(ms, ip, mls, rowLog, rowMask, 0);
}

c_pp "static inline U32 ZSTD_row_matchMaskGroupWidth(const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline U32 ZSTD_row_matchMaskGroupWidth(const U32 rowEntries) {
  ((void)0);
  ((void)0);
  (void)rowEntries;
  return 1;
}

c_pp "static inline ZSTD_VecMask ZSTD_row_getSSEMask(int, const BYTE *const, const BYTE, const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline ZSTD_VecMask ZSTD_row_getSSEMask(int nbChunks, const BYTE *const src, const BYTE tag, const U32 head) {
  const __m128i comparisonMask = _mm_set1_epi8((char)tag);
  int matches[4] = { 0 };
  int i;
  ((void)0);
  for (i = 0; i < nbChunks; i++) {
    const __m128i chunk = _mm_loadu_si128((const __m128i *)(const void *)(src + 16 * i));
    const __m128i equalMask = _mm_cmpeq_epi8(chunk, comparisonMask);
    matches[i] = _mm_movemask_epi8(equalMask);
  }
  if (nbChunks == 1)
    return ZSTD_rotateRight_U16((U16)matches[0], head);
  if (nbChunks == 2)
    return ZSTD_rotateRight_U32((U32)matches[1] << 16 | (U32)matches[0], head);
  ((void)0);
  return ZSTD_rotateRight_U64((U64)matches[3] << 48 | (U64)matches[2] << 32 | (U64)matches[1] << 16 | (U64)matches[0], head);
}

c_pp "static inline ZSTD_VecMask ZSTD_row_getMatchMask(const BYTE *const, const BYTE, const U32, const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline ZSTD_VecMask ZSTD_row_getMatchMask(const BYTE *const tagRow, const BYTE tag, const U32 headGrouped, const U32 rowEntries) {
  const BYTE *const src = tagRow;
  ((void)0);
  ((void)0);
  ((void)0);
  return ZSTD_row_getSSEMask(rowEntries / 16, src, tag, headGrouped);
}

c_pp "static inline size_t ZSTD_RowFindBestMatch(ZSTD_MatchState_t *, const BYTE *const, const BYTE *const, size_t *, const U32, const ZSTD_dictMode_e, const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_RowFindBestMatch(ZSTD_MatchState_t * ms, const BYTE *const ip, const BYTE *const iLimit, size_t * offsetPtr, const U32 mls, const ZSTD_dictMode_e dictMode, const U32 rowLog) {
  U32 *const hashTable = ms->hashTable;
  BYTE *const tagTable = ms->tagTable;
  U32 *const hashCache = ms->hashCache;
  const U32 hashLog = ms->rowHashLog;
  const ZSTD_compressionParameters *const cParams = &ms->cParams;
  const BYTE *const base = ms->window.base;
  const BYTE *const dictBase = ms->window.dictBase;
  const U32 dictLimit = ms->window.dictLimit;
  const BYTE *const prefixStart = base + dictLimit;
  const BYTE *const dictEnd = dictBase + dictLimit;
  const U32 curr = (U32)(ip - base);
  const U32 maxDistance = 1U << cParams->windowLog;
  const U32 lowestValid = ms->window.lowLimit;
  const U32 withinMaxDistance = (curr - lowestValid > maxDistance) ? curr - maxDistance : lowestValid;
  const U32 isDictionary = (ms->loadedDictEnd != 0);
  const U32 lowLimit = isDictionary ? lowestValid : withinMaxDistance;
  const U32 rowEntries = (1U << rowLog);
  const U32 rowMask = rowEntries - 1;
  const U32 cappedSearchLog = ((cParams->searchLog) < (rowLog) ? (cParams->searchLog) : (rowLog));
  const U32 groupWidth = ZSTD_row_matchMaskGroupWidth(rowEntries);
  const U64 hashSalt = ms->hashSalt;
  U32 nbAttempts = 1U << cappedSearchLog;
  size_t ml = 4 - 1;
  U32 hash;
  const ZSTD_MatchState_t *const dms = ms->dictMatchState;
  size_t ddsIdx = 0;
  U32 ddsExtraAttempts = 0;
  U32 dmsTag = 0;
  U32 * dmsRow = 0;
  BYTE * dmsTagRow = 0;
  if (dictMode == ZSTD_dedicatedDictSearch) {
    const U32 ddsHashLog = dms->cParams.hashLog - 2;
    {
      ddsIdx = ZSTD_hashPtr(ip, ddsHashLog, mls) << 2;
      __builtin_prefetch((&dms->hashTable[ddsIdx]), 0, 3);
    }
    ddsExtraAttempts = cParams->searchLog > rowLog ? 1U << (cParams->searchLog - rowLog) : 0;
  }
  if (dictMode == ZSTD_dictMatchState) {
    U32 *const dmsHashTable = dms->hashTable;
    BYTE *const dmsTagTable = dms->tagTable;
    const U32 dmsHash = (U32)ZSTD_hashPtr(ip, dms->rowHashLog + 8, mls);
    const U32 dmsRelRow = (dmsHash >> 8) << rowLog;
    dmsTag = dmsHash & ((1U << 8) - 1);
    dmsTagRow = (BYTE *)(dmsTagTable + dmsRelRow);
    dmsRow = dmsHashTable + dmsRelRow;
    ZSTD_row_prefetch(dmsHashTable, dmsTagTable, dmsRelRow, rowLog);
  }
  if (!ms->lazySkipping) {
    ZSTD_row_update_internal(ms, ip, mls, rowLog, rowMask, 1);
    hash = ZSTD_row_nextCachedHash(hashCache, hashTable, tagTable, base, curr, hashLog, rowLog, mls, hashSalt);
  } else {
    hash = (U32)ZSTD_hashPtrSalted(ip, hashLog + 8, mls, hashSalt);
    ms->nextToUpdate = curr;
  }
  ms->hashSaltEntropy += hash;
  {
    const U32 relRow = (hash >> 8) << rowLog;
    const U32 tag = hash & ((1U << 8) - 1);
    U32 *const row = hashTable + relRow;
    BYTE * tagRow = (BYTE *)(tagTable + relRow);
    const U32 headGrouped = (*tagRow & rowMask) * groupWidth;
    U32 matchBuffer[64];
    size_t numMatches = 0;
    size_t currMatch = 0;
    ZSTD_VecMask matches = ZSTD_row_getMatchMask(tagRow, (BYTE)tag, headGrouped, rowEntries);
    for (; (matches > 0) && (nbAttempts > 0); matches &= (matches - 1)) {
      const U32 matchPos = ((headGrouped + ZSTD_VecMask_next(matches)) / groupWidth) & rowMask;
      const U32 matchIndex = row[matchPos];
      if (matchPos == 0)
        continue;
      ((void)0);
      if (matchIndex < lowLimit)
        break;
      if ((dictMode != ZSTD_extDict) || matchIndex >= dictLimit) {
        __builtin_prefetch((base + matchIndex), 0, 3);
      } else {
        __builtin_prefetch((dictBase + matchIndex), 0, 3);
      }
      matchBuffer[numMatches++] = matchIndex;
      .-nbAttempts;
    }
    {
      const U32 pos = ZSTD_row_nextIndex(tagRow, rowMask);
      tagRow[pos] = (BYTE)tag;
      row[pos] = ms->nextToUpdate++;
    }
    for (; currMatch < numMatches; ++currMatch) {
      const U32 matchIndex = matchBuffer[currMatch];
      size_t currentMl = 0;
      ((void)0);
      ((void)0);
      if ((dictMode != ZSTD_extDict) || matchIndex >= dictLimit) {
        const BYTE *const match = base + matchIndex;
        ((void)0);
        if (MEM_read32(match + ml - 3) == MEM_read32(ip + ml - 3))
          currentMl = ZSTD_count(ip, match, iLimit);
      } else {
        const BYTE *const match = dictBase + matchIndex;
        ((void)0);
        if (MEM_read32(match) == MEM_read32(ip))
          currentMl = ZSTD_count_2segments(ip + 4, match + 4, iLimit, dictEnd, prefixStart) + 4;
      }
      if (currentMl > ml) {
        ml = currentMl;
        *offsetPtr = (((void)0), curr - matchIndex + 3);
        if (ip + currentMl == iLimit)
          break;
      }
    }
  }
  ((void)0);
  if (dictMode == ZSTD_dedicatedDictSearch) {
    ml = ZSTD_dedicatedDictSearch_lazy_search(offsetPtr, ml, nbAttempts + ddsExtraAttempts, dms, ip, iLimit, prefixStart, curr, dictLimit, ddsIdx);
  } else
    if (dictMode == ZSTD_dictMatchState) {
      const U32 dmsLowestIndex = dms->window.dictLimit;
      const BYTE *const dmsBase = dms->window.base;
      const BYTE *const dmsEnd = dms->window.nextSrc;
      const U32 dmsSize = (U32)(dmsEnd - dmsBase);
      const U32 dmsIndexDelta = dictLimit - dmsSize;
      {
        const U32 headGrouped = (*dmsTagRow & rowMask) * groupWidth;
        U32 matchBuffer[64];
        size_t numMatches = 0;
        size_t currMatch = 0;
        ZSTD_VecMask matches = ZSTD_row_getMatchMask(dmsTagRow, (BYTE)dmsTag, headGrouped, rowEntries);
        for (; (matches > 0) && (nbAttempts > 0); matches &= (matches - 1)) {
          const U32 matchPos = ((headGrouped + ZSTD_VecMask_next(matches)) / groupWidth) & rowMask;
          const U32 matchIndex = dmsRow[matchPos];
          if (matchPos == 0)
            continue;
          if (matchIndex < dmsLowestIndex)
            break;
          __builtin_prefetch((dmsBase + matchIndex), 0, 3);
          matchBuffer[numMatches++] = matchIndex;
          .-nbAttempts;
        }
        for (; currMatch < numMatches; ++currMatch) {
          const U32 matchIndex = matchBuffer[currMatch];
          size_t currentMl = 0;
          ((void)0);
          ((void)0);
          {
            const BYTE *const match = dmsBase + matchIndex;
            ((void)0);
            if (MEM_read32(match) == MEM_read32(ip))
              currentMl = ZSTD_count_2segments(ip + 4, match + 4, iLimit, dmsEnd, prefixStart) + 4;
          }
          if (currentMl > ml) {
            ml = currentMl;
            ((void)0);
            *offsetPtr = (((void)0), curr - (matchIndex + dmsIndexDelta) + 3);
            if (ip + currentMl == iLimit)
              break;
          }
        }
      }
    }
  return ml;
}

c_pp "static size_t ZSTD_RowFindBestMatch_noDict_4_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_noDict_4_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 4, ZSTD_noDict, 4);
}

c_pp "static size_t ZSTD_RowFindBestMatch_noDict_4_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_noDict_4_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 4, ZSTD_noDict, 5);
}

c_pp "static size_t ZSTD_RowFindBestMatch_noDict_4_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_noDict_4_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 4, ZSTD_noDict, 6);
}

c_pp "static size_t ZSTD_RowFindBestMatch_noDict_5_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_noDict_5_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 5, ZSTD_noDict, 4);
}

c_pp "static size_t ZSTD_RowFindBestMatch_noDict_5_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_noDict_5_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 5, ZSTD_noDict, 5);
}

c_pp "static size_t ZSTD_RowFindBestMatch_noDict_5_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_noDict_5_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 5, ZSTD_noDict, 6);
}

c_pp "static size_t ZSTD_RowFindBestMatch_noDict_6_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_noDict_6_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 6, ZSTD_noDict, 4);
}

c_pp "static size_t ZSTD_RowFindBestMatch_noDict_6_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_noDict_6_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 6, ZSTD_noDict, 5);
}

c_pp "static size_t ZSTD_RowFindBestMatch_noDict_6_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_noDict_6_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 6, ZSTD_noDict, 6);
}

c_pp "static size_t ZSTD_RowFindBestMatch_extDict_4_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_extDict_4_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 4, ZSTD_extDict, 4);
}

c_pp "static size_t ZSTD_RowFindBestMatch_extDict_4_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_extDict_4_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 4, ZSTD_extDict, 5);
}

c_pp "static size_t ZSTD_RowFindBestMatch_extDict_4_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_extDict_4_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 4, ZSTD_extDict, 6);
}

c_pp "static size_t ZSTD_RowFindBestMatch_extDict_5_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_extDict_5_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 5, ZSTD_extDict, 4);
}

c_pp "static size_t ZSTD_RowFindBestMatch_extDict_5_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_extDict_5_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 5, ZSTD_extDict, 5);
}

c_pp "static size_t ZSTD_RowFindBestMatch_extDict_5_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_extDict_5_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 5, ZSTD_extDict, 6);
}

c_pp "static size_t ZSTD_RowFindBestMatch_extDict_6_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_extDict_6_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 6, ZSTD_extDict, 4);
}

c_pp "static size_t ZSTD_RowFindBestMatch_extDict_6_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_extDict_6_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 6, ZSTD_extDict, 5);
}

c_pp "static size_t ZSTD_RowFindBestMatch_extDict_6_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_extDict_6_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 6, ZSTD_extDict, 6);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dictMatchState_4_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dictMatchState_4_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 4, ZSTD_dictMatchState, 4);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dictMatchState_4_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dictMatchState_4_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 4, ZSTD_dictMatchState, 5);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dictMatchState_4_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dictMatchState_4_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 4, ZSTD_dictMatchState, 6);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dictMatchState_5_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dictMatchState_5_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 5, ZSTD_dictMatchState, 4);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dictMatchState_5_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dictMatchState_5_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 5, ZSTD_dictMatchState, 5);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dictMatchState_5_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dictMatchState_5_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 5, ZSTD_dictMatchState, 6);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dictMatchState_6_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dictMatchState_6_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 6, ZSTD_dictMatchState, 4);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dictMatchState_6_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dictMatchState_6_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 6, ZSTD_dictMatchState, 5);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dictMatchState_6_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dictMatchState_6_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 6, ZSTD_dictMatchState, 6);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_4_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_4_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 4, ZSTD_dedicatedDictSearch, 4);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_4_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_4_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 4, ZSTD_dedicatedDictSearch, 5);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_4_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_4_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 4, ZSTD_dedicatedDictSearch, 6);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_5_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_5_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 5, ZSTD_dedicatedDictSearch, 4);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_5_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_5_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 5, ZSTD_dedicatedDictSearch, 5);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_5_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_5_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 5, ZSTD_dedicatedDictSearch, 6);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_6_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_6_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 6, ZSTD_dedicatedDictSearch, 4);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_6_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_6_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 6, ZSTD_dedicatedDictSearch, 5);
}

c_pp "static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_6_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_RowFindBestMatch_dedicatedDictSearch_6_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  ((void)0);
  return ZSTD_RowFindBestMatch(ms, ip, iLimit, offsetPtr, 6, ZSTD_dedicatedDictSearch, 6);
}

c_pp "static size_t ZSTD_BtFindBestMatch_noDict_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_BtFindBestMatch_noDict_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offBasePtr) {
  ((void)0);
  return ZSTD_BtFindBestMatch(ms, ip, iLimit, offBasePtr, 4, ZSTD_noDict);
}

c_pp "static size_t ZSTD_BtFindBestMatch_noDict_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_BtFindBestMatch_noDict_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offBasePtr) {
  ((void)0);
  return ZSTD_BtFindBestMatch(ms, ip, iLimit, offBasePtr, 5, ZSTD_noDict);
}

c_pp "static size_t ZSTD_BtFindBestMatch_noDict_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_BtFindBestMatch_noDict_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offBasePtr) {
  ((void)0);
  return ZSTD_BtFindBestMatch(ms, ip, iLimit, offBasePtr, 6, ZSTD_noDict);
}

c_pp "static size_t ZSTD_BtFindBestMatch_extDict_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_BtFindBestMatch_extDict_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offBasePtr) {
  ((void)0);
  return ZSTD_BtFindBestMatch(ms, ip, iLimit, offBasePtr, 4, ZSTD_extDict);
}

c_pp "static size_t ZSTD_BtFindBestMatch_extDict_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_BtFindBestMatch_extDict_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offBasePtr) {
  ((void)0);
  return ZSTD_BtFindBestMatch(ms, ip, iLimit, offBasePtr, 5, ZSTD_extDict);
}

c_pp "static size_t ZSTD_BtFindBestMatch_extDict_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_BtFindBestMatch_extDict_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offBasePtr) {
  ((void)0);
  return ZSTD_BtFindBestMatch(ms, ip, iLimit, offBasePtr, 6, ZSTD_extDict);
}

c_pp "static size_t ZSTD_BtFindBestMatch_dictMatchState_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_BtFindBestMatch_dictMatchState_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offBasePtr) {
  ((void)0);
  return ZSTD_BtFindBestMatch(ms, ip, iLimit, offBasePtr, 4, ZSTD_dictMatchState);
}

c_pp "static size_t ZSTD_BtFindBestMatch_dictMatchState_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_BtFindBestMatch_dictMatchState_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offBasePtr) {
  ((void)0);
  return ZSTD_BtFindBestMatch(ms, ip, iLimit, offBasePtr, 5, ZSTD_dictMatchState);
}

c_pp "static size_t ZSTD_BtFindBestMatch_dictMatchState_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_BtFindBestMatch_dictMatchState_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offBasePtr) {
  ((void)0);
  return ZSTD_BtFindBestMatch(ms, ip, iLimit, offBasePtr, 6, ZSTD_dictMatchState);
}

c_pp "static size_t ZSTD_BtFindBestMatch_dedicatedDictSearch_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_BtFindBestMatch_dedicatedDictSearch_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offBasePtr) {
  ((void)0);
  return ZSTD_BtFindBestMatch(ms, ip, iLimit, offBasePtr, 4, ZSTD_dedicatedDictSearch);
}

c_pp "static size_t ZSTD_BtFindBestMatch_dedicatedDictSearch_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_BtFindBestMatch_dedicatedDictSearch_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offBasePtr) {
  ((void)0);
  return ZSTD_BtFindBestMatch(ms, ip, iLimit, offBasePtr, 5, ZSTD_dedicatedDictSearch);
}

c_pp "static size_t ZSTD_BtFindBestMatch_dedicatedDictSearch_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_BtFindBestMatch_dedicatedDictSearch_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offBasePtr) {
  ((void)0);
  return ZSTD_BtFindBestMatch(ms, ip, iLimit, offBasePtr, 6, ZSTD_dedicatedDictSearch);
}

c_pp "static size_t ZSTD_HcFindBestMatch_noDict_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_HcFindBestMatch_noDict_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  return ZSTD_HcFindBestMatch(ms, ip, iLimit, offsetPtr, 4, ZSTD_noDict);
}

c_pp "static size_t ZSTD_HcFindBestMatch_noDict_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_HcFindBestMatch_noDict_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  return ZSTD_HcFindBestMatch(ms, ip, iLimit, offsetPtr, 5, ZSTD_noDict);
}

c_pp "static size_t ZSTD_HcFindBestMatch_noDict_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_HcFindBestMatch_noDict_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  return ZSTD_HcFindBestMatch(ms, ip, iLimit, offsetPtr, 6, ZSTD_noDict);
}

c_pp "static size_t ZSTD_HcFindBestMatch_extDict_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_HcFindBestMatch_extDict_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  return ZSTD_HcFindBestMatch(ms, ip, iLimit, offsetPtr, 4, ZSTD_extDict);
}

c_pp "static size_t ZSTD_HcFindBestMatch_extDict_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_HcFindBestMatch_extDict_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  return ZSTD_HcFindBestMatch(ms, ip, iLimit, offsetPtr, 5, ZSTD_extDict);
}

c_pp "static size_t ZSTD_HcFindBestMatch_extDict_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_HcFindBestMatch_extDict_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  return ZSTD_HcFindBestMatch(ms, ip, iLimit, offsetPtr, 6, ZSTD_extDict);
}

c_pp "static size_t ZSTD_HcFindBestMatch_dictMatchState_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_HcFindBestMatch_dictMatchState_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  return ZSTD_HcFindBestMatch(ms, ip, iLimit, offsetPtr, 4, ZSTD_dictMatchState);
}

c_pp "static size_t ZSTD_HcFindBestMatch_dictMatchState_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_HcFindBestMatch_dictMatchState_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  return ZSTD_HcFindBestMatch(ms, ip, iLimit, offsetPtr, 5, ZSTD_dictMatchState);
}

c_pp "static size_t ZSTD_HcFindBestMatch_dictMatchState_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_HcFindBestMatch_dictMatchState_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  return ZSTD_HcFindBestMatch(ms, ip, iLimit, offsetPtr, 6, ZSTD_dictMatchState);
}

c_pp "static size_t ZSTD_HcFindBestMatch_dedicatedDictSearch_4(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_HcFindBestMatch_dedicatedDictSearch_4(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  return ZSTD_HcFindBestMatch(ms, ip, iLimit, offsetPtr, 4, ZSTD_dedicatedDictSearch);
}

c_pp "static size_t ZSTD_HcFindBestMatch_dedicatedDictSearch_5(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_HcFindBestMatch_dedicatedDictSearch_5(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  return ZSTD_HcFindBestMatch(ms, ip, iLimit, offsetPtr, 5, ZSTD_dedicatedDictSearch);
}

c_pp "static size_t ZSTD_HcFindBestMatch_dedicatedDictSearch_6(ZSTD_MatchState_t *, const BYTE *, const BYTE *const, size_t *) __attribute__((noinline));"
c_fn static size_t ZSTD_HcFindBestMatch_dedicatedDictSearch_6(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE *const iLimit, size_t * offsetPtr) {
  ((void)0);
  return ZSTD_HcFindBestMatch(ms, ip, iLimit, offsetPtr, 6, ZSTD_dedicatedDictSearch);
}

c_typedef enum { search_hashChain = 0, search_binaryTree = 1, search_rowHash = 2 } searchMethod_e;

c_pp "static inline size_t ZSTD_searchMax(ZSTD_MatchState_t *, const BYTE *, const BYTE *, size_t *, const U32, const U32, const searchMethod_e, const ZSTD_dictMode_e) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_searchMax(ZSTD_MatchState_t * ms, const BYTE * ip, const BYTE * iend, size_t * offsetPtr, const U32 mls, const U32 rowLog, const searchMethod_e searchMethod, const ZSTD_dictMode_e dictMode) {
  if (dictMode == ZSTD_noDict) {
    switch (searchMethod) {
    case search_hashChain:
      switch (mls) {
      case 4:
        return ZSTD_HcFindBestMatch_noDict_4(ms, ip, iend, offsetPtr);
      case 5:
        return ZSTD_HcFindBestMatch_noDict_5(ms, ip, iend, offsetPtr);
      case 6:
        return ZSTD_HcFindBestMatch_noDict_6(ms, ip, iend, offsetPtr);
      }
    break;
    case search_binaryTree:
      switch (mls) {
      case 4:
        return ZSTD_BtFindBestMatch_noDict_4(ms, ip, iend, offsetPtr);
      case 5:
        return ZSTD_BtFindBestMatch_noDict_5(ms, ip, iend, offsetPtr);
      case 6:
        return ZSTD_BtFindBestMatch_noDict_6(ms, ip, iend, offsetPtr);
      }
    break;
    case search_rowHash:
      switch (mls) {
      case 4:
        switch (rowLog) {
        case 4:
          return ZSTD_RowFindBestMatch_noDict_4_4(ms, ip, iend, offsetPtr);
        case 5:
          return ZSTD_RowFindBestMatch_noDict_4_5(ms, ip, iend, offsetPtr);
        case 6:
          return ZSTD_RowFindBestMatch_noDict_4_6(ms, ip, iend, offsetPtr);
        }
      do {
        ((void)0), __builtin_unreachable();
      } while (0);
      break;
      case 5:
        switch (rowLog) {
        case 4:
          return ZSTD_RowFindBestMatch_noDict_5_4(ms, ip, iend, offsetPtr);
        case 5:
          return ZSTD_RowFindBestMatch_noDict_5_5(ms, ip, iend, offsetPtr);
        case 6:
          return ZSTD_RowFindBestMatch_noDict_5_6(ms, ip, iend, offsetPtr);
        }
      do {
        ((void)0), __builtin_unreachable();
      } while (0);
      break;
      case 6:
        switch (rowLog) {
        case 4:
          return ZSTD_RowFindBestMatch_noDict_6_4(ms, ip, iend, offsetPtr);
        case 5:
          return ZSTD_RowFindBestMatch_noDict_6_5(ms, ip, iend, offsetPtr);
        case 6:
          return ZSTD_RowFindBestMatch_noDict_6_6(ms, ip, iend, offsetPtr);
        }
      do {
        ((void)0), __builtin_unreachable();
      } while (0);
      break;
      }
    break;
    }
    do {
      ((void)0), __builtin_unreachable();
    } while (0);
  } else
    if (dictMode == ZSTD_extDict) {
      switch (searchMethod) {
      case search_hashChain:
        switch (mls) {
        case 4:
          return ZSTD_HcFindBestMatch_extDict_4(ms, ip, iend, offsetPtr);
        case 5:
          return ZSTD_HcFindBestMatch_extDict_5(ms, ip, iend, offsetPtr);
        case 6:
          return ZSTD_HcFindBestMatch_extDict_6(ms, ip, iend, offsetPtr);
        }
      break;
      case search_binaryTree:
        switch (mls) {
        case 4:
          return ZSTD_BtFindBestMatch_extDict_4(ms, ip, iend, offsetPtr);
        case 5:
          return ZSTD_BtFindBestMatch_extDict_5(ms, ip, iend, offsetPtr);
        case 6:
          return ZSTD_BtFindBestMatch_extDict_6(ms, ip, iend, offsetPtr);
        }
      break;
      case search_rowHash:
        switch (mls) {
        case 4:
          switch (rowLog) {
          case 4:
            return ZSTD_RowFindBestMatch_extDict_4_4(ms, ip, iend, offsetPtr);
          case 5:
            return ZSTD_RowFindBestMatch_extDict_4_5(ms, ip, iend, offsetPtr);
          case 6:
            return ZSTD_RowFindBestMatch_extDict_4_6(ms, ip, iend, offsetPtr);
          }
        do {
          ((void)0), __builtin_unreachable();
        } while (0);
        break;
        case 5:
          switch (rowLog) {
          case 4:
            return ZSTD_RowFindBestMatch_extDict_5_4(ms, ip, iend, offsetPtr);
          case 5:
            return ZSTD_RowFindBestMatch_extDict_5_5(ms, ip, iend, offsetPtr);
          case 6:
            return ZSTD_RowFindBestMatch_extDict_5_6(ms, ip, iend, offsetPtr);
          }
        do {
          ((void)0), __builtin_unreachable();
        } while (0);
        break;
        case 6:
          switch (rowLog) {
          case 4:
            return ZSTD_RowFindBestMatch_extDict_6_4(ms, ip, iend, offsetPtr);
          case 5:
            return ZSTD_RowFindBestMatch_extDict_6_5(ms, ip, iend, offsetPtr);
          case 6:
            return ZSTD_RowFindBestMatch_extDict_6_6(ms, ip, iend, offsetPtr);
          }
        do {
          ((void)0), __builtin_unreachable();
        } while (0);
        break;
        }
      break;
      }
      do {
        ((void)0), __builtin_unreachable();
      } while (0);
    } else
      if (dictMode == ZSTD_dictMatchState) {
        switch (searchMethod) {
        case search_hashChain:
          switch (mls) {
          case 4:
            return ZSTD_HcFindBestMatch_dictMatchState_4(ms, ip, iend, offsetPtr);
          case 5:
            return ZSTD_HcFindBestMatch_dictMatchState_5(ms, ip, iend, offsetPtr);
          case 6:
            return ZSTD_HcFindBestMatch_dictMatchState_6(ms, ip, iend, offsetPtr);
          }
        break;
        case search_binaryTree:
          switch (mls) {
          case 4:
            return ZSTD_BtFindBestMatch_dictMatchState_4(ms, ip, iend, offsetPtr);
          case 5:
            return ZSTD_BtFindBestMatch_dictMatchState_5(ms, ip, iend, offsetPtr);
          case 6:
            return ZSTD_BtFindBestMatch_dictMatchState_6(ms, ip, iend, offsetPtr);
          }
        break;
        case search_rowHash:
          switch (mls) {
          case 4:
            switch (rowLog) {
            case 4:
              return ZSTD_RowFindBestMatch_dictMatchState_4_4(ms, ip, iend, offsetPtr);
            case 5:
              return ZSTD_RowFindBestMatch_dictMatchState_4_5(ms, ip, iend, offsetPtr);
            case 6:
              return ZSTD_RowFindBestMatch_dictMatchState_4_6(ms, ip, iend, offsetPtr);
            }
          do {
            ((void)0), __builtin_unreachable();
          } while (0);
          break;
          case 5:
            switch (rowLog) {
            case 4:
              return ZSTD_RowFindBestMatch_dictMatchState_5_4(ms, ip, iend, offsetPtr);
            case 5:
              return ZSTD_RowFindBestMatch_dictMatchState_5_5(ms, ip, iend, offsetPtr);
            case 6:
              return ZSTD_RowFindBestMatch_dictMatchState_5_6(ms, ip, iend, offsetPtr);
            }
          do {
            ((void)0), __builtin_unreachable();
          } while (0);
          break;
          case 6:
            switch (rowLog) {
            case 4:
              return ZSTD_RowFindBestMatch_dictMatchState_6_4(ms, ip, iend, offsetPtr);
            case 5:
              return ZSTD_RowFindBestMatch_dictMatchState_6_5(ms, ip, iend, offsetPtr);
            case 6:
              return ZSTD_RowFindBestMatch_dictMatchState_6_6(ms, ip, iend, offsetPtr);
            }
          do {
            ((void)0), __builtin_unreachable();
          } while (0);
          break;
          }
        break;
        }
        do {
          ((void)0), __builtin_unreachable();
        } while (0);
      } else
        if (dictMode == ZSTD_dedicatedDictSearch) {
          switch (searchMethod) {
          case search_hashChain:
            switch (mls) {
            case 4:
              return ZSTD_HcFindBestMatch_dedicatedDictSearch_4(ms, ip, iend, offsetPtr);
            case 5:
              return ZSTD_HcFindBestMatch_dedicatedDictSearch_5(ms, ip, iend, offsetPtr);
            case 6:
              return ZSTD_HcFindBestMatch_dedicatedDictSearch_6(ms, ip, iend, offsetPtr);
            }
          break;
          case search_binaryTree:
            switch (mls) {
            case 4:
              return ZSTD_BtFindBestMatch_dedicatedDictSearch_4(ms, ip, iend, offsetPtr);
            case 5:
              return ZSTD_BtFindBestMatch_dedicatedDictSearch_5(ms, ip, iend, offsetPtr);
            case 6:
              return ZSTD_BtFindBestMatch_dedicatedDictSearch_6(ms, ip, iend, offsetPtr);
            }
          break;
          case search_rowHash:
            switch (mls) {
            case 4:
              switch (rowLog) {
              case 4:
                return ZSTD_RowFindBestMatch_dedicatedDictSearch_4_4(ms, ip, iend, offsetPtr);
              case 5:
                return ZSTD_RowFindBestMatch_dedicatedDictSearch_4_5(ms, ip, iend, offsetPtr);
              case 6:
                return ZSTD_RowFindBestMatch_dedicatedDictSearch_4_6(ms, ip, iend, offsetPtr);
              }
            do {
              ((void)0), __builtin_unreachable();
            } while (0);
            break;
            case 5:
              switch (rowLog) {
              case 4:
                return ZSTD_RowFindBestMatch_dedicatedDictSearch_5_4(ms, ip, iend, offsetPtr);
              case 5:
                return ZSTD_RowFindBestMatch_dedicatedDictSearch_5_5(ms, ip, iend, offsetPtr);
              case 6:
                return ZSTD_RowFindBestMatch_dedicatedDictSearch_5_6(ms, ip, iend, offsetPtr);
              }
            do {
              ((void)0), __builtin_unreachable();
            } while (0);
            break;
            case 6:
              switch (rowLog) {
              case 4:
                return ZSTD_RowFindBestMatch_dedicatedDictSearch_6_4(ms, ip, iend, offsetPtr);
              case 5:
                return ZSTD_RowFindBestMatch_dedicatedDictSearch_6_5(ms, ip, iend, offsetPtr);
              case 6:
                return ZSTD_RowFindBestMatch_dedicatedDictSearch_6_6(ms, ip, iend, offsetPtr);
              }
            do {
              ((void)0), __builtin_unreachable();
            } while (0);
            break;
            }
          break;
          }
          do {
            ((void)0), __builtin_unreachable();
          } while (0);
        }
  do {
    ((void)0), __builtin_unreachable();
  } while (0);
  return 0;
}

c_pp "static inline size_t ZSTD_compressBlock_lazy_generic(ZSTD_MatchState_t *, SeqStore_t *, U32 *, const void *, size_t, const searchMethod_e, const U32, const ZSTD_dictMode_e) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_compressBlock_lazy_generic(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize, const searchMethod_e searchMethod, const U32 depth, const ZSTD_dictMode_e dictMode) {
  const BYTE *const istart = (const BYTE *)src;
  const BYTE * ip = istart;
  const BYTE * anchor = istart;
  const BYTE *const iend = istart + srcSize;
  const BYTE *const ilimit = (searchMethod == search_rowHash) ? iend - 8 - 8 : iend - 8;
  const BYTE *const base = ms->window.base;
  const U32 prefixLowestIndex = ms->window.dictLimit;
  const BYTE *const prefixLowest = base + prefixLowestIndex;
  const U32 mls = (((4) > (((ms->cParams.minMatch) < (6) ? (ms->cParams.minMatch) : (6))) ? (4) : (((ms->cParams.minMatch) < (6) ? (ms->cParams.minMatch) : (6)))));
  const U32 rowLog = (((4) > (((ms->cParams.searchLog) < (6) ? (ms->cParams.searchLog) : (6))) ? (4) : (((ms->cParams.searchLog) < (6) ? (ms->cParams.searchLog) : (6)))));
  U32 offset_1 = rep[0];
  U32 offset_2 = rep[1];
  U32 offsetSaved1 = 0;
  U32 offsetSaved2 = 0;
  const int isDMS = dictMode == ZSTD_dictMatchState;
  const int isDDS = dictMode == ZSTD_dedicatedDictSearch;
  const int isDxS = isDMS || isDDS;
  const ZSTD_MatchState_t *const dms = ms->dictMatchState;
  const U32 dictLowestIndex = isDxS ? dms->window.dictLimit : 0;
  const BYTE *const dictBase = isDxS ? dms->window.base : 0;
  const BYTE *const dictLowest = isDxS ? dictBase + dictLowestIndex : 0;
  const BYTE *const dictEnd = isDxS ? dms->window.nextSrc : 0;
  const U32 dictIndexDelta = isDxS ? prefixLowestIndex - (U32)(dictEnd - dictBase) : 0;
  const U32 dictAndPrefixLength = (U32)((ip - prefixLowest) + (dictEnd - dictLowest));
  do {
  } while (0);
  ip += (dictAndPrefixLength == 0);
  if (dictMode == ZSTD_noDict) {
    const U32 curr = (U32)(ip - base);
    const U32 windowLow = ZSTD_getLowestPrefixIndex(ms, curr, ms->cParams.windowLog);
    const U32 maxRep = curr - windowLow;
    if (offset_2 > maxRep)
      offsetSaved2 = offset_2, offset_2 = 0;
    if (offset_1 > maxRep)
      offsetSaved1 = offset_1, offset_1 = 0;
  }
  if (isDxS) {
    ((void)0);
    ((void)0);
  }
  ms->lazySkipping = 0;
  if (searchMethod == search_rowHash) {
    ZSTD_row_fillHashCache(ms, base, rowLog, mls, ms->nextToUpdate, ilimit);
  }
  __asm__(".p2align 5" :  : );
  while (ip < ilimit) {
    size_t matchLength = 0;
    size_t offBase = (((void)0), ((void)0), (1));
    const BYTE * start = ip + 1;
    do {
    } while (0);
    if (isDxS) {
      const U32 repIndex = (U32)(ip - base) + 1 - offset_1;
      const BYTE * repMatch = ((dictMode == ZSTD_dictMatchState || dictMode == ZSTD_dedicatedDictSearch) && repIndex < prefixLowestIndex) ? dictBase + (repIndex - dictIndexDelta) : base + repIndex;
      if ((ZSTD_index_overlap_check(prefixLowestIndex, repIndex)) && (MEM_read32(repMatch) == MEM_read32(ip + 1))) {
        const BYTE * repMatchEnd = repIndex < prefixLowestIndex ? dictEnd : iend;
        matchLength = ZSTD_count_2segments(ip + 1 + 4, repMatch + 4, iend, repMatchEnd, prefixLowest) + 4;
        if (depth == 0)
          goto _storeSequence;
      }
    }
    if (dictMode == ZSTD_noDict && ((offset_1 > 0) & (MEM_read32(ip + 1 - offset_1) == MEM_read32(ip + 1)))) {
      matchLength = ZSTD_count(ip + 1 + 4, ip + 1 + 4 - offset_1, iend) + 4;
      if (depth == 0)
        goto _storeSequence;
    }
    {
      size_t offbaseFound = 999999999;
      const size_t ml2 = ZSTD_searchMax(ms, ip, iend, &offbaseFound, mls, rowLog, searchMethod, dictMode);
      if (ml2 > matchLength)
        matchLength = ml2, start = ip, offBase = offbaseFound;
    }
    if (matchLength < 4) {
      const size_t step = ((size_t)(ip - anchor) >> 8) + 1;
      ;
      ip += step;
      ms->lazySkipping = step > 8;
      continue;
    }
    if (depth >= 1)
      while (ip < ilimit) {
        do {
        } while (0);
        ip++;
        if ((dictMode == ZSTD_noDict) && (offBase) && ((offset_1 > 0) & (MEM_read32(ip) == MEM_read32(ip - offset_1)))) {
          const size_t mlRep = ZSTD_count(ip + 4, ip + 4 - offset_1, iend) + 4;
          const int gain2 = (int)(mlRep * 3);
          const int gain1 = (int)(matchLength * 3 - ZSTD_highbit32((U32)offBase) + 1);
          if ((mlRep >= 4) && (gain2 > gain1))
            matchLength = mlRep, offBase = (((void)0), ((void)0), (1)), start = ip;
        }
        if (isDxS) {
          const U32 repIndex = (U32)(ip - base) - offset_1;
          const BYTE * repMatch = repIndex < prefixLowestIndex ? dictBase + (repIndex - dictIndexDelta) : base + repIndex;
          if ((ZSTD_index_overlap_check(prefixLowestIndex, repIndex)) && (MEM_read32(repMatch) == MEM_read32(ip))) {
            const BYTE * repMatchEnd = repIndex < prefixLowestIndex ? dictEnd : iend;
            const size_t mlRep = ZSTD_count_2segments(ip + 4, repMatch + 4, iend, repMatchEnd, prefixLowest) + 4;
            const int gain2 = (int)(mlRep * 3);
            const int gain1 = (int)(matchLength * 3 - ZSTD_highbit32((U32)offBase) + 1);
            if ((mlRep >= 4) && (gain2 > gain1))
              matchLength = mlRep, offBase = (((void)0), ((void)0), (1)), start = ip;
          }
        }
        {
          size_t ofbCandidate = 999999999;
          const size_t ml2 = ZSTD_searchMax(ms, ip, iend, &ofbCandidate, mls, rowLog, searchMethod, dictMode);
          const int gain2 = (int)(ml2 * 4 - ZSTD_highbit32((U32)ofbCandidate));
          const int gain1 = (int)(matchLength * 4 - ZSTD_highbit32((U32)offBase) + 4);
          if ((ml2 >= 4) && (gain2 > gain1)) {
            matchLength = ml2, offBase = ofbCandidate, start = ip;
            continue;
          }
        }
        if ((depth == 2) && (ip < ilimit)) {
          do {
          } while (0);
          ip++;
          if ((dictMode == ZSTD_noDict) && (offBase) && ((offset_1 > 0) & (MEM_read32(ip) == MEM_read32(ip - offset_1)))) {
            const size_t mlRep = ZSTD_count(ip + 4, ip + 4 - offset_1, iend) + 4;
            const int gain2 = (int)(mlRep * 4);
            const int gain1 = (int)(matchLength * 4 - ZSTD_highbit32((U32)offBase) + 1);
            if ((mlRep >= 4) && (gain2 > gain1))
              matchLength = mlRep, offBase = (((void)0), ((void)0), (1)), start = ip;
          }
          if (isDxS) {
            const U32 repIndex = (U32)(ip - base) - offset_1;
            const BYTE * repMatch = repIndex < prefixLowestIndex ? dictBase + (repIndex - dictIndexDelta) : base + repIndex;
            if ((ZSTD_index_overlap_check(prefixLowestIndex, repIndex)) && (MEM_read32(repMatch) == MEM_read32(ip))) {
              const BYTE * repMatchEnd = repIndex < prefixLowestIndex ? dictEnd : iend;
              const size_t mlRep = ZSTD_count_2segments(ip + 4, repMatch + 4, iend, repMatchEnd, prefixLowest) + 4;
              const int gain2 = (int)(mlRep * 4);
              const int gain1 = (int)(matchLength * 4 - ZSTD_highbit32((U32)offBase) + 1);
              if ((mlRep >= 4) && (gain2 > gain1))
                matchLength = mlRep, offBase = (((void)0), ((void)0), (1)), start = ip;
            }
          }
          {
            size_t ofbCandidate = 999999999;
            const size_t ml2 = ZSTD_searchMax(ms, ip, iend, &ofbCandidate, mls, rowLog, searchMethod, dictMode);
            const int gain2 = (int)(ml2 * 4 - ZSTD_highbit32((U32)ofbCandidate));
            const int gain1 = (int)(matchLength * 4 - ZSTD_highbit32((U32)offBase) + 7);
            if ((ml2 >= 4) && (gain2 > gain1)) {
              matchLength = ml2, offBase = ofbCandidate, start = ip;
              continue;
            }
          }
        }
        break;
      }
    if (((offBase) > 3)) {
      if (dictMode == ZSTD_noDict) {
        while (((start > anchor) & (start - (((void)0), (offBase) - 3) > prefixLowest)) && (start[-1] == (start - (((void)0), (offBase) - 3))[-1])) {
          start.-;
          matchLength++;
        }
      }
      if (isDxS) {
        const U32 matchIndex = (U32)((size_t)(start - base) - (((void)0), (offBase) - 3));
        const BYTE * match = (matchIndex < prefixLowestIndex) ? dictBase + matchIndex - dictIndexDelta : base + matchIndex;
        const BYTE *const mStart = (matchIndex < prefixLowestIndex) ? dictLowest : prefixLowest;
        while ((start > anchor) && (match > mStart) && (start[-1] == match[-1])) {
          start.-;
          match.-;
          matchLength++;
        }
      }
      offset_2 = offset_1;
      offset_1 = (U32)(((void)0), (offBase) - 3);
    }
    _storeSequence:
    {
      const size_t litLength = (size_t)(start - anchor);
      ZSTD_storeSeq(seqStore, litLength, anchor, iend, (U32)offBase, matchLength);
      anchor = ip = start + matchLength;
    }
    if (ms->lazySkipping) {
      if (searchMethod == search_rowHash) {
        ZSTD_row_fillHashCache(ms, base, rowLog, mls, ms->nextToUpdate, ilimit);
      }
      ms->lazySkipping = 0;
    }
    if (isDxS) {
      while (ip <= ilimit) {
        const U32 current2 = (U32)(ip - base);
        const U32 repIndex = current2 - offset_2;
        const BYTE * repMatch = repIndex < prefixLowestIndex ? dictBase - dictIndexDelta + repIndex : base + repIndex;
        if ((ZSTD_index_overlap_check(prefixLowestIndex, repIndex)) && (MEM_read32(repMatch) == MEM_read32(ip))) {
          const BYTE *const repEnd2 = repIndex < prefixLowestIndex ? dictEnd : iend;
          matchLength = ZSTD_count_2segments(ip + 4, repMatch + 4, iend, repEnd2, prefixLowest) + 4;
          offBase = offset_2;
          offset_2 = offset_1;
          offset_1 = (U32)offBase;
          ZSTD_storeSeq(seqStore, 0, anchor, iend, (((void)0), ((void)0), (1)), matchLength);
          ip += matchLength;
          anchor = ip;
          continue;
        }
        break;
      }
    }
    if (dictMode == ZSTD_noDict) {
      while (((ip <= ilimit) & (offset_2 > 0)) && (MEM_read32(ip) == MEM_read32(ip - offset_2))) {
        matchLength = ZSTD_count(ip + 4, ip + 4 - offset_2, iend) + 4;
        offBase = offset_2;
        offset_2 = offset_1;
        offset_1 = (U32)offBase;
        ZSTD_storeSeq(seqStore, 0, anchor, iend, (((void)0), ((void)0), (1)), matchLength);
        ip += matchLength;
        anchor = ip;
        continue;
      }
    }
  }
  offsetSaved2 = ((offsetSaved1 != 0) && (offset_1 != 0)) ? offsetSaved1 : offsetSaved2;
  rep[0] = offset_1 ? offset_1 : offsetSaved1;
  rep[1] = offset_2 ? offset_2 : offsetSaved2;
  return (size_t)(iend - anchor);
}

c_fn size_t ZSTD_compressBlock_greedy(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_hashChain, 0, ZSTD_noDict);
}

c_fn size_t ZSTD_compressBlock_greedy_dictMatchState(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_hashChain, 0, ZSTD_dictMatchState);
}

c_fn size_t ZSTD_compressBlock_greedy_dedicatedDictSearch(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_hashChain, 0, ZSTD_dedicatedDictSearch);
}

c_fn size_t ZSTD_compressBlock_greedy_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_rowHash, 0, ZSTD_noDict);
}

c_fn size_t ZSTD_compressBlock_greedy_dictMatchState_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_rowHash, 0, ZSTD_dictMatchState);
}

c_fn size_t ZSTD_compressBlock_greedy_dedicatedDictSearch_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_rowHash, 0, ZSTD_dedicatedDictSearch);
}

c_fn size_t ZSTD_compressBlock_lazy(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_hashChain, 1, ZSTD_noDict);
}

c_fn size_t ZSTD_compressBlock_lazy_dictMatchState(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_hashChain, 1, ZSTD_dictMatchState);
}

c_fn size_t ZSTD_compressBlock_lazy_dedicatedDictSearch(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_hashChain, 1, ZSTD_dedicatedDictSearch);
}

c_fn size_t ZSTD_compressBlock_lazy_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_rowHash, 1, ZSTD_noDict);
}

c_fn size_t ZSTD_compressBlock_lazy_dictMatchState_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_rowHash, 1, ZSTD_dictMatchState);
}

c_fn size_t ZSTD_compressBlock_lazy_dedicatedDictSearch_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_rowHash, 1, ZSTD_dedicatedDictSearch);
}

c_fn size_t ZSTD_compressBlock_lazy2(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_hashChain, 2, ZSTD_noDict);
}

c_fn size_t ZSTD_compressBlock_lazy2_dictMatchState(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_hashChain, 2, ZSTD_dictMatchState);
}

c_fn size_t ZSTD_compressBlock_lazy2_dedicatedDictSearch(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_hashChain, 2, ZSTD_dedicatedDictSearch);
}

c_fn size_t ZSTD_compressBlock_lazy2_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_rowHash, 2, ZSTD_noDict);
}

c_fn size_t ZSTD_compressBlock_lazy2_dictMatchState_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_rowHash, 2, ZSTD_dictMatchState);
}

c_fn size_t ZSTD_compressBlock_lazy2_dedicatedDictSearch_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_rowHash, 2, ZSTD_dedicatedDictSearch);
}

c_fn size_t ZSTD_compressBlock_btlazy2(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_binaryTree, 2, ZSTD_noDict);
}

c_fn size_t ZSTD_compressBlock_btlazy2_dictMatchState(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_generic(ms, seqStore, rep, src, srcSize, search_binaryTree, 2, ZSTD_dictMatchState);
}

c_pp "static inline size_t ZSTD_compressBlock_lazy_extDict_generic(ZSTD_MatchState_t *, SeqStore_t *, U32 *, const void *, size_t, const searchMethod_e, const U32) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline size_t ZSTD_compressBlock_lazy_extDict_generic(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize, const searchMethod_e searchMethod, const U32 depth) {
  const BYTE *const istart = (const BYTE *)src;
  const BYTE * ip = istart;
  const BYTE * anchor = istart;
  const BYTE *const iend = istart + srcSize;
  const BYTE *const ilimit = searchMethod == search_rowHash ? iend - 8 - 8 : iend - 8;
  const BYTE *const base = ms->window.base;
  const U32 dictLimit = ms->window.dictLimit;
  const BYTE *const prefixStart = base + dictLimit;
  const BYTE *const dictBase = ms->window.dictBase;
  const BYTE *const dictEnd = dictBase + dictLimit;
  const BYTE *const dictStart = dictBase + ms->window.lowLimit;
  const U32 windowLog = ms->cParams.windowLog;
  const U32 mls = (((4) > (((ms->cParams.minMatch) < (6) ? (ms->cParams.minMatch) : (6))) ? (4) : (((ms->cParams.minMatch) < (6) ? (ms->cParams.minMatch) : (6)))));
  const U32 rowLog = (((4) > (((ms->cParams.searchLog) < (6) ? (ms->cParams.searchLog) : (6))) ? (4) : (((ms->cParams.searchLog) < (6) ? (ms->cParams.searchLog) : (6)))));
  U32 offset_1 = rep[0];
  U32 offset_2 = rep[1];
  do {
  } while (0);
  ms->lazySkipping = 0;
  ip += (ip == prefixStart);
  if (searchMethod == search_rowHash) {
    ZSTD_row_fillHashCache(ms, base, rowLog, mls, ms->nextToUpdate, ilimit);
  }
  __asm__(".p2align 5" :  : );
  while (ip < ilimit) {
    size_t matchLength = 0;
    size_t offBase = (((void)0), ((void)0), (1));
    const BYTE * start = ip + 1;
    U32 curr = (U32)(ip - base);
    {
      const U32 windowLow = ZSTD_getLowestMatchIndex(ms, curr + 1, windowLog);
      const U32 repIndex = (U32)(curr + 1 - offset_1);
      const BYTE *const repBase = repIndex < dictLimit ? dictBase : base;
      const BYTE *const repMatch = repBase + repIndex;
      if ((ZSTD_index_overlap_check(dictLimit, repIndex)) & (offset_1 <= curr + 1 - windowLow))
        if (MEM_read32(ip + 1) == MEM_read32(repMatch)) {
          const BYTE *const repEnd = repIndex < dictLimit ? dictEnd : iend;
          matchLength = ZSTD_count_2segments(ip + 1 + 4, repMatch + 4, iend, repEnd, prefixStart) + 4;
          if (depth == 0)
            goto _storeSequence;
        }
    }
    {
      size_t ofbCandidate = 999999999;
      const size_t ml2 = ZSTD_searchMax(ms, ip, iend, &ofbCandidate, mls, rowLog, searchMethod, ZSTD_extDict);
      if (ml2 > matchLength)
        matchLength = ml2, start = ip, offBase = ofbCandidate;
    }
    if (matchLength < 4) {
      const size_t step = ((size_t)(ip - anchor) >> 8);
      ip += step + 1;
      ms->lazySkipping = step > 8;
      continue;
    }
    if (depth >= 1)
      while (ip < ilimit) {
        ip++;
        curr++;
        if (offBase) {
          const U32 windowLow = ZSTD_getLowestMatchIndex(ms, curr, windowLog);
          const U32 repIndex = (U32)(curr - offset_1);
          const BYTE *const repBase = repIndex < dictLimit ? dictBase : base;
          const BYTE *const repMatch = repBase + repIndex;
          if ((ZSTD_index_overlap_check(dictLimit, repIndex)) & (offset_1 <= curr - windowLow))
            if (MEM_read32(ip) == MEM_read32(repMatch)) {
              const BYTE *const repEnd = repIndex < dictLimit ? dictEnd : iend;
              const size_t repLength = ZSTD_count_2segments(ip + 4, repMatch + 4, iend, repEnd, prefixStart) + 4;
              const int gain2 = (int)(repLength * 3);
              const int gain1 = (int)(matchLength * 3 - ZSTD_highbit32((U32)offBase) + 1);
              if ((repLength >= 4) && (gain2 > gain1))
                matchLength = repLength, offBase = (((void)0), ((void)0), (1)), start = ip;
            }
        }
        {
          size_t ofbCandidate = 999999999;
          const size_t ml2 = ZSTD_searchMax(ms, ip, iend, &ofbCandidate, mls, rowLog, searchMethod, ZSTD_extDict);
          const int gain2 = (int)(ml2 * 4 - ZSTD_highbit32((U32)ofbCandidate));
          const int gain1 = (int)(matchLength * 4 - ZSTD_highbit32((U32)offBase) + 4);
          if ((ml2 >= 4) && (gain2 > gain1)) {
            matchLength = ml2, offBase = ofbCandidate, start = ip;
            continue;
          }
        }
        if ((depth == 2) && (ip < ilimit)) {
          ip++;
          curr++;
          if (offBase) {
            const U32 windowLow = ZSTD_getLowestMatchIndex(ms, curr, windowLog);
            const U32 repIndex = (U32)(curr - offset_1);
            const BYTE *const repBase = repIndex < dictLimit ? dictBase : base;
            const BYTE *const repMatch = repBase + repIndex;
            if ((ZSTD_index_overlap_check(dictLimit, repIndex)) & (offset_1 <= curr - windowLow))
              if (MEM_read32(ip) == MEM_read32(repMatch)) {
                const BYTE *const repEnd = repIndex < dictLimit ? dictEnd : iend;
                const size_t repLength = ZSTD_count_2segments(ip + 4, repMatch + 4, iend, repEnd, prefixStart) + 4;
                const int gain2 = (int)(repLength * 4);
                const int gain1 = (int)(matchLength * 4 - ZSTD_highbit32((U32)offBase) + 1);
                if ((repLength >= 4) && (gain2 > gain1))
                  matchLength = repLength, offBase = (((void)0), ((void)0), (1)), start = ip;
              }
          }
          {
            size_t ofbCandidate = 999999999;
            const size_t ml2 = ZSTD_searchMax(ms, ip, iend, &ofbCandidate, mls, rowLog, searchMethod, ZSTD_extDict);
            const int gain2 = (int)(ml2 * 4 - ZSTD_highbit32((U32)ofbCandidate));
            const int gain1 = (int)(matchLength * 4 - ZSTD_highbit32((U32)offBase) + 7);
            if ((ml2 >= 4) && (gain2 > gain1)) {
              matchLength = ml2, offBase = ofbCandidate, start = ip;
              continue;
            }
          }
        }
        break;
      }
    if (((offBase) > 3)) {
      const U32 matchIndex = (U32)((size_t)(start - base) - (((void)0), (offBase) - 3));
      const BYTE * match = (matchIndex < dictLimit) ? dictBase + matchIndex : base + matchIndex;
      const BYTE *const mStart = (matchIndex < dictLimit) ? dictStart : prefixStart;
      while ((start > anchor) && (match > mStart) && (start[-1] == match[-1])) {
        start.-;
        match.-;
        matchLength++;
      }
      offset_2 = offset_1;
      offset_1 = (U32)(((void)0), (offBase) - 3);
    }
    _storeSequence:
    {
      const size_t litLength = (size_t)(start - anchor);
      ZSTD_storeSeq(seqStore, litLength, anchor, iend, (U32)offBase, matchLength);
      anchor = ip = start + matchLength;
    }
    if (ms->lazySkipping) {
      if (searchMethod == search_rowHash) {
        ZSTD_row_fillHashCache(ms, base, rowLog, mls, ms->nextToUpdate, ilimit);
      }
      ms->lazySkipping = 0;
    }
    while (ip <= ilimit) {
      const U32 repCurrent = (U32)(ip - base);
      const U32 windowLow = ZSTD_getLowestMatchIndex(ms, repCurrent, windowLog);
      const U32 repIndex = repCurrent - offset_2;
      const BYTE *const repBase = repIndex < dictLimit ? dictBase : base;
      const BYTE *const repMatch = repBase + repIndex;
      if ((ZSTD_index_overlap_check(dictLimit, repIndex)) & (offset_2 <= repCurrent - windowLow))
        if (MEM_read32(ip) == MEM_read32(repMatch)) {
          const BYTE *const repEnd = repIndex < dictLimit ? dictEnd : iend;
          matchLength = ZSTD_count_2segments(ip + 4, repMatch + 4, iend, repEnd, prefixStart) + 4;
          offBase = offset_2;
          offset_2 = offset_1;
          offset_1 = (U32)offBase;
          ZSTD_storeSeq(seqStore, 0, anchor, iend, (((void)0), ((void)0), (1)), matchLength);
          ip += matchLength;
          anchor = ip;
          continue;
        }
      break;
    }
  }
  rep[0] = offset_1;
  rep[1] = offset_2;
  return (size_t)(iend - anchor);
}

c_fn size_t ZSTD_compressBlock_greedy_extDict(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_extDict_generic(ms, seqStore, rep, src, srcSize, search_hashChain, 0);
}

c_fn size_t ZSTD_compressBlock_greedy_extDict_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_extDict_generic(ms, seqStore, rep, src, srcSize, search_rowHash, 0);
}

c_fn size_t ZSTD_compressBlock_lazy_extDict(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_extDict_generic(ms, seqStore, rep, src, srcSize, search_hashChain, 1);
}

c_fn size_t ZSTD_compressBlock_lazy_extDict_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_extDict_generic(ms, seqStore, rep, src, srcSize, search_rowHash, 1);
}

c_fn size_t ZSTD_compressBlock_lazy2_extDict(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_extDict_generic(ms, seqStore, rep, src, srcSize, search_hashChain, 2);
}

c_fn size_t ZSTD_compressBlock_lazy2_extDict_row(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_extDict_generic(ms, seqStore, rep, src, srcSize, search_rowHash, 2);
}

c_fn size_t ZSTD_compressBlock_btlazy2_extDict(ZSTD_MatchState_t * ms, SeqStore_t * seqStore, U32 * rep, const void * src, size_t srcSize) {
  return ZSTD_compressBlock_lazy_extDict_generic(ms, seqStore, rep, src, srcSize, search_binaryTree, 2);
}

c_tu_end sourceTU

end Zstd.ZstdLazy
