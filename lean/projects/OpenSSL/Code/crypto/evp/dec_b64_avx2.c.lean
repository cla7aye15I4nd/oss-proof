import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.DecB64Avx2

open C99

c_tu_begin sourceTU "crypto/evp/dec_b64_avx2.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct evp_Encode_Ctx_st;

c_typedef struct evp_Encode_Ctx_st EVP_ENCODE_CTX;

c_typedef __c_aligned(16) __c_vector(16) long long __m128i;

c_typedef __c_vector(16) long long __v2di;

c_typedef __c_vector(16) int __v4si;

c_typedef __c_vector(16) char __v16qi;

c_typedef __c_aligned(1) __c_vector(16) long long __m128i_u;

c_typedef __c_vector(16) unsigned char __v16qu;

c_typedef __c_vector(16) signed char __v16qs;

c_pp "static inline __m128i _mm_add_epi8(__m128i, __m128i) __attribute__((always_inline, target(\"sse2\")));"
c_fn static inline __m128i _mm_add_epi8(__m128i __a, __m128i __b) {
  return (__m128i)((__v16qu)__a + (__v16qu)__b);
}

c_pp "static inline __m128i _mm_sub_epi8(__m128i, __m128i) __attribute__((always_inline, target(\"sse2\")));"
c_fn static inline __m128i _mm_sub_epi8(__m128i __a, __m128i __b) {
  return (__m128i)((__v16qu)__a - (__v16qu)__b);
}

c_pp "static inline __m128i _mm_cmpgt_epi8(__m128i, __m128i) __attribute__((always_inline, target(\"sse2\")));"
c_fn static inline __m128i _mm_cmpgt_epi8(__m128i __a, __m128i __b) {
  return (__m128i)((__v16qs)__a > (__v16qs)__b);
}

c_fwd struct __loadu_si128;

c_pp "struct __attribute__((may_alias)) __loadu_si128;"
c_struct __loadu_si128 {
  __m128i_u __v;
} c_packed;

c_pp "static inline __m128i _mm_loadu_si128(const __m128i_u *) __attribute__((always_inline, target(\"sse2\")));"
c_fn static inline __m128i _mm_loadu_si128(const __m128i_u * __p) {
  return ((const struct __loadu_si128 *)__p)->__v;
}

c_pp "static inline __m128i _mm_set_epi64x(long long, long long) __attribute__((always_inline, target(\"sse2\")));"
c_fn static inline __m128i _mm_set_epi64x(long long __q1, long long __q0) {
  return (__m128i)(__v2di){ __q0, __q1 };
}

c_pp "static inline __m128i _mm_set_epi32(int, int, int, int) __attribute__((always_inline, target(\"sse2\")));"
c_fn static inline __m128i _mm_set_epi32(int __i3, int __i2, int __i1, int __i0) {
  return (__m128i)(__v4si){ __i0, __i1, __i2, __i3 };
}

c_pp "static inline __m128i _mm_set_epi8(char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char) __attribute__((always_inline, target(\"sse2\")));"
c_fn static inline __m128i _mm_set_epi8(char __b15, char __b14, char __b13, char __b12, char __b11, char __b10, char __b9, char __b8, char __b7, char __b6, char __b5, char __b4, char __b3, char __b2, char __b1, char __b0) {
  return (__m128i)(__v16qi){
  __b0, __b1, __b2, __b3, __b4, __b5, __b6, __b7,
  __b8, __b9, __b10, __b11, __b12, __b13, __b14, __b15
};
}

c_pp "static inline __m128i _mm_set1_epi8(char) __attribute__((always_inline, target(\"sse2\")));"
c_fn static inline __m128i _mm_set1_epi8(char __b) {
  return _mm_set_epi8(__b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b);
}

c_pp "static inline __m128i _mm_setr_epi8(char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char) __attribute__((always_inline, target(\"sse2\")));"
c_fn static inline __m128i _mm_setr_epi8(char __b0, char __b1, char __b2, char __b3, char __b4, char __b5, char __b6, char __b7, char __b8, char __b9, char __b10, char __b11, char __b12, char __b13, char __b14, char __b15) {
  return _mm_set_epi8(__b15, __b14, __b13, __b12, __b11, __b10, __b9, __b8, __b7, __b6, __b5, __b4, __b3, __b2, __b1, __b0);
}

c_fwd struct __storeu_si128;

c_pp "struct __attribute__((may_alias)) __storeu_si128;"
c_struct __storeu_si128 {
  __m128i_u __v;
} c_packed;

c_pp "static inline void _mm_storeu_si128(__m128i_u *, __m128i) __attribute__((always_inline, target(\"sse2\")));"
c_fn static inline void _mm_storeu_si128(__m128i_u * __p, __m128i __b) {
  ((struct __storeu_si128 *)__p)->__v = __b;
}

c_pp "static inline __m128i _mm_shuffle_epi8(__m128i, __m128i) __attribute__((always_inline, target(\"ssse3\")));"
c_fn static inline __m128i _mm_shuffle_epi8(__m128i __a, __m128i __b) {
  return (__m128i)__builtin_ia32_pshufb128((__v16qi)__a, (__v16qi)__b);
}

c_typedef __c_vector(32) long long __v4di;

c_typedef __c_vector(32) int __v8si;

c_typedef __c_vector(32) short __v16hi;

c_typedef __c_vector(32) char __v32qi;

c_typedef __c_vector(32) unsigned long long __v4du;

c_typedef __c_vector(32) unsigned char __v32qu;

c_typedef __c_aligned(32) __c_vector(32) long long __m256i;

c_typedef __c_aligned(1) __c_vector(32) long long __m256i_u;

c_fwd struct __loadu_si256;

c_pp "struct __attribute__((may_alias)) __loadu_si256;"
c_struct __loadu_si256 {
  __m256i_u __v;
} c_packed;

c_pp "static inline __m256i _mm256_loadu_si256(const __m256i_u *) __attribute__((always_inline, target(\"avx\")));"
c_fn static inline __m256i _mm256_loadu_si256(const __m256i_u * __p) {
  return ((const struct __loadu_si256 *)__p)->__v;
}

c_fwd struct __storeu_si256;

c_pp "struct __attribute__((may_alias)) __storeu_si256;"
c_struct __storeu_si256 {
  __m256i_u __v;
} c_packed;

c_pp "static inline void _mm256_storeu_si256(__m256i_u *, __m256i) __attribute__((always_inline, target(\"avx\")));"
c_fn static inline void _mm256_storeu_si256(__m256i_u * __p, __m256i __a) {
  ((struct __storeu_si256 *)__p)->__v = __a;
}

c_pp "static inline __m256i _mm256_set_epi32(int, int, int, int, int, int, int, int) __attribute__((always_inline, target(\"avx\")));"
c_fn static inline __m256i _mm256_set_epi32(int __i0, int __i1, int __i2, int __i3, int __i4, int __i5, int __i6, int __i7) {
  return (__m256i)(__v8si){ __i7, __i6, __i5, __i4, __i3, __i2, __i1, __i0 };
}

c_pp "static inline __m256i _mm256_set_epi8(char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char) __attribute__((always_inline, target(\"avx\")));"
c_fn static inline __m256i _mm256_set_epi8(char __b31, char __b30, char __b29, char __b28, char __b27, char __b26, char __b25, char __b24, char __b23, char __b22, char __b21, char __b20, char __b19, char __b18, char __b17, char __b16, char __b15, char __b14, char __b13, char __b12, char __b11, char __b10, char __b09, char __b08, char __b07, char __b06, char __b05, char __b04, char __b03, char __b02, char __b01, char __b00) {
  return (__m256i)(__v32qi){
  __b00, __b01, __b02, __b03, __b04, __b05, __b06, __b07,
  __b08, __b09, __b10, __b11, __b12, __b13, __b14, __b15,
  __b16, __b17, __b18, __b19, __b20, __b21, __b22, __b23,
  __b24, __b25, __b26, __b27, __b28, __b29, __b30, __b31
};
}

c_pp "static inline __m256i _mm256_setr_epi32(int, int, int, int, int, int, int, int) __attribute__((always_inline, target(\"avx\")));"
c_fn static inline __m256i _mm256_setr_epi32(int __i0, int __i1, int __i2, int __i3, int __i4, int __i5, int __i6, int __i7) {
  return _mm256_set_epi32(__i7, __i6, __i5, __i4, __i3, __i2, __i1, __i0);
}

c_pp "static inline __m256i _mm256_setr_epi8(char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char) __attribute__((always_inline, target(\"avx\")));"
c_fn static inline __m256i _mm256_setr_epi8(char __b31, char __b30, char __b29, char __b28, char __b27, char __b26, char __b25, char __b24, char __b23, char __b22, char __b21, char __b20, char __b19, char __b18, char __b17, char __b16, char __b15, char __b14, char __b13, char __b12, char __b11, char __b10, char __b09, char __b08, char __b07, char __b06, char __b05, char __b04, char __b03, char __b02, char __b01, char __b00) {
  return _mm256_set_epi8(__b00, __b01, __b02, __b03, __b04, __b05, __b06, __b07, __b08, __b09, __b10, __b11, __b12, __b13, __b14, __b15, __b16, __b17, __b18, __b19, __b20, __b21, __b22, __b23, __b24, __b25, __b26, __b27, __b28, __b29, __b30, __b31);
}

c_pp "static inline __m256i _mm256_set1_epi32(int) __attribute__((always_inline, target(\"avx\")));"
c_fn static inline __m256i _mm256_set1_epi32(int __i) {
  return _mm256_set_epi32(__i, __i, __i, __i, __i, __i, __i, __i);
}

c_pp "static inline __m256i _mm256_set1_epi8(char) __attribute__((always_inline, target(\"avx\")));"
c_fn static inline __m256i _mm256_set1_epi8(char __b) {
  return _mm256_set_epi8(__b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b);
}

c_pp "static inline __m256i _mm256_setzero_si256(void) __attribute__((always_inline, target(\"avx\")));"
c_fn static inline __m256i _mm256_setzero_si256(void) {
  return (__m256i)(__v4di){ 0, 0, 0, 0 };
}

c_pp "static inline __m128i _mm256_castsi256_si128(__m256i) __attribute__((always_inline, target(\"avx\")));"
c_fn static inline __m128i _mm256_castsi256_si128(__m256i __a) {
  return __builtin_shufflevector((__v4di)__a, (__v4di)__a, 0, 1);
}

c_pp "static inline __m256i _mm256_add_epi8(__m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_add_epi8(__m256i __a, __m256i __b) {
  return (__m256i)((__v32qu)__a + (__v32qu)__b);
}

c_pp "static inline __m256i _mm256_and_si256(__m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_and_si256(__m256i __a, __m256i __b) {
  return (__m256i)((__v4du)__a & (__v4du)__b);
}

c_pp "static inline __m256i _mm256_andnot_si256(__m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_andnot_si256(__m256i __a, __m256i __b) {
  return (__m256i)(~(__v4du)__a & (__v4du)__b);
}

c_pp "static inline __m256i _mm256_cmpeq_epi8(__m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_cmpeq_epi8(__m256i __a, __m256i __b) {
  return (__m256i)((__v32qi)__a == (__v32qi)__b);
}

c_pp "static inline __m256i _mm256_maddubs_epi16(__m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_maddubs_epi16(__m256i __a, __m256i __b) {
  return (__m256i)__builtin_ia32_pmaddubsw256((__v32qi)__a, (__v32qi)__b);
}

c_pp "static inline __m256i _mm256_madd_epi16(__m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_madd_epi16(__m256i __a, __m256i __b) {
  return (__m256i)__builtin_ia32_pmaddwd256((__v16hi)__a, (__v16hi)__b);
}

c_pp "static inline int _mm256_movemask_epi8(__m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline int _mm256_movemask_epi8(__m256i __a) {
  return __builtin_ia32_pmovmskb256((__v32qi)__a);
}

c_pp "static inline __m256i _mm256_or_si256(__m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_or_si256(__m256i __a, __m256i __b) {
  return (__m256i)((__v4du)__a | (__v4du)__b);
}

c_pp "static inline __m256i _mm256_shuffle_epi8(__m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_shuffle_epi8(__m256i __a, __m256i __b) {
  return (__m256i)__builtin_ia32_pshufb256((__v32qi)__a, (__v32qi)__b);
}

c_pp "static inline __m256i _mm256_srli_epi32(__m256i, int) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_srli_epi32(__m256i __a, int __count) {
  return (__m256i)__builtin_ia32_psrldi256((__v8si)__a, __count);
}

c_pp "static inline __m256i _mm256_permutevar8x32_epi32(__m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_permutevar8x32_epi32(__m256i __a, __m256i __b) {
  return (__m256i)__builtin_ia32_permvarsi256((__v8si)__a, (__v8si)__b);
}

c_struct evp_Encode_Ctx_st {
  int num;
  unsigned char enc_data[80];
  int line_num;
  unsigned int flags;
};

c_global static const uint64_t thintable_epi8[256] = {
  506097522914230528L, 1976943448883713L, 1976943448883712L, 7722435347202L, 1976943448883456L, 7722435347201L, 7722435347200L, 30165763075L,
  1976943448817920L, 7722435346945L, 7722435346944L, 30165763074L, 7722435346688L, 30165763073L, 30165763072L, 117835012,
  1976943432040704L, 7722435281409L, 7722435281408L, 30165762818L, 7722435281152L, 30165762817L, 30165762816L, 117835011,
  7722435215616L, 30165762561L, 30165762560L, 117835010, 30165762304L, 117835009, 117835008, 460293,
  1976939137073408L, 7722418504193L, 7722418504192L, 30165697282L, 7722418503936L, 30165697281L, 30165697280L, 117834755,
  7722418438400L, 30165697025L, 30165697024L, 117834754, 30165696768L, 117834753, 117834752, 460292,
  7722401661184L, 30165631489L, 30165631488L, 117834498, 30165631232L, 117834497, 117834496, 460291,
  30165565696L, 117834241, 117834240, 460290, 117833984, 460289, 460288, 1798,
  1975839625445632L, 7718123536897L, 7718123536896L, 30148920066L, 7718123536640L, 30148920065L, 30148920064L, 117769219,
  7718123471104L, 30148919809L, 30148919808L, 117769218, 30148919552L, 117769217, 117769216, 460036,
  7718106693888L, 30148854273L, 30148854272L, 117768962, 30148854016L, 117768961, 117768960, 460035,
  30148788480L, 117768705, 117768704, 460034, 117768448, 460033, 460032, 1797,
  7713811726592L, 30132077057L, 30132077056L, 117703426, 30132076800L, 117703425, 117703424, 459779,
  30132011264L, 117703169, 117703168, 459778, 117702912, 459777, 459776, 1796,
  30115234048L, 117637633, 117637632, 459522, 117637376, 459521, 459520, 1795,
  117571840, 459265, 459264, 1794, 459008, 1793, 1792, 7,
  1694364648734976L, 6618611909121L, 6618611909120L, 25853952770L, 6618611908864L, 25853952769L, 25853952768L, 100992003,
  6618611843328L, 25853952513L, 25853952512L, 100992002, 25853952256L, 100992001, 100992000, 394500,
  6618595066112L, 25853886977L, 25853886976L, 100991746, 25853886720L, 100991745, 100991744, 394499,
  25853821184L, 100991489, 100991488, 394498, 100991232, 394497, 394496, 1541,
  6614300098816L, 25837109761L, 25837109760L, 100926210, 25837109504L, 100926209, 100926208, 394243,
  25837043968L, 100925953, 100925952, 394242, 100925696, 394241, 394240, 1540,
  25820266752L, 100860417, 100860416, 393986, 100860160, 393985, 393984, 1539,
  100794624, 393729, 393728, 1538, 393472, 1537, 1536, 6,
  5514788471040L, 21542142465L, 21542142464L, 84148994, 21542142208L, 84148993, 84148992, 328707,
  21542076672L, 84148737, 84148736, 328706, 84148480, 328705, 328704, 1284,
  21525299456L, 84083201, 84083200, 328450, 84082944, 328449, 328448, 1283,
  84017408, 328193, 328192, 1282, 327936, 1281, 1280, 5,
  17230332160L, 67305985, 67305984, 262914, 67305728, 262913, 262912, 1027,
  67240192, 262657, 262656, 1026, 262400, 1025, 1024, 4,
  50462976, 197121, 197120, 770, 196864, 769, 768, 3,
  131328, 513, 512, 2, 256, 1, 0, 0
};

c_global static const uint8_t pshufb_combine_table[272] = {
  0, 1, 2, 3, 4, 5, 6, 7,
  8, 9, 10, 11, 12, 13, 14, 15,
  0, 1, 2, 3, 4, 5, 6, 8,
  9, 10, 11, 12, 13, 14, 15, 255,
  0, 1, 2, 3, 4, 5, 8, 9,
  10, 11, 12, 13, 14, 15, 255, 255,
  0, 1, 2, 3, 4, 8, 9, 10,
  11, 12, 13, 14, 15, 255, 255, 255,
  0, 1, 2, 3, 8, 9, 10, 11,
  12, 13, 14, 15, 255, 255, 255, 255,
  0, 1, 2, 8, 9, 10, 11, 12,
  13, 14, 15, 255, 255, 255, 255, 255,
  0, 1, 8, 9, 10, 11, 12, 13,
  14, 15, 255, 255, 255, 255, 255, 255,
  0, 8, 9, 10, 11, 12, 13, 14,
  15, 255, 255, 255, 255, 255, 255, 255,
  8, 9, 10, 11, 12, 13, 14, 15,
  255, 255, 255, 255, 255, 255, 255, 255
};

c_global static const unsigned char BitsSetTable256mul2[256] = {
  0, 2, 2, 4, 2, 4, 4, 6,
  2, 4, 4, 6, 4, 6, 6, 8,
  2, 4, 4, 6, 4, 6, 6, 8,
  4, 6, 6, 8, 6, 8, 8, 10,
  2, 4, 4, 6, 4, 6, 6, 8,
  4, 6, 6, 8, 6, 8, 8, 10,
  4, 6, 6, 8, 6, 8, 8, 10,
  6, 8, 8, 10, 8, 10, 10, 12,
  2, 4, 4, 6, 4, 6, 6, 8,
  4, 6, 6, 8, 6, 8, 8, 10,
  4, 6, 6, 8, 6, 8, 8, 10,
  6, 8, 8, 10, 8, 10, 10, 12,
  4, 6, 6, 8, 6, 8, 8, 10,
  6, 8, 8, 10, 8, 10, 10, 12,
  6, 8, 8, 10, 8, 10, 10, 12,
  8, 10, 10, 12, 10, 12, 12, 14,
  2, 4, 4, 6, 4, 6, 6, 8,
  4, 6, 6, 8, 6, 8, 8, 10,
  4, 6, 6, 8, 6, 8, 8, 10,
  6, 8, 8, 10, 8, 10, 10, 12,
  4, 6, 6, 8, 6, 8, 8, 10,
  6, 8, 8, 10, 8, 10, 10, 12,
  6, 8, 8, 10, 8, 10, 10, 12,
  8, 10, 10, 12, 10, 12, 12, 14,
  4, 6, 6, 8, 6, 8, 8, 10,
  6, 8, 8, 10, 8, 10, 10, 12,
  6, 8, 8, 10, 8, 10, 10, 12,
  8, 10, 10, 12, 10, 12, 12, 14,
  6, 8, 8, 10, 8, 10, 10, 12,
  8, 10, 10, 12, 10, 12, 12, 14,
  8, 10, 10, 12, 10, 12, 12, 14,
  10, 12, 12, 14, 12, 14, 14, 16
};

c_pp "static inline __m256i invalid_std(__m256i) __attribute__((target(\"avx2\")));"
c_fn static inline __m256i invalid_std(__m256i input) {
  const __m256i mask_0f = _mm256_set1_epi8(15);
  const __m256i lo_nib = _mm256_and_si256(input, mask_0f);
  const __m256i hi_nib = _mm256_and_si256(_mm256_srli_epi32(input, 4), mask_0f);
  const __m256i hi_lut = _mm256_setr_epi8(0, 0, 1, 2, 4, 8, 4, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 8, 4, 8, 0, 0, 0, 0, 0, 0, 0, 0);
  const __m256i lo_lut = _mm256_setr_epi8(10, 14, 14, 14, 14, 14, 14, 14, 14, 14, 12, 5, 4, 4, 4, 5, 10, 14, 14, 14, 14, 14, 14, 14, 14, 14, 12, 5, 4, 4, 4, 5);
  const __m256i check = _mm256_and_si256(_mm256_shuffle_epi8(hi_lut, hi_nib), _mm256_shuffle_epi8(lo_lut, lo_nib));
  return _mm256_cmpeq_epi8(check, _mm256_setzero_si256());
}

c_pp "static inline __m256i decode_std(__m256i, __m256i *) __attribute__((target(\"avx2\")));"
c_fn static inline __m256i decode_std(__m256i input, __m256i * err_acc) {
  const __m256i mask_0f = _mm256_set1_epi8(15);
  const __m256i hi_nib = _mm256_and_si256(_mm256_srli_epi32(input, 4), mask_0f);
  *err_acc = _mm256_or_si256(*err_acc, invalid_std(input));
  const __m256i off_lut = _mm256_setr_epi8(0, 0, 16, 4, -65, -65, -71, -71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 4, -65, -65, -71, -71, 0, 0, 0, 0, 0, 0, 0, 0);
  __m256i offset = _mm256_shuffle_epi8(off_lut, hi_nib);
  __m256i plus_fix = _mm256_and_si256(_mm256_cmpeq_epi8(input, _mm256_set1_epi8('+')), _mm256_set1_epi8(3));
  offset = _mm256_add_epi8(offset, plus_fix);
  return _mm256_add_epi8(input, offset);
}

c_pp "static inline __m256i invalid_srp(__m256i) __attribute__((target(\"avx2\")));"
c_fn static inline __m256i invalid_srp(__m256i input) {
  const __m256i mask_0f = _mm256_set1_epi8(15);
  const __m256i lo_nib = _mm256_and_si256(input, mask_0f);
  const __m256i hi_nib = _mm256_and_si256(_mm256_srli_epi32(input, 4), mask_0f);
  const __m256i hi_lut = _mm256_setr_epi8(0, 0, 1, 2, 4, 8, 4, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 8, 4, 8, 0, 0, 0, 0, 0, 0, 0, 0);
  const __m256i lo_lut = _mm256_setr_epi8(10, 14, 14, 14, 14, 14, 14, 14, 14, 14, 12, 4, 4, 4, 5, 5, 10, 14, 14, 14, 14, 14, 14, 14, 14, 14, 12, 4, 4, 4, 5, 5);
  const __m256i check = _mm256_and_si256(_mm256_shuffle_epi8(hi_lut, hi_nib), _mm256_shuffle_epi8(lo_lut, lo_nib));
  return _mm256_cmpeq_epi8(check, _mm256_setzero_si256());
}

c_pp "static inline __m256i decode_srp(__m256i, __m256i *) __attribute__((target(\"avx2\")));"
c_fn static inline __m256i decode_srp(__m256i input, __m256i * err_acc) {
  const __m256i mask_0f = _mm256_set1_epi8(15);
  const __m256i hi_nib = _mm256_and_si256(_mm256_srli_epi32(input, 4), mask_0f);
  *err_acc = _mm256_or_si256(*err_acc, invalid_srp(input));
  const __m256i off_lut = _mm256_setr_epi8(0, 0, 16, -48, -55, -55, -61, -61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, -48, -55, -55, -61, -61, 0, 0, 0, 0, 0, 0, 0, 0);
  return _mm256_add_epi8(input, _mm256_shuffle_epi8(off_lut, hi_nib));
}

c_pp "static inline __m256i invalid_b64(__m256i, int) __attribute__((target(\"avx2\")));"
c_fn static inline __m256i invalid_b64(__m256i input, int use_srp) {
  return use_srp ? invalid_srp(input) : invalid_std(input);
}

c_pp "static inline __m256i pack(__m256i) __attribute__((target(\"avx2\")));"
c_fn static inline __m256i pack(__m256i in) {
  __m256i merged = _mm256_maddubs_epi16(in, _mm256_set1_epi32(20971840));
  __m256i packed = _mm256_madd_epi16(merged, _mm256_set1_epi32(69632));
  const __m256i shuf = _mm256_setr_epi8(2, 1, 0, 6, 5, 4, 10, 9, 8, 14, 13, 12, -1, -1, -1, -1, 2, 1, 0, 6, 5, 4, 10, 9, 8, 14, 13, 12, -1, -1, -1, -1);
  return _mm256_shuffle_epi8(packed, shuf);
}

c_pp "static inline void store_48(unsigned char *, __m256i, __m256i) __attribute__((target(\"avx2\")));"
c_fn static inline void store_48(unsigned char * out, __m256i p0, __m256i p1) {
  const __m256i last16 = _mm256_setr_epi32(2, 4, 5, 6, 2, 4, 5, 6);
  _mm_storeu_si128((__m128i *)out, _mm256_castsi256_si128(p0));
  _mm_storeu_si128((__m128i *)(out + 12), ((__m128i)__builtin_ia32_extract128i256((__v4di)(__m256i)(p0), (int)(1))));
  _mm_storeu_si128((__m128i *)(out + 24), _mm256_castsi256_si128(p1));
  _mm_storeu_si128((__m128i *)(out + 32), _mm256_castsi256_si128(_mm256_permutevar8x32_epi32(p1, last16)));
}

c_fn static inline int b64_popcount32(uint32_t x) {
  return (BitsSetTable256mul2[x & 255] + BitsSetTable256mul2[(x >> 8) & 255] + BitsSetTable256mul2[(x >> 16) & 255] + BitsSetTable256mul2[x >> 24]) >> 1;
}

c_pp "static inline void compress128(__m128i, uint16_t, unsigned char *) __attribute__((target(\"avx2\")));"
c_fn static inline void compress128(__m128i data, uint16_t mask, unsigned char * output) {
  uint8_t mask1;
  uint8_t mask2;
  __m128i shufmask;
  __m128i pruned;
  __m128i compactmask;
  int pop1;
  if (mask == 0) {
    _mm_storeu_si128((__m128i *)output, data);
    return;
  }
  mask1 = (uint8_t)mask;
  mask2 = (uint8_t)(mask >> 8);
  shufmask = _mm_set_epi64x((long long)thintable_epi8[mask2], (long long)thintable_epi8[mask1]);
  shufmask = _mm_add_epi8(shufmask, _mm_set_epi32(134744072, 134744072, 0, 0));
  pruned = _mm_shuffle_epi8(data, shufmask);
  pop1 = BitsSetTable256mul2[mask1];
  compactmask = _mm_loadu_si128((const __m128i *)(pshufb_combine_table + pop1 * 8));
  _mm_storeu_si128((__m128i *)output, _mm_shuffle_epi8(pruned, compactmask));
}

c_pp "static inline void compress256(__m256i, uint32_t, unsigned char *) __attribute__((target(\"avx2\")));"
c_fn static inline void compress256(__m256i data, uint32_t mask, unsigned char * output) {
  if (mask == 0) {
    _mm256_storeu_si256((__m256i *)output, data);
    return;
  }
  compress128(_mm256_castsi256_si128(data), (uint16_t)mask, output);
  compress128(((__m128i)__builtin_ia32_extract128i256((__v4di)(__m256i)(data), (int)(1))), (uint16_t)(mask >> 16), output + 16 - b64_popcount32(mask & 65535));
}

c_pp "static inline void compress_block_single(__m256i, __m256i, uint64_t, unsigned char *) __attribute__((target(\"avx2\")));"
c_fn static inline void compress_block_single(__m256i v0, __m256i v1, uint64_t mask, unsigned char * output) {
  int pos64;
  int pos;
  int lane;
  __m128i threshold;
  __m128i iota;
  __m128i gt;
  __m128i sh;
  pos64 = __builtin_ctzll(mask);
  pos = pos64 & 15;
  lane = pos64 >> 4;
  threshold = _mm_set1_epi8((char)(pos - 1));
  iota = _mm_setr_epi8(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
  gt = _mm_cmpgt_epi8(iota, threshold);
  sh = _mm_sub_epi8(iota, gt);
  switch (lane) {
  case 0:
    {
      __m128i lane0 = _mm256_castsi256_si128(v0);
      __m128i lane1 = ((__m128i)__builtin_ia32_extract128i256((__v4di)(__m256i)(v0), (int)(1)));
      _mm_storeu_si128((__m128i *)output, _mm_shuffle_epi8(lane0, sh));
      _mm_storeu_si128((__m128i *)(output + 15), lane1);
      _mm256_storeu_si256((__m256i *)(output + 31), v1);
      break;
    }
  case 1:
    {
      __m128i lane0 = _mm256_castsi256_si128(v0);
      __m128i lane1 = ((__m128i)__builtin_ia32_extract128i256((__v4di)(__m256i)(v0), (int)(1)));
      _mm_storeu_si128((__m128i *)output, lane0);
      _mm_storeu_si128((__m128i *)(output + 16), _mm_shuffle_epi8(lane1, sh));
      _mm256_storeu_si256((__m256i *)(output + 31), v1);
      break;
    }
  case 2:
    {
      __m128i lane2 = _mm256_castsi256_si128(v1);
      __m128i lane3 = ((__m128i)__builtin_ia32_extract128i256((__v4di)(__m256i)(v1), (int)(1)));
      _mm256_storeu_si256((__m256i *)output, v0);
      _mm_storeu_si128((__m128i *)(output + 32), _mm_shuffle_epi8(lane2, sh));
      _mm_storeu_si128((__m128i *)(output + 47), lane3);
      break;
    }
  case 3:
    {
      __m128i lane2 = _mm256_castsi256_si128(v1);
      __m128i lane3 = ((__m128i)__builtin_ia32_extract128i256((__v4di)(__m256i)(v1), (int)(1)));
      _mm256_storeu_si256((__m256i *)output, v0);
      _mm_storeu_si128((__m128i *)(output + 32), lane2);
      _mm_storeu_si128((__m128i *)(output + 48), _mm_shuffle_epi8(lane3, sh));
      break;
    }
  }
}

c_pp "static inline void decode_buffer_block(const unsigned char *, unsigned char *, int) __attribute__((target(\"avx2\")));"
c_fn static inline void decode_buffer_block(const unsigned char * buf, unsigned char * out, int use_srp) {
  __m256i bv0 = _mm256_loadu_si256((const __m256i *)buf);
  __m256i bv1 = _mm256_loadu_si256((const __m256i *)(buf + 32));
  __m256i err = _mm256_setzero_si256();
  __m256i p0;
  __m256i p1;
  if (use_srp) {
    p0 = pack(decode_srp(bv0, &err));
    p1 = pack(decode_srp(bv1, &err));
  } else {
    p0 = pack(decode_std(bv0, &err));
    p1 = pack(decode_std(bv1, &err));
  }
  store_48(out, p0, p1);
}

c_pp "int decode_base64_avx2(EVP_ENCODE_CTX *, unsigned char *, const unsigned char *, int, int, int *) __attribute__((target(\"avx2\")));"
c_fn int decode_base64_avx2(EVP_ENCODE_CTX * ctx, unsigned char * dst, const unsigned char * src, int srclen, int swallow_ws, int * consumed_out) {
  unsigned char * out = dst;
  int consumed = 0;
  const int use_srp = (ctx->flags & 2) != 0;
  if (srclen > 2147483647 - 128)
    srclen = 2147483647 - 128;
  unsigned char buffer[512];
  unsigned char * bufferptr = buffer;
  int buf_rpos = 0;
  while (consumed + 128 <= srclen) {
    __m256i v0;
    __m256i v1;
    __m256i v2;
    __m256i v3;
    __m256i err01 = _mm256_setzero_si256();
    __m256i err23 = _mm256_setzero_si256();
    __m256i d0;
    __m256i d1;
    __m256i d2;
    __m256i d3;
    __m256i p0;
    __m256i p1;
    __m256i p2;
    __m256i p3;
    v0 = _mm256_loadu_si256((const __m256i *)(src + consumed));
    v1 = _mm256_loadu_si256((const __m256i *)(src + consumed + 32));
    if (use_srp) {
      d0 = decode_srp(v0, &err01);
      d1 = decode_srp(v1, &err01);
    } else {
      d0 = decode_std(v0, &err01);
      d1 = decode_std(v1, &err01);
    }
    p0 = pack(d0);
    p1 = pack(d1);
    if (_mm256_movemask_epi8(err01) != 0)
      break;
    v2 = _mm256_loadu_si256((const __m256i *)(src + consumed + 64));
    v3 = _mm256_loadu_si256((const __m256i *)(src + consumed + 96));
    store_48(out, p0, p1);
    if (use_srp) {
      d2 = decode_srp(v2, &err23);
      d3 = decode_srp(v3, &err23);
    } else {
      d2 = decode_std(v2, &err23);
      d3 = decode_std(v3, &err23);
    }
    p2 = pack(d2);
    p3 = pack(d3);
    if (_mm256_movemask_epi8(err23) != 0) {
      out += 48;
      consumed += 64;
      break;
    }
    store_48(out + 48, p2, p3);
    out += 96;
    consumed += 128;
  }
  while (bufferptr == buffer && consumed < srclen) {
    __m256i v0;
    __m256i v1;
    __m256i err;
    __m256i d0;
    __m256i d1;
    __m256i p0;
    __m256i p1;
    while (swallow_ws && consumed < srclen) {
      unsigned char c = src[consumed];
      if (c != '\x0a' && c != '\x0d' && c != ' ' && c != '\x09')
        break;
      consumed++;
    }
    if (consumed + 64 > srclen)
      break;
    v0 = _mm256_loadu_si256((const __m256i *)(src + consumed));
    v1 = _mm256_loadu_si256((const __m256i *)(src + consumed + 32));
    err = _mm256_setzero_si256();
    if (use_srp) {
      d0 = decode_srp(v0, &err);
      p0 = pack(d0);
      d1 = decode_srp(v1, &err);
      p1 = pack(d1);
    } else {
      d0 = decode_std(v0, &err);
      p0 = pack(d0);
      d1 = decode_std(v1, &err);
      p1 = pack(d1);
    }
    if (_mm256_movemask_epi8(err) != 0)
      break;
    store_48(out, p0, p1);
    out += 48;
    consumed += 64;
  }
  {
    const __m256i ws_tbl = _mm256_setr_epi8(32, 0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 0, 0, 13, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 9, 10, 0, 0, 13, 0, 0);
    while (swallow_ws && consumed + 64 <= srclen) {
      __m256i v0 = _mm256_loadu_si256((const __m256i *)(src + consumed));
      __m256i v1 = _mm256_loadu_si256((const __m256i *)(src + consumed + 32));
      __m256i bad0;
      __m256i bad1;
      __m256i ws0 = _mm256_cmpeq_epi8(_mm256_shuffle_epi8(ws_tbl, v0), v0);
      __m256i ws1 = _mm256_cmpeq_epi8(_mm256_shuffle_epi8(ws_tbl, v1), v1);
      uint32_t wsmask0 = (uint32_t)_mm256_movemask_epi8(ws0);
      uint32_t wsmask1 = (uint32_t)_mm256_movemask_epi8(ws1);
      uint64_t wsmask = (uint64_t)wsmask0 | ((uint64_t)wsmask1 << 32);
      bad0 = _mm256_andnot_si256(ws0, invalid_b64(v0, use_srp));
      bad1 = _mm256_andnot_si256(ws1, invalid_b64(v1, use_srp));
      if ((_mm256_movemask_epi8(bad0) | _mm256_movemask_epi8(bad1)) != 0)
        break;
      if (wsmask != 0) {
        if ((wsmask & (wsmask - 1)) == 0) {
          compress_block_single(v0, v1, wsmask, bufferptr);
          bufferptr += 63;
        } else {
          compress256(v0, wsmask0, bufferptr);
          bufferptr += 32 - b64_popcount32(wsmask0);
          compress256(v1, wsmask1, bufferptr);
          bufferptr += 32 - b64_popcount32(wsmask1);
        }
      } else {
        _mm256_storeu_si256((__m256i *)bufferptr, v0);
        _mm256_storeu_si256((__m256i *)(bufferptr + 32), v1);
        bufferptr += 64;
      }
      consumed += 64;
      {
        int buf_avail = (int)(bufferptr - buffer) - buf_rpos;
        while (buf_avail >= 64) {
          decode_buffer_block(buffer + buf_rpos, out, use_srp);
          out += 48;
          buf_rpos += 64;
          buf_avail -= 64;
        }
        if (buf_rpos >= 256) {
          memmove(buffer, buffer + buf_rpos, buf_avail);
          bufferptr = buffer + buf_avail;
          buf_rpos = 0;
        }
      }
    }
  }
  {
    int buf_avail = (int)(bufferptr - buffer) - buf_rpos;
    if (buf_avail > 0) {
      memcpy(ctx->enc_data, buffer + buf_rpos, buf_avail);
      ctx->num = buf_avail;
    } else {
      ctx->num = 0;
    }
  }
  *consumed_out = consumed;
  return (int)(out - dst);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.DecB64Avx2
