import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.EncB64Avx2

open C99

c_tu_begin sourceTU "crypto/evp/enc_b64_avx2.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef signed char __int8_t;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef long __int64_t;

c_typedef __int8_t int8_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_fwd struct evp_Encode_Ctx_st;

c_typedef struct evp_Encode_Ctx_st EVP_ENCODE_CTX;

c_proto size_t evp_encodeblock_int(EVP_ENCODE_CTX * ctx, unsigned char * t, const unsigned char * f, int dlen, int * wrap_cnt);

c_typedef __c_aligned(16) __c_vector(16) long long __m128i;

c_typedef __c_vector(16) long long __v2di;

c_typedef __c_vector(16) char __v16qi;

c_typedef __c_aligned(1) __c_vector(16) long long __m128i_u;

c_fwd struct __loadu_si128;

c_pp "struct __attribute__((may_alias)) __loadu_si128;"
c_struct __loadu_si128 {
  __m128i_u __v;
} c_packed;

c_pp "static inline __m128i _mm_loadu_si128(const __m128i_u *) __attribute__((always_inline, target(\"sse2\")));"
c_fn static inline __m128i _mm_loadu_si128(const __m128i_u * __p) {
  return ((const struct __loadu_si128 *)__p)->__v;
}

c_pp "static inline __m128i _mm_set_epi8(char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char) __attribute__((always_inline, target(\"sse2\")));"
c_fn static inline __m128i _mm_set_epi8(char __b15, char __b14, char __b13, char __b12, char __b11, char __b10, char __b9, char __b8, char __b7, char __b6, char __b5, char __b4, char __b3, char __b2, char __b1, char __b0) {
  return (__m128i)(__v16qi){
  __b0, __b1, __b2, __b3, __b4, __b5, __b6, __b7,
  __b8, __b9, __b10, __b11, __b12, __b13, __b14, __b15
};
}

c_pp "static inline __m128i _mm_setr_epi8(char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char) __attribute__((always_inline, target(\"sse2\")));"
c_fn static inline __m128i _mm_setr_epi8(char __b0, char __b1, char __b2, char __b3, char __b4, char __b5, char __b6, char __b7, char __b8, char __b9, char __b10, char __b11, char __b12, char __b13, char __b14, char __b15) {
  return _mm_set_epi8(__b15, __b14, __b13, __b12, __b11, __b10, __b9, __b8, __b7, __b6, __b5, __b4, __b3, __b2, __b1, __b0);
}

c_typedef __c_vector(32) long long __v4di;

c_typedef __c_vector(32) int __v8si;

c_typedef __c_vector(32) short __v16hi;

c_typedef __c_vector(32) char __v32qi;

c_typedef __c_vector(32) unsigned long long __v4du;

c_typedef __c_vector(32) unsigned short __v16hu;

c_typedef __c_vector(32) unsigned char __v32qu;

c_typedef __c_vector(32) signed char __v32qs;

c_typedef __c_aligned(32) __c_vector(32) long long __m256i;

c_typedef __c_aligned(1) __c_vector(32) long long __m256i_u;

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

c_pp "static inline __m256i _mm256_set_m128i(__m128i, __m128i) __attribute__((always_inline, target(\"avx\")));"
c_fn static inline __m256i _mm256_set_m128i(__m128i __hi, __m128i __lo) {
  return (__m256i)__builtin_shufflevector((__v2di)__lo, (__v2di)__hi, 0, 1, 2, 3);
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

c_pp "static inline __m256i _mm256_blendv_epi8(__m256i, __m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_blendv_epi8(__m256i __V1, __m256i __V2, __m256i __M) {
  return (__m256i)__builtin_ia32_pblendvb256((__v32qi)__V1, (__v32qi)__V2, (__v32qi)__M);
}

c_pp "static inline __m256i _mm256_cmpeq_epi8(__m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_cmpeq_epi8(__m256i __a, __m256i __b) {
  return (__m256i)((__v32qi)__a == (__v32qi)__b);
}

c_pp "static inline __m256i _mm256_cmpgt_epi8(__m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_cmpgt_epi8(__m256i __a, __m256i __b) {
  return (__m256i)((__v32qs)__a > (__v32qs)__b);
}

c_pp "static inline __m256i _mm256_mulhi_epu16(__m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_mulhi_epu16(__m256i __a, __m256i __b) {
  return (__m256i)__builtin_ia32_pmulhuw256((__v16hi)__a, (__v16hi)__b);
}

c_pp "static inline __m256i _mm256_mullo_epi16(__m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_mullo_epi16(__m256i __a, __m256i __b) {
  return (__m256i)((__v16hu)__a * (__v16hu)__b);
}

c_pp "static inline __m256i _mm256_or_si256(__m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_or_si256(__m256i __a, __m256i __b) {
  return (__m256i)((__v4du)__a | (__v4du)__b);
}

c_pp "static inline __m256i _mm256_shuffle_epi8(__m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_shuffle_epi8(__m256i __a, __m256i __b) {
  return (__m256i)__builtin_ia32_pshufb256((__v32qi)__a, (__v32qi)__b);
}

c_pp "static inline __m256i _mm256_sub_epi8(__m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_sub_epi8(__m256i __a, __m256i __b) {
  return (__m256i)((__v32qu)__a - (__v32qu)__b);
}

c_pp "static inline __m256i _mm256_subs_epu8(__m256i, __m256i) __attribute__((always_inline, target(\"avx2\")));"
c_fn static inline __m256i _mm256_subs_epu8(__m256i __a, __m256i __b) {
  return (__m256i)__builtin_elementwise_sub_sat((__v32qu)__a, (__v32qu)__b);
}

c_struct evp_Encode_Ctx_st {
  int num;
  unsigned char enc_data[80];
  int line_num;
  unsigned int flags;
};

c_pp "static __m256i lookup_pshufb_std(__m256i) __attribute__((target(\"avx2\")));"
c_fn static __m256i lookup_pshufb_std(__m256i input) {
  __m256i result = _mm256_subs_epu8(input, _mm256_set1_epi8(51));
  const __m256i less = _mm256_cmpgt_epi8(_mm256_set1_epi8(26), input);
  result = _mm256_or_si256(result, _mm256_and_si256(less, _mm256_set1_epi8(13)));
  __m256i shift_LUT = _mm256_setr_epi8('a' - 26, '0' - 52, '0' - 52, '0' - 52, '0' - 52, '0' - 52, '0' - 52, '0' - 52, '0' - 52, '0' - 52, '0' - 52, '+' - 62, '/' - 63, 'A', 0, 0, 'a' - 26, '0' - 52, '0' - 52, '0' - 52, '0' - 52, '0' - 52, '0' - 52, '0' - 52, '0' - 52, '0' - 52, '0' - 52, '+' - 62, '/' - 63, 'A', 0, 0);
  result = _mm256_shuffle_epi8(shift_LUT, result);
  return _mm256_add_epi8(result, input);
}

c_pp "static inline __m256i lookup_pshufb_srp(__m256i) __attribute__((target(\"avx2\")));"
c_fn static inline __m256i lookup_pshufb_srp(__m256i input) {
  const __m256i zero = _mm256_setzero_si256();
  const __m256i hi = _mm256_set1_epi8((char)128);
  __m256i invalid = _mm256_or_si256(_mm256_cmpgt_epi8(zero, input), _mm256_cmpgt_epi8(input, _mm256_set1_epi8(63)));
  __m256i idx = _mm256_setzero_si256();
  idx = _mm256_sub_epi8(idx, _mm256_cmpgt_epi8(input, _mm256_set1_epi8(9)));
  idx = _mm256_sub_epi8(idx, _mm256_cmpgt_epi8(input, _mm256_set1_epi8(35)));
  idx = _mm256_blendv_epi8(idx, _mm256_set1_epi8(3), _mm256_cmpeq_epi8(input, _mm256_set1_epi8(62)));
  idx = _mm256_blendv_epi8(idx, _mm256_set1_epi8(4), _mm256_cmpeq_epi8(input, _mm256_set1_epi8(63)));
  idx = _mm256_or_si256(idx, _mm256_and_si256(invalid, hi));
  const __m256i shift_LUT = _mm256_setr_epi8('0' - 0, 'A' - 10, 'a' - 36, '.' - 62, '/' - 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, '0' - 0, 'A' - 10, 'a' - 36, '.' - 62, '/' - 63, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
  __m256i shift = _mm256_shuffle_epi8(shift_LUT, idx);
  __m256i ascii = _mm256_add_epi8(shift, input);
  return ascii;
}

c_pp "static inline __m256i shift_right_zeros(__m256i, int) __attribute__((target(\"avx2\")));"
c_fn static inline __m256i shift_right_zeros(__m256i v, int n) {
  switch (n) {
  case 0:
    return v;
  case 1:
    return ((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v), (int)(1)));
  case 2:
    return ((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v), (int)(2)));
  case 3:
    return ((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v), (int)(3)));
  case 4:
    return ((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v), (int)(4)));
  case 5:
    return ((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v), (int)(5)));
  case 6:
    return ((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v), (int)(6)));
  case 7:
    return ((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v), (int)(7)));
  case 8:
    return ((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v), (int)(8)));
  case 9:
    return ((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v), (int)(9)));
  case 10:
    return ((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v), (int)(10)));
  case 11:
    return ((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v), (int)(11)));
  case 12:
    return ((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v), (int)(12)));
  case 13:
    return ((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v), (int)(13)));
  case 14:
    return ((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v), (int)(14)));
  case 15:
    return ((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v), (int)(15)));
  default:
    return _mm256_setzero_si256();
  }
}

c_pp "static inline __m256i shift_left_zeros(__m256i, int) __attribute__((target(\"avx2\")));"
c_fn static inline __m256i shift_left_zeros(__m256i v, int n) {
  switch (n) {
  case 0:
    return v;
  case 1:
    return ((__m256i)__builtin_ia32_pslldqi256_byteshift((__v4di)(__m256i)(v), (int)(1)));
  case 2:
    return ((__m256i)__builtin_ia32_pslldqi256_byteshift((__v4di)(__m256i)(v), (int)(2)));
  case 3:
    return ((__m256i)__builtin_ia32_pslldqi256_byteshift((__v4di)(__m256i)(v), (int)(3)));
  case 4:
    return ((__m256i)__builtin_ia32_pslldqi256_byteshift((__v4di)(__m256i)(v), (int)(4)));
  case 5:
    return ((__m256i)__builtin_ia32_pslldqi256_byteshift((__v4di)(__m256i)(v), (int)(5)));
  case 6:
    return ((__m256i)__builtin_ia32_pslldqi256_byteshift((__v4di)(__m256i)(v), (int)(6)));
  case 7:
    return ((__m256i)__builtin_ia32_pslldqi256_byteshift((__v4di)(__m256i)(v), (int)(7)));
  case 8:
    return ((__m256i)__builtin_ia32_pslldqi256_byteshift((__v4di)(__m256i)(v), (int)(8)));
  case 9:
    return ((__m256i)__builtin_ia32_pslldqi256_byteshift((__v4di)(__m256i)(v), (int)(9)));
  case 10:
    return ((__m256i)__builtin_ia32_pslldqi256_byteshift((__v4di)(__m256i)(v), (int)(10)));
  case 11:
    return ((__m256i)__builtin_ia32_pslldqi256_byteshift((__v4di)(__m256i)(v), (int)(11)));
  case 12:
    return ((__m256i)__builtin_ia32_pslldqi256_byteshift((__v4di)(__m256i)(v), (int)(12)));
  case 13:
    return ((__m256i)__builtin_ia32_pslldqi256_byteshift((__v4di)(__m256i)(v), (int)(13)));
  case 14:
    return ((__m256i)__builtin_ia32_pslldqi256_byteshift((__v4di)(__m256i)(v), (int)(14)));
  case 15:
    return ((__m256i)__builtin_ia32_pslldqi256_byteshift((__v4di)(__m256i)(v), (int)(15)));
  case 16:
    return _mm256_setzero_si256();
  default:
    return _mm256_setzero_si256();
  }
}

c_global static const uint8_t shuffle_masks[16][16] = {
  {
    128, 0, 1, 2, 3, 4, 5, 6,
    7, 8, 9, 10, 11, 12, 13, 14
  }, {
    0, 128, 1, 2, 3, 4, 5, 6,
    7, 8, 9, 10, 11, 12, 13, 14
  }, {
    0, 1, 128, 2, 3, 4, 5, 6,
    7, 8, 9, 10, 11, 12, 13, 14
  }, {
    0, 1, 2, 128, 3, 4, 5, 6,
    7, 8, 9, 10, 11, 12, 13, 14
  }, {
    0, 1, 2, 3, 128, 4, 5, 6,
    7, 8, 9, 10, 11, 12, 13, 14
  }, {
    0, 1, 2, 3, 4, 128, 5, 6,
    7, 8, 9, 10, 11, 12, 13, 14
  }, {
    0, 1, 2, 3, 4, 5, 128, 6,
    7, 8, 9, 10, 11, 12, 13, 14
  }, {
    0, 1, 2, 3, 4, 5, 6, 128,
    7, 8, 9, 10, 11, 12, 13, 14
  },
  {
    0, 1, 2, 3, 4, 5, 6, 7,
    128, 8, 9, 10, 11, 12, 13, 14
  }, {
    0, 1, 2, 3, 4, 5, 6, 7,
    8, 128, 9, 10, 11, 12, 13, 14
  }, {
    0, 1, 2, 3, 4, 5, 6, 7,
    8, 9, 128, 10, 11, 12, 13, 14
  }, {
    0, 1, 2, 3, 4, 5, 6, 7,
    8, 9, 10, 128, 11, 12, 13, 14
  }, {
    0, 1, 2, 3, 4, 5, 6, 7,
    8, 9, 10, 11, 128, 12, 13, 14
  }, {
    0, 1, 2, 3, 4, 5, 6, 7,
    8, 9, 10, 11, 12, 128, 13, 14
  }, {
    0, 1, 2, 3, 4, 5, 6, 7,
    8, 9, 10, 11, 12, 13, 128, 14
  }, {
    0, 1, 2, 3, 4, 5, 6, 7,
    8, 9, 10, 11, 12, 13, 14, 128
  }
};

c_pp "static inline __m256i insert_line_feed32(__m256i, int) __attribute__((target(\"avx2\")));"
c_fn static inline __m256i insert_line_feed32(__m256i input, int K) {
  __m256i line_feed_vector = _mm256_set1_epi8('\x0a');
  __m128i identity = _mm_setr_epi8(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
  if (K >= 16) {
    __m128i maskhi = _mm_loadu_si128((__m128i *)shuffle_masks[K - 16]);
    __m256i mask = _mm256_set_m128i(maskhi, identity);
    __m256i lf_pos = _mm256_cmpeq_epi8(mask, _mm256_set1_epi8((char)128));
    __m256i shuffled = _mm256_shuffle_epi8(input, mask);
    __m256i result = _mm256_blendv_epi8(shuffled, line_feed_vector, lf_pos);
    return result;
  }
  __m256i shift = ((__m256i)__builtin_ia32_palignr256((__v32qi)(__m256i)(input), (__v32qi)(__m256i)(((__m256i)__builtin_ia32_permti256((__m256i)(input), (__m256i)(input), (int)(33)))), (15)));
  input = ((__m256i)__builtin_ia32_pblendd256((__v8si)(__m256i)(input), (__v8si)(__m256i)(shift), (int)(240)));
  __m128i masklo = _mm_loadu_si128((__m128i *)shuffle_masks[K]);
  __m256i mask = _mm256_set_m128i(identity, masklo);
  __m256i lf_pos = _mm256_cmpeq_epi8(mask, _mm256_set1_epi8((char)128));
  __m256i shuffled = _mm256_shuffle_epi8(input, mask);
  __m256i result = _mm256_blendv_epi8(shuffled, line_feed_vector, lf_pos);
  return result;
}

c_pp "static inline size_t ins_nl_gt32(__m256i, uint8_t *, int, int *) __attribute__((target(\"avx2\")));"
c_fn static inline size_t ins_nl_gt32(__m256i v, uint8_t * out, int stride, int * wrap_cnt) {
  const int until_nl = stride - *wrap_cnt;
  if (until_nl > 32) {
    _mm256_storeu_si256((__m256i *)out, v);
    *wrap_cnt += 32;
    return 32;
  }
  if (until_nl == 32) {
    _mm256_storeu_si256((__m256i *)out, v);
    out[32] = '\x0a';
    *wrap_cnt = 0;
    return 33;
  }
  const uint8_t last = (uint8_t)((int)(unsigned char)__builtin_ia32_vec_ext_v32qi((__v32qi)(__m256i)(v), (int)(31)));
  const __m256i with_lf = insert_line_feed32(v, until_nl);
  _mm256_storeu_si256((__m256i *)out, with_lf);
  out[32] = last;
  *wrap_cnt = 32 - until_nl;
  return 33;
}

c_pp "static inline size_t insert_nl_gt16(const __m256i, uint8_t *, int, int *) __attribute__((target(\"avx2\")));"
c_fn static inline size_t insert_nl_gt16(const __m256i v0, uint8_t * output, int wrap_max, int * wrap_cnt) {
  uint8_t * out = output;
  int wrap_rem = wrap_max - *wrap_cnt;
  _mm256_storeu_si256((__m256i *)(output), v0);
  if (wrap_rem > 32) {
    *wrap_cnt += 32;
    return 32;
  }
  __m256i all_ff_mask = _mm256_set1_epi8((char)255);
  __m256i mask_second_lane = _mm256_setr_epi8(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (char)255, (char)255, (char)255, (char)255, (char)255, (char)255, (char)255, (char)255, (char)255, (char)255, (char)255, (char)255, (char)255, (char)255, (char)255, (char)255);
  __m256i blended_0L = v0;
  int surplus_0 = wrap_rem < 16 ? 1 : 0;
  if (surplus_0 == 1) {
    __m256i shifted_0_L = shift_left_zeros(shift_right_zeros(v0, wrap_rem), wrap_rem + surplus_0);
    __m256i mask_shifted_0_L = shift_left_zeros(all_ff_mask, wrap_rem + surplus_0);
    __m256i mask = _mm256_or_si256(mask_shifted_0_L, mask_second_lane);
    __m256i shifted_1_L = shift_left_zeros(v0, 1);
    __m256i shifted = _mm256_blendv_epi8(shifted_0_L, shifted_1_L, mask);
    blended_0L = _mm256_blendv_epi8(v0, shifted, mask);
    _mm256_storeu_si256((__m256i *)(output), blended_0L);
    wrap_rem += wrap_max;
  }
  int surplus_1 = (wrap_rem >= 16 && wrap_rem < 32) ? 1 : 0;
  int last_of_1L = ((int)(unsigned char)__builtin_ia32_vec_ext_v32qi((__v32qi)(__m256i)(v0), (int)(31)));
  if (surplus_1 == 1) {
    uint16_t sec_last_of_1L = ((int)(unsigned char)__builtin_ia32_vec_ext_v32qi((__v32qi)(__m256i)(v0), (int)(30)));
    int wrap_rem_1 = wrap_rem - 16;
    __m256i shifted_1_L = shift_left_zeros(shift_right_zeros(v0, wrap_rem_1), wrap_rem_1 + surplus_0 + surplus_1);
    __m256i mask_shifted_1_L = shift_left_zeros(all_ff_mask, wrap_rem_1 + surplus_0 + surplus_1);
    __m256i mask = _mm256_and_si256(mask_second_lane, mask_shifted_1_L);
    __m256i blended_1L = _mm256_blendv_epi8(blended_0L, shifted_1_L, mask);
    _mm256_storeu_si256((__m256i *)(output), blended_1L);
    output[wrap_rem + surplus_0] = '\x0a';
    output[31 + surplus_0] = (uint8_t)sec_last_of_1L;
    output[31 + surplus_0 + surplus_1] = last_of_1L;
  }
  if (surplus_0 == 1) {
    output[wrap_rem - wrap_max] = '\x0a';
    output[16] = ((int)(unsigned char)__builtin_ia32_vec_ext_v32qi((__v32qi)(__m256i)(v0), (int)(15)));
    output[31 + surplus_0 + surplus_1] = last_of_1L;
  }
  *wrap_cnt = wrap_rem > 32 ? 32 - (wrap_rem - wrap_max) : 32 - wrap_rem;
  int nl_at_end = 0;
  if (*wrap_cnt == wrap_max || *wrap_cnt == 0) {
    *wrap_cnt = 0;
    output[32 + surplus_0 + surplus_1] = '\x0a';
    nl_at_end = 1;
  }
  out += 32 + surplus_0 + surplus_1 + nl_at_end;
  size_t written = (size_t)(out - output);
  return written;
}

c_pp "static inline size_t insert_nl_2nd_vec_stride_12(const __m256i, uint8_t *, int, int *) __attribute__((target(\"avx2\")));"
c_fn static inline size_t insert_nl_2nd_vec_stride_12(const __m256i v0, uint8_t * output, int dummy_stride, int * wrap_cnt) {
  __m256i shuffling_mask = _mm256_setr_epi8(0, 1, 2, 3, (char)255, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, (char)255, (char)255, (char)255, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, (char)255, 12);
  __m256i shuffled = _mm256_shuffle_epi8(v0, shuffling_mask);
  _mm256_storeu_si256((__m256i *)(output + 0), shuffled);
  int16_t rem_1_L_ext = ((int)(unsigned short)__builtin_ia32_vec_ext_v16hi((__v16hi)(__m256i)(v0), (int)(7)));
  int8_t rem_2_L_ext_P1 = ((int)(unsigned char)__builtin_ia32_vec_ext_v32qi((__v32qi)(__m256i)(v0), (int)(29)));
  int16_t rem_2_L_ext_P2 = ((int)(unsigned short)__builtin_ia32_vec_ext_v16hi((__v16hi)(__m256i)(v0), (int)(15)));
  uint8_t * out = output;
  out[4] = '\x0a';
  memcpy(out + 15, &rem_1_L_ext, (sizeof((rem_1_L_ext))));
  out[16 + 1] = '\x0a';
  memcpy(out + 15 + 17, &rem_2_L_ext_P1, (sizeof((rem_2_L_ext_P1))));
  out[16 + 14] = '\x0a';
  memcpy(out + 15 + 17 + 1, &rem_2_L_ext_P2, (sizeof((rem_2_L_ext_P2))));
  out += 32 + 3;
  *wrap_cnt = 4;
  size_t written = (out - output);
  return written;
}

c_pp "static inline __m256i insert_newlines_by_mask(__m256i, __m256i) __attribute__((target(\"avx2\")));"
c_fn static inline __m256i insert_newlines_by_mask(__m256i data, __m256i mask) {
  __m256i newline = _mm256_set1_epi8('\x0a');
  return _mm256_or_si256(_mm256_and_si256(mask, newline), _mm256_andnot_si256(mask, data));
}

c_pp "static inline size_t insert_nl_str4(const __m256i, uint8_t *) __attribute__((target(\"avx2\")));"
c_fn static inline size_t insert_nl_str4(const __m256i v0, uint8_t * output) {
  __m256i shuffling_mask = _mm256_setr_epi8(0, 1, 2, 3, (char)255, 4, 5, 6, 7, (char)255, 8, 9, 10, 11, (char)255, 12, (char)255, (char)255, (char)255, (char)255, 0, 1, 2, 3, (char)255, 4, 5, 6, 7, (char)255, 8, 9);
  __m256i mask_5_bytes = _mm256_setr_epi8(0, 0, 0, 0, (char)255, 0, 0, 0, 0, (char)255, 0, 0, 0, 0, (char)255, 0, 0, 0, 0, (char)255, 0, 0, 0, 0, (char)255, 0, 0, 0, 0, (char)255, 0, 0);
  __m256i shuffled_4_bytes = _mm256_shuffle_epi8(v0, shuffling_mask);
  __m256i v0_w_nl = insert_newlines_by_mask(shuffled_4_bytes, mask_5_bytes);
  _mm256_storeu_si256((__m256i *)(output + 0), v0_w_nl);
  __m256i rem_1_L = ((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v0), (int)(16 - 3)));
  __m256i rem_2_L_P1 = ((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(((__m256i)__builtin_ia32_pslldqi256_byteshift((__v4di)(__m256i)(((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v0), (int)(16 - (3 + 4))))), (int)(16 - 3)))), (int)(16 - 2)));
  __m256i rem_2_L_P2 = ((__m256i)__builtin_ia32_pslldqi256_byteshift((__v4di)(__m256i)(((__m256i)__builtin_ia32_psrldqi256_byteshift((__m256i)(v0), (int)(16 - (3 + 4) + 3)))), (int)(3)));
  __m256i rem_2_L = _mm256_or_si256(rem_2_L_P1, rem_2_L_P2);
  int32_t rem_1_L_ext = ((int)__builtin_ia32_vec_ext_v8si((__v8si)(__m256i)(rem_1_L), (int)(0)));
  int64_t rem_2_L_ext = ((long long)__builtin_ia32_vec_ext_v4di((__v4di)(__m256i)(rem_2_L), (int)(2)));
  uint8_t * out = output + 16;
  memcpy(out, &rem_1_L_ext, (sizeof((rem_1_L_ext))));
  out += 3;
  *out++ = '\x0a';
  out = output + 32;
  memcpy(out, &rem_2_L_ext, (sizeof((rem_2_L_ext))));
  out += 2;
  *out++ = '\x0a';
  out += 4;
  *out++ = '\x0a';
  size_t written = (out - output);
  return written;
}

c_pp "static inline size_t insert_nl_str8(const __m256i, uint8_t *) __attribute__((target(\"avx2\")));"
c_fn static inline size_t insert_nl_str8(const __m256i v0, uint8_t * output) {
  __m256i shuffling_mask = _mm256_setr_epi8(0, 1, 2, 3, 4, 5, 6, 7, (char)255, 8, 9, 10, 11, 12, 13, 14, (char)255, (char)255, 0, 1, 2, 3, 4, 5, 6, 7, (char)255, 8, 9, 10, 11, 12);
  __m256i shuffled_4_bytes = _mm256_shuffle_epi8(v0, shuffling_mask);
  _mm256_storeu_si256((__m256i *)(output), shuffled_4_bytes);
  int8_t rem_1_L = ((int)(unsigned char)__builtin_ia32_vec_ext_v32qi((__v32qi)(__m256i)(v0), (int)(15)));
  int8_t rem_2_L_P1 = ((int)(unsigned char)__builtin_ia32_vec_ext_v32qi((__v32qi)(__m256i)(v0), (int)(29)));
  int16_t rem_2_L_P2 = ((int)(unsigned short)__builtin_ia32_vec_ext_v16hi((__v16hi)(__m256i)(v0), (int)(15)));
  uint8_t * out = output;
  memcpy(out + 16, &rem_1_L, (sizeof((rem_1_L))));
  memcpy(out + 32, &rem_2_L_P1, (sizeof((rem_2_L_P1))));
  memcpy(out + 32 + 1, &rem_2_L_P2, (sizeof((rem_2_L_P2))));
  output[8] = '\x0a';
  output[17] = '\x0a';
  output[26] = '\x0a';
  output[35] = '\x0a';
  out += 32 + 4;
  size_t written = (out - output);
  return written;
}

c_pp "size_t encode_base64_avx2(EVP_ENCODE_CTX *, unsigned char *, const unsigned char *, int, int, int *) __attribute__((target(\"avx2\")));"
c_fn size_t encode_base64_avx2(EVP_ENCODE_CTX * ctx, unsigned char * dst, const unsigned char * src, int srclen, int ctx_length, int * final_wrap_cnt) {
  const uint8_t * input = (const uint8_t *)src;
  uint8_t * out = (uint8_t *)dst;
  int i = 0;
  int stride = (ctx == ((void *)0)) ? 0 : ctx_length / 3 * 4;
  int wrap_cnt = 0;
  const int use_srp = (ctx != ((void *)0) && (ctx->flags & 2) != 0);
  const __m256i shuf = _mm256_set_epi8(10, 11, 9, 10, 7, 8, 6, 7, 4, 5, 3, 4, 1, 2, 0, 1, 10, 11, 9, 10, 7, 8, 6, 7, 4, 5, 3, 4, 1, 2, 0, 1);
  int base = 0;
  for (; i + 100 <= srclen; i += 96) {
    (__builtin_prefetch((const void *)((const char *)(input + i + 192)), ((3) >> 2) & 1, (3) & 3));
    const __m128i lo0 = _mm_loadu_si128((const __m128i *)(input + i + 4 * 3 * 0));
    const __m128i hi0 = _mm_loadu_si128((const __m128i *)(input + i + 4 * 3 * 1));
    __m256i in0 = _mm256_shuffle_epi8(_mm256_set_m128i(hi0, lo0), shuf);
    const __m256i t0_0 = _mm256_and_si256(in0, _mm256_set1_epi32(264305664));
    const __m256i t1_0 = _mm256_mulhi_epu16(t0_0, _mm256_set1_epi32(67108928));
    const __m256i t2_0 = _mm256_and_si256(in0, _mm256_set1_epi32(4129776));
    const __m256i t3_0 = _mm256_mullo_epi16(t2_0, _mm256_set1_epi32(16777232));
    const __m256i input0 = _mm256_or_si256(t1_0, t3_0);
    const __m128i lo1 = _mm_loadu_si128((const __m128i *)(input + i + 4 * 3 * 2));
    const __m128i hi1 = _mm_loadu_si128((const __m128i *)(input + i + 4 * 3 * 3));
    __m256i in1 = _mm256_shuffle_epi8(_mm256_set_m128i(hi1, lo1), shuf);
    const __m256i t0_1 = _mm256_and_si256(in1, _mm256_set1_epi32(264305664));
    const __m256i t1_1 = _mm256_mulhi_epu16(t0_1, _mm256_set1_epi32(67108928));
    const __m256i t2_1 = _mm256_and_si256(in1, _mm256_set1_epi32(4129776));
    const __m256i t3_1 = _mm256_mullo_epi16(t2_1, _mm256_set1_epi32(16777232));
    const __m256i input1 = _mm256_or_si256(t1_1, t3_1);
    const __m128i lo2 = _mm_loadu_si128((const __m128i *)(input + i + 4 * 3 * 4));
    const __m128i hi2 = _mm_loadu_si128((const __m128i *)(input + i + 4 * 3 * 5));
    __m256i in2 = _mm256_shuffle_epi8(_mm256_set_m128i(hi2, lo2), shuf);
    const __m256i t0_2 = _mm256_and_si256(in2, _mm256_set1_epi32(264305664));
    const __m256i t1_2 = _mm256_mulhi_epu16(t0_2, _mm256_set1_epi32(67108928));
    const __m256i t2_2 = _mm256_and_si256(in2, _mm256_set1_epi32(4129776));
    const __m256i t3_2 = _mm256_mullo_epi16(t2_2, _mm256_set1_epi32(16777232));
    const __m256i input2 = _mm256_or_si256(t1_2, t3_2);
    const __m128i lo3 = _mm_loadu_si128((const __m128i *)(input + i + 4 * 3 * 6));
    const __m128i hi3 = _mm_loadu_si128((const __m128i *)(input + i + 4 * 3 * 7));
    __m256i in3 = _mm256_shuffle_epi8(_mm256_set_m128i(hi3, lo3), shuf);
    const __m256i t0_3 = _mm256_and_si256(in3, _mm256_set1_epi32(264305664));
    const __m256i t1_3 = _mm256_mulhi_epu16(t0_3, _mm256_set1_epi32(67108928));
    const __m256i t2_3 = _mm256_and_si256(in3, _mm256_set1_epi32(4129776));
    const __m256i t3_3 = _mm256_mullo_epi16(t2_3, _mm256_set1_epi32(16777232));
    const __m256i input3 = _mm256_or_si256(t1_3, t3_3);
    __m256i vec0;
    __m256i vec1;
    __m256i vec2;
    __m256i vec3;
    if (use_srp) {
      vec0 = lookup_pshufb_srp(input0);
      vec1 = lookup_pshufb_srp(input1);
      vec2 = lookup_pshufb_srp(input2);
      vec3 = lookup_pshufb_srp(input3);
    } else {
      vec0 = lookup_pshufb_std(input0);
      vec1 = lookup_pshufb_std(input1);
      vec2 = lookup_pshufb_std(input2);
      vec3 = lookup_pshufb_std(input3);
    }
    if (stride == 0) {
      _mm256_storeu_si256((__m256i *)out, vec0);
      out += 32;
      _mm256_storeu_si256((__m256i *)out, vec1);
      out += 32;
      _mm256_storeu_si256((__m256i *)out, vec2);
      out += 32;
      _mm256_storeu_si256((__m256i *)out, vec3);
      out += 32;
    } else
      if (stride == 64) {
        _mm256_storeu_si256((__m256i *)out, vec0);
        out += 32;
        _mm256_storeu_si256((__m256i *)out, vec1);
        out += 32;
        *(out++) = '\x0a';
        _mm256_storeu_si256((__m256i *)out, vec2);
        out += 32;
        _mm256_storeu_si256((__m256i *)out, vec3);
        out += 32;
        *(out++) = '\x0a';
      } else
        if (stride == 4) {
          int out_idx = 0;
          out_idx += (int)insert_nl_str4(vec0, out + out_idx);
          out_idx += (int)insert_nl_str4(vec1, out + out_idx);
          out_idx += (int)insert_nl_str4(vec2, out + out_idx);
          out_idx += (int)insert_nl_str4(vec3, out + out_idx);
          out += out_idx;
        } else
          if (stride == 8) {
            out += insert_nl_str8(vec0, out);
            out += insert_nl_str8(vec1, out);
            out += insert_nl_str8(vec2, out);
            out += insert_nl_str8(vec3, out);
          } else
            if (stride == 12) {
              switch (base) {
              case 0:
                out += insert_nl_gt16(vec0, out, stride, &wrap_cnt);
              out += insert_nl_2nd_vec_stride_12(vec1, out, stride, &wrap_cnt);
              out += insert_nl_gt16(vec2, out, stride, &wrap_cnt);
              out += insert_nl_gt16(vec3, out, stride, &wrap_cnt);
              break;
              case 1:
                out += insert_nl_2nd_vec_stride_12(vec0, out, stride, &wrap_cnt);
              out += insert_nl_gt16(vec1, out, stride, &wrap_cnt);
              out += insert_nl_gt16(vec2, out, stride, &wrap_cnt);
              out += insert_nl_2nd_vec_stride_12(vec3, out, stride, &wrap_cnt);
              break;
              default:
                out += insert_nl_gt16(vec0, out, stride, &wrap_cnt);
              out += insert_nl_gt16(vec1, out, stride, &wrap_cnt);
              out += insert_nl_2nd_vec_stride_12(vec2, out, stride, &wrap_cnt);
              out += insert_nl_gt16(vec3, out, stride, &wrap_cnt);
              break;
              }
              if (++base == 3)
                base = 0;
            } else
              if (stride >= 32) {
                out += ins_nl_gt32(vec0, out, stride, &wrap_cnt);
                out += ins_nl_gt32(vec1, out, stride, &wrap_cnt);
                out += ins_nl_gt32(vec2, out, stride, &wrap_cnt);
                out += ins_nl_gt32(vec3, out, stride, &wrap_cnt);
              } else
                if (stride >= 16) {
                  out += insert_nl_gt16(vec0, out, stride, &wrap_cnt);
                  out += insert_nl_gt16(vec1, out, stride, &wrap_cnt);
                  out += insert_nl_gt16(vec2, out, stride, &wrap_cnt);
                  out += insert_nl_gt16(vec3, out, stride, &wrap_cnt);
                }
  }
  if (stride == 0) {
    for (; i + 28 <= srclen; i += 24) {
      const __m128i lo = _mm_loadu_si128((const __m128i *)(input + i));
      const __m128i hi = _mm_loadu_si128((const __m128i *)(input + i + 4 * 3));
      __m256i in = _mm256_shuffle_epi8(_mm256_set_m128i(hi, lo), shuf);
      const __m256i t0 = _mm256_and_si256(in, _mm256_set1_epi32(264305664));
      const __m256i t1 = _mm256_mulhi_epu16(t0, _mm256_set1_epi32(67108928));
      const __m256i t2 = _mm256_and_si256(in, _mm256_set1_epi32(4129776));
      const __m256i t3 = _mm256_mullo_epi16(t2, _mm256_set1_epi32(16777232));
      const __m256i indices = _mm256_or_si256(t1, t3);
      _mm256_storeu_si256((__m256i *)out, (use_srp ? lookup_pshufb_srp : lookup_pshufb_std)(indices));
      out += 32;
    }
  }
  *final_wrap_cnt = wrap_cnt;
  if (stride >= 32 && wrap_cnt == stride) {
    wrap_cnt = 0;
    *out++ = '\x0a';
  }
  return (size_t)(out - (uint8_t *)dst) + evp_encodeblock_int(ctx, out, src + i, srclen - i, final_wrap_cnt);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.EncB64Avx2
