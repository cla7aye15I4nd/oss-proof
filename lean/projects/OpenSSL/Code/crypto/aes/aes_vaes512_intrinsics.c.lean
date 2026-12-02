import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAes.AesVaes512Intrinsics

open C99

c_tu_begin sourceTU "crypto/aes/aes_vaes512_intrinsics.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_global extern unsigned int OPENSSL_ia32cap_P[];

c_struct aes_key_st {
  unsigned int rd_key[60];
  int rounds;
};

c_typedef struct aes_key_st AES_KEY;

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_proto void CRYPTO_ctr128_encrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, unsigned char * ecount_buf, unsigned int * num, block128_f block);

c_proto void aesni_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto void aesni_cbc_encrypt(const unsigned char * in, unsigned char * out, size_t length, const AES_KEY * key, unsigned char * ivec, int enc);

c_typedef __c_aligned(16) __c_vector(16) long long __m128i;

c_typedef __c_vector(16) long long __v2di;

c_typedef __c_vector(16) int __v4si;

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

c_pp "static inline __m128i _mm_setzero_si128(void) __attribute__((always_inline, target(\"sse2\")));"
c_fn static inline __m128i _mm_setzero_si128(void) {
  return (__m128i)(__v2di){ 0LL, 0LL };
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

c_typedef __c_vector(64) char __v64qi;

c_typedef __c_vector(64) long long __v8di;

c_typedef __c_vector(64) int __v16si;

c_typedef __c_vector(64) unsigned long long __v8du;

c_typedef __c_aligned(64) __c_vector(64) long long __m512i;

c_typedef __c_aligned(1) __c_vector(64) long long __m512i_u;

c_typedef unsigned char __mmask8;

c_pp "static inline __m512i _mm512_setzero_si512(void) __attribute__((always_inline, target(\"avx512f,evex512\")));"
c_fn static inline __m512i _mm512_setzero_si512(void) {
  return (__m512i)(__v8di){ 0, 0, 0, 0, 0, 0, 0, 0 };
}

c_pp "static inline __m512i _mm512_xor_si512(__m512i, __m512i) __attribute__((always_inline, target(\"avx512f,evex512\")));"
c_fn static inline __m512i _mm512_xor_si512(__m512i __a, __m512i __b) {
  return (__m512i)((__v8du)__a ^ (__v8du)__b);
}

c_pp "static inline __m512i _mm512_add_epi64(__m512i, __m512i) __attribute__((always_inline, target(\"avx512f,evex512\")));"
c_fn static inline __m512i _mm512_add_epi64(__m512i __A, __m512i __B) {
  return (__m512i)((__v8du)__A + (__v8du)__B);
}

c_pp "static inline __m512i _mm512_mask_blend_epi64(__mmask8, __m512i, __m512i) __attribute__((always_inline, target(\"avx512f,evex512\")));"
c_fn static inline __m512i _mm512_mask_blend_epi64(__mmask8 __U, __m512i __A, __m512i __W) {
  return (__m512i)__builtin_ia32_selectq_512((__mmask8)__U, (__v8di)__W, (__v8di)__A);
}

c_fwd struct __loadu_si512;

c_pp "struct __attribute__((may_alias)) __loadu_si512;"
c_struct __loadu_si512 {
  __m512i_u __v;
} c_packed;

c_pp "static inline __m512i _mm512_loadu_si512(const void *) __attribute__((always_inline, target(\"avx512f,evex512\")));"
c_fn static inline __m512i _mm512_loadu_si512(const void * __P) {
  return ((const struct __loadu_si512 *)__P)->__v;
}

c_pp "static inline __m512i _mm512_maskz_loadu_epi64(__mmask8, const void *) __attribute__((always_inline, target(\"avx512f,evex512\")));"
c_fn static inline __m512i _mm512_maskz_loadu_epi64(__mmask8 __U, const void * __P) {
  return (__m512i)__builtin_ia32_loaddqudi512_mask((const long long *)__P, (__v8di)_mm512_setzero_si512(), (__mmask8)__U);
}

c_pp "static inline void _mm512_mask_storeu_epi64(void *, __mmask8, __m512i) __attribute__((always_inline, target(\"avx512f,evex512\")));"
c_fn static inline void _mm512_mask_storeu_epi64(void * __P, __mmask8 __U, __m512i __A) {
  __builtin_ia32_storedqudi512_mask((long long *)__P, (__v8di)__A, (__mmask8)__U);
}

c_fwd struct __storeu_si512;

c_pp "struct __attribute__((may_alias)) __storeu_si512;"
c_struct __storeu_si512 {
  __m512i_u __v;
} c_packed;

c_pp "static inline void _mm512_storeu_si512(void *, __m512i) __attribute__((always_inline, target(\"avx512f,evex512\")));"
c_fn static inline void _mm512_storeu_si512(void * __P, __m512i __A) {
  ((struct __storeu_si512 *)__P)->__v = __A;
}

c_pp "static inline __m512i _mm512_broadcast_i32x4(__m128i) __attribute__((always_inline, target(\"avx512f,evex512\")));"
c_fn static inline __m512i _mm512_broadcast_i32x4(__m128i __A) {
  return (__m512i)__builtin_shufflevector((__v4si)__A, (__v4si)__A, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3);
}

c_pp "static inline __m512i _mm512_permutexvar_epi64(__m512i, __m512i) __attribute__((always_inline, target(\"avx512f,evex512\")));"
c_fn static inline __m512i _mm512_permutexvar_epi64(__m512i __X, __m512i __Y) {
  return (__m512i)__builtin_ia32_permvardi512((__v8di)__Y, (__v8di)__X);
}

c_pp "static inline __m512i _mm512_set_epi32(int, int, int, int, int, int, int, int, int, int, int, int, int, int, int, int) __attribute__((always_inline, target(\"avx512f,evex512\")));"
c_fn static inline __m512i _mm512_set_epi32(int __A, int __B, int __C, int __D, int __E, int __F, int __G, int __H, int __I, int __J, int __K, int __L, int __M, int __N, int __O, int __P) {
  return (__m512i)(__v16si){
  __P, __O, __N, __M, __L, __K, __J, __I,
  __H, __G, __F, __E, __D, __C, __B, __A
};
}

c_pp "static inline __m512i _mm512_set_epi64(long long, long long, long long, long long, long long, long long, long long, long long) __attribute__((always_inline, target(\"avx512f,evex512\")));"
c_fn static inline __m512i _mm512_set_epi64(long long __A, long long __B, long long __C, long long __D, long long __E, long long __F, long long __G, long long __H) {
  return (__m512i)(__v8di){ __H, __G, __F, __E, __D, __C, __B, __A };
}

c_typedef unsigned long long __mmask64;

c_pp "static inline __m512i _mm512_shuffle_epi8(__m512i, __m512i) __attribute__((always_inline, target(\"avx512bw,evex512\")));"
c_fn static inline __m512i _mm512_shuffle_epi8(__m512i __A, __m512i __B) {
  return (__m512i)__builtin_ia32_pshufb512((__v64qi)__A, (__v64qi)__B);
}

c_pp "static inline __m512i _mm512_maskz_loadu_epi8(__mmask64, const void *) __attribute__((always_inline, target(\"avx512bw,evex512\")));"
c_fn static inline __m512i _mm512_maskz_loadu_epi8(__mmask64 __U, const void * __P) {
  return (__m512i)__builtin_ia32_loaddquqi512_mask((const __v64qi *)__P, (__v64qi)_mm512_setzero_si512(), (__mmask64)__U);
}

c_pp "static inline void _mm512_mask_storeu_epi8(void *, __mmask64, __m512i) __attribute__((always_inline, target(\"avx512bw,evex512\")));"
c_fn static inline void _mm512_mask_storeu_epi8(void * __P, __mmask64 __U, __m512i __A) {
  __builtin_ia32_storedquqi512_mask((__v64qi *)__P, (__v64qi)__A, (__mmask64)__U);
}

c_pp "static inline __m512i _mm512_broadcast_i64x2(__m128i) __attribute__((always_inline, target(\"avx512dq,evex512\")));"
c_fn static inline __m512i _mm512_broadcast_i64x2(__m128i __A) {
  return (__m512i)__builtin_shufflevector((__v2di)__A, (__v2di)__A, 0, 1, 0, 1, 0, 1, 0, 1);
}

c_pp "static inline __m512i _mm512_aesenc_epi128(__m512i, __m512i) __attribute__((always_inline, target(\"avx512f,evex512,vaes\")));"
c_fn static inline __m512i _mm512_aesenc_epi128(__m512i __A, __m512i __B) {
  return (__m512i)__builtin_ia32_aesenc512((__v8di)__A, (__v8di)__B);
}

c_pp "static inline __m512i _mm512_aesdec_epi128(__m512i, __m512i) __attribute__((always_inline, target(\"avx512f,evex512,vaes\")));"
c_fn static inline __m512i _mm512_aesdec_epi128(__m512i __A, __m512i __B) {
  return (__m512i)__builtin_ia32_aesdec512((__v8di)__A, (__v8di)__B);
}

c_pp "static inline __m512i _mm512_aesenclast_epi128(__m512i, __m512i) __attribute__((always_inline, target(\"avx512f,evex512,vaes\")));"
c_fn static inline __m512i _mm512_aesenclast_epi128(__m512i __A, __m512i __B) {
  return (__m512i)__builtin_ia32_aesenclast512((__v8di)__A, (__v8di)__B);
}

c_pp "static inline __m512i _mm512_aesdeclast_epi128(__m512i, __m512i) __attribute__((always_inline, target(\"avx512f,evex512,vaes\")));"
c_fn static inline __m512i _mm512_aesdeclast_epi128(__m512i __A, __m512i __B) {
  return (__m512i)__builtin_ia32_aesdeclast512((__v8di)__A, (__v8di)__B);
}

c_proto void ossl_aes_ctr_vaes(const unsigned char * in, unsigned char * out, size_t length, const AES_KEY * key, unsigned char * counter, unsigned char * ecount_buf, unsigned int * num);

c_proto int ossl_aes_ctr_vaes_eligible(void);

c_proto void ossl_aes_cbc_vaes_decrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, int enc);

c_proto int ossl_aes_cbc_vaes_eligible(void);

c_proto void aesni_decrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto void ossl_aes_vaes_cleanup(void * key_schedule, size_t num_keys);

c_proto int ossl_aes_vaes_cleanup_eligible(void);

c_fn static inline int ossl_vaes512_cpu_capable(void) {
  return (OPENSSL_ia32cap_P[2] & (1 << 16)) && (OPENSSL_ia32cap_P[2] & (1 << 17)) && (OPENSSL_ia32cap_P[2] & (1 << 30)) && (OPENSSL_ia32cap_P[3] & (1 << 9));
}

c_pp "static inline void AesEnc_4x512_10(__m512i *, __m512i *, __m512i *, __m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesEnc_4x512_10(__m512i * b1, __m512i * b2, __m512i * b3, __m512i * b4, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  *b2 = _mm512_xor_si512(*b2, rk[0]);
  *b3 = _mm512_xor_si512(*b3, rk[0]);
  *b4 = _mm512_xor_si512(*b4, rk[0]);
  {
    int i = 1;
    for (; i < 10; i++) {
      *b1 = _mm512_aesenc_epi128(*b1, rk[i]);
      *b2 = _mm512_aesenc_epi128(*b2, rk[i]);
      *b3 = _mm512_aesenc_epi128(*b3, rk[i]);
      *b4 = _mm512_aesenc_epi128(*b4, rk[i]);
    }
  }
  *b1 = _mm512_aesenclast_epi128(*b1, rk[10]);
  *b2 = _mm512_aesenclast_epi128(*b2, rk[10]);
  *b3 = _mm512_aesenclast_epi128(*b3, rk[10]);
  *b4 = _mm512_aesenclast_epi128(*b4, rk[10]);
}

c_pp "static inline void AesEnc_2x512_10(__m512i *, __m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesEnc_2x512_10(__m512i * b1, __m512i * b2, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  *b2 = _mm512_xor_si512(*b2, rk[0]);
  {
    int i = 1;
    for (; i < 10; i++) {
      *b1 = _mm512_aesenc_epi128(*b1, rk[i]);
      *b2 = _mm512_aesenc_epi128(*b2, rk[i]);
    }
  }
  *b1 = _mm512_aesenclast_epi128(*b1, rk[10]);
  *b2 = _mm512_aesenclast_epi128(*b2, rk[10]);
}

c_pp "static inline void AesEnc_1x512_10(__m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesEnc_1x512_10(__m512i * b1, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  {
    int i = 1;
    for (; i < 10; i++)
      *b1 = _mm512_aesenc_epi128(*b1, rk[i]);
  }
  *b1 = _mm512_aesenclast_epi128(*b1, rk[10]);
}

c_pp "static inline void AesEnc_4x512_12(__m512i *, __m512i *, __m512i *, __m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesEnc_4x512_12(__m512i * b1, __m512i * b2, __m512i * b3, __m512i * b4, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  *b2 = _mm512_xor_si512(*b2, rk[0]);
  *b3 = _mm512_xor_si512(*b3, rk[0]);
  *b4 = _mm512_xor_si512(*b4, rk[0]);
  {
    int i = 1;
    for (; i < 12; i++) {
      *b1 = _mm512_aesenc_epi128(*b1, rk[i]);
      *b2 = _mm512_aesenc_epi128(*b2, rk[i]);
      *b3 = _mm512_aesenc_epi128(*b3, rk[i]);
      *b4 = _mm512_aesenc_epi128(*b4, rk[i]);
    }
  }
  *b1 = _mm512_aesenclast_epi128(*b1, rk[12]);
  *b2 = _mm512_aesenclast_epi128(*b2, rk[12]);
  *b3 = _mm512_aesenclast_epi128(*b3, rk[12]);
  *b4 = _mm512_aesenclast_epi128(*b4, rk[12]);
}

c_pp "static inline void AesEnc_2x512_12(__m512i *, __m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesEnc_2x512_12(__m512i * b1, __m512i * b2, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  *b2 = _mm512_xor_si512(*b2, rk[0]);
  {
    int i = 1;
    for (; i < 12; i++) {
      *b1 = _mm512_aesenc_epi128(*b1, rk[i]);
      *b2 = _mm512_aesenc_epi128(*b2, rk[i]);
    }
  }
  *b1 = _mm512_aesenclast_epi128(*b1, rk[12]);
  *b2 = _mm512_aesenclast_epi128(*b2, rk[12]);
}

c_pp "static inline void AesEnc_1x512_12(__m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesEnc_1x512_12(__m512i * b1, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  {
    int i = 1;
    for (; i < 12; i++)
      *b1 = _mm512_aesenc_epi128(*b1, rk[i]);
  }
  *b1 = _mm512_aesenclast_epi128(*b1, rk[12]);
}

c_pp "static inline void AesEnc_4x512_14(__m512i *, __m512i *, __m512i *, __m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesEnc_4x512_14(__m512i * b1, __m512i * b2, __m512i * b3, __m512i * b4, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  *b2 = _mm512_xor_si512(*b2, rk[0]);
  *b3 = _mm512_xor_si512(*b3, rk[0]);
  *b4 = _mm512_xor_si512(*b4, rk[0]);
  {
    int i = 1;
    for (; i < 14; i++) {
      *b1 = _mm512_aesenc_epi128(*b1, rk[i]);
      *b2 = _mm512_aesenc_epi128(*b2, rk[i]);
      *b3 = _mm512_aesenc_epi128(*b3, rk[i]);
      *b4 = _mm512_aesenc_epi128(*b4, rk[i]);
    }
  }
  *b1 = _mm512_aesenclast_epi128(*b1, rk[14]);
  *b2 = _mm512_aesenclast_epi128(*b2, rk[14]);
  *b3 = _mm512_aesenclast_epi128(*b3, rk[14]);
  *b4 = _mm512_aesenclast_epi128(*b4, rk[14]);
}

c_pp "static inline void AesEnc_2x512_14(__m512i *, __m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesEnc_2x512_14(__m512i * b1, __m512i * b2, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  *b2 = _mm512_xor_si512(*b2, rk[0]);
  {
    int i = 1;
    for (; i < 14; i++) {
      *b1 = _mm512_aesenc_epi128(*b1, rk[i]);
      *b2 = _mm512_aesenc_epi128(*b2, rk[i]);
    }
  }
  *b1 = _mm512_aesenclast_epi128(*b1, rk[14]);
  *b2 = _mm512_aesenclast_epi128(*b2, rk[14]);
}

c_pp "static inline void AesEnc_1x512_14(__m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesEnc_1x512_14(__m512i * b1, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  {
    int i = 1;
    for (; i < 14; i++)
      *b1 = _mm512_aesenc_epi128(*b1, rk[i]);
  }
  *b1 = _mm512_aesenclast_epi128(*b1, rk[14]);
}

c_pp "static inline __m512i ctr_swap_mask(void) __attribute__((target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline __m512i ctr_swap_mask(void) {
  return _mm512_set_epi32(66051, 67438087, 134810123, 202182159, 66051, 67438087, 134810123, 202182159, 66051, 67438087, 134810123, 202182159, 66051, 67438087, 134810123, 202182159);
}

c_pp "static inline __m512i ctr_init4(const unsigned char *, __m512i) __attribute__((target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline __m512i ctr_init4(const unsigned char * iv, __m512i swap) {
  __m128i iv128 = _mm_loadu_si128((const __m128i *)iv);
  __m512i c = _mm512_broadcast_i64x2(iv128);
  c = _mm512_shuffle_epi8(c, swap);
  c = _mm512_add_epi64(c, _mm512_set_epi64(0, 3, 0, 2, 0, 1, 0, 0));
  return c;
}

c_pp "static void ctr_process_10(const unsigned char *, unsigned char *, size_t, const AES_KEY *, unsigned char *) __attribute__((noinline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static void ctr_process_10(const unsigned char * in, unsigned char * out, size_t len, const AES_KEY * key, unsigned char * iv) {
  __m512i rk[11];
  do {
    const unsigned char * rk_bytes_ = (const unsigned char *)(key)->rd_key;
    {
      int i_ = 0;
      for (; i_ <= (10); i_++) {
        __m128i t_ = _mm_loadu_si128((const __m128i *)(rk_bytes_ + i_ * 16));
        (rk)[i_] = _mm512_broadcast_i32x4(t_);
      }
    }
  } while (0);
  const __m512i * p_in = (const __m512i *)in;
  __m512i * p_out = (__m512i *)out;
  __m512i swap = ctr_swap_mask();
  __m512i c1 = ctr_init4(iv, swap);
  __m512i a1;
  __m512i a2;
  __m512i a3;
  __m512i a4;
  __m512i b1;
  __m512i b2;
  __m512i b3;
  __m512i b4;
  __m512i c2;
  __m512i c3;
  __m512i c4;
  size_t blocks = len / 16;
  size_t res = len % 16;
  const __m512i inc4 = _mm512_set_epi64(0, 4, 0, 4, 0, 4, 0, 4);
  const __m512i inc8 = _mm512_set_epi64(0, 8, 0, 8, 0, 8, 0, 8);
  const __m512i inc12 = _mm512_set_epi64(0, 12, 0, 12, 0, 12, 0, 12);
  const __m512i inc16 = _mm512_set_epi64(0, 16, 0, 16, 0, 16, 0, 16);
  while (blocks >= 16) {
    c2 = _mm512_add_epi64(c1, inc4);
    c3 = _mm512_add_epi64(c1, inc8);
    c4 = _mm512_add_epi64(c1, inc12);
    a1 = _mm512_loadu_si512(p_in);
    a2 = _mm512_loadu_si512(p_in + 1);
    a3 = _mm512_loadu_si512(p_in + 2);
    a4 = _mm512_loadu_si512(p_in + 3);
    b1 = _mm512_shuffle_epi8(c1, swap);
    b2 = _mm512_shuffle_epi8(c2, swap);
    b3 = _mm512_shuffle_epi8(c3, swap);
    b4 = _mm512_shuffle_epi8(c4, swap);
    AesEnc_4x512_10(&b1, &b2, &b3, &b4, rk);
    _mm512_storeu_si512(p_out, _mm512_xor_si512(b1, a1));
    _mm512_storeu_si512(p_out + 1, _mm512_xor_si512(b2, a2));
    _mm512_storeu_si512(p_out + 2, _mm512_xor_si512(b3, a3));
    _mm512_storeu_si512(p_out + 3, _mm512_xor_si512(b4, a4));
    c1 = _mm512_add_epi64(c1, inc16);
    p_in += 4;
    p_out += 4;
    blocks -= 16;
  }
  if (blocks >= 8) {
    c2 = _mm512_add_epi64(c1, inc4);
    a1 = _mm512_loadu_si512(p_in);
    a2 = _mm512_loadu_si512(p_in + 1);
    b1 = _mm512_shuffle_epi8(c1, swap);
    b2 = _mm512_shuffle_epi8(c2, swap);
    AesEnc_2x512_10(&b1, &b2, rk);
    _mm512_storeu_si512(p_out, _mm512_xor_si512(b1, a1));
    _mm512_storeu_si512(p_out + 1, _mm512_xor_si512(b2, a2));
    c1 = _mm512_add_epi64(c1, inc8);
    p_in += 2;
    p_out += 2;
    blocks -= 8;
  }
  if (blocks >= 4) {
    a1 = _mm512_loadu_si512(p_in);
    b1 = _mm512_shuffle_epi8(c1, swap);
    AesEnc_1x512_10(&b1, rk);
    _mm512_storeu_si512(p_out, _mm512_xor_si512(b1, a1));
    c1 = _mm512_add_epi64(c1, inc4);
    p_in += 1;
    p_out += 1;
    blocks -= 4;
  }
  {
    size_t tail_bytes = (blocks * 16) + res;
    if (tail_bytes > 0) {
      __mmask64 mask = (__mmask64)((1ULL << tail_bytes) - 1ULL);
      a1 = _mm512_maskz_loadu_epi8(mask, p_in);
      b1 = _mm512_shuffle_epi8(c1, swap);
      AesEnc_1x512_10(&b1, rk);
      _mm512_mask_storeu_epi8(p_out, mask, _mm512_xor_si512(b1, a1));
      size_t adv = blocks + (res > 0 ? 1 : 0);
      __m512i one_lo = _mm512_set_epi64(0, 0, 0, 0, 0, 0, 0, 1);
      {
        size_t i = 0;
        for (; i < adv; i++)
          c1 = _mm512_add_epi64(c1, one_lo);
      }
    }
  }
  {
    __m512i c_be = _mm512_shuffle_epi8(c1, swap);
    _mm512_mask_storeu_epi64((__m128i *)iv, 3, c_be);
  }
  ossl_aes_vaes_cleanup(rk, 10 + 1);
}

c_pp "static void ctr_process_12(const unsigned char *, unsigned char *, size_t, const AES_KEY *, unsigned char *) __attribute__((noinline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static void ctr_process_12(const unsigned char * in, unsigned char * out, size_t len, const AES_KEY * key, unsigned char * iv) {
  __m512i rk[13];
  do {
    const unsigned char * rk_bytes_ = (const unsigned char *)(key)->rd_key;
    {
      int i_ = 0;
      for (; i_ <= (12); i_++) {
        __m128i t_ = _mm_loadu_si128((const __m128i *)(rk_bytes_ + i_ * 16));
        (rk)[i_] = _mm512_broadcast_i32x4(t_);
      }
    }
  } while (0);
  const __m512i * p_in = (const __m512i *)in;
  __m512i * p_out = (__m512i *)out;
  __m512i swap = ctr_swap_mask();
  __m512i c1 = ctr_init4(iv, swap);
  __m512i a1;
  __m512i a2;
  __m512i a3;
  __m512i a4;
  __m512i b1;
  __m512i b2;
  __m512i b3;
  __m512i b4;
  __m512i c2;
  __m512i c3;
  __m512i c4;
  size_t blocks = len / 16;
  size_t res = len % 16;
  const __m512i inc4 = _mm512_set_epi64(0, 4, 0, 4, 0, 4, 0, 4);
  const __m512i inc8 = _mm512_set_epi64(0, 8, 0, 8, 0, 8, 0, 8);
  const __m512i inc12 = _mm512_set_epi64(0, 12, 0, 12, 0, 12, 0, 12);
  const __m512i inc16 = _mm512_set_epi64(0, 16, 0, 16, 0, 16, 0, 16);
  while (blocks >= 16) {
    c2 = _mm512_add_epi64(c1, inc4);
    c3 = _mm512_add_epi64(c1, inc8);
    c4 = _mm512_add_epi64(c1, inc12);
    a1 = _mm512_loadu_si512(p_in);
    a2 = _mm512_loadu_si512(p_in + 1);
    a3 = _mm512_loadu_si512(p_in + 2);
    a4 = _mm512_loadu_si512(p_in + 3);
    b1 = _mm512_shuffle_epi8(c1, swap);
    b2 = _mm512_shuffle_epi8(c2, swap);
    b3 = _mm512_shuffle_epi8(c3, swap);
    b4 = _mm512_shuffle_epi8(c4, swap);
    AesEnc_4x512_12(&b1, &b2, &b3, &b4, rk);
    _mm512_storeu_si512(p_out, _mm512_xor_si512(b1, a1));
    _mm512_storeu_si512(p_out + 1, _mm512_xor_si512(b2, a2));
    _mm512_storeu_si512(p_out + 2, _mm512_xor_si512(b3, a3));
    _mm512_storeu_si512(p_out + 3, _mm512_xor_si512(b4, a4));
    c1 = _mm512_add_epi64(c1, inc16);
    p_in += 4;
    p_out += 4;
    blocks -= 16;
  }
  if (blocks >= 8) {
    c2 = _mm512_add_epi64(c1, inc4);
    a1 = _mm512_loadu_si512(p_in);
    a2 = _mm512_loadu_si512(p_in + 1);
    b1 = _mm512_shuffle_epi8(c1, swap);
    b2 = _mm512_shuffle_epi8(c2, swap);
    AesEnc_2x512_12(&b1, &b2, rk);
    _mm512_storeu_si512(p_out, _mm512_xor_si512(b1, a1));
    _mm512_storeu_si512(p_out + 1, _mm512_xor_si512(b2, a2));
    c1 = _mm512_add_epi64(c1, inc8);
    p_in += 2;
    p_out += 2;
    blocks -= 8;
  }
  if (blocks >= 4) {
    a1 = _mm512_loadu_si512(p_in);
    b1 = _mm512_shuffle_epi8(c1, swap);
    AesEnc_1x512_12(&b1, rk);
    _mm512_storeu_si512(p_out, _mm512_xor_si512(b1, a1));
    c1 = _mm512_add_epi64(c1, inc4);
    p_in += 1;
    p_out += 1;
    blocks -= 4;
  }
  {
    size_t tail_bytes = (blocks * 16) + res;
    if (tail_bytes > 0) {
      __mmask64 mask = (__mmask64)((1ULL << tail_bytes) - 1ULL);
      a1 = _mm512_maskz_loadu_epi8(mask, p_in);
      b1 = _mm512_shuffle_epi8(c1, swap);
      AesEnc_1x512_12(&b1, rk);
      _mm512_mask_storeu_epi8(p_out, mask, _mm512_xor_si512(b1, a1));
      size_t adv = blocks + (res > 0 ? 1 : 0);
      __m512i one_lo = _mm512_set_epi64(0, 0, 0, 0, 0, 0, 0, 1);
      {
        size_t i = 0;
        for (; i < adv; i++)
          c1 = _mm512_add_epi64(c1, one_lo);
      }
    }
  }
  {
    __m512i c_be = _mm512_shuffle_epi8(c1, swap);
    _mm512_mask_storeu_epi64((__m128i *)iv, 3, c_be);
  }
  ossl_aes_vaes_cleanup(rk, 12 + 1);
}

c_pp "static void ctr_process_14(const unsigned char *, unsigned char *, size_t, const AES_KEY *, unsigned char *) __attribute__((noinline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static void ctr_process_14(const unsigned char * in, unsigned char * out, size_t len, const AES_KEY * key, unsigned char * iv) {
  __m512i rk[15];
  do {
    const unsigned char * rk_bytes_ = (const unsigned char *)(key)->rd_key;
    {
      int i_ = 0;
      for (; i_ <= (14); i_++) {
        __m128i t_ = _mm_loadu_si128((const __m128i *)(rk_bytes_ + i_ * 16));
        (rk)[i_] = _mm512_broadcast_i32x4(t_);
      }
    }
  } while (0);
  const __m512i * p_in = (const __m512i *)in;
  __m512i * p_out = (__m512i *)out;
  __m512i swap = ctr_swap_mask();
  __m512i c1 = ctr_init4(iv, swap);
  __m512i a1;
  __m512i a2;
  __m512i a3;
  __m512i a4;
  __m512i b1;
  __m512i b2;
  __m512i b3;
  __m512i b4;
  __m512i c2;
  __m512i c3;
  __m512i c4;
  size_t blocks = len / 16;
  size_t res = len % 16;
  const __m512i inc4 = _mm512_set_epi64(0, 4, 0, 4, 0, 4, 0, 4);
  const __m512i inc8 = _mm512_set_epi64(0, 8, 0, 8, 0, 8, 0, 8);
  const __m512i inc12 = _mm512_set_epi64(0, 12, 0, 12, 0, 12, 0, 12);
  const __m512i inc16 = _mm512_set_epi64(0, 16, 0, 16, 0, 16, 0, 16);
  while (blocks >= 16) {
    c2 = _mm512_add_epi64(c1, inc4);
    c3 = _mm512_add_epi64(c1, inc8);
    c4 = _mm512_add_epi64(c1, inc12);
    a1 = _mm512_loadu_si512(p_in);
    a2 = _mm512_loadu_si512(p_in + 1);
    a3 = _mm512_loadu_si512(p_in + 2);
    a4 = _mm512_loadu_si512(p_in + 3);
    b1 = _mm512_shuffle_epi8(c1, swap);
    b2 = _mm512_shuffle_epi8(c2, swap);
    b3 = _mm512_shuffle_epi8(c3, swap);
    b4 = _mm512_shuffle_epi8(c4, swap);
    AesEnc_4x512_14(&b1, &b2, &b3, &b4, rk);
    _mm512_storeu_si512(p_out, _mm512_xor_si512(b1, a1));
    _mm512_storeu_si512(p_out + 1, _mm512_xor_si512(b2, a2));
    _mm512_storeu_si512(p_out + 2, _mm512_xor_si512(b3, a3));
    _mm512_storeu_si512(p_out + 3, _mm512_xor_si512(b4, a4));
    c1 = _mm512_add_epi64(c1, inc16);
    p_in += 4;
    p_out += 4;
    blocks -= 16;
  }
  if (blocks >= 8) {
    c2 = _mm512_add_epi64(c1, inc4);
    a1 = _mm512_loadu_si512(p_in);
    a2 = _mm512_loadu_si512(p_in + 1);
    b1 = _mm512_shuffle_epi8(c1, swap);
    b2 = _mm512_shuffle_epi8(c2, swap);
    AesEnc_2x512_14(&b1, &b2, rk);
    _mm512_storeu_si512(p_out, _mm512_xor_si512(b1, a1));
    _mm512_storeu_si512(p_out + 1, _mm512_xor_si512(b2, a2));
    c1 = _mm512_add_epi64(c1, inc8);
    p_in += 2;
    p_out += 2;
    blocks -= 8;
  }
  if (blocks >= 4) {
    a1 = _mm512_loadu_si512(p_in);
    b1 = _mm512_shuffle_epi8(c1, swap);
    AesEnc_1x512_14(&b1, rk);
    _mm512_storeu_si512(p_out, _mm512_xor_si512(b1, a1));
    c1 = _mm512_add_epi64(c1, inc4);
    p_in += 1;
    p_out += 1;
    blocks -= 4;
  }
  {
    size_t tail_bytes = (blocks * 16) + res;
    if (tail_bytes > 0) {
      __mmask64 mask = (__mmask64)((1ULL << tail_bytes) - 1ULL);
      a1 = _mm512_maskz_loadu_epi8(mask, p_in);
      b1 = _mm512_shuffle_epi8(c1, swap);
      AesEnc_1x512_14(&b1, rk);
      _mm512_mask_storeu_epi8(p_out, mask, _mm512_xor_si512(b1, a1));
      size_t adv = blocks + (res > 0 ? 1 : 0);
      __m512i one_lo = _mm512_set_epi64(0, 0, 0, 0, 0, 0, 0, 1);
      {
        size_t i = 0;
        for (; i < adv; i++)
          c1 = _mm512_add_epi64(c1, one_lo);
      }
    }
  }
  {
    __m512i c_be = _mm512_shuffle_epi8(c1, swap);
    _mm512_mask_storeu_epi64((__m128i *)iv, 3, c_be);
  }
  ossl_aes_vaes_cleanup(rk, 14 + 1);
}

c_pp "void ossl_aes_ctr_vaes(const unsigned char *, unsigned char *, size_t, const AES_KEY *, unsigned char *, unsigned char *, unsigned int *) __attribute__((target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn void ossl_aes_ctr_vaes(const unsigned char * in, unsigned char * out, size_t length, const AES_KEY * key, unsigned char * counter, unsigned char * ecount_buf, unsigned int * num) {
  size_t n = *num;
  size_t l = length;
  int nr = key->rounds + 1;
  if (n != 0) {
    while (l > 0 && n < 16) {
      *(out++) = *(in++) ^ ecount_buf[n];
      ++n;
      l.-;
    }
    *num = n % 16;
    if (l == 0)
      return;
  }
  {
    size_t block_bytes = (l / 16) * 16;
    if (block_bytes > 0) {
      size_t total_blocks = block_bytes / 16;
      uint64_t ctr_lo = ((uint64_t)counter[8] << 56) | ((uint64_t)counter[9] << 48) | ((uint64_t)counter[10] << 40) | ((uint64_t)counter[11] << 32) | ((uint64_t)counter[12] << 24) | ((uint64_t)counter[13] << 16) | ((uint64_t)counter[14] << 8) | ((uint64_t)counter[15]);
      size_t safe_blocks = (ctr_lo <= (18446744073709551615UL) - total_blocks) ? total_blocks : (size_t)((18446744073709551615UL) - ctr_lo);
      size_t safe_bytes = safe_blocks * 16;
      if (safe_bytes > 0) {
        switch (nr) {
        case 10:
          ctr_process_10(in, out, safe_bytes, key, counter);
        break;
        case 12:
          ctr_process_12(in, out, safe_bytes, key, counter);
        break;
        case 14:
          ctr_process_14(in, out, safe_bytes, key, counter);
        break;
        default:
          CRYPTO_ctr128_encrypt(in, out, safe_bytes, key, counter, ecount_buf, num, (block128_f)aesni_encrypt);
        break;
        }
        in += safe_bytes;
        out += safe_bytes;
        l -= safe_bytes;
      }
      if (safe_blocks < total_blocks && l > 0) {
        CRYPTO_ctr128_encrypt(in, out, 16, key, counter, ecount_buf, num, (block128_f)aesni_encrypt);
        in += 16;
        out += 16;
        l -= 16;
        if (l >= 512) {
          size_t resume_bytes = (l / 16) * 16;
          switch (nr) {
          case 10:
            ctr_process_10(in, out, resume_bytes, key, counter);
          break;
          case 12:
            ctr_process_12(in, out, resume_bytes, key, counter);
          break;
          case 14:
            ctr_process_14(in, out, resume_bytes, key, counter);
          break;
          default:
            CRYPTO_ctr128_encrypt(in, out, resume_bytes, key, counter, ecount_buf, num, (block128_f)aesni_encrypt);
          break;
          }
          in += resume_bytes;
          out += resume_bytes;
          l -= resume_bytes;
        }
      }
    }
  }
  if (l > 0)
    CRYPTO_ctr128_encrypt(in, out, l, key, counter, ecount_buf, num, (block128_f)aesni_encrypt);
  else
    *num = 0;
}

c_pp "int ossl_aes_ctr_vaes_eligible(void) __attribute__((target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn int ossl_aes_ctr_vaes_eligible(void) {
  return ossl_aes_vaes_cleanup_eligible() && ossl_vaes512_cpu_capable();
}

c_pp "static inline void AesDec_4x512_10(__m512i *, __m512i *, __m512i *, __m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesDec_4x512_10(__m512i * b1, __m512i * b2, __m512i * b3, __m512i * b4, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  *b2 = _mm512_xor_si512(*b2, rk[0]);
  *b3 = _mm512_xor_si512(*b3, rk[0]);
  *b4 = _mm512_xor_si512(*b4, rk[0]);
  {
    int i = 1;
    for (; i < 10; i++) {
      *b1 = _mm512_aesdec_epi128(*b1, rk[i]);
      *b2 = _mm512_aesdec_epi128(*b2, rk[i]);
      *b3 = _mm512_aesdec_epi128(*b3, rk[i]);
      *b4 = _mm512_aesdec_epi128(*b4, rk[i]);
    }
  }
  *b1 = _mm512_aesdeclast_epi128(*b1, rk[10]);
  *b2 = _mm512_aesdeclast_epi128(*b2, rk[10]);
  *b3 = _mm512_aesdeclast_epi128(*b3, rk[10]);
  *b4 = _mm512_aesdeclast_epi128(*b4, rk[10]);
}

c_pp "static inline void AesDec_2x512_10(__m512i *, __m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesDec_2x512_10(__m512i * b1, __m512i * b2, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  *b2 = _mm512_xor_si512(*b2, rk[0]);
  {
    int i = 1;
    for (; i < 10; i++) {
      *b1 = _mm512_aesdec_epi128(*b1, rk[i]);
      *b2 = _mm512_aesdec_epi128(*b2, rk[i]);
    }
  }
  *b1 = _mm512_aesdeclast_epi128(*b1, rk[10]);
  *b2 = _mm512_aesdeclast_epi128(*b2, rk[10]);
}

c_pp "static inline void AesDec_1x512_10(__m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesDec_1x512_10(__m512i * b1, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  {
    int i = 1;
    for (; i < 10; i++)
      *b1 = _mm512_aesdec_epi128(*b1, rk[i]);
  }
  *b1 = _mm512_aesdeclast_epi128(*b1, rk[10]);
}

c_pp "static inline void AesDec_4x512_12(__m512i *, __m512i *, __m512i *, __m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesDec_4x512_12(__m512i * b1, __m512i * b2, __m512i * b3, __m512i * b4, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  *b2 = _mm512_xor_si512(*b2, rk[0]);
  *b3 = _mm512_xor_si512(*b3, rk[0]);
  *b4 = _mm512_xor_si512(*b4, rk[0]);
  {
    int i = 1;
    for (; i < 12; i++) {
      *b1 = _mm512_aesdec_epi128(*b1, rk[i]);
      *b2 = _mm512_aesdec_epi128(*b2, rk[i]);
      *b3 = _mm512_aesdec_epi128(*b3, rk[i]);
      *b4 = _mm512_aesdec_epi128(*b4, rk[i]);
    }
  }
  *b1 = _mm512_aesdeclast_epi128(*b1, rk[12]);
  *b2 = _mm512_aesdeclast_epi128(*b2, rk[12]);
  *b3 = _mm512_aesdeclast_epi128(*b3, rk[12]);
  *b4 = _mm512_aesdeclast_epi128(*b4, rk[12]);
}

c_pp "static inline void AesDec_2x512_12(__m512i *, __m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesDec_2x512_12(__m512i * b1, __m512i * b2, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  *b2 = _mm512_xor_si512(*b2, rk[0]);
  {
    int i = 1;
    for (; i < 12; i++) {
      *b1 = _mm512_aesdec_epi128(*b1, rk[i]);
      *b2 = _mm512_aesdec_epi128(*b2, rk[i]);
    }
  }
  *b1 = _mm512_aesdeclast_epi128(*b1, rk[12]);
  *b2 = _mm512_aesdeclast_epi128(*b2, rk[12]);
}

c_pp "static inline void AesDec_1x512_12(__m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesDec_1x512_12(__m512i * b1, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  {
    int i = 1;
    for (; i < 12; i++)
      *b1 = _mm512_aesdec_epi128(*b1, rk[i]);
  }
  *b1 = _mm512_aesdeclast_epi128(*b1, rk[12]);
}

c_pp "static inline void AesDec_4x512_14(__m512i *, __m512i *, __m512i *, __m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesDec_4x512_14(__m512i * b1, __m512i * b2, __m512i * b3, __m512i * b4, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  *b2 = _mm512_xor_si512(*b2, rk[0]);
  *b3 = _mm512_xor_si512(*b3, rk[0]);
  *b4 = _mm512_xor_si512(*b4, rk[0]);
  {
    int i = 1;
    for (; i < 14; i++) {
      *b1 = _mm512_aesdec_epi128(*b1, rk[i]);
      *b2 = _mm512_aesdec_epi128(*b2, rk[i]);
      *b3 = _mm512_aesdec_epi128(*b3, rk[i]);
      *b4 = _mm512_aesdec_epi128(*b4, rk[i]);
    }
  }
  *b1 = _mm512_aesdeclast_epi128(*b1, rk[14]);
  *b2 = _mm512_aesdeclast_epi128(*b2, rk[14]);
  *b3 = _mm512_aesdeclast_epi128(*b3, rk[14]);
  *b4 = _mm512_aesdeclast_epi128(*b4, rk[14]);
}

c_pp "static inline void AesDec_2x512_14(__m512i *, __m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesDec_2x512_14(__m512i * b1, __m512i * b2, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  *b2 = _mm512_xor_si512(*b2, rk[0]);
  {
    int i = 1;
    for (; i < 14; i++) {
      *b1 = _mm512_aesdec_epi128(*b1, rk[i]);
      *b2 = _mm512_aesdec_epi128(*b2, rk[i]);
    }
  }
  *b1 = _mm512_aesdeclast_epi128(*b1, rk[14]);
  *b2 = _mm512_aesdeclast_epi128(*b2, rk[14]);
}

c_pp "static inline void AesDec_1x512_14(__m512i *, const __m512i *) __attribute__((always_inline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static inline void AesDec_1x512_14(__m512i * b1, const __m512i * rk) {
  *b1 = _mm512_xor_si512(*b1, rk[0]);
  {
    int i = 1;
    for (; i < 14; i++)
      *b1 = _mm512_aesdec_epi128(*b1, rk[i]);
  }
  *b1 = _mm512_aesdeclast_epi128(*b1, rk[14]);
}

c_pp "static void cbc_decrypt_10(const unsigned char *, unsigned char *, size_t, const AES_KEY *, unsigned char *) __attribute__((noinline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static void cbc_decrypt_10(const unsigned char * in, unsigned char * out, size_t len, const AES_KEY * key, unsigned char * iv) {
  __m512i rk[11];
  do {
    const unsigned char * rk_bytes_ = (const unsigned char *)(key)->rd_key;
    {
      int i_ = 0;
      for (; i_ <= (10); i_++) {
        __m128i t_ = _mm_loadu_si128((const __m128i *)(rk_bytes_ + i_ * 16));
        (rk)[i_] = _mm512_broadcast_i32x4(t_);
      }
    }
  } while (0);
  __m512i a1;
  __m512i a2;
  __m512i a3;
  __m512i a4;
  __m512i b1;
  __m512i b2;
  __m512i b3;
  __m512i b4;
  const __m128i * pa = (const __m128i *)in;
  __m512i * po = (__m512i *)out;
  size_t blocks = len / 16;
  __m128i saved_iv = _mm_setzero_si128();
  int has_blocks = (blocks > 0);
  if (has_blocks)
    saved_iv = _mm_loadu_si128(pa + blocks - 1);
  if (blocks >= 4) {
    __m512i idx = _mm512_set_epi64(5, 4, 3, 2, 1, 0, 0, 0);
    __m512i ct0;
    b1 = _mm512_maskz_loadu_epi64(3, iv);
    ct0 = _mm512_loadu_si512(pa);
    ct0 = _mm512_permutexvar_epi64(idx, ct0);
    b1 = _mm512_mask_blend_epi64(252, b1, ct0);
    while (blocks >= 16) {
      __m128i last;
      a1 = _mm512_loadu_si512(pa);
      a2 = _mm512_loadu_si512(pa + 4);
      a3 = _mm512_loadu_si512(pa + 8);
      a4 = _mm512_loadu_si512(pa + 12);
      b2 = _mm512_loadu_si512(pa + 3);
      b3 = _mm512_loadu_si512(pa + 7);
      b4 = _mm512_loadu_si512(pa + 11);
      last = _mm_loadu_si128(pa + 15);
      AesDec_4x512_10(&a1, &a2, &a3, &a4, rk);
      a1 = _mm512_xor_si512(a1, b1);
      a2 = _mm512_xor_si512(a2, b2);
      a3 = _mm512_xor_si512(a3, b3);
      a4 = _mm512_xor_si512(a4, b4);
      _mm512_storeu_si512(po, a1);
      _mm512_storeu_si512(po + 1, a2);
      _mm512_storeu_si512(po + 2, a3);
      _mm512_storeu_si512(po + 3, a4);
      b1 = _mm512_maskz_loadu_epi64(3, &last);
      if (blocks > 16) {
        size_t rem = blocks - 16;
        __mmask8 nxmask = (rem >= 3) ? 63 : (rem == 2 ? 15 : 3);
        __m512i nx = _mm512_maskz_loadu_epi64(nxmask, pa + 16);
        nx = _mm512_permutexvar_epi64(idx, nx);
        b1 = _mm512_mask_blend_epi64(252, b1, nx);
      }
      pa += 16;
      po += 4;
      blocks -= 16;
    }
    if (blocks >= 8) {
      __m128i last8;
      a1 = _mm512_loadu_si512(pa);
      a2 = _mm512_loadu_si512(pa + 4);
      b2 = _mm512_loadu_si512(pa + 3);
      last8 = _mm_loadu_si128(pa + 7);
      AesDec_2x512_10(&a1, &a2, rk);
      a1 = _mm512_xor_si512(a1, b1);
      a2 = _mm512_xor_si512(a2, b2);
      _mm512_storeu_si512(po, a1);
      _mm512_storeu_si512(po + 1, a2);
      b1 = _mm512_maskz_loadu_epi64(3, &last8);
      pa += 8;
      po += 2;
      blocks -= 8;
      if (blocks >= 4) {
        __m512i nx = _mm512_loadu_si512(pa);
        nx = _mm512_permutexvar_epi64(idx, nx);
        b1 = _mm512_mask_blend_epi64(252, b1, nx);
      }
    }
    if (blocks >= 4) {
      __m128i last4;
      a1 = _mm512_loadu_si512(pa);
      last4 = _mm_loadu_si128(pa + 3);
      AesDec_1x512_10(&a1, rk);
      a1 = _mm512_xor_si512(a1, b1);
      _mm512_storeu_si512(po, a1);
      b1 = _mm512_maskz_loadu_epi64(3, &last4);
      pa += 4;
      po += 1;
      blocks -= 4;
    }
    {
      __m128i * po128 = (__m128i *)po;
      while (blocks > 0) {
        __m128i ct = _mm_loadu_si128(pa);
        a1 = _mm512_maskz_loadu_epi64(3, pa);
        AesDec_1x512_10(&a1, rk);
        a1 = _mm512_xor_si512(a1, b1);
        _mm512_mask_storeu_epi64(po128, 3, a1);
        b1 = _mm512_maskz_loadu_epi64(3, &ct);
        pa++;
        po128++;
        blocks.-;
      }
    }
  } else {
    __m128i * po128 = (__m128i *)po;
    b1 = _mm512_maskz_loadu_epi64(3, iv);
    while (blocks > 0) {
      __m128i ct = _mm_loadu_si128(pa);
      a1 = _mm512_maskz_loadu_epi64(3, pa);
      AesDec_1x512_10(&a1, rk);
      a1 = _mm512_xor_si512(a1, b1);
      _mm512_mask_storeu_epi64(po128, 3, a1);
      b1 = _mm512_maskz_loadu_epi64(3, &ct);
      pa++;
      po128++;
      blocks.-;
    }
  }
  if (has_blocks)
    _mm_storeu_si128((__m128i *)iv, saved_iv);
  ossl_aes_vaes_cleanup(rk, 10 + 1);
}

c_pp "static void cbc_decrypt_12(const unsigned char *, unsigned char *, size_t, const AES_KEY *, unsigned char *) __attribute__((noinline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static void cbc_decrypt_12(const unsigned char * in, unsigned char * out, size_t len, const AES_KEY * key, unsigned char * iv) {
  __m512i rk[13];
  do {
    const unsigned char * rk_bytes_ = (const unsigned char *)(key)->rd_key;
    {
      int i_ = 0;
      for (; i_ <= (12); i_++) {
        __m128i t_ = _mm_loadu_si128((const __m128i *)(rk_bytes_ + i_ * 16));
        (rk)[i_] = _mm512_broadcast_i32x4(t_);
      }
    }
  } while (0);
  __m512i a1;
  __m512i a2;
  __m512i a3;
  __m512i a4;
  __m512i b1;
  __m512i b2;
  __m512i b3;
  __m512i b4;
  const __m128i * pa = (const __m128i *)in;
  __m512i * po = (__m512i *)out;
  size_t blocks = len / 16;
  __m128i saved_iv = _mm_setzero_si128();
  int has_blocks = (blocks > 0);
  if (has_blocks)
    saved_iv = _mm_loadu_si128(pa + blocks - 1);
  if (blocks >= 4) {
    __m512i idx = _mm512_set_epi64(5, 4, 3, 2, 1, 0, 0, 0);
    __m512i ct0;
    b1 = _mm512_maskz_loadu_epi64(3, iv);
    ct0 = _mm512_loadu_si512(pa);
    ct0 = _mm512_permutexvar_epi64(idx, ct0);
    b1 = _mm512_mask_blend_epi64(252, b1, ct0);
    while (blocks >= 16) {
      __m128i last;
      a1 = _mm512_loadu_si512(pa);
      a2 = _mm512_loadu_si512(pa + 4);
      a3 = _mm512_loadu_si512(pa + 8);
      a4 = _mm512_loadu_si512(pa + 12);
      b2 = _mm512_loadu_si512(pa + 3);
      b3 = _mm512_loadu_si512(pa + 7);
      b4 = _mm512_loadu_si512(pa + 11);
      last = _mm_loadu_si128(pa + 15);
      AesDec_4x512_12(&a1, &a2, &a3, &a4, rk);
      a1 = _mm512_xor_si512(a1, b1);
      a2 = _mm512_xor_si512(a2, b2);
      a3 = _mm512_xor_si512(a3, b3);
      a4 = _mm512_xor_si512(a4, b4);
      _mm512_storeu_si512(po, a1);
      _mm512_storeu_si512(po + 1, a2);
      _mm512_storeu_si512(po + 2, a3);
      _mm512_storeu_si512(po + 3, a4);
      b1 = _mm512_maskz_loadu_epi64(3, &last);
      if (blocks > 16) {
        size_t rem = blocks - 16;
        __mmask8 nxmask = (rem >= 3) ? 63 : (rem == 2 ? 15 : 3);
        __m512i nx = _mm512_maskz_loadu_epi64(nxmask, pa + 16);
        nx = _mm512_permutexvar_epi64(idx, nx);
        b1 = _mm512_mask_blend_epi64(252, b1, nx);
      }
      pa += 16;
      po += 4;
      blocks -= 16;
    }
    if (blocks >= 8) {
      __m128i last8;
      a1 = _mm512_loadu_si512(pa);
      a2 = _mm512_loadu_si512(pa + 4);
      b2 = _mm512_loadu_si512(pa + 3);
      last8 = _mm_loadu_si128(pa + 7);
      AesDec_2x512_12(&a1, &a2, rk);
      a1 = _mm512_xor_si512(a1, b1);
      a2 = _mm512_xor_si512(a2, b2);
      _mm512_storeu_si512(po, a1);
      _mm512_storeu_si512(po + 1, a2);
      b1 = _mm512_maskz_loadu_epi64(3, &last8);
      pa += 8;
      po += 2;
      blocks -= 8;
      if (blocks >= 4) {
        __m512i nx = _mm512_loadu_si512(pa);
        nx = _mm512_permutexvar_epi64(idx, nx);
        b1 = _mm512_mask_blend_epi64(252, b1, nx);
      }
    }
    if (blocks >= 4) {
      __m128i last4;
      a1 = _mm512_loadu_si512(pa);
      last4 = _mm_loadu_si128(pa + 3);
      AesDec_1x512_12(&a1, rk);
      a1 = _mm512_xor_si512(a1, b1);
      _mm512_storeu_si512(po, a1);
      b1 = _mm512_maskz_loadu_epi64(3, &last4);
      pa += 4;
      po += 1;
      blocks -= 4;
    }
    {
      __m128i * po128 = (__m128i *)po;
      while (blocks > 0) {
        __m128i ct = _mm_loadu_si128(pa);
        a1 = _mm512_maskz_loadu_epi64(3, pa);
        AesDec_1x512_12(&a1, rk);
        a1 = _mm512_xor_si512(a1, b1);
        _mm512_mask_storeu_epi64(po128, 3, a1);
        b1 = _mm512_maskz_loadu_epi64(3, &ct);
        pa++;
        po128++;
        blocks.-;
      }
    }
  } else {
    __m128i * po128 = (__m128i *)po;
    b1 = _mm512_maskz_loadu_epi64(3, iv);
    while (blocks > 0) {
      __m128i ct = _mm_loadu_si128(pa);
      a1 = _mm512_maskz_loadu_epi64(3, pa);
      AesDec_1x512_12(&a1, rk);
      a1 = _mm512_xor_si512(a1, b1);
      _mm512_mask_storeu_epi64(po128, 3, a1);
      b1 = _mm512_maskz_loadu_epi64(3, &ct);
      pa++;
      po128++;
      blocks.-;
    }
  }
  if (has_blocks)
    _mm_storeu_si128((__m128i *)iv, saved_iv);
  ossl_aes_vaes_cleanup(rk, 12 + 1);
}

c_pp "static void cbc_decrypt_14(const unsigned char *, unsigned char *, size_t, const AES_KEY *, unsigned char *) __attribute__((noinline, target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn static void cbc_decrypt_14(const unsigned char * in, unsigned char * out, size_t len, const AES_KEY * key, unsigned char * iv) {
  __m512i rk[15];
  do {
    const unsigned char * rk_bytes_ = (const unsigned char *)(key)->rd_key;
    {
      int i_ = 0;
      for (; i_ <= (14); i_++) {
        __m128i t_ = _mm_loadu_si128((const __m128i *)(rk_bytes_ + i_ * 16));
        (rk)[i_] = _mm512_broadcast_i32x4(t_);
      }
    }
  } while (0);
  __m512i a1;
  __m512i a2;
  __m512i a3;
  __m512i a4;
  __m512i b1;
  __m512i b2;
  __m512i b3;
  __m512i b4;
  const __m128i * pa = (const __m128i *)in;
  __m512i * po = (__m512i *)out;
  size_t blocks = len / 16;
  __m128i saved_iv = _mm_setzero_si128();
  int has_blocks = (blocks > 0);
  if (has_blocks)
    saved_iv = _mm_loadu_si128(pa + blocks - 1);
  if (blocks >= 4) {
    __m512i idx = _mm512_set_epi64(5, 4, 3, 2, 1, 0, 0, 0);
    __m512i ct0;
    b1 = _mm512_maskz_loadu_epi64(3, iv);
    ct0 = _mm512_loadu_si512(pa);
    ct0 = _mm512_permutexvar_epi64(idx, ct0);
    b1 = _mm512_mask_blend_epi64(252, b1, ct0);
    while (blocks >= 16) {
      __m128i last;
      a1 = _mm512_loadu_si512(pa);
      a2 = _mm512_loadu_si512(pa + 4);
      a3 = _mm512_loadu_si512(pa + 8);
      a4 = _mm512_loadu_si512(pa + 12);
      b2 = _mm512_loadu_si512(pa + 3);
      b3 = _mm512_loadu_si512(pa + 7);
      b4 = _mm512_loadu_si512(pa + 11);
      last = _mm_loadu_si128(pa + 15);
      AesDec_4x512_14(&a1, &a2, &a3, &a4, rk);
      a1 = _mm512_xor_si512(a1, b1);
      a2 = _mm512_xor_si512(a2, b2);
      a3 = _mm512_xor_si512(a3, b3);
      a4 = _mm512_xor_si512(a4, b4);
      _mm512_storeu_si512(po, a1);
      _mm512_storeu_si512(po + 1, a2);
      _mm512_storeu_si512(po + 2, a3);
      _mm512_storeu_si512(po + 3, a4);
      b1 = _mm512_maskz_loadu_epi64(3, &last);
      if (blocks > 16) {
        size_t rem = blocks - 16;
        __mmask8 nxmask = (rem >= 3) ? 63 : (rem == 2 ? 15 : 3);
        __m512i nx = _mm512_maskz_loadu_epi64(nxmask, pa + 16);
        nx = _mm512_permutexvar_epi64(idx, nx);
        b1 = _mm512_mask_blend_epi64(252, b1, nx);
      }
      pa += 16;
      po += 4;
      blocks -= 16;
    }
    if (blocks >= 8) {
      __m128i last8;
      a1 = _mm512_loadu_si512(pa);
      a2 = _mm512_loadu_si512(pa + 4);
      b2 = _mm512_loadu_si512(pa + 3);
      last8 = _mm_loadu_si128(pa + 7);
      AesDec_2x512_14(&a1, &a2, rk);
      a1 = _mm512_xor_si512(a1, b1);
      a2 = _mm512_xor_si512(a2, b2);
      _mm512_storeu_si512(po, a1);
      _mm512_storeu_si512(po + 1, a2);
      b1 = _mm512_maskz_loadu_epi64(3, &last8);
      pa += 8;
      po += 2;
      blocks -= 8;
      if (blocks >= 4) {
        __m512i nx = _mm512_loadu_si512(pa);
        nx = _mm512_permutexvar_epi64(idx, nx);
        b1 = _mm512_mask_blend_epi64(252, b1, nx);
      }
    }
    if (blocks >= 4) {
      __m128i last4;
      a1 = _mm512_loadu_si512(pa);
      last4 = _mm_loadu_si128(pa + 3);
      AesDec_1x512_14(&a1, rk);
      a1 = _mm512_xor_si512(a1, b1);
      _mm512_storeu_si512(po, a1);
      b1 = _mm512_maskz_loadu_epi64(3, &last4);
      pa += 4;
      po += 1;
      blocks -= 4;
    }
    {
      __m128i * po128 = (__m128i *)po;
      while (blocks > 0) {
        __m128i ct = _mm_loadu_si128(pa);
        a1 = _mm512_maskz_loadu_epi64(3, pa);
        AesDec_1x512_14(&a1, rk);
        a1 = _mm512_xor_si512(a1, b1);
        _mm512_mask_storeu_epi64(po128, 3, a1);
        b1 = _mm512_maskz_loadu_epi64(3, &ct);
        pa++;
        po128++;
        blocks.-;
      }
    }
  } else {
    __m128i * po128 = (__m128i *)po;
    b1 = _mm512_maskz_loadu_epi64(3, iv);
    while (blocks > 0) {
      __m128i ct = _mm_loadu_si128(pa);
      a1 = _mm512_maskz_loadu_epi64(3, pa);
      AesDec_1x512_14(&a1, rk);
      a1 = _mm512_xor_si512(a1, b1);
      _mm512_mask_storeu_epi64(po128, 3, a1);
      b1 = _mm512_maskz_loadu_epi64(3, &ct);
      pa++;
      po128++;
      blocks.-;
    }
  }
  if (has_blocks)
    _mm_storeu_si128((__m128i *)iv, saved_iv);
  ossl_aes_vaes_cleanup(rk, 14 + 1);
}

c_pp "void ossl_aes_cbc_vaes_decrypt(const unsigned char *, unsigned char *, size_t, const void *, unsigned char *, int) __attribute__((target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn void ossl_aes_cbc_vaes_decrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, int enc) {
  size_t full_bytes;
  int nr = ((const AES_KEY *)key)->rounds + 1;
  if (len == 0)
    return;
  if (enc) {
    aesni_cbc_encrypt(in, out, len, (const AES_KEY *)key, ivec, enc);
    return;
  }
  full_bytes = (len / 16) * 16;
  if (full_bytes > 0) {
    switch (nr) {
    case 10:
      cbc_decrypt_10(in, out, full_bytes, (const AES_KEY *)key, ivec);
    break;
    case 12:
      cbc_decrypt_12(in, out, full_bytes, (const AES_KEY *)key, ivec);
    break;
    case 14:
      cbc_decrypt_14(in, out, full_bytes, (const AES_KEY *)key, ivec);
    break;
    default:
      aesni_cbc_encrypt(in, out, len, (const AES_KEY *)key, ivec, 0);
    break;
    }
  }
}

c_pp "int ossl_aes_cbc_vaes_eligible(void) __attribute__((target(\"avx512f,avx512dq,avx512bw,vaes,aes\")));"
c_fn int ossl_aes_cbc_vaes_eligible(void) {
  return ossl_aes_vaes_cleanup_eligible() && ossl_vaes512_cpu_capable();
}

c_tu_end sourceTU

end OpenSSL.CryptoAes.AesVaes512Intrinsics
