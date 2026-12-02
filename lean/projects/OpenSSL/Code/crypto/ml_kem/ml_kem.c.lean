import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoMlKem.MlKem

open C99

c_tu_begin sourceTU "crypto/ml_kem/ml_kem.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fn static inline __uint64_t __uint64_identity(__uint64_t __x) {
  return __x;
}

c_typedef int pthread_once_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * OPENSSL_store_u64_le(unsigned char * out, uint64_t val) {
  uint64_t t = __uint64_identity(val);
  memcpy(out, (unsigned char *)&t, 8);
  return out + 8;
}

c_pp "__attribute__((unused))"
c_fn static inline const unsigned char * OPENSSL_load_u64_le(uint64_t * val, const unsigned char * in) {
  uint64_t t;
  memcpy((unsigned char *)&t, in, 8);
  *val = __uint64_identity(t);
  return in + 8;
}

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "void * CRYPTO_secure_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_typedef pthread_once_t CRYPTO_ONCE;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_squeeze_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_digest_fn(void *, const unsigned char *, size_t, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_digest_copyctx_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_serialize_fn(void *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_digest_deserialize_fn(void *, const unsigned char *, size_t);

c_proto int EVP_MD_xof(const EVP_MD * md);

c_proto const EVP_MD * EVP_MD_CTX_get0_md(const EVP_MD_CTX * ctx);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto int EVP_DigestFinalXOF(EVP_MD_CTX * ctx, unsigned char * out, size_t outlen);

c_proto int EVP_DigestSqueeze(EVP_MD_CTX * ctx, unsigned char * out, size_t outlen);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_MD_up_ref(EVP_MD * md);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct evp_md_st {
  int type;
  int pkey_type;
  int md_size;
  unsigned long flags;
  int origin;
  int block_size;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_digest_newctx_fn * newctx;
  OSSL_FUNC_digest_init_fn * dinit;
  OSSL_FUNC_digest_update_fn * dupdate;
  OSSL_FUNC_digest_final_fn * dfinal;
  OSSL_FUNC_digest_squeeze_fn * dsqueeze;
  OSSL_FUNC_digest_digest_fn * digest;
  OSSL_FUNC_digest_freectx_fn * freectx;
  OSSL_FUNC_digest_copyctx_fn * copyctx;
  OSSL_FUNC_digest_dupctx_fn * dupctx;
  OSSL_FUNC_digest_get_params_fn * get_params;
  OSSL_FUNC_digest_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_digest_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_digest_gettable_params_fn * gettable_params;
  OSSL_FUNC_digest_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_digest_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_digest_serialize_fn * serialize;
  OSSL_FUNC_digest_deserialize_fn * deserialize;
};

c_struct ossl_ml_kem_scalar_st {
  uint16_t c[256];
};

c_typedef struct ossl_ml_kem_scalar_st scalar;

c_typedef struct {
  const char * algorithm_name;
  size_t prvkey_bytes;
  size_t prvalloc;
  size_t pubkey_bytes;
  size_t puballoc;
  size_t ctext_bytes;
  size_t vector_bytes;
  size_t u_vector_bytes;
  int evp_type;
  int bits;
  int rank;
  int du;
  int dv;
  int secbits;
  int security_category;
} ML_KEM_VINFO;

c_proto const ML_KEM_VINFO * ossl_ml_kem_get_vinfo(int evp_type);

c_struct ossl_ml_kem_key_st {
  const ML_KEM_VINFO * vinfo;
  OSSL_LIB_CTX * libctx;
  EVP_MD * shake128_md;
  EVP_MD * shake256_md;
  EVP_MD * sha3_256_md;
  EVP_MD * sha3_512_md;
  uint8_t * rho;
  uint8_t * pkhash;
  struct ossl_ml_kem_scalar_st * t;
  struct ossl_ml_kem_scalar_st * m;
  struct ossl_ml_kem_scalar_st * s;
  uint8_t * z;
  uint8_t * d;
  int prov_flags;
  uint8_t rho_pkhash[64];
  uint8_t * seedbuf;
  uint8_t * encoded_dk;
};

c_typedef struct ossl_ml_kem_key_st ML_KEM_KEY;

c_proto void ossl_ml_kem_key_reset(ML_KEM_KEY * key);

c_proto void ossl_ml_kem_key_free(ML_KEM_KEY * key);

c_proto int ossl_ml_kem_key_fetch_digest(ML_KEM_KEY * key, const char * propq);

c_proto int ossl_ml_kem_encode_seed(uint8_t * out, size_t len, const ML_KEM_KEY * key);

c_proto int ossl_ml_kem_encap_seed(uint8_t * ctext, size_t clen, uint8_t * shared_secret, size_t slen, const uint8_t * entropy, size_t elen, const ML_KEM_KEY * key);

c_proto static inline unsigned int constant_time_msb(unsigned int a);

c_proto static inline uint32_t constant_time_msb_32(uint32_t a);

c_proto static inline uint32_t constant_time_lt_32(uint32_t a, uint32_t b);

c_proto static inline unsigned int constant_time_is_zero(unsigned int a);

c_proto static inline unsigned int constant_time_eq(unsigned int a, unsigned int b);

c_proto static inline unsigned char constant_time_eq_8(unsigned int a, unsigned int b);

c_proto static inline unsigned char constant_time_eq_int_8(int a, int b);

c_proto static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b);

c_proto static inline unsigned char constant_time_select_8(unsigned char mask, unsigned char a, unsigned char b);

c_fn static inline unsigned int constant_time_msb(unsigned int a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline uint32_t constant_time_msb_32(uint32_t a) {
  return 0 - (a >> 31);
}

c_fn static inline uint32_t constant_time_lt_32(uint32_t a, uint32_t b) {
  return constant_time_msb_32(a ^ ((a ^ b) | ((a - b) ^ b)));
}

c_fn static inline unsigned int constant_time_is_zero(unsigned int a) {
  return constant_time_msb(~a & (a - 1));
}

c_fn static inline unsigned int constant_time_eq(unsigned int a, unsigned int b) {
  return constant_time_is_zero(a ^ b);
}

c_fn static inline unsigned char constant_time_eq_8(unsigned int a, unsigned int b) {
  return (unsigned char)constant_time_eq(a, b);
}

c_fn static inline unsigned char constant_time_eq_int_8(int a, int b) {
  return constant_time_eq_8((unsigned int)(a), (unsigned int)(b));
}

c_fn static inline unsigned int value_barrier(unsigned int a) {
  unsigned int r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b) {
  return (value_barrier(mask) & a) | (value_barrier(~mask) & b);
}

c_fn static inline unsigned char constant_time_select_8(unsigned char mask, unsigned char a, unsigned char b) {
  return (unsigned char)constant_time_select(mask, a, b);
}

c_struct pubkey_512_alloc {
  scalar tbuf[2];
  scalar mbuf[4];
};

c_struct prvkey_512_alloc {
  scalar sbuf[2];
  uint8_t zbuf[64];
};

c_struct pubkey_768_alloc {
  scalar tbuf[3];
  scalar mbuf[9];
};

c_struct prvkey_768_alloc {
  scalar sbuf[3];
  uint8_t zbuf[64];
};

c_struct pubkey_1024_alloc {
  scalar tbuf[4];
  scalar mbuf[16];
};

c_struct prvkey_1024_alloc {
  scalar sbuf[4];
  uint8_t zbuf[64];
};

c_typedef int (*CBD_FUNC)(scalar *, uint8_t *, EVP_MD_CTX *, const ML_KEM_KEY *);

c_proto static void scalar_encode(uint8_t * out, const scalar * s, int bits);

c_global static const ML_KEM_VINFO vinfo_map[3] = { {
    "ML-KEM-512", (2 * (((3 * 256 / 2) * 2) + 32) + 32), (sizeof(struct prvkey_512_alloc)), (((3 * 256 / 2) * 2) + 32), (sizeof(struct pubkey_512_alloc)), (((256 / 8) * 10 * 2) + ((256 / 8) * 4)), ((3 * 256 / 2) * 2), ((256 / 8) * 10 * 2),
    1454, 512, 2, 10, 4, 128, 1
  }, {
    "ML-KEM-768", (2 * (((3 * 256 / 2) * 3) + 32) + 32), (sizeof(struct prvkey_768_alloc)), (((3 * 256 / 2) * 3) + 32), (sizeof(struct pubkey_768_alloc)), (((256 / 8) * 10 * 3) + ((256 / 8) * 4)), ((3 * 256 / 2) * 3), ((256 / 8) * 10 * 3),
    1455, 768, 3, 10, 4, 192, 3
  }, {
    "ML-KEM-1024", (2 * (((3 * 256 / 2) * 4) + 32) + 32), (sizeof(struct prvkey_1024_alloc)), (((3 * 256 / 2) * 4) + 32), (sizeof(struct pubkey_1024_alloc)), (((256 / 8) * 11 * 4) + ((256 / 8) * 5)), ((3 * 256 / 2) * 4), ((256 / 8) * 11 * 4),
    1456, 1024, 4, 11, 5, 256, 5
  } };

c_global static const int kPrime = (256 * 13 + 1);

c_global static const unsigned int kBarrettShift = 24;

c_global static const size_t kBarrettMultiplier = (1ULL << 24) / (256 * 13 + 1);

c_global static const uint16_t kHalfPrime = ((256 * 13 + 1) - 1) / 2;

c_global static const uint16_t kInverseDegree = ((256 * 13 + 1) - 2 * 13);

c_global static const uint16_t kNTTRoots[128] = {
  1, 1729, 2580, 3289, 2642, 630, 1897, 848,
  1062, 1919, 193, 797, 2786, 3260, 569, 1746,
  296, 2447, 1339, 1476, 3046, 56, 2240, 1333,
  1426, 2094, 535, 2882, 2393, 2879, 1974, 821,
  289, 331, 3253, 1756, 1197, 2304, 2277, 2055,
  650, 1977, 2513, 632, 2865, 33, 1320, 1915,
  2319, 1435, 807, 452, 1438, 2868, 1534, 2402,
  2647, 2617, 1481, 648, 2474, 3110, 1227, 910,
  17, 2761, 583, 2649, 1637, 723, 2288, 1100,
  1409, 2662, 3281, 233, 756, 2156, 3015, 3050,
  1703, 1651, 2789, 1789, 1847, 952, 1461, 2687,
  939, 2308, 2437, 2388, 733, 2337, 268, 641,
  1584, 2298, 2037, 3220, 375, 2549, 2090, 1645,
  1063, 319, 2773, 757, 2099, 561, 2466, 2594,
  2804, 1092, 403, 1026, 1143, 2150, 2775, 886,
  1722, 1212, 1874, 1029, 2110, 2935, 885, 2154
};

c_global static const uint16_t kInverseNTTRoots[128] = {
  1, 1175, 2444, 394, 1219, 2300, 1455, 2117,
  1607, 2443, 554, 1179, 2186, 2303, 2926, 2237,
  525, 735, 863, 2768, 1230, 2572, 556, 3010,
  2266, 1684, 1239, 780, 2954, 109, 1292, 1031,
  1745, 2688, 3061, 992, 2596, 941, 892, 1021,
  2390, 642, 1868, 2377, 1482, 1540, 540, 1678,
  1626, 279, 314, 1173, 2573, 3096, 48, 667,
  1920, 2229, 1041, 2606, 1692, 680, 2746, 568,
  3312, 2419, 2102, 219, 855, 2681, 1848, 712,
  682, 927, 1795, 461, 1891, 2877, 2522, 1894,
  1010, 1414, 2009, 3296, 464, 2697, 816, 1352,
  2679, 1274, 1052, 1025, 2132, 1573, 76, 2998,
  3040, 2508, 1355, 450, 936, 447, 2794, 1235,
  1903, 1996, 1089, 3273, 283, 1853, 1990, 882,
  3033, 1583, 2760, 69, 543, 2532, 3136, 1410,
  2267, 2481, 1432, 2699, 687, 40, 749, 1600
};

c_global static const uint16_t kModRoots[128] = {
  17, 3312, 2761, 568, 583, 2746, 2649, 680,
  1637, 1692, 723, 2606, 2288, 1041, 1100, 2229,
  1409, 1920, 2662, 667, 3281, 48, 233, 3096,
  756, 2573, 2156, 1173, 3015, 314, 3050, 279,
  1703, 1626, 1651, 1678, 2789, 540, 1789, 1540,
  1847, 1482, 952, 2377, 1461, 1868, 2687, 642,
  939, 2390, 2308, 1021, 2437, 892, 2388, 941,
  733, 2596, 2337, 992, 268, 3061, 641, 2688,
  1584, 1745, 2298, 1031, 2037, 1292, 3220, 109,
  375, 2954, 2549, 780, 2090, 1239, 1645, 1684,
  1063, 2266, 319, 3010, 2773, 556, 757, 2572,
  2099, 1230, 561, 2768, 2466, 863, 2594, 735,
  2804, 525, 1092, 2237, 403, 2926, 1026, 2303,
  1143, 2186, 2150, 1179, 2775, 554, 886, 2443,
  1722, 1607, 1212, 2117, 1874, 1455, 1029, 2300,
  2110, 1219, 2935, 394, 885, 2444, 2154, 1175
};

c_fn static int single_keccak(uint8_t * out, size_t outlen, const uint8_t * in, size_t inlen, EVP_MD_CTX * mdctx) {
  unsigned int sz = (unsigned int)outlen;
  if (!EVP_DigestUpdate(mdctx, in, inlen))
    return 0;
  if (EVP_MD_xof(EVP_MD_CTX_get0_md(mdctx)))
    return EVP_DigestFinalXOF(mdctx, out, outlen);
  return EVP_DigestFinal_ex(mdctx, out, &sz) && __builtin_expect(!!(((size_t)sz == outlen) != 0), 1);
}

c_fn static int prf(uint8_t * out, size_t len, const uint8_t * in, EVP_MD_CTX * mdctx, const ML_KEM_KEY * key) {
  return EVP_DigestInit_ex(mdctx, key->shake256_md, ((void *)0)) && single_keccak(out, len, in, 32 + 1, mdctx);
}

c_fn static int hash_h(uint8_t * out, const uint8_t * in, size_t len, EVP_MD_CTX * mdctx, const ML_KEM_KEY * key) {
  return EVP_DigestInit_ex(mdctx, key->sha3_256_md, ((void *)0)) && single_keccak(out, 32, in, len, mdctx);
}

c_fn static int hash_h_pubkey(uint8_t * pkhash, EVP_MD_CTX * mdctx, ML_KEM_KEY * key) {
  const ML_KEM_VINFO * vinfo = key->vinfo;
  const scalar * t = key->t;
  const scalar * end = t + vinfo->rank;
  unsigned int sz;
  if (!EVP_DigestInit_ex(mdctx, key->sha3_256_md, ((void *)0)))
    return 0;
  do {
    uint8_t buf[384];
    scalar_encode(buf, t++, 12);
    if (!EVP_DigestUpdate(mdctx, buf, (sizeof((buf)))))
      return 0;
  } while (t < end);
  if (!EVP_DigestUpdate(mdctx, key->rho, 32))
    return 0;
  return EVP_DigestFinal_ex(mdctx, pkhash, &sz) && __builtin_expect(!!((sz == 32) != 0), 1);
}

c_fn static int hash_g(uint8_t * out, const uint8_t * in, size_t len, EVP_MD_CTX * mdctx, const ML_KEM_KEY * key) {
  return EVP_DigestInit_ex(mdctx, key->sha3_512_md, ((void *)0)) && single_keccak(out, (32 * 2), in, len, mdctx);
}

c_fn static int kdf(uint8_t * out, const uint8_t * z, const uint8_t * ctext, size_t len, EVP_MD_CTX * mdctx, const ML_KEM_KEY * key) {
  return EVP_DigestInit_ex(mdctx, key->shake256_md, ((void *)0)) && EVP_DigestUpdate(mdctx, z, 32) && EVP_DigestUpdate(mdctx, ctext, len) && EVP_DigestFinalXOF(mdctx, out, 32);
}

c_fn static int sample_scalar(scalar * out, EVP_MD_CTX * mdctx) {
  uint16_t * curr = out->c;
  uint16_t * endout = curr + 256;
  uint8_t buf[168];
  uint8_t * in;
  uint8_t * endin = buf + (sizeof((buf)));
  uint16_t d;
  uint8_t b1;
  uint8_t b2;
  uint8_t b3;
  do {
    if (!EVP_DigestSqueeze(mdctx, in = buf, (sizeof((buf)))))
      return 0;
    do {
      b1 = *in++;
      b2 = *in++;
      b3 = *in++;
      if (curr >= endout)
        break;
      if ((d = ((b2 & 15) << 8) + b1) < kPrime)
        *curr++ = d;
      if (curr >= endout)
        break;
      if ((d = (b3 << 4) + (b2 >> 4)) < kPrime)
        *curr++ = d;
    } while (in < endin);
  } while (curr < endout);
  return 1;
}

c_global static CRYPTO_ONCE ml_kem_ntt_once = 0;

c_typedef void (*ml_kem_scalar_ntt_fn)(scalar *);

c_typedef void (*ml_kem_scalar_inverse_ntt_fn)(scalar *);

c_typedef void (*ml_kem_scalar_inverse_ntt_demontgomerize_fn)(scalar *);

c_proto static void ossl_ml_kem_scalar_ntt_generic(scalar * s);

c_proto static void ossl_ml_kem_scalar_inverse_ntt_generic(scalar * s);

c_global static ml_kem_scalar_ntt_fn scalar_ntt = ossl_ml_kem_scalar_ntt_generic;

c_global static ml_kem_scalar_inverse_ntt_fn scalar_inverse_ntt = ossl_ml_kem_scalar_inverse_ntt_generic;

c_global static ml_kem_scalar_inverse_ntt_demontgomerize_fn scalar_inverse_ntt_demontgomerize = ossl_ml_kem_scalar_inverse_ntt_generic;

c_proto int mlkem_avx2_capable(void);

c_proto void mlkem_ntt_avx2(uint16_t * c);

c_proto void mlkem_inverse_ntt_avx2(uint16_t * c);

c_fn static void scalar_ntt_avx2(scalar * s) {
  mlkem_ntt_avx2(s->c);
}

c_fn static void scalar_inverse_ntt_avx2(scalar * s) {
  mlkem_inverse_ntt_avx2(s->c);
}

c_typedef void (*ml_kem_scalar_mult_add_fn)(scalar *, const scalar *, const scalar *);

c_typedef void (*ml_kem_inner_product_montgomery_fn)(scalar *, const scalar *, const scalar *, int);

c_typedef void (*ml_kem_matrix_mult_intt_fn)(scalar *, const scalar *, const scalar *, int);

c_typedef void (*ml_kem_matrix_mult_transpose_add_fn)(scalar *, const scalar *, const scalar *, int);

c_proto static void scalar_mult_generic(scalar * out, const scalar * lhs, const scalar * rhs);

c_proto static void scalar_mult_add_generic(scalar * out, const scalar * lhs, const scalar * rhs);

c_proto static void inner_product_generic(scalar * out, const scalar * lhs, const scalar * rhs, int rank);

c_proto static void matrix_mult_intt_generic(scalar * out, const scalar * m, const scalar * a, int rank);

c_proto static void matrix_mult_transpose_add_generic(scalar * out, const scalar * m, const scalar * a, int rank);

c_proto void mlkem_basemul_acc_avx2(uint16_t * out, const uint16_t * lhs, const uint16_t * rhs, int rank);

c_proto void mlkem_basemul_acc_transpose_add_avx2(uint16_t * out, const uint16_t * lhs, const uint16_t * rhs, int rank);

c_fn static void inner_product_avx2(scalar * out, const scalar * lhs, const scalar * rhs, int rank) {
  mlkem_basemul_acc_avx2(out->c, lhs->c, rhs->c, rank);
}

c_fn static void matrix_mult_intt_avx2(scalar * out, const scalar * m, const scalar * a, int rank) {
  int i;
  for (i = 0; i < rank; i++, out++, m += rank) {
    mlkem_basemul_acc_avx2(out->c, m->c, a->c, rank);
    scalar_inverse_ntt(out);
  }
}

c_fn static void matrix_mult_transpose_add_avx2(scalar * out, const scalar * m, const scalar * a, int rank) {
  int i;
  for (i = 0; i < rank; i++)
    mlkem_basemul_acc_transpose_add_avx2(out[i].c, m[i].c, a[0].c, rank);
}

c_global static ml_kem_scalar_mult_add_fn scalar_mult_add = scalar_mult_add_generic;

c_global static ml_kem_inner_product_montgomery_fn inner_product_montgomery = inner_product_generic;

c_global static ml_kem_matrix_mult_intt_fn matrix_mult_intt = matrix_mult_intt_generic;

c_global static ml_kem_matrix_mult_transpose_add_fn matrix_mult_transpose_add = matrix_mult_transpose_add_generic;

c_fn static void ml_kem_ntt_init(void) {
  if (mlkem_avx2_capable()) {
    scalar_ntt = scalar_ntt_avx2;
    scalar_inverse_ntt = scalar_inverse_ntt_avx2;
    scalar_inverse_ntt_demontgomerize = scalar_inverse_ntt_avx2;
    inner_product_montgomery = inner_product_avx2;
    matrix_mult_intt = matrix_mult_intt_avx2;
    matrix_mult_transpose_add = matrix_mult_transpose_add_avx2;
  }
}

c_fn static uint16_t reduce_once(uint16_t x) {
  const uint16_t subtracted = x - kPrime;
  uint16_t mask = (0U - (subtracted >> 15));
  return (mask & x) | (~mask & subtracted);
}

c_fn static uint16_t reduce(uint32_t x) {
  uint64_t product = (uint64_t)x * kBarrettMultiplier;
  uint32_t quotient = (uint32_t)(product >> kBarrettShift);
  uint32_t remainder = x - quotient * kPrime;
  return reduce_once(remainder);
}

c_fn static void scalar_mult_const(scalar * s, uint16_t a) {
  uint16_t * curr = s->c;
  uint16_t * end = curr + 256;
  uint16_t tmp;
  do {
    tmp = reduce(*curr * a);
    *curr++ = tmp;
  } while (curr < end);
}

c_fn static void ossl_ml_kem_scalar_ntt_generic(scalar * s) {
  const uint16_t * roots = kNTTRoots;
  uint16_t * end = s->c + 256;
  int offset = 256 / 2;
  do {
    uint16_t * curr = s->c;
    uint16_t * peer;
    do {
      uint16_t * pause = curr + offset;
      uint16_t even;
      uint16_t odd;
      uint32_t zeta = *++roots;
      peer = pause;
      do {
        even = *curr;
        odd = reduce(*peer * zeta);
        *peer++ = reduce_once(even - odd + kPrime);
        *curr++ = reduce_once(odd + even);
      } while (curr < pause);
    } while ((curr = peer) < end);
  } while ((offset >>= 1) >= 2);
}

c_fn static void ossl_ml_kem_scalar_inverse_ntt_generic(scalar * s) {
  const uint16_t * roots = kInverseNTTRoots;
  uint16_t * end = s->c + 256;
  int offset = 2;
  do {
    uint16_t * curr = s->c;
    uint16_t * peer;
    do {
      uint16_t * pause = curr + offset;
      uint16_t even;
      uint16_t odd;
      uint32_t zeta = *++roots;
      peer = pause;
      do {
        even = *curr;
        odd = *peer;
        *peer++ = reduce(zeta * (even - odd + kPrime));
        *curr++ = reduce_once(odd + even);
      } while (curr < pause);
    } while ((curr = peer) < end);
  } while ((offset <<= 1) < 256);
  scalar_mult_const(s, kInverseDegree);
}

c_fn static void scalar_add(scalar * lhs, const scalar * rhs) {
  int i;
  for (i = 0; i < 256; i++)
    lhs->c[i] = reduce_once(lhs->c[i] + rhs->c[i]);
}

c_fn static void scalar_sub(scalar * lhs, const scalar * rhs) {
  int i;
  for (i = 0; i < 256; i++)
    lhs->c[i] = reduce_once(lhs->c[i] - rhs->c[i] + kPrime);
}

c_fn static void scalar_mult_generic(scalar * out, const scalar * lhs, const scalar * rhs) {
  uint16_t * curr = out->c;
  uint16_t * end = curr + 256;
  const uint16_t * lc = lhs->c;
  const uint16_t * rc = rhs->c;
  const uint16_t * roots = kModRoots;
  do {
    uint32_t l0 = *lc++;
    uint32_t r0 = *rc++;
    uint32_t l1 = *lc++;
    uint32_t r1 = *rc++;
    uint32_t zetapow = *roots++;
    *curr++ = reduce(l0 * r0 + reduce(l1 * r1) * zetapow);
    *curr++ = reduce(l0 * r1 + l1 * r0);
  } while (curr < end);
}

c_fn static inline void scalar_mult_add_generic(scalar * out, const scalar * lhs, const scalar * rhs) {
  uint16_t * curr = out->c;
  uint16_t * end = curr + 256;
  const uint16_t * lc = lhs->c;
  const uint16_t * rc = rhs->c;
  const uint16_t * roots = kModRoots;
  do {
    uint32_t l0 = *lc++;
    uint32_t r0 = *rc++;
    uint32_t l1 = *lc++;
    uint32_t r1 = *rc++;
    uint16_t * c0 = curr++;
    uint16_t * c1 = curr++;
    uint32_t zetapow = *roots++;
    *c0 = reduce(*c0 + l0 * r0 + reduce(l1 * r1) * zetapow);
    *c1 = reduce(*c1 + l0 * r1 + l1 * r0);
  } while (curr < end);
}

c_fn static void scalar_encode(uint8_t * out, const scalar * s, int bits) {
  const uint16_t * curr = s->c;
  const uint16_t * end = curr + 256;
  uint64_t accum = 0;
  uint64_t element;
  int used = 0;
  do {
    element = *curr++;
    if (used + bits < 64) {
      accum |= element << used;
      used += bits;
    } else
      if (used + bits > 64) {
        out = OPENSSL_store_u64_le(out, accum | (element << used));
        accum = element >> (64 - used);
        used = (used + bits) - 64;
      } else {
        out = OPENSSL_store_u64_le(out, accum | (element << used));
        accum = 0;
        used = 0;
      }
  } while (curr < end);
}

c_fn static void scalar_encode_1(uint8_t * out, const scalar * s) {
  int i;
  int j;
  uint8_t out_byte;
  for (i = 0; i < 256; i += 8) {
    out_byte = 0;
    for (j = 0; j < 8; j++)
      out_byte |= ((s->c[i + j]) & 1) << j;
    *out = out_byte;
    out++;
  }
}

c_fn static void scalar_decode(scalar * out, const uint8_t * in, int bits) {
  uint16_t * curr = out->c;
  uint16_t * end = curr + 256;
  uint64_t accum = 0;
  int accum_bits = 0;
  int todo = bits;
  uint16_t bitmask = (((uint16_t)1) << bits) - 1;
  uint16_t mask = bitmask;
  uint16_t element = 0;
  do {
    if (accum_bits == 0) {
      in = OPENSSL_load_u64_le(&accum, in);
      accum_bits = 64;
    }
    if (todo == bits && accum_bits >= bits) {
      *curr++ = ((uint16_t)accum) & mask;
      accum >>= bits;
      accum_bits -= bits;
    } else
      if (accum_bits >= todo) {
        *curr++ = element | ((((uint16_t)accum) & mask) << (bits - todo));
        accum >>= todo;
        accum_bits -= todo;
        element = 0;
        todo = bits;
        mask = bitmask;
      } else {
        element = ((uint16_t)accum) & mask;
        todo -= accum_bits;
        mask = bitmask >> accum_bits;
        accum_bits = 0;
      }
  } while (curr < end);
}

c_fn static int scalar_decode_12(scalar * out, const uint8_t * in) {
  int i;
  uint16_t * c = out->c;
  for (i = 0; i < 256 / 2; ++i) {
    uint8_t b1 = *in++;
    uint8_t b2 = *in++;
    uint8_t b3 = *in++;
    int outOfRange1 = (*c++ = b1 | ((b2 & 15) << 8)) >= kPrime;
    int outOfRange2 = (*c++ = (b2 >> 4) | (b3 << 4)) >= kPrime;
    if (outOfRange1 | outOfRange2)
      return 0;
  }
  return 1;
}

c_fn static void scalar_decode_decompress_add(scalar * out, const uint8_t * in) {
  static const uint16_t half_q_plus_1 = ((256 * 13 + 1) >> 1) + 1;
  uint16_t * curr = out->c;
  uint16_t * end = curr + 256;
  uint16_t mask;
  uint8_t b;
  do {
    b = *in++;
    mask = (0U - (((b) & 1)));
    *curr = reduce_once(*curr + (mask & half_q_plus_1));
    curr++;
    b >>= 1;
    mask = (0U - (((b) & 1)));
    *curr = reduce_once(*curr + (mask & half_q_plus_1));
    curr++;
    b >>= 1;
    mask = (0U - (((b) & 1)));
    *curr = reduce_once(*curr + (mask & half_q_plus_1));
    curr++;
    b >>= 1;
    mask = (0U - (((b) & 1)));
    *curr = reduce_once(*curr + (mask & half_q_plus_1));
    curr++;
    b >>= 1;
    mask = (0U - (((b) & 1)));
    *curr = reduce_once(*curr + (mask & half_q_plus_1));
    curr++;
    b >>= 1;
    mask = (0U - (((b) & 1)));
    *curr = reduce_once(*curr + (mask & half_q_plus_1));
    curr++;
    b >>= 1;
    mask = (0U - (((b) & 1)));
    *curr = reduce_once(*curr + (mask & half_q_plus_1));
    curr++;
    b >>= 1;
    mask = (0U - (((b) & 1)));
    *curr = reduce_once(*curr + (mask & half_q_plus_1));
    curr++;
    b >>= 1;
  } while (curr < end);
}

c_fn static uint16_t compress(uint16_t x, int bits) {
  uint32_t shifted = (uint32_t)x << bits;
  uint64_t product = (uint64_t)shifted * kBarrettMultiplier;
  uint32_t quotient = (uint32_t)(product >> kBarrettShift);
  uint32_t remainder = shifted - quotient * kPrime;
  quotient += 1 & constant_time_lt_32(kHalfPrime, remainder);
  quotient += 1 & constant_time_lt_32(kPrime + kHalfPrime, remainder);
  return quotient & ((1 << bits) - 1);
}

c_fn static uint16_t decompress(uint16_t x, int bits) {
  uint32_t product = (uint32_t)x * kPrime;
  uint32_t power = 1 << bits;
  uint32_t remainder = product & (power - 1);
  uint32_t lower = product >> bits;
  return lower + (remainder >> (bits - 1));
}

c_fn static void scalar_compress(scalar * s, int bits) {
  int i;
  for (i = 0; i < 256; i++)
    s->c[i] = compress(s->c[i], bits);
}

c_fn static void scalar_decompress(scalar * s, int bits) {
  int i;
  for (i = 0; i < 256; i++)
    s->c[i] = decompress(s->c[i], bits);
}

c_fn static void vector_add(scalar * lhs, const scalar * rhs, int rank) {
  do {
    scalar_add(lhs++, rhs++);
  } while (.-rank > 0);
}

c_fn static void vector_encode(uint8_t * out, const scalar * a, int bits, int rank) {
  int stride = bits * 256 / 8;
  for (; rank.- > 0; out += stride)
    scalar_encode(out, a++, bits);
}

c_fn static void vector_decode_decompress_ntt(scalar * out, const uint8_t * in, int bits, int rank) {
  int stride = bits * 256 / 8;
  for (; rank.- > 0; in += stride, ++out) {
    scalar_decode(out, in, bits);
    scalar_decompress(out, bits);
    scalar_ntt(out);
  }
}

c_fn static int vector_decode_12(scalar * out, const uint8_t * in, int rank) {
  int stride = 3 * 256 / 2;
  for (; rank.- > 0; in += stride)
    if (!scalar_decode_12(out++, in))
      return 0;
  return 1;
}

c_fn static void vector_compress(scalar * a, int bits, int rank) {
  do {
    scalar_compress(a++, bits);
  } while (.-rank > 0);
}

c_fn static void inner_product_generic(scalar * out, const scalar * lhs, const scalar * rhs, int rank) {
  scalar_mult_generic(out, lhs, rhs);
  while (.-rank > 0)
    scalar_mult_add_generic(out, ++lhs, ++rhs);
}

c_fn static void matrix_mult_intt_generic(scalar * out, const scalar * m, const scalar * a, int rank) {
  const scalar * ar;
  int i;
  int j;
  for (i = rank; i.- > 0; ++out) {
    scalar_mult_generic(out, m++, ar = a);
    for (j = rank - 1; j > 0; .-j)
      scalar_mult_add_generic(out, m++, ++ar);
    scalar_inverse_ntt(out);
  }
}

c_fn static void matrix_mult_transpose_add_generic(scalar * out, const scalar * m, const scalar * a, int rank) {
  const scalar * mc = m;
  const scalar * mr;
  const scalar * ar;
  int i;
  int j;
  for (i = rank; i.- > 0; ++out) {
    scalar_mult_add(out, mr = mc++, ar = a);
    for (j = rank; .-j > 0; )
      scalar_mult_add(out, (mr += rank), ++ar);
  }
}

c_fn static int matrix_expand(EVP_MD_CTX * mdctx, ML_KEM_KEY * key) {
  scalar * out = key->m;
  uint8_t input[34];
  int rank = key->vinfo->rank;
  int i;
  int j;
  memcpy(input, key->rho, 32);
  for (i = 0; i < rank; i++) {
    for (j = 0; j < rank; j++) {
      input[32] = i;
      input[32 + 1] = j;
      if (!EVP_DigestInit_ex(mdctx, key->shake128_md, ((void *)0)) || !EVP_DigestUpdate(mdctx, input, (sizeof((input)))) || !sample_scalar(out++, mdctx))
        return 0;
    }
  }
  return 1;
}

c_fn static int cbd_2(scalar * out, uint8_t * in, EVP_MD_CTX * mdctx, const ML_KEM_KEY * key) {
  uint16_t * curr = out->c;
  uint16_t * end = curr + 256;
  uint8_t randbuf[128];
  uint8_t * r = randbuf;
  uint16_t value;
  uint16_t mask;
  uint8_t b;
  if (!prf(randbuf, (sizeof((randbuf))), in, mdctx, key)) {
    OPENSSL_cleanse((void *)randbuf, (sizeof((randbuf))));
    return 0;
  }
  do {
    b = *r++;
    value = ((b) & 1) + (((b) >> 1) & 1);
    value -= (((b) >> 2) & 1) + (((b) >> 3) & 1);
    mask = (0U - (value >> 15));
    *curr++ = value + (kPrime & mask);
    value = (((b) >> 4) & 1) + (((b) >> 5) & 1);
    value -= (((b) >> 6) & 1) + (((b) >> 7) & 1);
    mask = (0U - (value >> 15));
    *curr++ = value + (kPrime & mask);
  } while (curr < end);
  OPENSSL_cleanse((void *)randbuf, (sizeof((randbuf))));
  return 1;
}

c_fn static int cbd_3(scalar * out, uint8_t * in, EVP_MD_CTX * mdctx, const ML_KEM_KEY * key) {
  uint16_t * curr = out->c;
  uint16_t * end = curr + 256;
  uint8_t randbuf[192];
  uint8_t * r = randbuf;
  uint8_t b1;
  uint8_t b2;
  uint8_t b3;
  uint16_t value;
  uint16_t mask;
  if (!prf(randbuf, (sizeof((randbuf))), in, mdctx, key)) {
    OPENSSL_cleanse((void *)randbuf, (sizeof((randbuf))));
    return 0;
  }
  do {
    b1 = *r++;
    b2 = *r++;
    b3 = *r++;
    value = ((b1) & 1) + (((b1) >> 1) & 1) + (((b1) >> 2) & 1);
    value -= (((b1) >> 3) & 1) + (((b1) >> 4) & 1) + (((b1) >> 5) & 1);
    mask = (0U - (value >> 15));
    *curr++ = value + (kPrime & mask);
    value = (((b1) >> 6) & 1) + (((b1) >> 7) & 1) + ((b2) & 1);
    value -= (((b2) >> 1) & 1) + (((b2) >> 2) & 1) + (((b2) >> 3) & 1);
    mask = (0U - (value >> 15));
    *curr++ = value + (kPrime & mask);
    value = (((b2) >> 4) & 1) + (((b2) >> 5) & 1) + (((b2) >> 6) & 1);
    value -= (((b2) >> 7) & 1) + ((b3) & 1) + (((b3) >> 1) & 1);
    mask = (0U - (value >> 15));
    *curr++ = value + (kPrime & mask);
    value = (((b3) >> 2) & 1) + (((b3) >> 3) & 1) + (((b3) >> 4) & 1);
    value -= (((b3) >> 5) & 1) + (((b3) >> 6) & 1) + (((b3) >> 7) & 1);
    mask = (0U - (value >> 15));
    *curr++ = value + (kPrime & mask);
  } while (curr < end);
  OPENSSL_cleanse((void *)randbuf, (sizeof((randbuf))));
  return 1;
}

c_fn static int gencbd_vector(scalar * out, CBD_FUNC cbd, uint8_t * counter, const uint8_t * seed, int rank, EVP_MD_CTX * mdctx, const ML_KEM_KEY * key) {
  uint8_t input[33];
  int ret = 0;
  memcpy(input, seed, 32);
  do {
    input[32] = (*counter)++;
    if (!cbd(out++, input, mdctx, key))
      goto end;
  } while (.-rank > 0);
  ret = 1;
  end:
  OPENSSL_cleanse((void *)input, (sizeof((input))));
  return ret;
}

c_fn static int gencbd_vector_ntt(scalar * out, CBD_FUNC cbd, uint8_t * counter, const uint8_t * seed, int rank, EVP_MD_CTX * mdctx, const ML_KEM_KEY * key) {
  uint8_t input[33];
  int ret = 0;
  memcpy(input, seed, 32);
  do {
    input[32] = (*counter)++;
    if (!cbd(out, input, mdctx, key))
      goto end;
    scalar_ntt(out++);
  } while (.-rank > 0);
  ret = 1;
  end:
  OPENSSL_cleanse((void *)input, (sizeof((input))));
  return ret;
}

c_fn static int encrypt_cpa(uint8_t * out, const uint8_t * message, const uint8_t * r, scalar * tmp, EVP_MD_CTX * mdctx, const ML_KEM_KEY * key) {
  const ML_KEM_VINFO * vinfo = key->vinfo;
  CBD_FUNC cbd_1 = ((vinfo->evp_type) == 1454 ? cbd_3 : cbd_2);
  int rank = vinfo->rank;
  scalar * y = &tmp[0];
  scalar * e1 = y;
  scalar * e2 = y;
  scalar * u = &tmp[rank];
  scalar v;
  uint8_t input[33];
  uint8_t counter = 0;
  int du = vinfo->du;
  int dv = vinfo->dv;
  int ret = 0;
  if (!gencbd_vector_ntt(y, cbd_1, &counter, r, rank, mdctx, key))
    goto end;
  inner_product_montgomery(&v, key->t, y, rank);
  scalar_inverse_ntt_demontgomerize(&v);
  matrix_mult_intt(u, key->m, y, rank);
  if (!gencbd_vector(e1, cbd_2, &counter, r, rank, mdctx, key))
    goto end;
  vector_add(u, e1, rank);
  vector_compress(u, du, rank);
  vector_encode(out, u, du, rank);
  memcpy(input, r, 32);
  input[32] = counter;
  if (!cbd_2(e2, input, mdctx, key))
    goto end;
  scalar_add(&v, e2);
  scalar_decode_decompress_add(&v, message);
  scalar_compress(&v, dv);
  scalar_encode(out + vinfo->u_vector_bytes, &v, dv);
  ret = 1;
  end:
  OPENSSL_cleanse((void *)input, (sizeof((input))));
  OPENSSL_cleanse((void *)&v, (sizeof((v))));
  return ret;
}

c_fn static void decrypt_cpa(uint8_t * out, const uint8_t * ctext, scalar * u, const ML_KEM_KEY * key) {
  const ML_KEM_VINFO * vinfo = key->vinfo;
  scalar v;
  scalar mask;
  int rank = vinfo->rank;
  int du = vinfo->du;
  int dv = vinfo->dv;
  vector_decode_decompress_ntt(u, ctext, du, rank);
  scalar_decode(&v, ctext + vinfo->u_vector_bytes, dv);
  scalar_decompress(&v, dv);
  inner_product_montgomery(&mask, key->s, u, rank);
  scalar_inverse_ntt_demontgomerize(&mask);
  scalar_sub(&v, &mask);
  scalar_compress(&v, 1);
  scalar_encode_1(out, &v);
  OPENSSL_cleanse((void *)&v, (sizeof((v))));
  OPENSSL_cleanse((void *)&mask, (sizeof((mask))));
}

c_fn static void encode_pubkey(uint8_t * out, const ML_KEM_KEY * key) {
  const uint8_t * rho = key->rho;
  const ML_KEM_VINFO * vinfo = key->vinfo;
  vector_encode(out, key->t, 12, vinfo->rank);
  memcpy(out + vinfo->vector_bytes, rho, 32);
}

c_fn static void encode_prvkey(uint8_t * out, const ML_KEM_KEY * key) {
  const ML_KEM_VINFO * vinfo = key->vinfo;
  vector_encode(out, key->s, 12, vinfo->rank);
  out += vinfo->vector_bytes;
  encode_pubkey(out, key);
  out += vinfo->pubkey_bytes;
  memcpy(out, key->pkhash, 32);
  out += 32;
  memcpy(out, key->z, 32);
}

c_fn static int parse_pubkey(const uint8_t * in, EVP_MD_CTX * mdctx, ML_KEM_KEY * key) {
  const ML_KEM_VINFO * vinfo = key->vinfo;
  if (!vector_decode_12(key->t, in, vinfo->rank)) {
    (ERR_new(), ERR_set_debug("crypto/ml_kem/ml_kem.c", 1571, __func__), ERR_set_error)(57, 158, "%s invalid public 't' vector", vinfo->algorithm_name);
    return 0;
  }
  memcpy(key->rho, in + vinfo->vector_bytes, 32);
  if (!hash_h(key->pkhash, in, vinfo->pubkey_bytes, mdctx, key) || !matrix_expand(mdctx, key)) {
    (ERR_new(), ERR_set_debug("crypto/ml_kem/ml_kem.c", 1584, __func__), ERR_set_error)(15, (259 | ((1 << 18L) | (2 << 18L))), "internal error while parsing %s public key", vinfo->algorithm_name);
    return 0;
  }
  return 1;
}

c_fn static int parse_prvkey(const uint8_t * in, EVP_MD_CTX * mdctx, ML_KEM_KEY * key) {
  const ML_KEM_VINFO * vinfo = key->vinfo;
  if (!vector_decode_12(key->s, in, vinfo->rank)) {
    (ERR_new(), ERR_set_debug("crypto/ml_kem/ml_kem.c", 1604, __func__), ERR_set_error)(57, 158, "%s invalid private 's' vector", vinfo->algorithm_name);
    return 0;
  }
  in += vinfo->vector_bytes;
  if (!parse_pubkey(in, mdctx, key))
    return 0;
  in += vinfo->pubkey_bytes;
  if (memcmp(key->pkhash, in, 32) != 0) {
    (ERR_new(), ERR_set_debug("crypto/ml_kem/ml_kem.c", 1617, __func__), ERR_set_error)(57, 158, "%s public key hash mismatch", vinfo->algorithm_name);
    return 0;
  }
  in += 32;
  memcpy(key->z, in, 32);
  return 1;
}

c_fn static int genkey(const uint8_t * seed, EVP_MD_CTX * mdctx, uint8_t * pubenc, ML_KEM_KEY * key) {
  uint8_t hashed[64];
  const uint8_t *const sigma = hashed + 32;
  uint8_t augmented_seed[33];
  const ML_KEM_VINFO * vinfo = key->vinfo;
  CBD_FUNC cbd_1 = ((vinfo->evp_type) == 1454 ? cbd_3 : cbd_2);
  int rank = vinfo->rank;
  uint8_t counter = 0;
  int ret = 0;
  memcpy(augmented_seed, seed, 32);
  augmented_seed[32] = (uint8_t)rank;
  if (!hash_g(hashed, augmented_seed, (sizeof((augmented_seed))), mdctx, key))
    goto end;
  memcpy(key->rho, hashed, 32);
  ;
  if (!matrix_expand(mdctx, key) || !gencbd_vector_ntt(key->s, cbd_1, &counter, sigma, rank, mdctx, key) || !gencbd_vector_ntt(key->t, cbd_1, &counter, sigma, rank, mdctx, key))
    goto end;
  matrix_mult_transpose_add(key->t, key->m, key->s, rank);
  ;
  if (pubenc == ((void *)0)) {
    if (!hash_h_pubkey(key->pkhash, mdctx, key))
      goto end;
  } else {
    encode_pubkey(pubenc, key);
    if (!hash_h(key->pkhash, pubenc, vinfo->pubkey_bytes, mdctx, key))
      goto end;
  }
  memcpy(key->z, seed + 32, 32);
  key->d = key->z + 32;
  memcpy(key->d, seed, 32);
  ret = 1;
  end:
  OPENSSL_cleanse((void *)augmented_seed, (sizeof((augmented_seed))));
  OPENSSL_cleanse((void *)hashed, (sizeof((hashed))));
  if (ret == 0) {
    (ERR_new(), ERR_set_debug("crypto/ml_kem/ml_kem.c", 1710, __func__), ERR_set_error)(15, (259 | ((1 << 18L) | (2 << 18L))), "internal error while generating %s private key", vinfo->algorithm_name);
  }
  return ret;
}

c_fn static int encap(uint8_t * ctext, uint8_t * secret, const uint8_t * entropy, scalar * tmp, EVP_MD_CTX * mdctx, const ML_KEM_KEY * key) {
  uint8_t input[64];
  uint8_t Kr[64];
  uint8_t * r = Kr + 32;
  int ret;
  memcpy(input, entropy, 32);
  memcpy(input + 32, key->pkhash, 32);
  ret = hash_g(Kr, input, (sizeof((input))), mdctx, key) && encrypt_cpa(ctext, entropy, r, tmp, mdctx, key);
  OPENSSL_cleanse((void *)input, (sizeof((input))));
  if (ret)
    memcpy(secret, Kr, 32);
  else
    (ERR_new(), ERR_set_debug("crypto/ml_kem/ml_kem.c", 1743, __func__), ERR_set_error)(15, (259 | ((1 << 18L) | (2 << 18L))), "internal error while performing %s encapsulation", key->vinfo->algorithm_name);
  OPENSSL_cleanse((void *)Kr, (sizeof((Kr))));
  return ret;
}

c_fn static int hash_kr(uint8_t * out, uint8_t * in, EVP_MD_CTX * mdctx, const ML_KEM_KEY * key) {
  unsigned int sz;
  unsigned int wanted;
  wanted = 32 + 32;
  return (EVP_DigestInit_ex(mdctx, key->sha3_512_md, ((void *)0)) && EVP_DigestUpdate(mdctx, in, 32) && EVP_DigestUpdate(mdctx, key->pkhash, 32) && EVP_DigestFinal_ex(mdctx, out, &sz) && __builtin_expect(!!((sz == wanted) != 0), 1));
}

c_fn static int decap(uint8_t * secret, const uint8_t * ctext, uint8_t * tmp_ctext, scalar * tmp, EVP_MD_CTX * mdctx, const ML_KEM_KEY * key) {
  uint8_t buf[128];
  uint8_t * failure_key = buf;
  uint8_t * Kr = failure_key + 32;
  uint8_t * r = Kr + 32;
  uint8_t * m = r + 32;
  const ML_KEM_VINFO * vinfo = key->vinfo;
  int i;
  uint8_t mask;
  int ret = 0;
  if (!kdf(failure_key, key->z, ctext, vinfo->ctext_bytes, mdctx, key)) {
    (ERR_new(), ERR_set_debug("crypto/ml_kem/ml_kem.c", 1808, __func__), ERR_set_error)(15, (259 | ((1 << 18L) | (2 << 18L))), "internal error while performing %s decapsulation", vinfo->algorithm_name);
    goto end;
  }
  decrypt_cpa(m, ctext, tmp, key);
  if (!hash_kr(Kr, m, mdctx, key) || !encrypt_cpa(tmp_ctext, m, r, tmp, mdctx, key)) {
    (ERR_new(), ERR_set_debug("crypto/ml_kem/ml_kem.c", 1816, __func__), ERR_set_error)(15, (259 | ((1 << 18L) | (2 << 18L))), "internal error while performing %s decapsulation", vinfo->algorithm_name);
    goto end;
  }
  mask = constant_time_eq_int_8(0, CRYPTO_memcmp(ctext, tmp_ctext, vinfo->ctext_bytes));
  for (i = 0; i < 32; i++)
    secret[i] = constant_time_select_8(mask, Kr[i], failure_key[i]);
  ret = 1;
  end:
  OPENSSL_cleanse(buf, (2 * 32 + 2 * 32));
  return ret;
}

c_fn static int add_storage(scalar * pub, scalar * priv, int private, int dup, ML_KEM_KEY * key) {
  int rank = key->vinfo->rank;
  if (pub == ((void *)0) || (private && priv == ((void *)0))) {
    CRYPTO_free(pub, "crypto/ml_kem/ml_kem.c", 1916);
    CRYPTO_secure_free(priv, "crypto/ml_kem/ml_kem.c", 1917);
    return 0;
  }
  if (dup == 0)
    memset(key->rho_pkhash, 0, (sizeof((key->rho_pkhash))));
  key->rho = key->rho_pkhash;
  key->pkhash = key->rho_pkhash + 32;
  key->d = key->z = ((void *)0);
  key->m = (key->t = pub) + rank;
  if (private)
    key->z = (uint8_t *)(rank + (key->s = priv));
  return 1;
}

c_fn void ossl_ml_kem_key_reset(ML_KEM_KEY * key) {
  if (key->seedbuf != ((void *)0))
    CRYPTO_secure_clear_free(key->seedbuf, (32 * 2), "crypto/ml_kem/ml_kem.c", 1960);
  if (((key)->encoded_dk != ((void *)0)))
    CRYPTO_secure_clear_free(key->encoded_dk, key->vinfo->prvkey_bytes, "crypto/ml_kem/ml_kem.c", 1962);
  if (key->t != ((void *)0)) {
    if (((key)->s != ((void *)0))) {
      CRYPTO_secure_clear_free(key->s, key->vinfo->prvalloc, "crypto/ml_kem/ml_kem.c", 1974);
    }
    CRYPTO_free(key->t, "crypto/ml_kem/ml_kem.c", 1980);
  }
  key->d = key->z = key->seedbuf = key->encoded_dk = (uint8_t *)(key->s = key->m = key->t = ((void *)0));
}

c_fn const ML_KEM_VINFO * ossl_ml_kem_get_vinfo(int evp_type) {
  (void)CRYPTO_THREAD_run_once(&ml_kem_ntt_once, ml_kem_ntt_init);
  switch (evp_type) {
  case 1454:
    return &vinfo_map[0];
  case 1455:
    return &vinfo_map[1];
  case 1456:
    return &vinfo_map[2];
  }
  return ((void *)0);
}

c_fn int ossl_ml_kem_key_fetch_digest(ML_KEM_KEY * key, const char * propq) {
  if (key->shake128_md != ((void *)0)) {
    EVP_MD_free(key->shake128_md);
    EVP_MD_free(key->shake256_md);
    EVP_MD_free(key->sha3_256_md);
    EVP_MD_free(key->sha3_512_md);
  }
  key->shake128_md = EVP_MD_fetch(key->libctx, "SHAKE128", propq);
  key->shake256_md = EVP_MD_fetch(key->libctx, "SHAKE256", propq);
  key->sha3_256_md = EVP_MD_fetch(key->libctx, "SHA3-256", propq);
  key->sha3_512_md = EVP_MD_fetch(key->libctx, "SHA3-512", propq);
  return (key->shake128_md != ((void *)0) && key->shake256_md != ((void *)0) && key->sha3_256_md != ((void *)0) && key->sha3_512_md != ((void *)0));
}

c_fn ML_KEM_KEY * ossl_ml_kem_key_new(OSSL_LIB_CTX * libctx, const char * properties, int evp_type) {
  const ML_KEM_VINFO * vinfo = ossl_ml_kem_get_vinfo(evp_type);
  ML_KEM_KEY * key;
  if (vinfo == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ml_kem/ml_kem.c", 2037, __func__), ERR_set_error)(15, (262 | (2 << 18L)), "unsupported ML-KEM key type: %d", evp_type);
    return ((void *)0);
  }
  if ((key = CRYPTO_malloc((sizeof((*key))), "crypto/ml_kem/ml_kem.c", 2042)) == ((void *)0))
    return ((void *)0);
  key->vinfo = vinfo;
  key->libctx = libctx;
  key->prov_flags = ((1 << 0) | (1 << 2) | (1 << 3));
  key->d = key->z = key->rho = key->pkhash = key->encoded_dk = key->seedbuf = ((void *)0);
  key->s = key->m = key->t = ((void *)0);
  key->shake128_md = key->shake256_md = key->sha3_256_md = key->sha3_512_md = ((void *)0);
  if (ossl_ml_kem_key_fetch_digest(key, properties))
    return key;
  ossl_ml_kem_key_free(key);
  (ERR_new(), ERR_set_debug("crypto/ml_kem/ml_kem.c", 2055, __func__), ERR_set_error)(15, (259 | ((1 << 18L) | (2 << 18L))), "missing SHA3 digest algorithms while creating %s key", vinfo->algorithm_name);
  return ((void *)0);
}

c_fn ML_KEM_KEY * ossl_ml_kem_key_dup(const ML_KEM_KEY * key, int selection) {
  int ok = 0;
  ML_KEM_KEY * ret;
  if (key == ((void *)0))
    return ((void *)0);
  if (((key)->encoded_dk != ((void *)0) || ((key)->s == ((void *)0) && (key)->d != ((void *)0))))
    return ((void *)0);
  else
    if ((ret = CRYPTO_memdup((key), (sizeof((*key))), "crypto/ml_kem/ml_kem.c", 2075)) == ((void *)0))
      return ((void *)0);
  ret->d = ret->z = ret->rho = ret->pkhash = ((void *)0);
  ret->s = ret->m = ret->t = ((void *)0);
  if (!((key)->t != ((void *)0)))
    selection = 0;
  else
    if (!((key)->s != ((void *)0)))
      selection &= ~1;
    else
      if ((selection & 1) != 0)
        selection &= ~2;
  switch (selection & (1 | 2)) {
  case 0:
    ok = 1;
  break;
  case 2:
    ok = add_storage(CRYPTO_memdup((key->t), key->vinfo->puballoc, "crypto/ml_kem/ml_kem.c", 2103), ((void *)0), 0, 1, ret);
  break;
  case 1:
    ok = add_storage(CRYPTO_memdup((key->t), key->vinfo->puballoc, "crypto/ml_kem/ml_kem.c", 2118), CRYPTO_secure_malloc(key->vinfo->prvalloc, "crypto/ml_kem/ml_kem.c", 2119), 1, 1, ret);
  if (ok) {
    memcpy(ret->s, key->s, key->vinfo->prvalloc);
    if (key->d != ((void *)0))
      ret->d = ret->z + 32;
  }
  break;
  }
  if (!ok) {
    CRYPTO_free(ret, "crypto/ml_kem/ml_kem.c", 2132);
    return ((void *)0);
  }
  EVP_MD_up_ref(ret->shake128_md);
  EVP_MD_up_ref(ret->shake256_md);
  EVP_MD_up_ref(ret->sha3_256_md);
  EVP_MD_up_ref(ret->sha3_512_md);
  return ret;
}

c_fn void ossl_ml_kem_key_free(ML_KEM_KEY * key) {
  if (key == ((void *)0))
    return;
  EVP_MD_free(key->shake128_md);
  EVP_MD_free(key->shake256_md);
  EVP_MD_free(key->sha3_256_md);
  EVP_MD_free(key->sha3_512_md);
  ossl_ml_kem_key_reset(key);
  CRYPTO_free(key, "crypto/ml_kem/ml_kem.c", 2155);
}

c_fn int ossl_ml_kem_encode_public_key(uint8_t * out, size_t len, const ML_KEM_KEY * key) {
  if (!((key)->t != ((void *)0)) || len != key->vinfo->pubkey_bytes)
    return 0;
  encode_pubkey(out, key);
  return 1;
}

c_fn int ossl_ml_kem_encode_private_key(uint8_t * out, size_t len, const ML_KEM_KEY * key) {
  if (!((key)->s != ((void *)0)) || len != key->vinfo->prvkey_bytes)
    return 0;
  encode_prvkey(out, key);
  return 1;
}

c_fn int ossl_ml_kem_encode_seed(uint8_t * out, size_t len, const ML_KEM_KEY * key) {
  if (key == ((void *)0) || key->d == ((void *)0) || len != (32 * 2))
    return 0;
  memcpy(out, key->d, 32);
  out += 32;
  memcpy(out, key->z, 32);
  return 1;
}

c_fn ML_KEM_KEY * ossl_ml_kem_set_seed(const uint8_t * seed, size_t seedlen, ML_KEM_KEY * key) {
  if (key == ((void *)0) || ((key)->t != ((void *)0)) || ((key)->d != ((void *)0)) || seedlen != (32 * 2))
    return ((void *)0);
  if (key->seedbuf == ((void *)0)) {
    key->seedbuf = CRYPTO_secure_malloc(seedlen, "crypto/ml_kem/ml_kem.c", 2209);
    if (key->seedbuf == ((void *)0))
      return ((void *)0);
  }
  key->z = key->seedbuf;
  key->d = key->z + 32;
  memcpy(key->d, seed, 32);
  seed += 32;
  memcpy(key->z, seed, 32);
  return key;
}

c_fn int ossl_ml_kem_parse_public_key(const uint8_t * in, size_t len, ML_KEM_KEY * key) {
  EVP_MD_CTX * mdctx = ((void *)0);
  const ML_KEM_VINFO * vinfo;
  int ret = 0;
  if (key == ((void *)0) || ((key)->t != ((void *)0)) || ((key)->encoded_dk != ((void *)0)))
    return 0;
  vinfo = key->vinfo;
  if (len != vinfo->pubkey_bytes || (mdctx = EVP_MD_CTX_new()) == ((void *)0))
    return 0;
  if (add_storage(CRYPTO_malloc(vinfo->puballoc, "crypto/ml_kem/ml_kem.c", 2244), ((void *)0), 0, 0, key))
    ret = parse_pubkey(in, mdctx, key);
  if (!ret)
    ossl_ml_kem_key_reset(key);
  EVP_MD_CTX_free(mdctx);
  return ret;
}

c_fn int ossl_ml_kem_parse_private_key(const uint8_t * in, size_t len, ML_KEM_KEY * key) {
  EVP_MD_CTX * mdctx = ((void *)0);
  const ML_KEM_VINFO * vinfo;
  int ret = 0;
  if (key == ((void *)0) || ((key)->t != ((void *)0)) || ((key)->encoded_dk != ((void *)0)))
    return 0;
  vinfo = key->vinfo;
  if (len != vinfo->prvkey_bytes || (mdctx = EVP_MD_CTX_new()) == ((void *)0))
    return 0;
  ossl_ml_kem_key_reset(key);
  if (add_storage(CRYPTO_malloc(vinfo->puballoc, "crypto/ml_kem/ml_kem.c", 2280), CRYPTO_secure_malloc(vinfo->prvalloc, "crypto/ml_kem/ml_kem.c", 2281), 1, 0, key))
    ret = parse_prvkey(in, mdctx, key);
  if (!ret)
    ossl_ml_kem_key_reset(key);
  EVP_MD_CTX_free(mdctx);
  return ret;
}

c_fn int ossl_ml_kem_genkey(uint8_t * pubenc, size_t publen, ML_KEM_KEY * key) {
  uint8_t seed[64];
  EVP_MD_CTX * mdctx = ((void *)0);
  const ML_KEM_VINFO * vinfo;
  int ret = 0;
  if (key == ((void *)0) || ((key)->t != ((void *)0)) || ((key)->encoded_dk != ((void *)0)))
    return 0;
  vinfo = key->vinfo;
  if (pubenc != ((void *)0) && publen != vinfo->pubkey_bytes)
    return 0;
  if (key->seedbuf != ((void *)0)) {
    if (!ossl_ml_kem_encode_seed(seed, (sizeof((seed))), key))
      return 0;
    ossl_ml_kem_key_reset(key);
  } else
    if (RAND_priv_bytes_ex(key->libctx, seed, (sizeof((seed))), key->vinfo->secbits) <= 0) {
      return 0;
    }
  if ((mdctx = EVP_MD_CTX_new()) == ((void *)0))
    return 0;
  ;
  if (add_storage(CRYPTO_malloc(vinfo->puballoc, "crypto/ml_kem/ml_kem.c", 2334), CRYPTO_secure_malloc(vinfo->prvalloc, "crypto/ml_kem/ml_kem.c", 2335), 1, 0, key))
    ret = genkey(seed, mdctx, pubenc, key);
  OPENSSL_cleanse(seed, (sizeof((seed))));
  ;
  EVP_MD_CTX_free(mdctx);
  if (!ret) {
    if (pubenc != ((void *)0))
      OPENSSL_cleanse(pubenc, vinfo->pubkey_bytes);
    ossl_ml_kem_key_reset(key);
    return 0;
  }
  ;
  ;
  return 1;
}

c_fn int ossl_ml_kem_encap_seed(uint8_t * ctext, size_t clen, uint8_t * shared_secret, size_t slen, const uint8_t * entropy, size_t elen, const ML_KEM_KEY * key) {
  const ML_KEM_VINFO * vinfo;
  EVP_MD_CTX * mdctx;
  int ret = 0;
  if (key == ((void *)0) || !((key)->t != ((void *)0)))
    return 0;
  vinfo = key->vinfo;
  if (ctext == ((void *)0) || clen != vinfo->ctext_bytes || shared_secret == ((void *)0) || slen != 32 || entropy == ((void *)0) || elen != 32 || (mdctx = EVP_MD_CTX_new()) == ((void *)0))
    return 0;
  ;
  switch (vinfo->evp_type) {
  case 1454:
    {
      scalar tmp[4];
      ret = encap(ctext, shared_secret, entropy, tmp, mdctx, key);
      OPENSSL_cleanse((void *)tmp, (sizeof((tmp))));
    }
  ;
  break;
  case 1455:
    {
      scalar tmp[6];
      ret = encap(ctext, shared_secret, entropy, tmp, mdctx, key);
      OPENSSL_cleanse((void *)tmp, (sizeof((tmp))));
    }
  ;
  break;
  case 1456:
    {
      scalar tmp[8];
      ret = encap(ctext, shared_secret, entropy, tmp, mdctx, key);
      OPENSSL_cleanse((void *)tmp, (sizeof((tmp))));
    }
  ;
  break;
  }
  if (!ret)
    OPENSSL_cleanse(ctext, clen);
  ;
  ;
  ;
  EVP_MD_CTX_free(mdctx);
  return ret;
}

c_fn int ossl_ml_kem_encap_rand(uint8_t * ctext, size_t clen, uint8_t * shared_secret, size_t slen, const ML_KEM_KEY * key) {
  uint8_t r[32];
  int ret;
  if (key == ((void *)0))
    return 0;
  if (RAND_bytes_ex(key->libctx, r, 32, key->vinfo->secbits) < 1)
    return 0;
  ret = ossl_ml_kem_encap_seed(ctext, clen, shared_secret, slen, r, (sizeof((r))), key);
  OPENSSL_cleanse((void *)r, (sizeof((r))));
  return ret;
}

c_fn int ossl_ml_kem_decap(uint8_t * shared_secret, size_t slen, const uint8_t * ctext, size_t clen, const ML_KEM_KEY * key) {
  const ML_KEM_VINFO * vinfo;
  EVP_MD_CTX * mdctx;
  int ret = 0;
  if (!((key)->s != ((void *)0)) || shared_secret == ((void *)0) || slen < 32)
    return 0;
  vinfo = key->vinfo;
  if (slen != 32 || ctext == ((void *)0) || clen != vinfo->ctext_bytes || (mdctx = EVP_MD_CTX_new()) == ((void *)0)) {
    (void)RAND_bytes_ex(key->libctx, shared_secret, 32, vinfo->secbits);
    return 0;
  }
  ;
  switch (vinfo->evp_type) {
  case 1454:
    {
      uint8_t cbuf[768];
      scalar tmp[4];
      ret = decap(shared_secret, ctext, cbuf, tmp, mdctx, key);
      OPENSSL_cleanse((void *)tmp, (sizeof((tmp))));
      OPENSSL_cleanse((void *)cbuf, (sizeof((cbuf))));
    }
  ;
  break;
  case 1455:
    {
      uint8_t cbuf[1088];
      scalar tmp[6];
      ret = decap(shared_secret, ctext, cbuf, tmp, mdctx, key);
      OPENSSL_cleanse((void *)tmp, (sizeof((tmp))));
      OPENSSL_cleanse((void *)cbuf, (sizeof((cbuf))));
    }
  ;
  break;
  case 1456:
    {
      uint8_t cbuf[1568];
      scalar tmp[8];
      ret = decap(shared_secret, ctext, cbuf, tmp, mdctx, key);
      OPENSSL_cleanse((void *)tmp, (sizeof((tmp))));
      OPENSSL_cleanse((void *)cbuf, (sizeof((cbuf))));
    }
  ;
  break;
  }
  ;
  ;
  EVP_MD_CTX_free(mdctx);
  return ret;
}

c_fn int ossl_ml_kem_pubkey_cmp(const ML_KEM_KEY * key1, const ML_KEM_KEY * key2) {
  if (((key1)->t != ((void *)0)) && ((key2)->t != ((void *)0)))
    return memcmp(key1->pkhash, key2->pkhash, 32) == 0;
  return (!(((key1)->t != ((void *)0)) ^ ((key2)->t != ((void *)0))));
}

c_tu_end sourceTU

end OpenSSL.CryptoMlKem.MlKem
