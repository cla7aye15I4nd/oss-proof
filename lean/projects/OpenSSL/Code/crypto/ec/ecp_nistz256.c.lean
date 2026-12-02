import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcpNistz256

open C99

c_tu_begin sourceTU "crypto/ec/ecp_nistz256.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef __int32_t int32_t;

c_typedef __uint32_t uint32_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct ec_key_method_st;

c_typedef struct ec_key_method_st EC_KEY_METHOD;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_pp "void * CRYPTO_aligned_alloc_array(size_t, size_t, size_t, void **, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_aligned_alloc_array(size_t num, size_t size, size_t align, void * * freeptr, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto int BN_nnmod(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto void BN_free(BIGNUM * a);

c_proto BN_MONT_CTX * BN_MONT_CTX_new(void);

c_proto int BN_to_montgomery(BIGNUM * r, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto void BN_MONT_CTX_free(BN_MONT_CTX * mont);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto int bn_get_top(const BIGNUM * a);

c_proto int bn_copy_words(BN_ULONG * out, const BIGNUM * in, int size);

c_proto BN_ULONG * bn_get_words(const BIGNUM * a);

c_proto int bn_set_words(BIGNUM * a, const BN_ULONG * words, int num_words);

c_proto int ossl_bn_mont_ctx_set(BN_MONT_CTX * ctx, const BIGNUM * modulus, int ri, const unsigned char * rr, int rrlen, uint32_t nlo, uint32_t nhi);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_fwd struct ec_method_st;

c_typedef struct ec_method_st EC_METHOD;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto const EC_POINT * EC_GROUP_get0_generator(const EC_GROUP * group);

c_proto const BIGNUM * EC_GROUP_get0_order(const EC_GROUP * group);

c_proto size_t EC_GROUP_set_seed(EC_GROUP * arg0, const unsigned char * arg1, size_t len);

c_proto EC_POINT * EC_POINT_new(const EC_GROUP * group);

c_proto void EC_POINT_free(EC_POINT * point);

c_proto int EC_POINT_copy(EC_POINT * dst, const EC_POINT * src);

c_proto int EC_POINT_set_affine_coordinates(const EC_GROUP * group, EC_POINT * p, const BIGNUM * x, const BIGNUM * y, BN_CTX * ctx);

c_proto int EC_POINT_add(const EC_GROUP * group, EC_POINT * r, const EC_POINT * a, const EC_POINT * b, BN_CTX * ctx);

c_proto int EC_POINT_dbl(const EC_GROUP * group, EC_POINT * r, const EC_POINT * a, BN_CTX * ctx);

c_proto int EC_POINT_is_at_infinity(const EC_GROUP * group, const EC_POINT * p);

c_proto int EC_POINT_cmp(const EC_GROUP * group, const EC_POINT * a, const EC_POINT * b, BN_CTX * ctx);

c_fwd struct ECDSA_SIG_st;

c_typedef struct ECDSA_SIG_st ECDSA_SIG;

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fn static inline _Bool CRYPTO_UP_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_add(&refcnt->val, 1, memory_order_relaxed) + 1;
  return 1;
}

c_fn static inline int CRYPTO_DOWN_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_sub(&refcnt->val, 1, memory_order_release) - 1;
  if (*ret == 0)
    __c11_atomic_thread_fence(memory_order_acquire);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int CRYPTO_NEW_REF(CRYPTO_REF_COUNT * refcnt, int n) {
  refcnt->val = n;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void CRYPTO_FREE_REF(CRYPTO_REF_COUNT * refcnt) {
}

c_struct ec_method_st {
  int flags;
  int field_type;
  int (*group_init)(EC_GROUP *);
  void (*group_finish)(EC_GROUP *);
  void (*group_clear_finish)(EC_GROUP *);
  int (*group_copy)(EC_GROUP *, const EC_GROUP *);
  int (*group_set_curve)(EC_GROUP *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*group_get_curve)(const EC_GROUP *, BIGNUM *, BIGNUM *, BIGNUM *, BN_CTX *);
  int (*group_get_degree)(const EC_GROUP *);
  int (*group_order_bits)(const EC_GROUP *);
  int (*group_check_discriminant)(const EC_GROUP *, BN_CTX *);
  int (*point_init)(EC_POINT *);
  void (*point_finish)(EC_POINT *);
  void (*point_clear_finish)(EC_POINT *);
  int (*point_copy)(EC_POINT *, const EC_POINT *);
  int (*point_set_to_infinity)(const EC_GROUP *, EC_POINT *);
  int (*point_set_affine_coordinates)(const EC_GROUP *, EC_POINT *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*point_get_affine_coordinates)(const EC_GROUP *, const EC_POINT *, BIGNUM *, BIGNUM *, BN_CTX *);
  int (*point_set_compressed_coordinates)(const EC_GROUP *, EC_POINT *, const BIGNUM *, int, BN_CTX *);
  size_t (*point2oct)(const EC_GROUP *, const EC_POINT *, point_conversion_form_t, unsigned char *, size_t, BN_CTX *);
  int (*oct2point)(const EC_GROUP *, EC_POINT *, const unsigned char *, size_t, BN_CTX *);
  int (*add)(const EC_GROUP *, EC_POINT *, const EC_POINT *, const EC_POINT *, BN_CTX *);
  int (*dbl)(const EC_GROUP *, EC_POINT *, const EC_POINT *, BN_CTX *);
  int (*invert)(const EC_GROUP *, EC_POINT *, BN_CTX *);
  int (*is_at_infinity)(const EC_GROUP *, const EC_POINT *);
  int (*is_on_curve)(const EC_GROUP *, const EC_POINT *, BN_CTX *);
  int (*point_cmp)(const EC_GROUP *, const EC_POINT *, const EC_POINT *, BN_CTX *);
  int (*make_affine)(const EC_GROUP *, EC_POINT *, BN_CTX *);
  int (*points_make_affine)(const EC_GROUP *, size_t, EC_POINT * *, BN_CTX *);
  int (*mul)(const EC_GROUP *, EC_POINT *, const BIGNUM *, size_t, const EC_POINT * *, const BIGNUM * *, BN_CTX *);
  int (*precompute_mult)(EC_GROUP *, BN_CTX *);
  int (*have_precompute_mult)(const EC_GROUP *);
  int (*field_mul)(const EC_GROUP *, BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_sqr)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_div)(const EC_GROUP *, BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_inv)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_encode)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_decode)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_set_to_one)(const EC_GROUP *, BIGNUM *, BN_CTX *);
  size_t (*priv2oct)(const EC_KEY *, unsigned char *, size_t);
  int (*oct2priv)(EC_KEY *, const unsigned char *, size_t);
  int (*set_private)(EC_KEY *, const BIGNUM *);
  int (*keygen)(EC_KEY *);
  int (*keycheck)(const EC_KEY *);
  int (*keygenpub)(EC_KEY *);
  int (*keycopy)(EC_KEY *, const EC_KEY *);
  void (*keyfinish)(EC_KEY *);
  int (*ecdh_compute_key)(unsigned char * *, size_t *, const EC_POINT *, const EC_KEY *);
  int (*ecdsa_sign_setup)(EC_KEY *, BN_CTX *, BIGNUM * *, BIGNUM * *);
  ECDSA_SIG * (*ecdsa_sign_sig)(const unsigned char *, int, const BIGNUM *, const BIGNUM *, EC_KEY *);
  int (*ecdsa_verify_sig)(const unsigned char *, int, const ECDSA_SIG *, EC_KEY *);
  int (*field_inverse_mod_ord)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*blind_coordinates)(const EC_GROUP *, EC_POINT *, BN_CTX *);
  int (*ladder_pre)(const EC_GROUP *, EC_POINT *, EC_POINT *, EC_POINT *, BN_CTX *);
  int (*ladder_step)(const EC_GROUP *, EC_POINT *, EC_POINT *, EC_POINT *, BN_CTX *);
  int (*ladder_post)(const EC_GROUP *, EC_POINT *, EC_POINT *, EC_POINT *, BN_CTX *);
  int (*group_full_init)(EC_GROUP *, const unsigned char *);
};

c_fwd struct nistp224_pre_comp_st;

c_typedef struct nistp224_pre_comp_st NISTP224_PRE_COMP;

c_fwd struct nistp256_pre_comp_st;

c_typedef struct nistp256_pre_comp_st NISTP256_PRE_COMP;

c_fwd struct nistp384_pre_comp_st;

c_typedef struct nistp384_pre_comp_st NISTP384_PRE_COMP;

c_fwd struct nistp521_pre_comp_st;

c_typedef struct nistp521_pre_comp_st NISTP521_PRE_COMP;

c_fwd struct nistz256_pre_comp_st;

c_typedef struct nistz256_pre_comp_st NISTZ256_PRE_COMP;

c_fwd struct ec_pre_comp_st;

c_typedef struct ec_pre_comp_st EC_PRE_COMP;

c_enum {
  PCT_none,
  PCT_nistp224,
  PCT_nistp256,
  PCT_nistp384,
  PCT_nistp521,
  PCT_nistz256,
  PCT_ec
};

c_struct ec_group_st {
  const EC_METHOD * meth;
  EC_POINT * generator;
  BIGNUM * order;
  BIGNUM * cofactor;
  int curve_name;
  int asn1_flag;
  int decoded_from_explicit_params;
  point_conversion_form_t asn1_form;
  unsigned char * seed;
  size_t seed_len;
  BIGNUM * field;
  int poly[6];
  BIGNUM * a;
  BIGNUM * b;
  int a_is_minus3;
  void * field_data1;
  void * field_data2;
  int (*field_mod_func)(BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  BN_MONT_CTX * mont_data;
  unsigned int pre_comp_type;
  union {
    NISTP224_PRE_COMP * nistp224;
    NISTP256_PRE_COMP * nistp256;
    NISTP384_PRE_COMP * nistp384;
    NISTP521_PRE_COMP * nistp521;
    NISTZ256_PRE_COMP * nistz256;
    EC_PRE_COMP * ec;
  } pre_comp;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_struct ec_key_st {
  const EC_KEY_METHOD * meth;
  int version;
  EC_GROUP * group;
  EC_POINT * pub_key;
  BIGNUM * priv_key;
  unsigned int enc_flag;
  CRYPTO_REF_COUNT references;
  int flags;
  CRYPTO_EX_DATA ex_data;
  OSSL_LIB_CTX * libctx;
  char * propq;
  size_t dirty_cnt;
};

c_struct ec_point_st {
  const EC_METHOD * meth;
  int curve_name;
  BIGNUM * X;
  BIGNUM * Y;
  BIGNUM * Z;
  int Z_is_one;
};

c_proto void EC_pre_comp_free(EC_GROUP * group);

c_proto void EC_nistz256_pre_comp_free(NISTZ256_PRE_COMP * arg0);

c_proto int ossl_ec_GFp_simple_group_set_curve(EC_GROUP * arg0, const BIGNUM * p, const BIGNUM * a, const BIGNUM * b, BN_CTX * arg4);

c_proto int ossl_ec_GFp_simple_group_get_curve(const EC_GROUP * arg0, BIGNUM * p, BIGNUM * a, BIGNUM * b, BN_CTX * arg4);

c_proto int ossl_ec_GFp_simple_group_get_degree(const EC_GROUP * arg0);

c_proto int ossl_ec_GFp_simple_group_check_discriminant(const EC_GROUP * arg0, BN_CTX * arg1);

c_proto int ossl_ec_GFp_simple_point_init(EC_POINT * arg0);

c_proto void ossl_ec_GFp_simple_point_finish(EC_POINT * arg0);

c_proto void ossl_ec_GFp_simple_point_clear_finish(EC_POINT * arg0);

c_proto int ossl_ec_GFp_simple_point_copy(EC_POINT * arg0, const EC_POINT * arg1);

c_proto int ossl_ec_GFp_simple_point_set_to_infinity(const EC_GROUP * arg0, EC_POINT * arg1);

c_proto int ossl_ec_GFp_simple_point_set_affine_coordinates(const EC_GROUP * arg0, EC_POINT * arg1, const BIGNUM * x, const BIGNUM * y, BN_CTX * arg4);

c_proto int ossl_ec_GFp_simple_add(const EC_GROUP * arg0, EC_POINT * r, const EC_POINT * a, const EC_POINT * b, BN_CTX * arg4);

c_proto int ossl_ec_GFp_simple_dbl(const EC_GROUP * arg0, EC_POINT * r, const EC_POINT * a, BN_CTX * arg3);

c_proto int ossl_ec_GFp_simple_invert(const EC_GROUP * arg0, EC_POINT * arg1, BN_CTX * arg2);

c_proto int ossl_ec_GFp_simple_is_at_infinity(const EC_GROUP * arg0, const EC_POINT * arg1);

c_proto int ossl_ec_GFp_simple_is_on_curve(const EC_GROUP * arg0, const EC_POINT * arg1, BN_CTX * arg2);

c_proto int ossl_ec_GFp_simple_cmp(const EC_GROUP * arg0, const EC_POINT * a, const EC_POINT * b, BN_CTX * arg3);

c_proto int ossl_ec_GFp_simple_make_affine(const EC_GROUP * arg0, EC_POINT * arg1, BN_CTX * arg2);

c_proto int ossl_ec_GFp_simple_points_make_affine(const EC_GROUP * arg0, size_t num, EC_POINT * * arg2, BN_CTX * arg3);

c_proto int ossl_ec_GFp_mont_group_init(EC_GROUP * arg0);

c_proto int ossl_ec_GFp_mont_group_set_curve(EC_GROUP * arg0, const BIGNUM * p, const BIGNUM * a, const BIGNUM * b, BN_CTX * arg4);

c_proto void ossl_ec_GFp_mont_group_finish(EC_GROUP * arg0);

c_proto void ossl_ec_GFp_mont_group_clear_finish(EC_GROUP * arg0);

c_proto int ossl_ec_GFp_mont_group_copy(EC_GROUP * arg0, const EC_GROUP * arg1);

c_proto int ossl_ec_GFp_mont_field_mul(const EC_GROUP * arg0, BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * arg4);

c_proto int ossl_ec_GFp_mont_field_sqr(const EC_GROUP * arg0, BIGNUM * r, const BIGNUM * a, BN_CTX * arg3);

c_proto int ossl_ec_GFp_mont_field_inv(const EC_GROUP * arg0, BIGNUM * r, const BIGNUM * a, BN_CTX * arg3);

c_proto int ossl_ec_GFp_mont_field_encode(const EC_GROUP * arg0, BIGNUM * r, const BIGNUM * a, BN_CTX * arg3);

c_proto int ossl_ec_GFp_mont_field_decode(const EC_GROUP * arg0, BIGNUM * r, const BIGNUM * a, BN_CTX * arg3);

c_proto int ossl_ec_GFp_mont_field_set_to_one(const EC_GROUP * arg0, BIGNUM * r, BN_CTX * arg2);

c_proto int ossl_ec_group_simple_order_bits(const EC_GROUP * group);

c_proto size_t ossl_ec_key_simple_priv2oct(const EC_KEY * eckey, unsigned char * buf, size_t len);

c_proto int ossl_ec_key_simple_oct2priv(EC_KEY * eckey, const unsigned char * buf, size_t len);

c_proto int ossl_ec_key_simple_generate_key(EC_KEY * eckey);

c_proto int ossl_ec_key_simple_generate_public_key(EC_KEY * eckey);

c_proto int ossl_ec_key_simple_check_key(const EC_KEY * eckey);

c_struct ec_key_method_st {
  const char * name;
  int32_t flags;
  int (*init)(EC_KEY *);
  void (*finish)(EC_KEY *);
  int (*copy)(EC_KEY *, const EC_KEY *);
  int (*set_group)(EC_KEY *, const EC_GROUP *);
  int (*set_private)(EC_KEY *, const BIGNUM *);
  int (*set_public)(EC_KEY *, const EC_POINT *);
  int (*keygen)(EC_KEY *);
  int (*compute_key)(unsigned char * *, size_t *, const EC_POINT *, const EC_KEY *);
  int (*sign)(int, const unsigned char *, int, unsigned char *, unsigned int *, const BIGNUM *, const BIGNUM *, EC_KEY *);
  int (*sign_setup)(EC_KEY *, BN_CTX *, BIGNUM * *, BIGNUM * *);
  ECDSA_SIG * (*sign_sig)(const unsigned char *, int, const BIGNUM *, const BIGNUM *, EC_KEY *);
  int (*verify)(int, const unsigned char *, int, const unsigned char *, int, EC_KEY *);
  int (*verify_sig)(const unsigned char *, int, const ECDSA_SIG *, EC_KEY *);
};

c_proto int ossl_ecdh_simple_compute_key(unsigned char * * pout, size_t * poutlen, const EC_POINT * pub_key, const EC_KEY * ecdh);

c_struct ECDSA_SIG_st {
  BIGNUM * r;
  BIGNUM * s;
};

c_proto int ossl_ecdsa_simple_sign_setup(EC_KEY * eckey, BN_CTX * ctx_in, BIGNUM * * kinvp, BIGNUM * * rp);

c_proto ECDSA_SIG * ossl_ecdsa_simple_sign_sig(const unsigned char * dgst, int dgst_len, const BIGNUM * in_kinv, const BIGNUM * in_r, EC_KEY * eckey);

c_proto int ossl_ecdsa_simple_verify_sig(const unsigned char * dgst, int dgst_len, const ECDSA_SIG * sig, EC_KEY * eckey);

c_typedef struct {
  BN_ULONG X[4];
  BN_ULONG Y[4];
  BN_ULONG Z[4];
} P256_POINT;

c_typedef struct {
  BN_ULONG X[4];
  BN_ULONG Y[4];
} P256_POINT_AFFINE;

c_typedef P256_POINT_AFFINE PRECOMP256_ROW[64];

c_struct nistz256_pre_comp_st {
  const EC_GROUP * group;
  size_t w;
  PRECOMP256_ROW * precomp;
  void * precomp_storage;
  CRYPTO_REF_COUNT references;
};

c_proto void ecp_nistz256_add(BN_ULONG * res, const BN_ULONG * a, const BN_ULONG * b);

c_proto void ecp_nistz256_mul_by_2(BN_ULONG * res, const BN_ULONG * a);

c_proto void ecp_nistz256_mul_by_3(BN_ULONG * res, const BN_ULONG * a);

c_proto void ecp_nistz256_div_by_2(BN_ULONG * res, const BN_ULONG * a);

c_proto void ecp_nistz256_sub(BN_ULONG * res, const BN_ULONG * a, const BN_ULONG * b);

c_proto void ecp_nistz256_neg(BN_ULONG * res, const BN_ULONG * a);

c_proto void ecp_nistz256_mul_mont(BN_ULONG * res, const BN_ULONG * a, const BN_ULONG * b);

c_proto void ecp_nistz256_sqr_mont(BN_ULONG * res, const BN_ULONG * a);

c_proto void ecp_nistz256_from_mont(BN_ULONG * res, const BN_ULONG * in);

c_proto void ecp_nistz256_to_mont(BN_ULONG * res, const BN_ULONG * in);

c_proto void ecp_nistz256_scatter_w5(P256_POINT * val, const P256_POINT * in_t, int idx);

c_proto void ecp_nistz256_gather_w5(P256_POINT * val, const P256_POINT * in_t, int idx);

c_proto void ecp_nistz256_scatter_w7(P256_POINT_AFFINE * val, const P256_POINT_AFFINE * in_t, int idx);

c_proto void ecp_nistz256_gather_w7(P256_POINT_AFFINE * val, const P256_POINT_AFFINE * in_t, int idx);

c_global static const BN_ULONG ONE[4] = { ((BN_ULONG)0 << 32 | 1), ((BN_ULONG)4294967295U << 32 | 0), ((BN_ULONG)4294967295U << 32 | 4294967295U), ((BN_ULONG)0 << 32 | 4294967294U) };

c_proto static NISTZ256_PRE_COMP * ecp_nistz256_pre_comp_new(const EC_GROUP * group);

c_global extern const PRECOMP256_ROW ecp_nistz256_precomputed[37];

c_fn static unsigned int _booth_recode_w5(unsigned int in) {
  unsigned int s;
  unsigned int d;
  s = ~((in >> 5) - 1);
  d = (1 << 6) - in - 1;
  d = (d & s) | (in & ~s);
  d = (d >> 1) + (d & 1);
  return (d << 1) + (s & 1);
}

c_fn static unsigned int _booth_recode_w7(unsigned int in) {
  unsigned int s;
  unsigned int d;
  s = ~((in >> 7) - 1);
  d = (1 << 8) - in - 1;
  d = (d & s) | (in & ~s);
  d = (d >> 1) + (d & 1);
  return (d << 1) + (s & 1);
}

c_fn static void copy_conditional(BN_ULONG * dst, const BN_ULONG * src, BN_ULONG move) {
  BN_ULONG mask1 = 0 - move;
  BN_ULONG mask2 = ~mask1;
  dst[0] = (src[0] & mask1) ^ (dst[0] & mask2);
  dst[1] = (src[1] & mask1) ^ (dst[1] & mask2);
  dst[2] = (src[2] & mask1) ^ (dst[2] & mask2);
  dst[3] = (src[3] & mask1) ^ (dst[3] & mask2);
  if ((256 / (8 * 8)) == 8) {
    dst[4] = (src[4] & mask1) ^ (dst[4] & mask2);
    dst[5] = (src[5] & mask1) ^ (dst[5] & mask2);
    dst[6] = (src[6] & mask1) ^ (dst[6] & mask2);
    dst[7] = (src[7] & mask1) ^ (dst[7] & mask2);
  }
}

c_fn static BN_ULONG is_zero(BN_ULONG in) {
  in |= (0 - in);
  in = ~in;
  in >>= (8 * 8) - 1;
  return in;
}

c_fn static BN_ULONG is_equal(const BN_ULONG * a, const BN_ULONG * b) {
  BN_ULONG res;
  res = a[0] ^ b[0];
  res |= a[1] ^ b[1];
  res |= a[2] ^ b[2];
  res |= a[3] ^ b[3];
  if ((256 / (8 * 8)) == 8) {
    res |= a[4] ^ b[4];
    res |= a[5] ^ b[5];
    res |= a[6] ^ b[6];
    res |= a[7] ^ b[7];
  }
  return is_zero(res);
}

c_fn static BN_ULONG is_one(const BIGNUM * z) {
  BN_ULONG res = 0;
  BN_ULONG * a = bn_get_words(z);
  if (bn_get_top(z) == ((256 / (8 * 8)) - (256 / (8 * 8)) / 8)) {
    res = a[0] ^ ONE[0];
    res |= a[1] ^ ONE[1];
    res |= a[2] ^ ONE[2];
    res |= a[3] ^ ONE[3];
    if ((256 / (8 * 8)) == 8) {
      res |= a[4] ^ ONE[4];
      res |= a[5] ^ ONE[5];
      res |= a[6] ^ ONE[6];
    }
    res = is_zero(res);
  }
  return res;
}

c_proto void ecp_nistz256_point_double(P256_POINT * r, const P256_POINT * a);

c_proto void ecp_nistz256_point_add(P256_POINT * r, const P256_POINT * a, const P256_POINT * b);

c_proto void ecp_nistz256_point_add_affine(P256_POINT * r, const P256_POINT * a, const P256_POINT_AFFINE * b);

c_fn static void ecp_nistz256_mod_inverse(BN_ULONG * r, const BN_ULONG * in) {
  BN_ULONG p2[4];
  BN_ULONG p4[4];
  BN_ULONG p8[4];
  BN_ULONG p16[4];
  BN_ULONG p32[4];
  BN_ULONG res[4];
  int i;
  ecp_nistz256_sqr_mont(res, in);
  ecp_nistz256_mul_mont(p2, res, in);
  ecp_nistz256_sqr_mont(res, p2);
  ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_mul_mont(p4, res, p2);
  ecp_nistz256_sqr_mont(res, p4);
  ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_mul_mont(p8, res, p4);
  ecp_nistz256_sqr_mont(res, p8);
  for (i = 0; i < 7; i++)
    ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_mul_mont(p16, res, p8);
  ecp_nistz256_sqr_mont(res, p16);
  for (i = 0; i < 15; i++)
    ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_mul_mont(p32, res, p16);
  ecp_nistz256_sqr_mont(res, p32);
  for (i = 0; i < 31; i++)
    ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_mul_mont(res, res, in);
  for (i = 0; i < 32 * 4; i++)
    ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_mul_mont(res, res, p32);
  for (i = 0; i < 32; i++)
    ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_mul_mont(res, res, p32);
  for (i = 0; i < 16; i++)
    ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_mul_mont(res, res, p16);
  for (i = 0; i < 8; i++)
    ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_mul_mont(res, res, p8);
  ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_mul_mont(res, res, p4);
  ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_mul_mont(res, res, p2);
  ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_sqr_mont(res, res);
  ecp_nistz256_mul_mont(res, res, in);
  memcpy(r, res, (sizeof((res))));
}

c_fn static int ecp_nistz256_bignum_to_field_elem(BN_ULONG * out, const BIGNUM * in) {
  return bn_copy_words(out, in, (256 / (8 * 8)));
}

c_typedef unsigned char c2lean_arr_1[33];

c_typedef P256_POINT c2lean_arr_2[16];

c_fn static int ecp_nistz256_windowed_mul(const EC_GROUP * group, P256_POINT * r, const BIGNUM * * scalar, const EC_POINT * * point, size_t num, BN_CTX * ctx) {
  size_t i;
  int j;
  int ret = 0;
  unsigned int idx;
  c2lean_arr_1 *p_str = ((void *)0);
  const unsigned int window_size = 5;
  const unsigned int mask = (1 << (window_size + 1)) - 1;
  unsigned int wvalue;
  P256_POINT * temp;
  const BIGNUM * * scalars = ((void *)0);
  c2lean_arr_2 *table = ((void *)0);
  void * table_storage = ((void *)0);
  if ((num * 16 + 6) > (((1U << ((sizeof(int)) * 8 - 1)) - 1) / (sizeof(P256_POINT))) || (table = CRYPTO_aligned_alloc_array(num * 16 + 5, (sizeof(P256_POINT)), 64, &table_storage, "crypto/ec/ecp_nistz256.c", 623)) == ((void *)0) || (p_str = CRYPTO_malloc_array(num, 33, "crypto/ec/ecp_nistz256.c", 625)) == ((void *)0) || (scalars = CRYPTO_malloc_array(num, (sizeof(BIGNUM *)), "crypto/ec/ecp_nistz256.c", 626)) == ((void *)0))
    goto err;
  temp = (P256_POINT *)(table + num);
  for (i = 0; i < num; i++) {
    P256_POINT * row = table[i];
    if ((BN_num_bits(scalar[i]) > 256) || BN_is_negative(scalar[i])) {
      BIGNUM * mod;
      if ((mod = BN_CTX_get(ctx)) == ((void *)0))
        goto err;
      if (!BN_nnmod(mod, scalar[i], group->order, ctx)) {
        (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 641, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
        goto err;
      }
      scalars[i] = mod;
    } else
      scalars[i] = scalar[i];
    for (j = 0; j < bn_get_top(scalars[i]) * 8; j += 8) {
      BN_ULONG d = bn_get_words(scalars[i])[j / 8];
      p_str[i][j + 0] = (unsigned char)d;
      p_str[i][j + 1] = (unsigned char)(d >> 8);
      p_str[i][j + 2] = (unsigned char)(d >> 16);
      p_str[i][j + 3] = (unsigned char)(d >>= 24);
      if (8 == 8) {
        d >>= 8;
        p_str[i][j + 4] = (unsigned char)d;
        p_str[i][j + 5] = (unsigned char)(d >> 8);
        p_str[i][j + 6] = (unsigned char)(d >> 16);
        p_str[i][j + 7] = (unsigned char)(d >> 24);
      }
    }
    for (; j < 33; j++)
      p_str[i][j] = 0;
    if (!ecp_nistz256_bignum_to_field_elem(temp[0].X, point[i]->X) || !ecp_nistz256_bignum_to_field_elem(temp[0].Y, point[i]->Y) || !ecp_nistz256_bignum_to_field_elem(temp[0].Z, point[i]->Z)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 669, __func__), ERR_set_error)((16), (146), ((void *)0));
      goto err;
    }
    ecp_nistz256_scatter_w5(row, &temp[0], 1);
    ecp_nistz256_point_double(&temp[1], &temp[0]);
    ecp_nistz256_scatter_w5(row, &temp[1], 2);
    ecp_nistz256_point_add(&temp[2], &temp[1], &temp[0]);
    ecp_nistz256_scatter_w5(row, &temp[2], 3);
    ecp_nistz256_point_double(&temp[1], &temp[1]);
    ecp_nistz256_scatter_w5(row, &temp[1], 4);
    ecp_nistz256_point_double(&temp[2], &temp[2]);
    ecp_nistz256_scatter_w5(row, &temp[2], 6);
    ecp_nistz256_point_add(&temp[3], &temp[1], &temp[0]);
    ecp_nistz256_scatter_w5(row, &temp[3], 5);
    ecp_nistz256_point_add(&temp[4], &temp[2], &temp[0]);
    ecp_nistz256_scatter_w5(row, &temp[4], 7);
    ecp_nistz256_point_double(&temp[1], &temp[1]);
    ecp_nistz256_scatter_w5(row, &temp[1], 8);
    ecp_nistz256_point_double(&temp[2], &temp[2]);
    ecp_nistz256_scatter_w5(row, &temp[2], 12);
    ecp_nistz256_point_double(&temp[3], &temp[3]);
    ecp_nistz256_scatter_w5(row, &temp[3], 10);
    ecp_nistz256_point_double(&temp[4], &temp[4]);
    ecp_nistz256_scatter_w5(row, &temp[4], 14);
    ecp_nistz256_point_add(&temp[2], &temp[2], &temp[0]);
    ecp_nistz256_scatter_w5(row, &temp[2], 13);
    ecp_nistz256_point_add(&temp[3], &temp[3], &temp[0]);
    ecp_nistz256_scatter_w5(row, &temp[3], 11);
    ecp_nistz256_point_add(&temp[4], &temp[4], &temp[0]);
    ecp_nistz256_scatter_w5(row, &temp[4], 15);
    ecp_nistz256_point_add(&temp[2], &temp[1], &temp[0]);
    ecp_nistz256_scatter_w5(row, &temp[2], 9);
    ecp_nistz256_point_double(&temp[1], &temp[1]);
    ecp_nistz256_scatter_w5(row, &temp[1], 16);
  }
  idx = 255;
  wvalue = p_str[0][(idx - 1) / 8];
  wvalue = (wvalue >> ((idx - 1) % 8)) & mask;
  ecp_nistz256_gather_w5(&temp[0], table[0], _booth_recode_w5(wvalue) >> 1);
  memcpy(r, &temp[0], (sizeof((temp[0]))));
  while (idx >= 5) {
    for (i = (idx == 255 ? 1 : 0); i < num; i++) {
      unsigned int off = (idx - 1) / 8;
      wvalue = p_str[i][off] | p_str[i][off + 1] << 8;
      wvalue = (wvalue >> ((idx - 1) % 8)) & mask;
      wvalue = _booth_recode_w5(wvalue);
      ecp_nistz256_gather_w5(&temp[0], table[i], wvalue >> 1);
      ecp_nistz256_neg(temp[1].Y, temp[0].Y);
      copy_conditional(temp[0].Y, temp[1].Y, (wvalue & 1));
      ecp_nistz256_point_add(r, r, &temp[0]);
    }
    idx -= window_size;
    ecp_nistz256_point_double(r, r);
    ecp_nistz256_point_double(r, r);
    ecp_nistz256_point_double(r, r);
    ecp_nistz256_point_double(r, r);
    ecp_nistz256_point_double(r, r);
  }
  for (i = 0; i < num; i++) {
    wvalue = p_str[i][0];
    wvalue = (wvalue << 1) & mask;
    wvalue = _booth_recode_w5(wvalue);
    ecp_nistz256_gather_w5(&temp[0], table[i], wvalue >> 1);
    ecp_nistz256_neg(temp[1].Y, temp[0].Y);
    copy_conditional(temp[0].Y, temp[1].Y, wvalue & 1);
    ecp_nistz256_point_add(r, r, &temp[0]);
  }
  ret = 1;
  err:
  CRYPTO_free(table_storage, "crypto/ec/ecp_nistz256.c", 767);
  CRYPTO_free(p_str, "crypto/ec/ecp_nistz256.c", 768);
  CRYPTO_free(scalars, "crypto/ec/ecp_nistz256.c", 769);
  return ret;
}

c_global static const BN_ULONG def_xG[4] = { ((BN_ULONG)2045194452 << 32 | 413733948), ((BN_ULONG)1975162364 << 32 | 1609414145), ((BN_ULONG)2046522155 << 32 | 2002920720), ((BN_ULONG)412114806 << 32 | 2771867078U) };

c_global static const BN_ULONG def_yG[4] = { ((BN_ULONG)3723645783U << 32 | 3465893386U), ((BN_ULONG)2336930020U << 32 | 3122259036U), ((BN_ULONG)3538454152U << 32 | 3709989669U), ((BN_ULONG)2238840600U << 32 | 629693829) };

c_fn static int ecp_nistz256_is_affine_G(const EC_POINT * generator) {
  return (bn_get_top(generator->X) == (256 / (8 * 8))) && (bn_get_top(generator->Y) == (256 / (8 * 8))) && is_equal(bn_get_words(generator->X), def_xG) && is_equal(bn_get_words(generator->Y), def_yG) && is_one(generator->Z);
}

c_fn static int ecp_nistz256_mult_precompute(EC_GROUP * group, BN_CTX * ctx) {
  const BIGNUM * order;
  EC_POINT * P = ((void *)0);
  EC_POINT * T = ((void *)0);
  const EC_POINT * generator;
  NISTZ256_PRE_COMP * pre_comp;
  BN_CTX * new_ctx = ((void *)0);
  int i;
  int j;
  int k;
  int ret = 0;
  size_t w;
  PRECOMP256_ROW * preComputedTable = ((void *)0);
  void * precomp_storage = ((void *)0);
  EC_pre_comp_free(group);
  generator = EC_GROUP_get0_generator(group);
  if (generator == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 816, __func__), ERR_set_error)((16), (113), ((void *)0));
    return 0;
  }
  if (ecp_nistz256_is_affine_G(generator)) {
    return 1;
  }
  if ((pre_comp = ecp_nistz256_pre_comp_new(group)) == ((void *)0))
    return 0;
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new_ex(group->libctx);
    if (ctx == ((void *)0))
      goto err;
  }
  BN_CTX_start(ctx);
  order = EC_GROUP_get0_order(group);
  if (order == ((void *)0))
    goto err;
  if (BN_is_zero(order)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 844, __func__), ERR_set_error)((16), (114), ((void *)0));
    goto err;
  }
  w = 7;
  if ((preComputedTable = CRYPTO_aligned_alloc_array(37 * 64, (sizeof(P256_POINT_AFFINE)), 64, &precomp_storage, "crypto/ec/ecp_nistz256.c", 851)) == ((void *)0))
    goto err;
  P = EC_POINT_new(group);
  T = EC_POINT_new(group);
  if (P == ((void *)0) || T == ((void *)0))
    goto err;
  if (!EC_POINT_copy(T, generator))
    goto err;
  for (k = 0; k < 64; k++) {
    if (!EC_POINT_copy(P, T))
      goto err;
    for (j = 0; j < 37; j++) {
      P256_POINT_AFFINE temp;
      if (group->meth->make_affine == ((void *)0) || !group->meth->make_affine(group, P, ctx))
        goto err;
      if (!ecp_nistz256_bignum_to_field_elem(temp.X, P->X) || !ecp_nistz256_bignum_to_field_elem(temp.Y, P->Y)) {
        (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 880, __func__), ERR_set_error)((16), (146), ((void *)0));
        goto err;
      }
      ecp_nistz256_scatter_w7(preComputedTable[j], &temp, k);
      for (i = 0; i < 7; i++) {
        if (!EC_POINT_dbl(group, P, P, ctx))
          goto err;
      }
    }
    if (!EC_POINT_add(group, T, T, generator, ctx))
      goto err;
  }
  pre_comp->group = group;
  pre_comp->w = w;
  pre_comp->precomp = preComputedTable;
  pre_comp->precomp_storage = precomp_storage;
  precomp_storage = ((void *)0);
  group->pre_comp_type = PCT_nistz256, group->pre_comp.nistz256 = pre_comp;
  pre_comp = ((void *)0);
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  EC_nistz256_pre_comp_free(pre_comp);
  CRYPTO_free(precomp_storage, "crypto/ec/ecp_nistz256.c", 907);
  EC_POINT_free(P);
  EC_POINT_free(T);
  return ret;
}

c_fn static int ecp_nistz256_set_from_affine(EC_POINT * out, const EC_GROUP * group, const P256_POINT_AFFINE * in, BN_CTX * ctx) {
  int ret = 0;
  if ((ret = bn_set_words(out->X, in->X, (256 / (8 * 8)))) && (ret = bn_set_words(out->Y, in->Y, (256 / (8 * 8)))) && (ret = bn_set_words(out->Z, ONE, (256 / (8 * 8)))))
    out->Z_is_one = 1;
  return ret;
}

c_union c2lean_anon_1 {
  P256_POINT p;
  P256_POINT_AFFINE a;
};

c_fn static int ecp_nistz256_points_mul(const EC_GROUP * group, EC_POINT * r, const BIGNUM * scalar, size_t num, const EC_POINT * * points, const BIGNUM * * scalars, BN_CTX * ctx) {
  int i = 0;
  int ret = 0;
  int no_precomp_for_generator = 0;
  int p_is_infinity = 0;
  unsigned char p_str[33] = { 0 };
  const PRECOMP256_ROW * preComputedTable = ((void *)0);
  const NISTZ256_PRE_COMP * pre_comp = ((void *)0);
  const EC_POINT * generator = ((void *)0);
  const BIGNUM * * new_scalars = ((void *)0);
  const EC_POINT * * new_points = ((void *)0);
  unsigned int idx = 0;
  const unsigned int window_size = 7;
  const unsigned int mask = (1 << (window_size + 1)) - 1;
  unsigned int wvalue;
  __c_aligned(32) union c2lean_anon_1 t;
  __c_aligned(32) union c2lean_anon_1 p;
  BIGNUM * tmp_scalar;
  if ((num + 1) == 0 || (num + 1) > (((1U << ((sizeof(int)) * 8 - 1)) - 1) / (sizeof(void *)))) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 953, __func__), ERR_set_error)((16), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  memset(&p, 0, (sizeof((p))));
  BN_CTX_start(ctx);
  if (scalar) {
    generator = EC_GROUP_get0_generator(group);
    if (generator == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 963, __func__), ERR_set_error)((16), (113), ((void *)0));
      goto err;
    }
    pre_comp = group->pre_comp.nistz256;
    if (pre_comp) {
      EC_POINT * pre_comp_generator = EC_POINT_new(group);
      if (pre_comp_generator == ((void *)0))
        goto err;
      ecp_nistz256_gather_w7(&p.a, pre_comp->precomp[0], 1);
      if (!ecp_nistz256_set_from_affine(pre_comp_generator, group, &p.a, ctx)) {
        EC_POINT_free(pre_comp_generator);
        goto err;
      }
      if (0 == EC_POINT_cmp(group, generator, pre_comp_generator, ctx))
        preComputedTable = (const PRECOMP256_ROW *)pre_comp->precomp;
      EC_POINT_free(pre_comp_generator);
    }
    if (preComputedTable == ((void *)0) && ecp_nistz256_is_affine_G(generator)) {
      preComputedTable = ecp_nistz256_precomputed;
    }
    if (preComputedTable) {
      BN_ULONG infty;
      if ((BN_num_bits(scalar) > 256) || BN_is_negative(scalar)) {
        if ((tmp_scalar = BN_CTX_get(ctx)) == ((void *)0))
          goto err;
        if (!BN_nnmod(tmp_scalar, scalar, group->order, ctx)) {
          (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 1011, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
          goto err;
        }
        scalar = tmp_scalar;
      }
      for (i = 0; i < bn_get_top(scalar) * 8; i += 8) {
        BN_ULONG d = bn_get_words(scalar)[i / 8];
        p_str[i + 0] = (unsigned char)d;
        p_str[i + 1] = (unsigned char)(d >> 8);
        p_str[i + 2] = (unsigned char)(d >> 16);
        p_str[i + 3] = (unsigned char)(d >>= 24);
        if (8 == 8) {
          d >>= 8;
          p_str[i + 4] = (unsigned char)d;
          p_str[i + 5] = (unsigned char)(d >> 8);
          p_str[i + 6] = (unsigned char)(d >> 16);
          p_str[i + 7] = (unsigned char)(d >> 24);
        }
      }
      for (; i < 33; i++)
        p_str[i] = 0;
      wvalue = (p_str[0] << 1) & mask;
      idx += window_size;
      wvalue = _booth_recode_w7(wvalue);
      ecp_nistz256_gather_w7(&p.a, preComputedTable[0], wvalue >> 1);
      ecp_nistz256_neg(p.p.Z, p.p.Y);
      copy_conditional(p.p.Y, p.p.Z, wvalue & 1);
      infty = (p.p.X[0] | p.p.X[1] | p.p.X[2] | p.p.X[3] | p.p.Y[0] | p.p.Y[1] | p.p.Y[2] | p.p.Y[3]);
      if ((256 / (8 * 8)) == 8)
        infty |= (p.p.X[4] | p.p.X[5] | p.p.X[6] | p.p.X[7] | p.p.Y[4] | p.p.Y[5] | p.p.Y[6] | p.p.Y[7]);
      infty = 0 - is_zero(infty);
      infty = ~infty;
      p.p.Z[0] = ONE[0] & infty;
      p.p.Z[1] = ONE[1] & infty;
      p.p.Z[2] = ONE[2] & infty;
      p.p.Z[3] = ONE[3] & infty;
      if ((256 / (8 * 8)) == 8) {
        p.p.Z[4] = ONE[4] & infty;
        p.p.Z[5] = ONE[5] & infty;
        p.p.Z[6] = ONE[6] & infty;
        p.p.Z[7] = ONE[7] & infty;
      }
      for (i = 1; i < 37; i++) {
        unsigned int off = (idx - 1) / 8;
        wvalue = p_str[off] | p_str[off + 1] << 8;
        wvalue = (wvalue >> ((idx - 1) % 8)) & mask;
        idx += window_size;
        wvalue = _booth_recode_w7(wvalue);
        ecp_nistz256_gather_w7(&t.a, preComputedTable[i], wvalue >> 1);
        ecp_nistz256_neg(t.p.Z, t.a.Y);
        copy_conditional(t.a.Y, t.p.Z, wvalue & 1);
        ecp_nistz256_point_add_affine(&p.p, &p.p, &t.a);
      }
    } else {
      p_is_infinity = 1;
      no_precomp_for_generator = 1;
    }
  } else
    p_is_infinity = 1;
  if (no_precomp_for_generator) {
    new_scalars = CRYPTO_malloc_array(num + 1, (sizeof(BIGNUM *)), "crypto/ec/ecp_nistz256.c", 1099);
    if (new_scalars == ((void *)0))
      goto err;
    new_points = CRYPTO_malloc_array(num + 1, (sizeof(EC_POINT *)), "crypto/ec/ecp_nistz256.c", 1103);
    if (new_points == ((void *)0))
      goto err;
    memcpy(new_scalars, scalars, num * (sizeof(BIGNUM *)));
    new_scalars[num] = scalar;
    memcpy(new_points, points, num * (sizeof(EC_POINT *)));
    new_points[num] = generator;
    scalars = new_scalars;
    points = new_points;
    num++;
  }
  if (num) {
    P256_POINT * out = &t.p;
    if (p_is_infinity)
      out = &p.p;
    if (!ecp_nistz256_windowed_mul(group, out, scalars, points, num, ctx))
      goto err;
    if (!p_is_infinity)
      ecp_nistz256_point_add(&p.p, &p.p, out);
  }
  if (!bn_set_words(r->X, p.p.X, (256 / (8 * 8))) || !bn_set_words(r->Y, p.p.Y, (256 / (8 * 8))) || !bn_set_words(r->Z, p.p.Z, (256 / (8 * 8)))) {
    goto err;
  }
  r->Z_is_one = is_one(r->Z) & 1;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  CRYPTO_free(new_points, "crypto/ec/ecp_nistz256.c", 1139);
  CRYPTO_free(new_scalars, "crypto/ec/ecp_nistz256.c", 1140);
  return ret;
}

c_fn static int ecp_nistz256_get_affine(const EC_GROUP * group, const EC_POINT * point, BIGNUM * x, BIGNUM * y, BN_CTX * ctx) {
  BN_ULONG z_inv2[4];
  BN_ULONG z_inv3[4];
  BN_ULONG x_aff[4];
  BN_ULONG y_aff[4];
  BN_ULONG point_x[4];
  BN_ULONG point_y[4];
  BN_ULONG point_z[4];
  BN_ULONG x_ret[4];
  BN_ULONG y_ret[4];
  if (EC_POINT_is_at_infinity(group, point)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 1156, __func__), ERR_set_error)((16), (106), ((void *)0));
    return 0;
  }
  if (!ecp_nistz256_bignum_to_field_elem(point_x, point->X) || !ecp_nistz256_bignum_to_field_elem(point_y, point->Y) || !ecp_nistz256_bignum_to_field_elem(point_z, point->Z)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 1161, __func__), ERR_set_error)((16), (146), ((void *)0));
    return 0;
  }
  ecp_nistz256_mod_inverse(z_inv3, point_z);
  ecp_nistz256_sqr_mont(z_inv2, z_inv3);
  ecp_nistz256_mul_mont(x_aff, z_inv2, point_x);
  if (x != ((void *)0)) {
    ecp_nistz256_from_mont(x_ret, x_aff);
    if (!bn_set_words(x, x_ret, (256 / (8 * 8))))
      return 0;
  }
  if (y != ((void *)0)) {
    ecp_nistz256_mul_mont(z_inv3, z_inv3, z_inv2);
    ecp_nistz256_mul_mont(y_aff, z_inv3, point_y);
    ecp_nistz256_from_mont(y_ret, y_aff);
    if (!bn_set_words(y, y_ret, (256 / (8 * 8))))
      return 0;
  }
  return 1;
}

c_fn static NISTZ256_PRE_COMP * ecp_nistz256_pre_comp_new(const EC_GROUP * group) {
  NISTZ256_PRE_COMP * ret = ((void *)0);
  if (!group)
    return ((void *)0);
  ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/ec/ecp_nistz256.c", 1193);
  if (ret == ((void *)0))
    return ret;
  ret->group = group;
  ret->w = 6;
  if (!CRYPTO_NEW_REF(&ret->references, 1)) {
    CRYPTO_free(ret, "crypto/ec/ecp_nistz256.c", 1202);
    return ((void *)0);
  }
  return ret;
}

c_fn NISTZ256_PRE_COMP * EC_nistz256_pre_comp_dup(NISTZ256_PRE_COMP * p) {
  int i;
  if (p == ((void *)0) || !CRYPTO_UP_REF(&p->references, &i))
    return ((void *)0);
  return p;
}

c_fn void EC_nistz256_pre_comp_free(NISTZ256_PRE_COMP * pre) {
  int i;
  if (pre == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&pre->references, &i);
  ((void)0);
  ;
  if (i > 0)
    return;
  ;
  CRYPTO_free(pre->precomp_storage, "crypto/ec/ecp_nistz256.c", 1229);
  CRYPTO_FREE_REF(&pre->references);
  CRYPTO_free(pre, "crypto/ec/ecp_nistz256.c", 1231);
}

c_fn static int ecp_nistz256_window_have_precompute_mult(const EC_GROUP * group) {
  const EC_POINT * generator = EC_GROUP_get0_generator(group);
  if (generator != ((void *)0) && ecp_nistz256_is_affine_G(generator)) {
    return 1;
  }
  return group->pre_comp_type == PCT_nistz256 && group->pre_comp.nistz256 != ((void *)0);
}

c_proto void ecp_nistz256_ord_mul_mont(BN_ULONG * res, const BN_ULONG * a, const BN_ULONG * b);

c_proto void ecp_nistz256_ord_sqr_mont(BN_ULONG * res, const BN_ULONG * a, BN_ULONG rep);

c_enum {
  i_1 = 0,
  i_10,
  i_11,
  i_101,
  i_111,
  i_1010,
  i_1111,
  i_10101,
  i_101010,
  i_101111,
  i_x6,
  i_x8,
  i_x16,
  i_x32
};

c_struct c2lean_anon_2 {
  unsigned char p;
  unsigned char i;
};

c_fn static int ecp_nistz256_inv_mod_ord(const EC_GROUP * group, BIGNUM * r, const BIGNUM * x, BN_CTX * ctx) {
  static const BN_ULONG RR[4] = { ((BN_ULONG)2200194197U << 32 | 3195661986U), ((BN_ULONG)1184463260 << 32 | 1237151654), ((BN_ULONG)675656249 << 32 | 728493145), ((BN_ULONG)1726033300 << 32 | 4091106848U) };
  static const BN_ULONG one[4] = { ((BN_ULONG)0 << 32 | 1), ((BN_ULONG)0 << 32 | 0), ((BN_ULONG)0 << 32 | 0), ((BN_ULONG)0 << 32 | 0) };
  BN_ULONG table[15][4];
  BN_ULONG out[4];
  BN_ULONG t[4];
  int i;
  int ret = 0;
  if (bn_wexpand(r, (256 / (8 * 8))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 1298, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((BN_num_bits(x) > 256) || BN_is_negative(x)) {
    BIGNUM * tmp;
    if ((tmp = BN_CTX_get(ctx)) == ((void *)0) || !BN_nnmod(tmp, x, group->order, ctx)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 1307, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
      goto err;
    }
    x = tmp;
  }
  if (!ecp_nistz256_bignum_to_field_elem(t, x)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 1314, __func__), ERR_set_error)((16), (146), ((void *)0));
    goto err;
  }
  ecp_nistz256_ord_mul_mont(table[0], t, RR);
  ecp_nistz256_ord_sqr_mont(table[i_10], table[i_1], 1);
  ecp_nistz256_ord_mul_mont(table[i_11], table[i_1], table[i_10]);
  ecp_nistz256_ord_mul_mont(table[i_101], table[i_11], table[i_10]);
  ecp_nistz256_ord_mul_mont(table[i_111], table[i_101], table[i_10]);
  ecp_nistz256_ord_sqr_mont(table[i_1010], table[i_101], 1);
  ecp_nistz256_ord_mul_mont(table[i_1111], table[i_1010], table[i_101]);
  ecp_nistz256_ord_sqr_mont(table[i_10101], table[i_1010], 1);
  ecp_nistz256_ord_mul_mont(table[i_10101], table[i_10101], table[i_1]);
  ecp_nistz256_ord_sqr_mont(table[i_101010], table[i_10101], 1);
  ecp_nistz256_ord_mul_mont(table[i_101111], table[i_101010], table[i_101]);
  ecp_nistz256_ord_mul_mont(table[i_x6], table[i_101010], table[i_10101]);
  ecp_nistz256_ord_sqr_mont(table[i_x8], table[i_x6], 2);
  ecp_nistz256_ord_mul_mont(table[i_x8], table[i_x8], table[i_11]);
  ecp_nistz256_ord_sqr_mont(table[i_x16], table[i_x8], 8);
  ecp_nistz256_ord_mul_mont(table[i_x16], table[i_x16], table[i_x8]);
  ecp_nistz256_ord_sqr_mont(table[i_x32], table[i_x16], 16);
  ecp_nistz256_ord_mul_mont(table[i_x32], table[i_x32], table[i_x16]);
  ecp_nistz256_ord_sqr_mont(out, table[i_x32], 64);
  ecp_nistz256_ord_mul_mont(out, out, table[i_x32]);
  for (i = 0; i < 27; i++) {
    static const struct c2lean_anon_2 chain[27] = {
      { 32, i_x32 }, { 6, i_101111 }, { 5, i_111 }, { 4, i_11 }, { 5, i_1111 }, { 5, i_10101 }, { 4, i_101 }, { 3, i_101 },
      { 3, i_101 }, { 5, i_111 }, { 9, i_101111 }, { 6, i_1111 }, { 2, i_1 }, { 5, i_1 }, { 6, i_1111 }, { 5, i_111 },
      { 4, i_111 }, { 5, i_111 }, { 5, i_101 }, { 3, i_11 }, { 10, i_101111 }, { 2, i_11 }, { 5, i_11 }, { 5, i_11 },
      { 3, i_1 }, { 7, i_10101 }, { 6, i_1111 }
    };
    ecp_nistz256_ord_sqr_mont(out, out, chain[i].p);
    ecp_nistz256_ord_mul_mont(out, out, table[chain[i].i]);
  }
  ecp_nistz256_ord_mul_mont(out, out, one);
  if (!bn_set_words(r, out, (256 / (8 * 8))))
    goto err;
  ret = 1;
  err:
  return ret;
}

c_fn static int ecp_nistz256group_full_init(EC_GROUP * group, const unsigned char * params) {
  BN_CTX * ctx = ((void *)0);
  BN_MONT_CTX * mont = ((void *)0);
  BN_MONT_CTX * ordmont = ((void *)0);
  const int param_len = 32;
  const int seed_len = 20;
  int ok = 0;
  uint32_t hi_order_n = 3436300458U;
  uint32_t lo_order_n = 3993025615U;
  BIGNUM * p = ((void *)0);
  BIGNUM * a = ((void *)0);
  BIGNUM * b = ((void *)0);
  BIGNUM * x = ((void *)0);
  BIGNUM * y = ((void *)0);
  BIGNUM * one = ((void *)0);
  BIGNUM * order = ((void *)0);
  EC_POINT * P = ((void *)0);
  if ((ctx = BN_CTX_new_ex(group->libctx)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 1456, __func__), ERR_set_error)((16), ((256 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!EC_GROUP_set_seed(group, params, seed_len)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 1461, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  params += seed_len;
  if ((p = BN_bin2bn(params + 0 * param_len, param_len, ((void *)0))) == ((void *)0) || (a = BN_bin2bn(params + 1 * param_len, param_len, ((void *)0))) == ((void *)0) || (b = BN_bin2bn(params + 2 * param_len, param_len, ((void *)0))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 1469, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  mont = BN_MONT_CTX_new();
  if (mont == ((void *)0))
    goto err;
  if (!ossl_bn_mont_ctx_set(mont, p, 256, params + 6 * param_len, param_len, 1, 0))
    goto err;
  one = BN_new();
  if (one == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 1487, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!BN_to_montgomery(one, BN_value_one(), mont, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 1491, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  group->field_data1 = mont;
  mont = ((void *)0);
  group->field_data2 = one;
  one = ((void *)0);
  if (!ossl_ec_GFp_simple_group_set_curve(group, p, a, b, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 1500, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((P = EC_POINT_new(group)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 1505, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((x = BN_bin2bn(params + 3 * param_len, param_len, ((void *)0))) == ((void *)0) || (y = BN_bin2bn(params + 4 * param_len, param_len, ((void *)0))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 1511, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EC_POINT_set_affine_coordinates(group, P, x, y, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 1515, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((order = BN_bin2bn(params + 5 * param_len, param_len, ((void *)0))) == ((void *)0) || !BN_set_word(x, (BN_ULONG)1)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 1520, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  group->generator = EC_POINT_new(group);
  if (group->generator == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_nistz256.c", 1529, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EC_POINT_copy(group->generator, P))
    goto err;
  if (BN_copy(group->order, order) == ((void *)0))
    goto err;
  if (!BN_set_word(group->cofactor, 1))
    goto err;
  ordmont = BN_MONT_CTX_new();
  if (ordmont == ((void *)0))
    goto err;
  if (!ossl_bn_mont_ctx_set(ordmont, order, 256, params + 7 * param_len, param_len, lo_order_n, hi_order_n))
    goto err;
  group->mont_data = ordmont;
  ordmont = ((void *)0);
  ok = 1;
  err:
  EC_POINT_free(P);
  BN_CTX_free(ctx);
  BN_MONT_CTX_free(mont);
  BN_MONT_CTX_free(ordmont);
  BN_free(p);
  BN_free(one);
  BN_free(a);
  BN_free(b);
  BN_free(order);
  BN_free(x);
  BN_free(y);
  return ok;
}

c_fn const EC_METHOD * EC_GFp_nistz256_method(void) {
  static const EC_METHOD ret = {
    1, 406, ossl_ec_GFp_mont_group_init, ossl_ec_GFp_mont_group_finish, ossl_ec_GFp_mont_group_clear_finish, ossl_ec_GFp_mont_group_copy, ossl_ec_GFp_mont_group_set_curve, ossl_ec_GFp_simple_group_get_curve,
    ossl_ec_GFp_simple_group_get_degree, ossl_ec_group_simple_order_bits, ossl_ec_GFp_simple_group_check_discriminant, ossl_ec_GFp_simple_point_init, ossl_ec_GFp_simple_point_finish, ossl_ec_GFp_simple_point_clear_finish, ossl_ec_GFp_simple_point_copy, ossl_ec_GFp_simple_point_set_to_infinity,
    ossl_ec_GFp_simple_point_set_affine_coordinates, ecp_nistz256_get_affine, 0, 0, 0, ossl_ec_GFp_simple_add, ossl_ec_GFp_simple_dbl, ossl_ec_GFp_simple_invert,
    ossl_ec_GFp_simple_is_at_infinity, ossl_ec_GFp_simple_is_on_curve, ossl_ec_GFp_simple_cmp, ossl_ec_GFp_simple_make_affine, ossl_ec_GFp_simple_points_make_affine, ecp_nistz256_points_mul, ecp_nistz256_mult_precompute, ecp_nistz256_window_have_precompute_mult,
    ossl_ec_GFp_mont_field_mul, ossl_ec_GFp_mont_field_sqr, 0, ossl_ec_GFp_mont_field_inv, ossl_ec_GFp_mont_field_encode, ossl_ec_GFp_mont_field_decode, ossl_ec_GFp_mont_field_set_to_one, ossl_ec_key_simple_priv2oct,
    ossl_ec_key_simple_oct2priv, 0, ossl_ec_key_simple_generate_key, ossl_ec_key_simple_check_key, ossl_ec_key_simple_generate_public_key, 0, 0, ossl_ecdh_simple_compute_key,
    ossl_ecdsa_simple_sign_setup, ossl_ecdsa_simple_sign_sig, ossl_ecdsa_simple_verify_sig, ecp_nistz256_inv_mod_ord, 0, 0, 0, 0,
    ecp_nistz256group_full_init
  };
  return &ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcpNistz256
