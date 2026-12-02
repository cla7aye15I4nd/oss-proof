import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcMult

open C99

c_tu_begin sourceTU "crypto/ec/ec_mult.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef unsigned long BN_ULONG;

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto BN_CTX * BN_CTX_new(void);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto int BN_nnmod(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_is_bit_set(const BIGNUM * a, int n);

c_proto void BN_consttime_swap(BN_ULONG swap, BIGNUM * a, BIGNUM * b, int nwords);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto int bn_set_top_fixed(BIGNUM * a, int words);

c_proto signed char * bn_compute_wNAF(const BIGNUM * scalar, int w, size_t * ret_len);

c_proto int bn_get_top(const BIGNUM * a);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_fwd struct ec_method_st;

c_typedef struct ec_method_st EC_METHOD;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto const EC_POINT * EC_GROUP_get0_generator(const EC_GROUP * group);

c_proto const BIGNUM * EC_GROUP_get0_order(const EC_GROUP * group);

c_proto EC_POINT * EC_POINT_new(const EC_GROUP * group);

c_proto void EC_POINT_free(EC_POINT * point);

c_proto void EC_POINT_clear_free(EC_POINT * point);

c_proto int EC_POINT_copy(EC_POINT * dst, const EC_POINT * src);

c_proto int EC_POINT_set_to_infinity(const EC_GROUP * group, EC_POINT * point);

c_proto int EC_POINT_add(const EC_GROUP * group, EC_POINT * r, const EC_POINT * a, const EC_POINT * b, BN_CTX * ctx);

c_proto int EC_POINT_dbl(const EC_GROUP * group, EC_POINT * r, const EC_POINT * a, BN_CTX * ctx);

c_proto int EC_POINT_invert(const EC_GROUP * group, EC_POINT * a, BN_CTX * ctx);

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

c_proto void EC_ec_pre_comp_free(EC_PRE_COMP * arg0);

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

c_struct ECDSA_SIG_st {
  BIGNUM * r;
  BIGNUM * s;
};

c_proto int ossl_ec_scalar_mul_ladder(const EC_GROUP * group, EC_POINT * r, const BIGNUM * scalar, const EC_POINT * point, BN_CTX * ctx);

c_proto int ossl_ec_point_blind_coordinates(const EC_GROUP * group, EC_POINT * p, BN_CTX * ctx);

c_fn static inline int ec_point_ladder_pre(const EC_GROUP * group, EC_POINT * r, EC_POINT * s, EC_POINT * p, BN_CTX * ctx) {
  if (group->meth->ladder_pre != ((void *)0))
    return group->meth->ladder_pre(group, r, s, p, ctx);
  if (!EC_POINT_copy(s, p) || !EC_POINT_dbl(group, r, s, ctx))
    return 0;
  return 1;
}

c_fn static inline int ec_point_ladder_step(const EC_GROUP * group, EC_POINT * r, EC_POINT * s, EC_POINT * p, BN_CTX * ctx) {
  if (group->meth->ladder_step != ((void *)0))
    return group->meth->ladder_step(group, r, s, p, ctx);
  if (!EC_POINT_add(group, s, r, s, ctx) || !EC_POINT_dbl(group, r, r, ctx))
    return 0;
  return 1;
}

c_fn static inline int ec_point_ladder_post(const EC_GROUP * group, EC_POINT * r, EC_POINT * s, EC_POINT * p, BN_CTX * ctx) {
  if (group->meth->ladder_post != ((void *)0))
    return group->meth->ladder_post(group, r, s, p, ctx);
  return 1;
}

c_struct ec_pre_comp_st {
  const EC_GROUP * group;
  size_t blocksize;
  size_t numblocks;
  size_t w;
  EC_POINT * * points;
  size_t num;
  CRYPTO_REF_COUNT references;
};

c_fn static EC_PRE_COMP * ec_pre_comp_new(const EC_GROUP * group) {
  EC_PRE_COMP * ret = ((void *)0);
  if (!group)
    return ((void *)0);
  ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/ec/ec_mult.c", 57);
  if (ret == ((void *)0))
    return ret;
  ret->group = group;
  ret->blocksize = 8;
  ret->w = 4;
  if (!CRYPTO_NEW_REF(&ret->references, 1)) {
    CRYPTO_free(ret, "crypto/ec/ec_mult.c", 66);
    return ((void *)0);
  }
  return ret;
}

c_fn EC_PRE_COMP * EC_ec_pre_comp_dup(EC_PRE_COMP * pre) {
  int i;
  if (pre == ((void *)0) || !CRYPTO_UP_REF(&pre->references, &i))
    return ((void *)0);
  return pre;
}

c_fn void EC_ec_pre_comp_free(EC_PRE_COMP * pre) {
  int i;
  if (pre == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&pre->references, &i);
  ((void)0);
  ;
  if (i > 0)
    return;
  ;
  if (pre->points != ((void *)0)) {
    EC_POINT * * pts;
    for (pts = pre->points; *pts != ((void *)0); pts++)
      EC_POINT_free(*pts);
    CRYPTO_free(pre->points, "crypto/ec/ec_mult.c", 98);
  }
  CRYPTO_FREE_REF(&pre->references);
  CRYPTO_free(pre, "crypto/ec/ec_mult.c", 101);
}

c_fn int ossl_ec_scalar_mul_ladder(const EC_GROUP * group, EC_POINT * r, const BIGNUM * scalar, const EC_POINT * point, BN_CTX * ctx) {
  int i;
  int cardinality_bits;
  int group_top;
  int kbit;
  int pbit;
  int Z_is_one;
  EC_POINT * p = ((void *)0);
  EC_POINT * s = ((void *)0);
  BIGNUM * k = ((void *)0);
  BIGNUM * lambda = ((void *)0);
  BIGNUM * cardinality = ((void *)0);
  int ret = 0;
  if (point != ((void *)0) && EC_POINT_is_at_infinity(group, point))
    return EC_POINT_set_to_infinity(group, r);
  if (BN_is_zero(group->order)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 157, __func__), ERR_set_error)((16), (114), ((void *)0));
    return 0;
  }
  if (BN_is_zero(group->cofactor)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 161, __func__), ERR_set_error)((16), (164), ((void *)0));
    return 0;
  }
  BN_CTX_start(ctx);
  if (((p = EC_POINT_new(group)) == ((void *)0)) || ((s = EC_POINT_new(group)) == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 169, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (point == ((void *)0)) {
    if (!EC_POINT_copy(p, group->generator)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 175, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      goto err;
    }
  } else {
    if (!EC_POINT_copy(p, point)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 180, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  do {
    BN_set_flags((p)->X, (4));
    BN_set_flags((p)->Y, (4));
    BN_set_flags((p)->Z, (4));
  } while (0);
  do {
    BN_set_flags((r)->X, (4));
    BN_set_flags((r)->Y, (4));
    BN_set_flags((r)->Z, (4));
  } while (0);
  do {
    BN_set_flags((s)->X, (4));
    BN_set_flags((s)->Y, (4));
    BN_set_flags((s)->Z, (4));
  } while (0);
  cardinality = BN_CTX_get(ctx);
  lambda = BN_CTX_get(ctx);
  k = BN_CTX_get(ctx);
  if (k == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 193, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!BN_mul(cardinality, group->order, group->cofactor, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 198, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  cardinality_bits = BN_num_bits(cardinality);
  group_top = bn_get_top(cardinality);
  if ((bn_wexpand(k, group_top + 2) == ((void *)0)) || (bn_wexpand(lambda, group_top + 2) == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 212, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (BN_copy(k, scalar) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 228, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  BN_set_flags(k, 4);
  if ((BN_num_bits(k) > cardinality_bits) || (BN_is_negative(k))) {
    if (!BN_nnmod(k, k, cardinality, ctx)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 240, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  if (!bn_set_top_fixed(k, group_top)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 256, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!BN_add(lambda, k, cardinality)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 261, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!bn_set_top_fixed(lambda, group_top + 1)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 272, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  BN_set_flags(lambda, 4);
  if (!BN_add(k, lambda, cardinality)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 277, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  kbit = BN_is_bit_set(lambda, cardinality_bits);
  BN_consttime_swap(kbit, k, lambda, group_top + 2);
  group_top = bn_get_top(group->field);
  if ((bn_wexpand(s->X, group_top) == ((void *)0)) || (bn_wexpand(s->Y, group_top) == ((void *)0)) || (bn_wexpand(s->Z, group_top) == ((void *)0)) || (bn_wexpand(r->X, group_top) == ((void *)0)) || (bn_wexpand(r->Y, group_top) == ((void *)0)) || (bn_wexpand(r->Z, group_top) == ((void *)0)) || (bn_wexpand(p->X, group_top) == ((void *)0)) || (bn_wexpand(p->Y, group_top) == ((void *)0)) || (bn_wexpand(p->Z, group_top) == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 297, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!p->Z_is_one && (group->meth->make_affine == ((void *)0) || !group->meth->make_affine(group, p, ctx))) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 303, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ec_point_ladder_pre(group, r, s, p, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 309, __func__), ERR_set_error)((16), (153), ((void *)0));
    goto err;
  }
  pbit = 1;
  for (i = cardinality_bits - 1; i >= 0; i.-) {
    kbit = BN_is_bit_set(k, i) ^ pbit;
    do {
      BN_consttime_swap(kbit, (r)->X, (s)->X, group_top);
      BN_consttime_swap(kbit, (r)->Y, (s)->Y, group_top);
      BN_consttime_swap(kbit, (r)->Z, (s)->Z, group_top);
      Z_is_one = ((r)->Z_is_one ^ (s)->Z_is_one) & (kbit);
      (r)->Z_is_one ^= (Z_is_one);
      (s)->Z_is_one ^= (Z_is_one);
    } while (0);
    if (!ec_point_ladder_step(group, r, s, p, ctx)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 390, __func__), ERR_set_error)((16), (162), ((void *)0));
      goto err;
    }
    pbit ^= kbit;
  }
  do {
    BN_consttime_swap(pbit, (r)->X, (s)->X, group_top);
    BN_consttime_swap(pbit, (r)->Y, (s)->Y, group_top);
    BN_consttime_swap(pbit, (r)->Z, (s)->Z, group_top);
    Z_is_one = ((r)->Z_is_one ^ (s)->Z_is_one) & (pbit);
    (r)->Z_is_one ^= (Z_is_one);
    (s)->Z_is_one ^= (Z_is_one);
  } while (0);
  if (!ec_point_ladder_post(group, r, s, p, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 405, __func__), ERR_set_error)((16), (136), ((void *)0));
    goto err;
  }
  ret = 1;
  err:
  EC_POINT_free(p);
  EC_POINT_clear_free(s);
  BN_CTX_end(ctx);
  return ret;
}

c_fn int ossl_ec_wNAF_mul(const EC_GROUP * group, EC_POINT * r, const BIGNUM * scalar, size_t num, const EC_POINT * * points, const BIGNUM * * scalars, BN_CTX * ctx) {
  const EC_POINT * generator = ((void *)0);
  EC_POINT * tmp = ((void *)0);
  size_t totalnum;
  size_t blocksize = 0;
  size_t numblocks = 0;
  size_t pre_points_per_block = 0;
  size_t i;
  size_t j;
  int k;
  int r_is_inverted = 0;
  int r_is_at_infinity = 1;
  size_t * wsize = ((void *)0);
  signed char * * wNAF = ((void *)0);
  size_t * wNAF_len = ((void *)0);
  size_t max_len = 0;
  size_t num_val;
  EC_POINT * * val = ((void *)0);
  EC_POINT * * v;
  EC_POINT * * * val_sub = ((void *)0);
  const EC_PRE_COMP * pre_comp = ((void *)0);
  int num_scalar = 0;
  int ret = 0;
  if (!BN_is_zero(group->order) && !BN_is_zero(group->cofactor)) {
    if ((scalar != group->order) && (scalar != ((void *)0)) && (num == 0)) {
      return ossl_ec_scalar_mul_ladder(group, r, scalar, ((void *)0), ctx);
    }
    if ((scalar == ((void *)0)) && (num == 1) && (scalars[0] != group->order)) {
      return ossl_ec_scalar_mul_ladder(group, r, scalars[0], points[0], ctx);
    }
  }
  if (scalar != ((void *)0)) {
    generator = EC_GROUP_get0_generator(group);
    if (generator == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 501, __func__), ERR_set_error)((16), (113), ((void *)0));
      goto err;
    }
    pre_comp = group->pre_comp.ec;
    if (pre_comp && pre_comp->numblocks && (EC_POINT_cmp(group, generator, pre_comp->points[0], ctx) == 0)) {
      blocksize = pre_comp->blocksize;
      numblocks = (BN_num_bits(scalar) / blocksize) + 1;
      if (numblocks > pre_comp->numblocks)
        numblocks = pre_comp->numblocks;
      pre_points_per_block = (size_t)1 << (pre_comp->w - 1);
      if (pre_comp->num != (pre_comp->numblocks * pre_points_per_block)) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 528, __func__), ERR_set_error)((16), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
    } else {
      pre_comp = ((void *)0);
      numblocks = 1;
      num_scalar = 1;
    }
  }
  totalnum = num + numblocks;
  wsize = CRYPTO_malloc_array(totalnum, (sizeof((wsize[0]))), "crypto/ec/ec_mult.c", 542);
  wNAF_len = CRYPTO_malloc_array(totalnum, (sizeof((wNAF_len[0]))), "crypto/ec/ec_mult.c", 543);
  wNAF = CRYPTO_malloc_array(totalnum + 1, (sizeof((wNAF[0]))), "crypto/ec/ec_mult.c", 545);
  val_sub = CRYPTO_malloc_array(totalnum, (sizeof((val_sub[0]))), "crypto/ec/ec_mult.c", 546);
  if (wNAF != ((void *)0))
    wNAF[0] = ((void *)0);
  if (wsize == ((void *)0) || wNAF_len == ((void *)0) || wNAF == ((void *)0) || val_sub == ((void *)0))
    goto err;
  num_val = 0;
  for (i = 0; i < num + num_scalar; i++) {
    size_t bits;
    bits = i < num ? BN_num_bits(scalars[i]) : BN_num_bits(scalar);
    wsize[i] = ((size_t)((bits) >= 2000 ? 6 : (bits) >= 800 ? 5 : (bits) >= 300 ? 4 : (bits) >= 70 ? 3 : (bits) >= 20 ? 2 : 1));
    num_val += (size_t)1 << (wsize[i] - 1);
    wNAF[i + 1] = ((void *)0);
    wNAF[i] = bn_compute_wNAF((i < num ? scalars[i] : scalar), (int)wsize[i], &wNAF_len[i]);
    if (wNAF[i] == ((void *)0))
      goto err;
    if (wNAF_len[i] > max_len)
      max_len = wNAF_len[i];
  }
  if (numblocks) {
    if (pre_comp == ((void *)0)) {
      if (num_scalar != 1) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 580, __func__), ERR_set_error)((16), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
    } else {
      signed char * tmp_wNAF = ((void *)0);
      size_t tmp_len = 0;
      if (num_scalar != 0) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 589, __func__), ERR_set_error)((16), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      wsize[num] = pre_comp->w;
      tmp_wNAF = bn_compute_wNAF(scalar, (int)wsize[num], &tmp_len);
      if (!tmp_wNAF)
        goto err;
      if (tmp_len <= max_len) {
        numblocks = 1;
        totalnum = num + 1;
        wNAF[num] = tmp_wNAF;
        wNAF[num + 1] = ((void *)0);
        wNAF_len[num] = tmp_len;
        val_sub[num] = pre_comp->points;
      } else {
        signed char * pp;
        EC_POINT * * tmp_points;
        if (tmp_len < numblocks * blocksize) {
          numblocks = (tmp_len + blocksize - 1) / blocksize;
          if (numblocks > pre_comp->numblocks) {
            (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 632, __func__), ERR_set_error)((16), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
            CRYPTO_free(tmp_wNAF, "crypto/ec/ec_mult.c", 633);
            goto err;
          }
          totalnum = num + numblocks;
        }
        pp = tmp_wNAF;
        tmp_points = pre_comp->points;
        for (i = num; i < totalnum; i++) {
          if (i < totalnum - 1) {
            wNAF_len[i] = blocksize;
            if (tmp_len < blocksize) {
              (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 647, __func__), ERR_set_error)((16), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
              CRYPTO_free(tmp_wNAF, "crypto/ec/ec_mult.c", 648);
              goto err;
            }
            tmp_len -= blocksize;
          } else
            wNAF_len[i] = tmp_len;
          wNAF[i + 1] = ((void *)0);
          wNAF[i] = CRYPTO_malloc(wNAF_len[i], "crypto/ec/ec_mult.c", 660);
          if (wNAF[i] == ((void *)0)) {
            CRYPTO_free(tmp_wNAF, "crypto/ec/ec_mult.c", 662);
            goto err;
          }
          memcpy(wNAF[i], pp, wNAF_len[i]);
          if (wNAF_len[i] > max_len)
            max_len = wNAF_len[i];
          if (*tmp_points == ((void *)0)) {
            (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 670, __func__), ERR_set_error)((16), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
            CRYPTO_free(tmp_wNAF, "crypto/ec/ec_mult.c", 671);
            goto err;
          }
          val_sub[i] = tmp_points;
          tmp_points += pre_points_per_block;
          pp += blocksize;
        }
        CRYPTO_free(tmp_wNAF, "crypto/ec/ec_mult.c", 678);
      }
    }
  }
  val = CRYPTO_malloc_array(num_val + 1, (sizeof((val[0]))), "crypto/ec/ec_mult.c", 688);
  if (val == ((void *)0))
    goto err;
  val[num_val] = ((void *)0);
  v = val;
  for (i = 0; i < num + num_scalar; i++) {
    val_sub[i] = v;
    for (j = 0; j < ((size_t)1 << (wsize[i] - 1)); j++) {
      *v = EC_POINT_new(group);
      if (*v == ((void *)0))
        goto err;
      v++;
    }
  }
  if (!(v == val + num_val)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 705, __func__), ERR_set_error)((16), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if ((tmp = EC_POINT_new(group)) == ((void *)0))
    goto err;
  for (i = 0; i < num + num_scalar; i++) {
    if (i < num) {
      if (!EC_POINT_copy(val_sub[i][0], points[i]))
        goto err;
    } else {
      if (!EC_POINT_copy(val_sub[i][0], generator))
        goto err;
    }
    if (wsize[i] > 1) {
      if (!EC_POINT_dbl(group, tmp, val_sub[i][0], ctx))
        goto err;
      for (j = 1; j < ((size_t)1 << (wsize[i] - 1)); j++) {
        if (!EC_POINT_add(group, val_sub[i][j], val_sub[i][j - 1], tmp, ctx))
          goto err;
      }
    }
  }
  if (group->meth->points_make_affine == ((void *)0) || !group->meth->points_make_affine(group, num_val, val, ctx))
    goto err;
  r_is_at_infinity = 1;
  if (max_len > 2147483647)
    goto err;
  for (k = (int)(max_len - 1); k >= 0; k.-) {
    if (!r_is_at_infinity) {
      if (!EC_POINT_dbl(group, r, r, ctx))
        goto err;
    }
    for (i = 0; i < totalnum; i++) {
      if (wNAF_len[i] > (size_t)k) {
        int digit = wNAF[i][k];
        int is_neg;
        if (digit) {
          is_neg = digit < 0;
          if (is_neg)
            digit = -digit;
          if (is_neg != r_is_inverted) {
            if (!r_is_at_infinity) {
              if (!EC_POINT_invert(group, r, ctx))
                goto err;
            }
            r_is_inverted = !r_is_inverted;
          }
          if (r_is_at_infinity) {
            if (!EC_POINT_copy(r, val_sub[i][digit >> 1]))
              goto err;
            if (!ossl_ec_point_blind_coordinates(group, r, ctx)) {
              (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 786, __func__), ERR_set_error)((16), (163), ((void *)0));
              goto err;
            }
            r_is_at_infinity = 0;
          } else {
            if (!EC_POINT_add(group, r, r, val_sub[i][digit >> 1], ctx))
              goto err;
          }
        }
      }
    }
  }
  if (r_is_at_infinity) {
    if (!EC_POINT_set_to_infinity(group, r))
      goto err;
  } else {
    if (r_is_inverted)
      if (!EC_POINT_invert(group, r, ctx))
        goto err;
  }
  ret = 1;
  err:
  EC_POINT_free(tmp);
  CRYPTO_free(wsize, "crypto/ec/ec_mult.c", 813);
  CRYPTO_free(wNAF_len, "crypto/ec/ec_mult.c", 814);
  if (wNAF != ((void *)0)) {
    signed char * * w;
    for (w = wNAF; *w != ((void *)0); w++)
      CRYPTO_free(*w, "crypto/ec/ec_mult.c", 819);
    CRYPTO_free(wNAF, "crypto/ec/ec_mult.c", 821);
  }
  if (val != ((void *)0)) {
    for (v = val; *v != ((void *)0); v++)
      EC_POINT_clear_free(*v);
    CRYPTO_free(val, "crypto/ec/ec_mult.c", 827);
  }
  CRYPTO_free(val_sub, "crypto/ec/ec_mult.c", 829);
  return ret;
}

c_fn int ossl_ec_wNAF_precompute_mult(EC_GROUP * group, BN_CTX * ctx) {
  const EC_POINT * generator;
  EC_POINT * tmp_point = ((void *)0);
  EC_POINT * base = ((void *)0);
  EC_POINT * * var;
  const BIGNUM * order;
  size_t i;
  size_t bits;
  size_t w;
  size_t pre_points_per_block;
  size_t blocksize;
  size_t numblocks;
  size_t num;
  EC_POINT * * points = ((void *)0);
  EC_PRE_COMP * pre_comp;
  int ret = 0;
  int used_ctx = 0;
  BN_CTX * new_ctx = ((void *)0);
  EC_pre_comp_free(group);
  if ((pre_comp = ec_pre_comp_new(group)) == ((void *)0))
    return 0;
  generator = EC_GROUP_get0_generator(group);
  if (generator == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 874, __func__), ERR_set_error)((16), (113), ((void *)0));
    goto err;
  }
  if (ctx == ((void *)0))
    ctx = new_ctx = BN_CTX_new();
  if (ctx == ((void *)0))
    goto err;
  BN_CTX_start(ctx);
  used_ctx = 1;
  order = EC_GROUP_get0_order(group);
  if (order == ((void *)0))
    goto err;
  if (BN_is_zero(order)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 892, __func__), ERR_set_error)((16), (114), ((void *)0));
    goto err;
  }
  bits = BN_num_bits(order);
  blocksize = 8;
  w = 4;
  if (((size_t)((bits) >= 2000 ? 6 : (bits) >= 800 ? 5 : (bits) >= 300 ? 4 : (bits) >= 70 ? 3 : (bits) >= 20 ? 2 : 1)) > w) {
    w = ((size_t)((bits) >= 2000 ? 6 : (bits) >= 800 ? 5 : (bits) >= 300 ? 4 : (bits) >= 70 ? 3 : (bits) >= 20 ? 2 : 1));
  }
  numblocks = (bits + blocksize - 1) / blocksize;
  pre_points_per_block = (size_t)1 << (w - 1);
  num = pre_points_per_block * numblocks;
  points = CRYPTO_malloc_array(num + 1, (sizeof((*points))), "crypto/ec/ec_mult.c", 918);
  if (points == ((void *)0))
    goto err;
  var = points;
  var[num] = ((void *)0);
  for (i = 0; i < num; i++) {
    if ((var[i] = EC_POINT_new(group)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 926, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  if ((tmp_point = EC_POINT_new(group)) == ((void *)0) || (base = EC_POINT_new(group)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 933, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EC_POINT_copy(base, generator))
    goto err;
  for (i = 0; i < numblocks; i++) {
    size_t j;
    if (!EC_POINT_dbl(group, tmp_point, base, ctx))
      goto err;
    if (!EC_POINT_copy(*var++, base))
      goto err;
    for (j = 1; j < pre_points_per_block; j++, var++) {
      if (!EC_POINT_add(group, *var, tmp_point, *(var - 1), ctx))
        goto err;
    }
    if (i < numblocks - 1) {
      size_t k;
      if (blocksize <= 2) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_mult.c", 965, __func__), ERR_set_error)((16), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      if (!EC_POINT_dbl(group, base, tmp_point, ctx))
        goto err;
      for (k = 2; k < blocksize; k++) {
        if (!EC_POINT_dbl(group, base, base, ctx))
          goto err;
      }
    }
  }
  if (group->meth->points_make_affine == ((void *)0) || !group->meth->points_make_affine(group, num, points, ctx))
    goto err;
  pre_comp->group = group;
  pre_comp->blocksize = blocksize;
  pre_comp->numblocks = numblocks;
  pre_comp->w = w;
  pre_comp->points = points;
  points = ((void *)0);
  pre_comp->num = num;
  group->pre_comp_type = PCT_ec, group->pre_comp.ec = pre_comp;
  pre_comp = ((void *)0);
  ret = 1;
  err:
  if (used_ctx)
    BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  EC_ec_pre_comp_free(pre_comp);
  if (points) {
    EC_POINT * * p;
    for (p = points; *p != ((void *)0); p++)
      EC_POINT_free(*p);
    CRYPTO_free(points, "crypto/ec/ec_mult.c", 1005);
  }
  EC_POINT_free(tmp_point);
  EC_POINT_free(base);
  return ret;
}

c_fn int ossl_ec_wNAF_have_precompute_mult(const EC_GROUP * group) {
  return group->pre_comp_type == PCT_ec && group->pre_comp.ec != ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcMult
