import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcdsaOssl

open C99

c_tu_begin sourceTU "crypto/ec/ecdsa_ossl.c"


c_typedef unsigned long size_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_secure_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto int BN_nnmod(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mod_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_rshift(BIGNUM * r, const BIGNUM * a, int n);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto int BN_set_bit(BIGNUM * a, int n);

c_proto int BN_mod_mul_montgomery(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int bn_mul_mont_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int bn_to_mont_fixed_top(BIGNUM * r, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int bn_mod_add_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m);

c_proto int ossl_bn_is_word_fixed_top(const BIGNUM * a, const BN_ULONG w);

c_proto int ossl_bn_priv_rand_range_fixed_top(BIGNUM * r, const BIGNUM * range, unsigned int strength, BN_CTX * ctx);

c_proto int ossl_bn_gen_dsa_nonce_fixed_top(BIGNUM * out, const BIGNUM * range, const BIGNUM * priv, const unsigned char * message, size_t message_len, BN_CTX * ctx);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_fwd struct ec_method_st;

c_typedef struct ec_method_st EC_METHOD;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto const BIGNUM * EC_GROUP_get0_order(const EC_GROUP * group);

c_proto EC_POINT * EC_POINT_new(const EC_GROUP * group);

c_proto void EC_POINT_free(EC_POINT * point);

c_proto int EC_POINT_get_affine_coordinates(const EC_GROUP * group, const EC_POINT * p, BIGNUM * x, BIGNUM * y, BN_CTX * ctx);

c_proto int EC_POINT_mul(const EC_GROUP * group, EC_POINT * r, const BIGNUM * n, const EC_POINT * q, const BIGNUM * m, BN_CTX * ctx);

c_proto extern const EC_GROUP * EC_KEY_get0_group(const EC_KEY * key);

c_proto extern const BIGNUM * EC_KEY_get0_private_key(const EC_KEY * key);

c_proto extern const EC_POINT * EC_KEY_get0_public_key(const EC_KEY * key);

c_proto extern int EC_KEY_can_sign(const EC_KEY * eckey);

c_fwd struct ECDSA_SIG_st;

c_typedef struct ECDSA_SIG_st ECDSA_SIG;

c_proto ECDSA_SIG * ECDSA_SIG_new(void);

c_proto void ECDSA_SIG_free(ECDSA_SIG * sig);

c_proto extern ECDSA_SIG * d2i_ECDSA_SIG(ECDSA_SIG * * a, const unsigned char * * in, long len);

c_proto extern int i2d_ECDSA_SIG(const ECDSA_SIG * a, unsigned char * * out);

c_proto extern ECDSA_SIG * ECDSA_do_sign_ex(const unsigned char * dgst, int dgstlen, const BIGNUM * kinv, const BIGNUM * rp, EC_KEY * eckey);

c_proto extern int ECDSA_do_verify(const unsigned char * dgst, int dgst_len, const ECDSA_SIG * sig, EC_KEY * eckey);

c_proto extern int ECDSA_size(const EC_KEY * eckey);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_proto int ossl_ec_group_do_inverse_ord(const EC_GROUP * group, BIGNUM * res, const BIGNUM * x, BN_CTX * ctx);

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

c_proto int ossl_gen_deterministic_nonce_rfc6979(BIGNUM * out, const BIGNUM * q, const BIGNUM * priv, const unsigned char * message, size_t message_len, const char * digestname, OSSL_LIB_CTX * libctx, const char * propq);

c_proto static int ecdsa_sign_setup(EC_KEY * eckey, BN_CTX * ctx_in, BIGNUM * * kinvp, BIGNUM * * rp, const unsigned char * dgst, int dlen, unsigned int nonce_type, const char * digestname, OSSL_LIB_CTX * libctx, const char * propq);

c_fn int ossl_ecdsa_sign_setup(EC_KEY * eckey, BN_CTX * ctx_in, BIGNUM * * kinvp, BIGNUM * * rp) {
  if (eckey->group->meth->ecdsa_sign_setup == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 43, __func__), ERR_set_error)((16), (170), ((void *)0));
    return 0;
  }
  return eckey->group->meth->ecdsa_sign_setup(eckey, ctx_in, kinvp, rp);
}

c_fn ECDSA_SIG * ossl_ecdsa_sign_sig(const unsigned char * dgst, int dgst_len, const BIGNUM * in_kinv, const BIGNUM * in_r, EC_KEY * eckey) {
  if (eckey->group->meth->ecdsa_sign_sig == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 55, __func__), ERR_set_error)((16), (170), ((void *)0));
    return ((void *)0);
  }
  return eckey->group->meth->ecdsa_sign_sig(dgst, dgst_len, in_kinv, in_r, eckey);
}

c_fn int ossl_ecdsa_verify_sig(const unsigned char * dgst, int dgst_len, const ECDSA_SIG * sig, EC_KEY * eckey) {
  if (eckey->group->meth->ecdsa_verify_sig == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 67, __func__), ERR_set_error)((16), (170), ((void *)0));
    return 0;
  }
  return eckey->group->meth->ecdsa_verify_sig(dgst, dgst_len, sig, eckey);
}

c_fn int ossl_ecdsa_sign(int type, const unsigned char * dgst, int dlen, unsigned char * sig, unsigned int * siglen, const BIGNUM * kinv, const BIGNUM * r, EC_KEY * eckey) {
  ECDSA_SIG * s;
  if (sig == ((void *)0) && (kinv == ((void *)0) || r == ((void *)0))) {
    *siglen = ECDSA_size(eckey);
    return 1;
  }
  s = ECDSA_do_sign_ex(dgst, dlen, kinv, r, eckey);
  if (s == ((void *)0)) {
    *siglen = 0;
    return 0;
  }
  *siglen = i2d_ECDSA_SIG(s, sig != ((void *)0) ? &sig : ((void *)0));
  ECDSA_SIG_free(s);
  return 1;
}

c_fn int ossl_ecdsa_deterministic_sign(const unsigned char * dgst, int dlen, unsigned char * sig, unsigned int * siglen, EC_KEY * eckey, unsigned int nonce_type, const char * digestname, OSSL_LIB_CTX * libctx, const char * propq) {
  ECDSA_SIG * s;
  BIGNUM * kinv = ((void *)0);
  BIGNUM * r = ((void *)0);
  int ret = 0;
  if (sig == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 106, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (digestname == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 110, __func__), ERR_set_error)((16), (151), ((void *)0));
    return 0;
  }
  *siglen = 0;
  if (!ecdsa_sign_setup(eckey, ((void *)0), &kinv, &r, dgst, dlen, nonce_type, digestname, libctx, propq))
    return 0;
  s = ECDSA_do_sign_ex(dgst, dlen, kinv, r, eckey);
  if (s == ((void *)0))
    goto end;
  *siglen = i2d_ECDSA_SIG(s, &sig);
  ECDSA_SIG_free(s);
  ret = 1;
  end:
  BN_clear_free(kinv);
  BN_clear_free(r);
  return ret;
}

c_fn static int ecdsa_sign_setup(EC_KEY * eckey, BN_CTX * ctx_in, BIGNUM * * kinvp, BIGNUM * * rp, const unsigned char * dgst, int dlen, unsigned int nonce_type, const char * digestname, OSSL_LIB_CTX * libctx, const char * propq) {
  BN_CTX * ctx = ((void *)0);
  BIGNUM * k = ((void *)0);
  BIGNUM * r = ((void *)0);
  BIGNUM * X = ((void *)0);
  const BIGNUM * order;
  EC_POINT * tmp_point = ((void *)0);
  const EC_GROUP * group;
  int ret = 0;
  int order_bits;
  const BIGNUM * priv_key;
  if (eckey == ((void *)0) || (group = EC_KEY_get0_group(eckey)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 148, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((priv_key = EC_KEY_get0_private_key(eckey)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 152, __func__), ERR_set_error)((16), (125), ((void *)0));
    return 0;
  }
  if (!EC_KEY_can_sign(eckey)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 157, __func__), ERR_set_error)((16), (159), ((void *)0));
    return 0;
  }
  if ((ctx = ctx_in) == ((void *)0)) {
    if ((ctx = BN_CTX_new_ex(eckey->libctx)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 163, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
      return 0;
    }
  }
  k = BN_secure_new();
  r = BN_new();
  X = BN_new();
  if (k == ((void *)0) || r == ((void *)0) || X == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 172, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((tmp_point = EC_POINT_new(group)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 176, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((order = EC_GROUP_get0_order(group)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 181, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  order_bits = BN_num_bits(order);
  if (order_bits < 64 || !BN_set_bit(k, order_bits) || !BN_set_bit(r, order_bits) || !BN_set_bit(X, order_bits))
    goto err;
  do {
    do {
      int res = 0;
      if (dgst != ((void *)0)) {
        if (nonce_type == 1) {
          res = ossl_gen_deterministic_nonce_rfc6979(k, order, priv_key, dgst, dlen, digestname, libctx, propq);
        } else {
          res = ossl_bn_gen_dsa_nonce_fixed_top(k, order, priv_key, dgst, dlen, ctx);
        }
      } else {
        res = ossl_bn_priv_rand_range_fixed_top(k, order, 0, ctx);
      }
      if (!res) {
        (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 214, __func__), ERR_set_error)((16), (158), ((void *)0));
        goto err;
      }
    } while (ossl_bn_is_word_fixed_top(k, 0));
    if (!EC_POINT_mul(group, tmp_point, k, ((void *)0), ((void *)0), ctx)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 221, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!EC_POINT_get_affine_coordinates(group, tmp_point, X, ((void *)0), ctx)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 226, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!BN_nnmod(r, X, order, ctx)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 231, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
      goto err;
    }
  } while (BN_is_zero(r));
  if (!ossl_ec_group_do_inverse_ord(group, k, k, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 238, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  BN_clear_free(*rp);
  BN_clear_free(*kinvp);
  *rp = r;
  *kinvp = k;
  ret = 1;
  err:
  if (!ret) {
    BN_clear_free(k);
    BN_clear_free(r);
  }
  if (ctx != ctx_in)
    BN_CTX_free(ctx);
  EC_POINT_free(tmp_point);
  BN_clear_free(X);
  return ret;
}

c_fn int ossl_ecdsa_simple_sign_setup(EC_KEY * eckey, BN_CTX * ctx_in, BIGNUM * * kinvp, BIGNUM * * rp) {
  return ecdsa_sign_setup(eckey, ctx_in, kinvp, rp, ((void *)0), 0, 0, ((void *)0), ((void *)0), ((void *)0));
}

c_fn ECDSA_SIG * ossl_ecdsa_simple_sign_sig(const unsigned char * dgst, int dgst_len, const BIGNUM * in_kinv, const BIGNUM * in_r, EC_KEY * eckey) {
  int ok = 0;
  int i;
  int retries = 0;
  BIGNUM * kinv = ((void *)0);
  BIGNUM * s;
  BIGNUM * m = ((void *)0);
  const BIGNUM * order;
  const BIGNUM * ckinv;
  BN_CTX * ctx = ((void *)0);
  const EC_GROUP * group;
  ECDSA_SIG * ret;
  const BIGNUM * priv_key;
  group = EC_KEY_get0_group(eckey);
  priv_key = EC_KEY_get0_private_key(eckey);
  if (group == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 285, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (priv_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 289, __func__), ERR_set_error)((16), (125), ((void *)0));
    return ((void *)0);
  }
  if (!EC_KEY_can_sign(eckey)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 294, __func__), ERR_set_error)((16), (159), ((void *)0));
    return ((void *)0);
  }
  ret = ECDSA_SIG_new();
  if (ret == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 300, __func__), ERR_set_error)((16), ((42 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  ret->r = BN_new();
  ret->s = BN_new();
  if (ret->r == ((void *)0) || ret->s == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 306, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  s = ret->s;
  if ((ctx = BN_CTX_new_ex(eckey->libctx)) == ((void *)0) || (m = BN_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 313, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((order = EC_GROUP_get0_order(group)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 318, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  i = BN_num_bits(order);
  if (8 * dgst_len > i)
    dgst_len = (i + 7) / 8;
  if (!BN_bin2bn(dgst, dgst_len, m)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 329, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((8 * dgst_len > i) && !BN_rshift(m, m, 8 - (i & 7))) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 334, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  do {
    if (in_kinv == ((void *)0) || in_r == ((void *)0)) {
      if (!ecdsa_sign_setup(eckey, ctx, &kinv, &ret->r, dgst, dgst_len, 0, ((void *)0), ((void *)0), ((void *)0))) {
        (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 341, __func__), ERR_set_error)((16), ((42 | (2 << 18L))), ((void *)0));
        goto err;
      }
      ckinv = kinv;
    } else {
      ckinv = in_kinv;
      if (BN_copy(ret->r, in_r) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 348, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
        goto err;
      }
    }
    if (!bn_to_mont_fixed_top(s, ret->r, group->mont_data, ctx) || !bn_mul_mont_fixed_top(s, s, priv_key, group->mont_data, ctx)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 362, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!bn_mod_add_fixed_top(s, s, m, order)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 366, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!bn_to_mont_fixed_top(s, s, group->mont_data, ctx) || !BN_mod_mul_montgomery(s, s, ckinv, group->mont_data, ctx)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 375, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (BN_is_zero(s)) {
      if (in_kinv != ((void *)0) && in_r != ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 385, __func__), ERR_set_error)((16), (157), ((void *)0));
        goto err;
      }
      if (retries++ > 8) {
        (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 390, __func__), ERR_set_error)((16), (176), ((void *)0));
        goto err;
      }
    } else {
      break;
    }
  } while (1);
  ok = 1;
  err:
  if (!ok) {
    ECDSA_SIG_free(ret);
    ret = ((void *)0);
  }
  BN_CTX_free(ctx);
  BN_clear_free(m);
  BN_clear_free(kinv);
  return ret;
}

c_fn int ossl_ecdsa_verify(int type, const unsigned char * dgst, int dgst_len, const unsigned char * sigbuf, int sig_len, EC_KEY * eckey) {
  ECDSA_SIG * s;
  const unsigned char * p = sigbuf;
  unsigned char * der = ((void *)0);
  int derlen = -1;
  int ret = -1;
  s = ECDSA_SIG_new();
  if (s == ((void *)0))
    return ret;
  if (d2i_ECDSA_SIG(&s, &p, sig_len) == ((void *)0))
    goto err;
  derlen = i2d_ECDSA_SIG(s, &der);
  if (derlen != sig_len || memcmp(sigbuf, der, derlen) != 0)
    goto err;
  ret = ECDSA_do_verify(dgst, dgst_len, s, eckey);
  err:
  CRYPTO_free(der, "crypto/ec/ecdsa_ossl.c", 437);
  ECDSA_SIG_free(s);
  return ret;
}

c_fn int ossl_ecdsa_simple_verify_sig(const unsigned char * dgst, int dgst_len, const ECDSA_SIG * sig, EC_KEY * eckey) {
  int ret = -1;
  int i;
  BN_CTX * ctx;
  const BIGNUM * order;
  BIGNUM * u1;
  BIGNUM * u2;
  BIGNUM * m;
  BIGNUM * X;
  EC_POINT * point = ((void *)0);
  const EC_GROUP * group;
  const EC_POINT * pub_key;
  if (eckey == ((void *)0) || (group = EC_KEY_get0_group(eckey)) == ((void *)0) || (pub_key = EC_KEY_get0_public_key(eckey)) == ((void *)0) || sig == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 455, __func__), ERR_set_error)((16), (124), ((void *)0));
    return -1;
  }
  if (!EC_KEY_can_sign(eckey)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 460, __func__), ERR_set_error)((16), (159), ((void *)0));
    return -1;
  }
  ctx = BN_CTX_new_ex(eckey->libctx);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 466, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    return -1;
  }
  BN_CTX_start(ctx);
  u1 = BN_CTX_get(ctx);
  u2 = BN_CTX_get(ctx);
  m = BN_CTX_get(ctx);
  X = BN_CTX_get(ctx);
  if (X == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 475, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  order = EC_GROUP_get0_order(group);
  if (order == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 481, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (BN_is_zero(sig->r) || BN_is_negative(sig->r) || BN_ucmp(sig->r, order) >= 0 || BN_is_zero(sig->s) || BN_is_negative(sig->s) || BN_ucmp(sig->s, order) >= 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 486, __func__), ERR_set_error)((16), (156), ((void *)0));
    ret = 0;
    goto err;
  }
  if (!ossl_ec_group_do_inverse_ord(group, u2, sig->s, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 492, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  i = BN_num_bits(order);
  if (8 * dgst_len > i)
    dgst_len = (i + 7) / 8;
  if (!BN_bin2bn(dgst, dgst_len, m)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 503, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((8 * dgst_len > i) && !BN_rshift(m, m, 8 - (i & 7))) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 508, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!BN_mod_mul(u1, m, u2, order, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 513, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!BN_mod_mul(u2, sig->r, u2, order, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 518, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((point = EC_POINT_new(group)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 523, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EC_POINT_mul(group, point, u1, pub_key, u2, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 527, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EC_POINT_get_affine_coordinates(group, point, X, ((void *)0), ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 532, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!BN_nnmod(u1, X, order, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecdsa_ossl.c", 537, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ret = (BN_ucmp(u1, sig->r) == 0);
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  EC_POINT_free(point);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcdsaOssl
