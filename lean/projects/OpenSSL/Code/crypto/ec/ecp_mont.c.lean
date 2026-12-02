import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcpMont

open C99

c_tu_begin sourceTU "crypto/ec/ecp_mont.c"


c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_typedef unsigned long size_t;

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto BN_CTX * BN_CTX_secure_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto BIGNUM * BN_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_mod_exp_mont(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * m_ctx);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_proto BN_MONT_CTX * BN_MONT_CTX_new(void);

c_proto int BN_mod_mul_montgomery(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int BN_to_montgomery(BIGNUM * r, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int BN_from_montgomery(BIGNUM * r, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto void BN_MONT_CTX_free(BN_MONT_CTX * mont);

c_proto int BN_MONT_CTX_set(BN_MONT_CTX * mont, const BIGNUM * mod, BN_CTX * ctx);

c_proto BN_MONT_CTX * BN_MONT_CTX_copy(BN_MONT_CTX * to, BN_MONT_CTX * from);

c_fwd struct ec_method_st;

c_typedef struct ec_method_st EC_METHOD;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_fwd struct ECDSA_SIG_st;

c_typedef struct ECDSA_SIG_st ECDSA_SIG;

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_proto int ossl_ec_GFp_simple_group_init(EC_GROUP * arg0);

c_proto void ossl_ec_GFp_simple_group_finish(EC_GROUP * arg0);

c_proto void ossl_ec_GFp_simple_group_clear_finish(EC_GROUP * arg0);

c_proto int ossl_ec_GFp_simple_group_copy(EC_GROUP * arg0, const EC_GROUP * arg1);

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

c_proto int ossl_ec_GFp_simple_point_get_affine_coordinates(const EC_GROUP * arg0, const EC_POINT * arg1, BIGNUM * x, BIGNUM * y, BN_CTX * arg4);

c_proto int ossl_ec_GFp_simple_add(const EC_GROUP * arg0, EC_POINT * r, const EC_POINT * a, const EC_POINT * b, BN_CTX * arg4);

c_proto int ossl_ec_GFp_simple_dbl(const EC_GROUP * arg0, EC_POINT * r, const EC_POINT * a, BN_CTX * arg3);

c_proto int ossl_ec_GFp_simple_invert(const EC_GROUP * arg0, EC_POINT * arg1, BN_CTX * arg2);

c_proto int ossl_ec_GFp_simple_is_at_infinity(const EC_GROUP * arg0, const EC_POINT * arg1);

c_proto int ossl_ec_GFp_simple_is_on_curve(const EC_GROUP * arg0, const EC_POINT * arg1, BN_CTX * arg2);

c_proto int ossl_ec_GFp_simple_cmp(const EC_GROUP * arg0, const EC_POINT * a, const EC_POINT * b, BN_CTX * arg3);

c_proto int ossl_ec_GFp_simple_make_affine(const EC_GROUP * arg0, EC_POINT * arg1, BN_CTX * arg2);

c_proto int ossl_ec_GFp_simple_points_make_affine(const EC_GROUP * arg0, size_t num, EC_POINT * * arg2, BN_CTX * arg3);

c_proto int ossl_ec_GFp_simple_blind_coordinates(const EC_GROUP * group, EC_POINT * p, BN_CTX * ctx);

c_proto int ossl_ec_GFp_simple_ladder_pre(const EC_GROUP * group, EC_POINT * r, EC_POINT * s, EC_POINT * p, BN_CTX * ctx);

c_proto int ossl_ec_GFp_simple_ladder_step(const EC_GROUP * group, EC_POINT * r, EC_POINT * s, EC_POINT * p, BN_CTX * ctx);

c_proto int ossl_ec_GFp_simple_ladder_post(const EC_GROUP * group, EC_POINT * r, EC_POINT * s, EC_POINT * p, BN_CTX * ctx);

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

c_fn const EC_METHOD * EC_GFp_mont_method(void) {
  static const EC_METHOD ret = {
    1, 406, ossl_ec_GFp_mont_group_init, ossl_ec_GFp_mont_group_finish, ossl_ec_GFp_mont_group_clear_finish, ossl_ec_GFp_mont_group_copy, ossl_ec_GFp_mont_group_set_curve, ossl_ec_GFp_simple_group_get_curve,
    ossl_ec_GFp_simple_group_get_degree, ossl_ec_group_simple_order_bits, ossl_ec_GFp_simple_group_check_discriminant, ossl_ec_GFp_simple_point_init, ossl_ec_GFp_simple_point_finish, ossl_ec_GFp_simple_point_clear_finish, ossl_ec_GFp_simple_point_copy, ossl_ec_GFp_simple_point_set_to_infinity,
    ossl_ec_GFp_simple_point_set_affine_coordinates, ossl_ec_GFp_simple_point_get_affine_coordinates, 0, 0, 0, ossl_ec_GFp_simple_add, ossl_ec_GFp_simple_dbl, ossl_ec_GFp_simple_invert,
    ossl_ec_GFp_simple_is_at_infinity, ossl_ec_GFp_simple_is_on_curve, ossl_ec_GFp_simple_cmp, ossl_ec_GFp_simple_make_affine, ossl_ec_GFp_simple_points_make_affine, 0, 0, 0,
    ossl_ec_GFp_mont_field_mul, ossl_ec_GFp_mont_field_sqr, 0, ossl_ec_GFp_mont_field_inv, ossl_ec_GFp_mont_field_encode, ossl_ec_GFp_mont_field_decode, ossl_ec_GFp_mont_field_set_to_one, ossl_ec_key_simple_priv2oct,
    ossl_ec_key_simple_oct2priv, 0, ossl_ec_key_simple_generate_key, ossl_ec_key_simple_check_key, ossl_ec_key_simple_generate_public_key, 0, 0, ossl_ecdh_simple_compute_key,
    ossl_ecdsa_simple_sign_setup, ossl_ecdsa_simple_sign_sig, ossl_ecdsa_simple_verify_sig, 0, ossl_ec_GFp_simple_blind_coordinates, ossl_ec_GFp_simple_ladder_pre, ossl_ec_GFp_simple_ladder_step, ossl_ec_GFp_simple_ladder_post
  };
  return &ret;
}

c_fn int ossl_ec_GFp_mont_group_init(EC_GROUP * group) {
  int ok;
  ok = ossl_ec_GFp_simple_group_init(group);
  group->field_data1 = ((void *)0);
  group->field_data2 = ((void *)0);
  return ok;
}

c_fn void ossl_ec_GFp_mont_group_finish(EC_GROUP * group) {
  BN_MONT_CTX_free(group->field_data1);
  group->field_data1 = ((void *)0);
  BN_free(group->field_data2);
  group->field_data2 = ((void *)0);
  ossl_ec_GFp_simple_group_finish(group);
}

c_fn void ossl_ec_GFp_mont_group_clear_finish(EC_GROUP * group) {
  BN_MONT_CTX_free(group->field_data1);
  group->field_data1 = ((void *)0);
  BN_clear_free(group->field_data2);
  group->field_data2 = ((void *)0);
  ossl_ec_GFp_simple_group_clear_finish(group);
}

c_fn int ossl_ec_GFp_mont_group_copy(EC_GROUP * dest, const EC_GROUP * src) {
  BN_MONT_CTX_free(dest->field_data1);
  dest->field_data1 = ((void *)0);
  BN_clear_free(dest->field_data2);
  dest->field_data2 = ((void *)0);
  if (!ossl_ec_GFp_simple_group_copy(dest, src))
    return 0;
  if (src->field_data1 != ((void *)0)) {
    dest->field_data1 = BN_MONT_CTX_new();
    if (dest->field_data1 == ((void *)0))
      return 0;
    if (!BN_MONT_CTX_copy(dest->field_data1, src->field_data1))
      goto err;
  }
  if (src->field_data2 != ((void *)0)) {
    dest->field_data2 = BN_dup(src->field_data2);
    if (dest->field_data2 == ((void *)0))
      goto err;
  }
  return 1;
  err:
  BN_MONT_CTX_free(dest->field_data1);
  dest->field_data1 = ((void *)0);
  return 0;
}

c_fn int ossl_ec_GFp_mont_group_set_curve(EC_GROUP * group, const BIGNUM * p, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx) {
  BN_CTX * new_ctx = ((void *)0);
  BN_MONT_CTX * mont = ((void *)0);
  BIGNUM * one = ((void *)0);
  int ret = 0;
  BN_MONT_CTX_free(group->field_data1);
  group->field_data1 = ((void *)0);
  BN_free(group->field_data2);
  group->field_data2 = ((void *)0);
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new_ex(group->libctx);
    if (ctx == ((void *)0))
      return 0;
  }
  mont = BN_MONT_CTX_new();
  if (mont == ((void *)0))
    goto err;
  if (!BN_MONT_CTX_set(mont, p, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_mont.c", 166, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  one = BN_new();
  if (one == ((void *)0))
    goto err;
  if (!BN_to_montgomery(one, BN_value_one(), mont, ctx))
    goto err;
  group->field_data1 = mont;
  mont = ((void *)0);
  group->field_data2 = one;
  one = ((void *)0);
  ret = ossl_ec_GFp_simple_group_set_curve(group, p, a, b, ctx);
  if (!ret) {
    BN_MONT_CTX_free(group->field_data1);
    group->field_data1 = ((void *)0);
    BN_free(group->field_data2);
    group->field_data2 = ((void *)0);
  }
  err:
  BN_free(one);
  BN_CTX_free(new_ctx);
  BN_MONT_CTX_free(mont);
  return ret;
}

c_fn int ossl_ec_GFp_mont_field_mul(const EC_GROUP * group, BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx) {
  if (group->field_data1 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_mont.c", 200, __func__), ERR_set_error)((16), (111), ((void *)0));
    return 0;
  }
  return BN_mod_mul_montgomery(r, a, b, group->field_data1, ctx);
}

c_fn int ossl_ec_GFp_mont_field_sqr(const EC_GROUP * group, BIGNUM * r, const BIGNUM * a, BN_CTX * ctx) {
  if (group->field_data1 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_mont.c", 211, __func__), ERR_set_error)((16), (111), ((void *)0));
    return 0;
  }
  return BN_mod_mul_montgomery(r, a, a, group->field_data1, ctx);
}

c_fn int ossl_ec_GFp_mont_field_inv(const EC_GROUP * group, BIGNUM * r, const BIGNUM * a, BN_CTX * ctx) {
  BIGNUM * e = ((void *)0);
  BN_CTX * new_ctx = ((void *)0);
  int ret = 0;
  if (group->field_data1 == ((void *)0))
    return 0;
  if (ctx == ((void *)0) && (ctx = new_ctx = BN_CTX_secure_new_ex(group->libctx)) == ((void *)0))
    return 0;
  BN_CTX_start(ctx);
  if ((e = BN_CTX_get(ctx)) == ((void *)0))
    goto err;
  if (!BN_set_word(e, 2))
    goto err;
  if (!BN_sub(e, group->field, e))
    goto err;
  if (!BN_mod_exp_mont(r, a, e, group->field, ctx, group->field_data1))
    goto err;
  if (BN_is_zero(r)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_mont.c", 255, __func__), ERR_set_error)((16), (165), ((void *)0));
    goto err;
  }
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GFp_mont_field_encode(const EC_GROUP * group, BIGNUM * r, const BIGNUM * a, BN_CTX * ctx) {
  if (group->field_data1 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_mont.c", 271, __func__), ERR_set_error)((16), (111), ((void *)0));
    return 0;
  }
  return BN_to_montgomery(r, a, (BN_MONT_CTX *)group->field_data1, ctx);
}

c_fn int ossl_ec_GFp_mont_field_decode(const EC_GROUP * group, BIGNUM * r, const BIGNUM * a, BN_CTX * ctx) {
  if (group->field_data1 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_mont.c", 282, __func__), ERR_set_error)((16), (111), ((void *)0));
    return 0;
  }
  return BN_from_montgomery(r, a, group->field_data1, ctx);
}

c_fn int ossl_ec_GFp_mont_field_set_to_one(const EC_GROUP * group, BIGNUM * r, BN_CTX * ctx) {
  if (group->field_data2 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_mont.c", 293, __func__), ERR_set_error)((16), (111), ((void *)0));
    return 0;
  }
  if (BN_copy(r, group->field_data2) == ((void *)0))
    return 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcpMont
