import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcpSmpl

open C99

c_tu_begin sourceTU "crypto/ec/ecp_smpl.c"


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

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_is_one(const BIGNUM * a);

c_proto int BN_is_odd(const BIGNUM * a);

c_proto void BN_zero_ex(BIGNUM * a);

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto BN_CTX * BN_CTX_secure_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_priv_rand_range_ex(BIGNUM * r, const BIGNUM * range, unsigned int strength, BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_usub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto void BN_set_negative(BIGNUM * b, int n);

c_proto int BN_nnmod(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mod_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mod_add_quick(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m);

c_proto int BN_mod_sub_quick(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m);

c_proto int BN_mod_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mod_sqr(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mod_lshift1_quick(BIGNUM * r, const BIGNUM * a, const BIGNUM * m);

c_proto int BN_mod_lshift_quick(BIGNUM * r, const BIGNUM * a, int n, const BIGNUM * m);

c_proto int BN_mul_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_add_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_lshift(BIGNUM * r, const BIGNUM * a, int n);

c_proto int BN_rshift1(BIGNUM * r, const BIGNUM * a);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto BIGNUM * BN_mod_inverse(BIGNUM * ret, const BIGNUM * a, const BIGNUM * n, BN_CTX * ctx);

c_fwd struct ec_method_st;

c_typedef struct ec_method_st EC_METHOD;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto int EC_POINT_copy(EC_POINT * dst, const EC_POINT * src);

c_proto int EC_POINT_set_to_infinity(const EC_GROUP * group, EC_POINT * point);

c_proto extern int EC_POINT_set_Jprojective_coordinates_GFp(const EC_GROUP * group, EC_POINT * p, const BIGNUM * x, const BIGNUM * y, const BIGNUM * z, BN_CTX * ctx);

c_proto int EC_POINT_set_affine_coordinates(const EC_GROUP * group, EC_POINT * p, const BIGNUM * x, const BIGNUM * y, BN_CTX * ctx);

c_proto int EC_POINT_get_affine_coordinates(const EC_GROUP * group, const EC_POINT * p, BIGNUM * x, BIGNUM * y, BN_CTX * ctx);

c_proto int EC_POINT_dbl(const EC_GROUP * group, EC_POINT * r, const EC_POINT * a, BN_CTX * ctx);

c_proto int EC_POINT_invert(const EC_GROUP * group, EC_POINT * a, BN_CTX * ctx);

c_proto int EC_POINT_is_at_infinity(const EC_GROUP * group, const EC_POINT * p);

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

c_proto int ossl_ec_GFp_simple_field_mul(const EC_GROUP * arg0, BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * arg4);

c_proto int ossl_ec_GFp_simple_field_sqr(const EC_GROUP * arg0, BIGNUM * r, const BIGNUM * a, BN_CTX * arg3);

c_proto int ossl_ec_GFp_simple_field_inv(const EC_GROUP * arg0, BIGNUM * r, const BIGNUM * a, BN_CTX * arg3);

c_proto int ossl_ec_GFp_simple_blind_coordinates(const EC_GROUP * group, EC_POINT * p, BN_CTX * ctx);

c_proto int ossl_ec_GFp_simple_ladder_pre(const EC_GROUP * group, EC_POINT * r, EC_POINT * s, EC_POINT * p, BN_CTX * ctx);

c_proto int ossl_ec_GFp_simple_ladder_step(const EC_GROUP * group, EC_POINT * r, EC_POINT * s, EC_POINT * p, BN_CTX * ctx);

c_proto int ossl_ec_GFp_simple_ladder_post(const EC_GROUP * group, EC_POINT * r, EC_POINT * s, EC_POINT * p, BN_CTX * ctx);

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

c_fn const EC_METHOD * EC_GFp_simple_method(void) {
  static const EC_METHOD ret = {
    1, 406, ossl_ec_GFp_simple_group_init, ossl_ec_GFp_simple_group_finish, ossl_ec_GFp_simple_group_clear_finish, ossl_ec_GFp_simple_group_copy, ossl_ec_GFp_simple_group_set_curve, ossl_ec_GFp_simple_group_get_curve,
    ossl_ec_GFp_simple_group_get_degree, ossl_ec_group_simple_order_bits, ossl_ec_GFp_simple_group_check_discriminant, ossl_ec_GFp_simple_point_init, ossl_ec_GFp_simple_point_finish, ossl_ec_GFp_simple_point_clear_finish, ossl_ec_GFp_simple_point_copy, ossl_ec_GFp_simple_point_set_to_infinity,
    ossl_ec_GFp_simple_point_set_affine_coordinates, ossl_ec_GFp_simple_point_get_affine_coordinates, 0, 0, 0, ossl_ec_GFp_simple_add, ossl_ec_GFp_simple_dbl, ossl_ec_GFp_simple_invert,
    ossl_ec_GFp_simple_is_at_infinity, ossl_ec_GFp_simple_is_on_curve, ossl_ec_GFp_simple_cmp, ossl_ec_GFp_simple_make_affine, ossl_ec_GFp_simple_points_make_affine, 0, 0, 0,
    ossl_ec_GFp_simple_field_mul, ossl_ec_GFp_simple_field_sqr, 0, ossl_ec_GFp_simple_field_inv, 0, 0, 0, ossl_ec_key_simple_priv2oct,
    ossl_ec_key_simple_oct2priv, 0, ossl_ec_key_simple_generate_key, ossl_ec_key_simple_check_key, ossl_ec_key_simple_generate_public_key, 0, 0, ossl_ecdh_simple_compute_key,
    ossl_ecdsa_simple_sign_setup, ossl_ecdsa_simple_sign_sig, ossl_ecdsa_simple_verify_sig, 0, ossl_ec_GFp_simple_blind_coordinates, ossl_ec_GFp_simple_ladder_pre, ossl_ec_GFp_simple_ladder_step, ossl_ec_GFp_simple_ladder_post
  };
  return &ret;
}

c_fn int ossl_ec_GFp_simple_group_init(EC_GROUP * group) {
  group->field = BN_new();
  group->a = BN_new();
  group->b = BN_new();
  if (group->field == ((void *)0) || group->a == ((void *)0) || group->b == ((void *)0)) {
    BN_free(group->field);
    BN_free(group->a);
    BN_free(group->b);
    return 0;
  }
  group->a_is_minus3 = 0;
  return 1;
}

c_fn void ossl_ec_GFp_simple_group_finish(EC_GROUP * group) {
  BN_free(group->field);
  BN_free(group->a);
  BN_free(group->b);
}

c_fn void ossl_ec_GFp_simple_group_clear_finish(EC_GROUP * group) {
  BN_clear_free(group->field);
  BN_clear_free(group->a);
  BN_clear_free(group->b);
}

c_fn int ossl_ec_GFp_simple_group_copy(EC_GROUP * dest, const EC_GROUP * src) {
  if (BN_copy(dest->field, src->field) == ((void *)0))
    return 0;
  if (BN_copy(dest->a, src->a) == ((void *)0))
    return 0;
  if (BN_copy(dest->b, src->b) == ((void *)0))
    return 0;
  dest->a_is_minus3 = src->a_is_minus3;
  return 1;
}

c_fn int ossl_ec_GFp_simple_group_set_curve(EC_GROUP * group, const BIGNUM * p, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx) {
  int ret = 0;
  BN_CTX * new_ctx = ((void *)0);
  BIGNUM * tmp_a;
  if (BN_num_bits(p) <= 2 || !BN_is_odd(p)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_smpl.c", 151, __func__), ERR_set_error)((16), (103), ((void *)0));
    return 0;
  }
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new_ex(group->libctx);
    if (ctx == ((void *)0))
      return 0;
  }
  BN_CTX_start(ctx);
  tmp_a = BN_CTX_get(ctx);
  if (tmp_a == ((void *)0))
    goto err;
  if (BN_copy(group->field, p) == ((void *)0))
    goto err;
  BN_set_negative(group->field, 0);
  if (!BN_nnmod(tmp_a, a, p, ctx))
    goto err;
  if (group->meth->field_encode != ((void *)0)) {
    if (!group->meth->field_encode(group, group->a, tmp_a, ctx))
      goto err;
  } else
    if (BN_copy(group->a, tmp_a) == ((void *)0))
      goto err;
  if (!BN_nnmod(group->b, b, p, ctx))
    goto err;
  if (group->meth->field_encode != ((void *)0))
    if (!group->meth->field_encode(group, group->b, group->b, ctx))
      goto err;
  if (!BN_add_word(tmp_a, 3))
    goto err;
  group->a_is_minus3 = (0 == BN_cmp(tmp_a, group->field));
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GFp_simple_group_get_curve(const EC_GROUP * group, BIGNUM * p, BIGNUM * a, BIGNUM * b, BN_CTX * ctx) {
  int ret = 0;
  BN_CTX * new_ctx = ((void *)0);
  if (p != ((void *)0)) {
    if (BN_copy(p, group->field) == ((void *)0))
      return 0;
  }
  if (a != ((void *)0) || b != ((void *)0)) {
    if (group->meth->field_decode != ((void *)0)) {
      if (ctx == ((void *)0)) {
        ctx = new_ctx = BN_CTX_new_ex(group->libctx);
        if (ctx == ((void *)0))
          return 0;
      }
      if (a != ((void *)0)) {
        if (!group->meth->field_decode(group, a, group->a, ctx))
          goto err;
      }
      if (b != ((void *)0)) {
        if (!group->meth->field_decode(group, b, group->b, ctx))
          goto err;
      }
    } else {
      if (a != ((void *)0)) {
        if (BN_copy(a, group->a) == ((void *)0))
          goto err;
      }
      if (b != ((void *)0)) {
        if (BN_copy(b, group->b) == ((void *)0))
          goto err;
      }
    }
  }
  ret = 1;
  err:
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GFp_simple_group_get_degree(const EC_GROUP * group) {
  return BN_num_bits(group->field);
}

c_fn int ossl_ec_GFp_simple_group_check_discriminant(const EC_GROUP * group, BN_CTX * ctx) {
  int ret = 0;
  BIGNUM * a;
  BIGNUM * b;
  BIGNUM * order;
  BIGNUM * tmp_1;
  BIGNUM * tmp_2;
  const BIGNUM * p = group->field;
  BN_CTX * new_ctx = ((void *)0);
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new_ex(group->libctx);
    if (ctx == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecp_smpl.c", 261, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  BN_CTX_start(ctx);
  a = BN_CTX_get(ctx);
  b = BN_CTX_get(ctx);
  tmp_1 = BN_CTX_get(ctx);
  tmp_2 = BN_CTX_get(ctx);
  order = BN_CTX_get(ctx);
  if (order == ((void *)0))
    goto err;
  if (group->meth->field_decode != ((void *)0)) {
    if (!group->meth->field_decode(group, a, group->a, ctx))
      goto err;
    if (!group->meth->field_decode(group, b, group->b, ctx))
      goto err;
  } else {
    if (BN_copy(a, group->a) == ((void *)0))
      goto err;
    if (BN_copy(b, group->b) == ((void *)0))
      goto err;
  }
  if (BN_is_zero(a)) {
    if (BN_is_zero(b))
      goto err;
  } else
    if (!BN_is_zero(b)) {
      if (!BN_mod_sqr(tmp_1, a, p, ctx))
        goto err;
      if (!BN_mod_mul(tmp_2, tmp_1, a, p, ctx))
        goto err;
      if (!BN_lshift(tmp_1, tmp_2, 2))
        goto err;
      if (!BN_mod_sqr(tmp_2, b, p, ctx))
        goto err;
      if (!BN_mul_word(tmp_2, 27))
        goto err;
      if (!BN_mod_add(a, tmp_1, tmp_2, p, ctx))
        goto err;
      if (BN_is_zero(a))
        goto err;
    }
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GFp_simple_point_init(EC_POINT * point) {
  point->X = BN_new();
  point->Y = BN_new();
  point->Z = BN_new();
  point->Z_is_one = 0;
  if (point->X == ((void *)0) || point->Y == ((void *)0) || point->Z == ((void *)0)) {
    BN_free(point->X);
    BN_free(point->Y);
    BN_free(point->Z);
    return 0;
  }
  return 1;
}

c_fn void ossl_ec_GFp_simple_point_finish(EC_POINT * point) {
  BN_free(point->X);
  BN_free(point->Y);
  BN_free(point->Z);
}

c_fn void ossl_ec_GFp_simple_point_clear_finish(EC_POINT * point) {
  BN_clear_free(point->X);
  BN_clear_free(point->Y);
  BN_clear_free(point->Z);
  point->Z_is_one = 0;
}

c_fn int ossl_ec_GFp_simple_point_copy(EC_POINT * dest, const EC_POINT * src) {
  if (BN_copy(dest->X, src->X) == ((void *)0))
    return 0;
  if (BN_copy(dest->Y, src->Y) == ((void *)0))
    return 0;
  if (BN_copy(dest->Z, src->Z) == ((void *)0))
    return 0;
  dest->Z_is_one = src->Z_is_one;
  dest->curve_name = src->curve_name;
  return 1;
}

c_fn int ossl_ec_GFp_simple_point_set_to_infinity(const EC_GROUP * group, EC_POINT * point) {
  point->Z_is_one = 0;
  BN_zero_ex(point->Z);
  return 1;
}

c_fn int ossl_ec_GFp_simple_set_Jprojective_coordinates_GFp(const EC_GROUP * group, EC_POINT * point, const BIGNUM * x, const BIGNUM * y, const BIGNUM * z, BN_CTX * ctx) {
  BN_CTX * new_ctx = ((void *)0);
  int ret = 0;
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new_ex(group->libctx);
    if (ctx == ((void *)0))
      return 0;
  }
  if (x != ((void *)0)) {
    if (!BN_nnmod(point->X, x, group->field, ctx))
      goto err;
    if (group->meth->field_encode) {
      if (!group->meth->field_encode(group, point->X, point->X, ctx))
        goto err;
    }
  }
  if (y != ((void *)0)) {
    if (!BN_nnmod(point->Y, y, group->field, ctx))
      goto err;
    if (group->meth->field_encode) {
      if (!group->meth->field_encode(group, point->Y, point->Y, ctx))
        goto err;
    }
  }
  if (z != ((void *)0)) {
    int Z_is_one;
    if (!BN_nnmod(point->Z, z, group->field, ctx))
      goto err;
    Z_is_one = BN_is_one(point->Z);
    if (group->meth->field_encode) {
      if (Z_is_one && (group->meth->field_set_to_one != 0)) {
        if (!group->meth->field_set_to_one(group, point->Z, ctx))
          goto err;
      } else {
        if (!group->meth->field_encode(group, point->Z, point->Z, ctx))
          goto err;
      }
    }
    point->Z_is_one = Z_is_one;
  }
  ret = 1;
  err:
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GFp_simple_get_Jprojective_coordinates_GFp(const EC_GROUP * group, const EC_POINT * point, BIGNUM * x, BIGNUM * y, BIGNUM * z, BN_CTX * ctx) {
  BN_CTX * new_ctx = ((void *)0);
  int ret = 0;
  if (group->meth->field_decode != ((void *)0)) {
    if (ctx == ((void *)0)) {
      ctx = new_ctx = BN_CTX_new_ex(group->libctx);
      if (ctx == ((void *)0))
        return 0;
    }
    if (x != ((void *)0)) {
      if (!group->meth->field_decode(group, x, point->X, ctx))
        goto err;
    }
    if (y != ((void *)0)) {
      if (!group->meth->field_decode(group, y, point->Y, ctx))
        goto err;
    }
    if (z != ((void *)0)) {
      if (!group->meth->field_decode(group, z, point->Z, ctx))
        goto err;
    }
  } else {
    if (x != ((void *)0)) {
      if (BN_copy(x, point->X) == ((void *)0))
        goto err;
    }
    if (y != ((void *)0)) {
      if (BN_copy(y, point->Y) == ((void *)0))
        goto err;
    }
    if (z != ((void *)0)) {
      if (BN_copy(z, point->Z) == ((void *)0))
        goto err;
    }
  }
  ret = 1;
  err:
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GFp_simple_point_set_affine_coordinates(const EC_GROUP * group, EC_POINT * point, const BIGNUM * x, const BIGNUM * y, BN_CTX * ctx) {
  if (x == ((void *)0) || y == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_smpl.c", 492, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return EC_POINT_set_Jprojective_coordinates_GFp(group, point, x, y, BN_value_one(), ctx);
}

c_fn int ossl_ec_GFp_simple_point_get_affine_coordinates(const EC_GROUP * group, const EC_POINT * point, BIGNUM * x, BIGNUM * y, BN_CTX * ctx) {
  BN_CTX * new_ctx = ((void *)0);
  BIGNUM * Z;
  BIGNUM * Z_1;
  BIGNUM * Z_2;
  BIGNUM * Z_3;
  const BIGNUM * Z_;
  int ret = 0;
  if (EC_POINT_is_at_infinity(group, point)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_smpl.c", 511, __func__), ERR_set_error)((16), (106), ((void *)0));
    return 0;
  }
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new_ex(group->libctx);
    if (ctx == ((void *)0))
      return 0;
  }
  BN_CTX_start(ctx);
  Z = BN_CTX_get(ctx);
  Z_1 = BN_CTX_get(ctx);
  Z_2 = BN_CTX_get(ctx);
  Z_3 = BN_CTX_get(ctx);
  if (Z_3 == ((void *)0))
    goto err;
  if (group->meth->field_decode != ((void *)0)) {
    if (!group->meth->field_decode(group, Z, point->Z, ctx))
      goto err;
    Z_ = Z;
  } else {
    Z_ = point->Z;
  }
  if (BN_is_one(Z_)) {
    if (group->meth->field_decode != ((void *)0)) {
      if (x != ((void *)0)) {
        if (!group->meth->field_decode(group, x, point->X, ctx))
          goto err;
      }
      if (y != ((void *)0)) {
        if (!group->meth->field_decode(group, y, point->Y, ctx))
          goto err;
      }
    } else {
      if (x != ((void *)0)) {
        if (BN_copy(x, point->X) == ((void *)0))
          goto err;
      }
      if (y != ((void *)0)) {
        if (BN_copy(y, point->Y) == ((void *)0))
          goto err;
      }
    }
  } else {
    if (!group->meth->field_inv(group, Z_1, Z_, ctx)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecp_smpl.c", 561, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (group->meth->field_encode == ((void *)0)) {
      if (!group->meth->field_sqr(group, Z_2, Z_1, ctx))
        goto err;
    } else {
      if (!BN_mod_sqr(Z_2, Z_1, group->field, ctx))
        goto err;
    }
    if (x != ((void *)0)) {
      if (!group->meth->field_mul(group, x, point->X, Z_2, ctx))
        goto err;
    }
    if (y != ((void *)0)) {
      if (group->meth->field_encode == ((void *)0)) {
        if (!group->meth->field_mul(group, Z_3, Z_2, Z_1, ctx))
          goto err;
      } else {
        if (!BN_mod_mul(Z_3, Z_2, Z_1, group->field, ctx))
          goto err;
      }
      if (!group->meth->field_mul(group, y, point->Y, Z_3, ctx))
        goto err;
    }
  }
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GFp_simple_add(const EC_GROUP * group, EC_POINT * r, const EC_POINT * a, const EC_POINT * b, BN_CTX * ctx) {
  int (*field_mul)(const EC_GROUP *, BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_sqr)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  const BIGNUM * p;
  BN_CTX * new_ctx = ((void *)0);
  BIGNUM * n0;
  BIGNUM * n1;
  BIGNUM * n2;
  BIGNUM * n3;
  BIGNUM * n4;
  BIGNUM * n5;
  BIGNUM * n6;
  int ret = 0;
  if (a == b)
    return EC_POINT_dbl(group, r, a, ctx);
  if (EC_POINT_is_at_infinity(group, a))
    return EC_POINT_copy(r, b);
  if (EC_POINT_is_at_infinity(group, b))
    return EC_POINT_copy(r, a);
  field_mul = group->meth->field_mul;
  field_sqr = group->meth->field_sqr;
  p = group->field;
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new_ex(group->libctx);
    if (ctx == ((void *)0))
      return 0;
  }
  BN_CTX_start(ctx);
  n0 = BN_CTX_get(ctx);
  n1 = BN_CTX_get(ctx);
  n2 = BN_CTX_get(ctx);
  n3 = BN_CTX_get(ctx);
  n4 = BN_CTX_get(ctx);
  n5 = BN_CTX_get(ctx);
  n6 = BN_CTX_get(ctx);
  if (n6 == ((void *)0))
    goto end;
  if (b->Z_is_one) {
    if (BN_copy(n1, a->X) == ((void *)0))
      goto end;
    if (BN_copy(n2, a->Y) == ((void *)0))
      goto end;
  } else {
    if (!field_sqr(group, n0, b->Z, ctx))
      goto end;
    if (!field_mul(group, n1, a->X, n0, ctx))
      goto end;
    if (!field_mul(group, n0, n0, b->Z, ctx))
      goto end;
    if (!field_mul(group, n2, a->Y, n0, ctx))
      goto end;
  }
  if (a->Z_is_one) {
    if (BN_copy(n3, b->X) == ((void *)0))
      goto end;
    if (BN_copy(n4, b->Y) == ((void *)0))
      goto end;
  } else {
    if (!field_sqr(group, n0, a->Z, ctx))
      goto end;
    if (!field_mul(group, n3, b->X, n0, ctx))
      goto end;
    if (!field_mul(group, n0, n0, a->Z, ctx))
      goto end;
    if (!field_mul(group, n4, b->Y, n0, ctx))
      goto end;
  }
  if (!BN_mod_sub_quick(n5, n1, n3, p))
    goto end;
  if (!BN_mod_sub_quick(n6, n2, n4, p))
    goto end;
  if (BN_is_zero(n5)) {
    if (BN_is_zero(n6)) {
      BN_CTX_end(ctx);
      ret = EC_POINT_dbl(group, r, a, ctx);
      ctx = ((void *)0);
      goto end;
    } else {
      BN_zero_ex(r->Z);
      r->Z_is_one = 0;
      ret = 1;
      goto end;
    }
  }
  if (!BN_mod_add_quick(n1, n1, n3, p))
    goto end;
  if (!BN_mod_add_quick(n2, n2, n4, p))
    goto end;
  if (a->Z_is_one && b->Z_is_one) {
    if (BN_copy(r->Z, n5) == ((void *)0))
      goto end;
  } else {
    if (a->Z_is_one) {
      if (BN_copy(n0, b->Z) == ((void *)0))
        goto end;
    } else
      if (b->Z_is_one) {
        if (BN_copy(n0, a->Z) == ((void *)0))
          goto end;
      } else {
        if (!field_mul(group, n0, a->Z, b->Z, ctx))
          goto end;
      }
    if (!field_mul(group, r->Z, n0, n5, ctx))
      goto end;
  }
  r->Z_is_one = 0;
  if (!field_sqr(group, n0, n6, ctx))
    goto end;
  if (!field_sqr(group, n4, n5, ctx))
    goto end;
  if (!field_mul(group, n3, n1, n4, ctx))
    goto end;
  if (!BN_mod_sub_quick(r->X, n0, n3, p))
    goto end;
  if (!BN_mod_lshift1_quick(n0, r->X, p))
    goto end;
  if (!BN_mod_sub_quick(n0, n3, n0, p))
    goto end;
  if (!field_mul(group, n0, n0, n6, ctx))
    goto end;
  if (!field_mul(group, n5, n4, n5, ctx))
    goto end;
  if (!field_mul(group, n1, n2, n5, ctx))
    goto end;
  if (!BN_mod_sub_quick(n0, n0, n1, p))
    goto end;
  if (BN_is_odd(n0))
    if (!BN_add(n0, n0, p))
      goto end;
  if (!BN_rshift1(r->Y, n0))
    goto end;
  ret = 1;
  end:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GFp_simple_dbl(const EC_GROUP * group, EC_POINT * r, const EC_POINT * a, BN_CTX * ctx) {
  int (*field_mul)(const EC_GROUP *, BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_sqr)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  const BIGNUM * p;
  BN_CTX * new_ctx = ((void *)0);
  BIGNUM * n0;
  BIGNUM * n1;
  BIGNUM * n2;
  BIGNUM * n3;
  int ret = 0;
  if (EC_POINT_is_at_infinity(group, a)) {
    BN_zero_ex(r->Z);
    r->Z_is_one = 0;
    return 1;
  }
  field_mul = group->meth->field_mul;
  field_sqr = group->meth->field_sqr;
  p = group->field;
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new_ex(group->libctx);
    if (ctx == ((void *)0))
      return 0;
  }
  BN_CTX_start(ctx);
  n0 = BN_CTX_get(ctx);
  n1 = BN_CTX_get(ctx);
  n2 = BN_CTX_get(ctx);
  n3 = BN_CTX_get(ctx);
  if (n3 == ((void *)0))
    goto err;
  if (a->Z_is_one) {
    if (!field_sqr(group, n0, a->X, ctx))
      goto err;
    if (!BN_mod_lshift1_quick(n1, n0, p))
      goto err;
    if (!BN_mod_add_quick(n0, n0, n1, p))
      goto err;
    if (!BN_mod_add_quick(n1, n0, group->a, p))
      goto err;
  } else
    if (group->a_is_minus3) {
      if (!field_sqr(group, n1, a->Z, ctx))
        goto err;
      if (!BN_mod_add_quick(n0, a->X, n1, p))
        goto err;
      if (!BN_mod_sub_quick(n2, a->X, n1, p))
        goto err;
      if (!field_mul(group, n1, n0, n2, ctx))
        goto err;
      if (!BN_mod_lshift1_quick(n0, n1, p))
        goto err;
      if (!BN_mod_add_quick(n1, n0, n1, p))
        goto err;
    } else {
      if (!field_sqr(group, n0, a->X, ctx))
        goto err;
      if (!BN_mod_lshift1_quick(n1, n0, p))
        goto err;
      if (!BN_mod_add_quick(n0, n0, n1, p))
        goto err;
      if (!field_sqr(group, n1, a->Z, ctx))
        goto err;
      if (!field_sqr(group, n1, n1, ctx))
        goto err;
      if (!field_mul(group, n1, n1, group->a, ctx))
        goto err;
      if (!BN_mod_add_quick(n1, n1, n0, p))
        goto err;
    }
  if (a->Z_is_one) {
    if (BN_copy(n0, a->Y) == ((void *)0))
      goto err;
  } else {
    if (!field_mul(group, n0, a->Y, a->Z, ctx))
      goto err;
  }
  if (!BN_mod_lshift1_quick(r->Z, n0, p))
    goto err;
  r->Z_is_one = 0;
  if (!field_sqr(group, n3, a->Y, ctx))
    goto err;
  if (!field_mul(group, n2, a->X, n3, ctx))
    goto err;
  if (!BN_mod_lshift_quick(n2, n2, 2, p))
    goto err;
  if (!BN_mod_lshift1_quick(n0, n2, p))
    goto err;
  if (!field_sqr(group, r->X, n1, ctx))
    goto err;
  if (!BN_mod_sub_quick(r->X, r->X, n0, p))
    goto err;
  if (!field_sqr(group, n0, n3, ctx))
    goto err;
  if (!BN_mod_lshift_quick(n3, n0, 3, p))
    goto err;
  if (!BN_mod_sub_quick(n0, n2, r->X, p))
    goto err;
  if (!field_mul(group, n0, n1, n0, ctx))
    goto err;
  if (!BN_mod_sub_quick(r->Y, n0, n3, p))
    goto err;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GFp_simple_invert(const EC_GROUP * group, EC_POINT * point, BN_CTX * ctx) {
  if (EC_POINT_is_at_infinity(group, point) || BN_is_zero(point->Y))
    return 1;
  return BN_usub(point->Y, group->field, point->Y);
}

c_fn int ossl_ec_GFp_simple_is_at_infinity(const EC_GROUP * group, const EC_POINT * point) {
  return BN_is_zero(point->Z);
}

c_fn int ossl_ec_GFp_simple_is_on_curve(const EC_GROUP * group, const EC_POINT * point, BN_CTX * ctx) {
  int (*field_mul)(const EC_GROUP *, BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_sqr)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  const BIGNUM * p;
  BN_CTX * new_ctx = ((void *)0);
  BIGNUM * rh;
  BIGNUM * tmp;
  BIGNUM * Z4;
  BIGNUM * Z6;
  int ret = -1;
  if (EC_POINT_is_at_infinity(group, point))
    return 1;
  field_mul = group->meth->field_mul;
  field_sqr = group->meth->field_sqr;
  p = group->field;
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new_ex(group->libctx);
    if (ctx == ((void *)0))
      return -1;
  }
  BN_CTX_start(ctx);
  rh = BN_CTX_get(ctx);
  tmp = BN_CTX_get(ctx);
  Z4 = BN_CTX_get(ctx);
  Z6 = BN_CTX_get(ctx);
  if (Z6 == ((void *)0))
    goto err;
  if (!field_sqr(group, rh, point->X, ctx))
    goto err;
  if (!point->Z_is_one) {
    if (!field_sqr(group, tmp, point->Z, ctx))
      goto err;
    if (!field_sqr(group, Z4, tmp, ctx))
      goto err;
    if (!field_mul(group, Z6, Z4, tmp, ctx))
      goto err;
    if (group->a_is_minus3) {
      if (!BN_mod_lshift1_quick(tmp, Z4, p))
        goto err;
      if (!BN_mod_add_quick(tmp, tmp, Z4, p))
        goto err;
      if (!BN_mod_sub_quick(rh, rh, tmp, p))
        goto err;
      if (!field_mul(group, rh, rh, point->X, ctx))
        goto err;
    } else {
      if (!field_mul(group, tmp, Z4, group->a, ctx))
        goto err;
      if (!BN_mod_add_quick(rh, rh, tmp, p))
        goto err;
      if (!field_mul(group, rh, rh, point->X, ctx))
        goto err;
    }
    if (!field_mul(group, tmp, group->b, Z6, ctx))
      goto err;
    if (!BN_mod_add_quick(rh, rh, tmp, p))
      goto err;
  } else {
    if (!BN_mod_add_quick(rh, rh, group->a, p))
      goto err;
    if (!field_mul(group, rh, rh, point->X, ctx))
      goto err;
    if (!BN_mod_add_quick(rh, rh, group->b, p))
      goto err;
  }
  if (!field_sqr(group, tmp, point->Y, ctx))
    goto err;
  ret = (0 == BN_ucmp(tmp, rh));
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GFp_simple_cmp(const EC_GROUP * group, const EC_POINT * a, const EC_POINT * b, BN_CTX * ctx) {
  int (*field_mul)(const EC_GROUP *, BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_sqr)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  BN_CTX * new_ctx = ((void *)0);
  BIGNUM * tmp1;
  BIGNUM * tmp2;
  BIGNUM * Za23;
  BIGNUM * Zb23;
  const BIGNUM * tmp1_;
  const BIGNUM * tmp2_;
  int ret = -1;
  if (EC_POINT_is_at_infinity(group, a)) {
    return EC_POINT_is_at_infinity(group, b) ? 0 : 1;
  }
  if (EC_POINT_is_at_infinity(group, b))
    return 1;
  if (a->Z_is_one && b->Z_is_one) {
    return ((BN_cmp(a->X, b->X) == 0) && BN_cmp(a->Y, b->Y) == 0) ? 0 : 1;
  }
  field_mul = group->meth->field_mul;
  field_sqr = group->meth->field_sqr;
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new_ex(group->libctx);
    if (ctx == ((void *)0))
      return -1;
  }
  BN_CTX_start(ctx);
  tmp1 = BN_CTX_get(ctx);
  tmp2 = BN_CTX_get(ctx);
  Za23 = BN_CTX_get(ctx);
  Zb23 = BN_CTX_get(ctx);
  if (Zb23 == ((void *)0))
    goto end;
  if (!b->Z_is_one) {
    if (!field_sqr(group, Zb23, b->Z, ctx))
      goto end;
    if (!field_mul(group, tmp1, a->X, Zb23, ctx))
      goto end;
    tmp1_ = tmp1;
  } else
    tmp1_ = a->X;
  if (!a->Z_is_one) {
    if (!field_sqr(group, Za23, a->Z, ctx))
      goto end;
    if (!field_mul(group, tmp2, b->X, Za23, ctx))
      goto end;
    tmp2_ = tmp2;
  } else
    tmp2_ = b->X;
  if (BN_cmp(tmp1_, tmp2_) != 0) {
    ret = 1;
    goto end;
  }
  if (!b->Z_is_one) {
    if (!field_mul(group, Zb23, Zb23, b->Z, ctx))
      goto end;
    if (!field_mul(group, tmp1, a->Y, Zb23, ctx))
      goto end;
  } else
    tmp1_ = a->Y;
  if (!a->Z_is_one) {
    if (!field_mul(group, Za23, Za23, a->Z, ctx))
      goto end;
    if (!field_mul(group, tmp2, b->Y, Za23, ctx))
      goto end;
  } else
    tmp2_ = b->Y;
  if (BN_cmp(tmp1_, tmp2_) != 0) {
    ret = 1;
    goto end;
  }
  ret = 0;
  end:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GFp_simple_make_affine(const EC_GROUP * group, EC_POINT * point, BN_CTX * ctx) {
  BN_CTX * new_ctx = ((void *)0);
  BIGNUM * x;
  BIGNUM * y;
  int ret = 0;
  if (point->Z_is_one || EC_POINT_is_at_infinity(group, point))
    return 1;
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new_ex(group->libctx);
    if (ctx == ((void *)0))
      return 0;
  }
  BN_CTX_start(ctx);
  x = BN_CTX_get(ctx);
  y = BN_CTX_get(ctx);
  if (y == ((void *)0))
    goto err;
  if (!EC_POINT_get_affine_coordinates(group, point, x, y, ctx))
    goto err;
  if (!EC_POINT_set_affine_coordinates(group, point, x, y, ctx))
    goto err;
  if (!point->Z_is_one) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_smpl.c", 1193, __func__), ERR_set_error)((16), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GFp_simple_points_make_affine(const EC_GROUP * group, size_t num, EC_POINT * * points, BN_CTX * ctx) {
  BN_CTX * new_ctx = ((void *)0);
  BIGNUM * tmp;
  BIGNUM * tmp_Z;
  BIGNUM * * prod_Z = ((void *)0);
  size_t i;
  int ret = 0;
  if (num == 0)
    return 1;
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new_ex(group->libctx);
    if (ctx == ((void *)0))
      return 0;
  }
  BN_CTX_start(ctx);
  tmp = BN_CTX_get(ctx);
  tmp_Z = BN_CTX_get(ctx);
  if (tmp_Z == ((void *)0))
    goto err;
  prod_Z = CRYPTO_malloc_array(num, (sizeof((prod_Z[0]))), "crypto/ec/ecp_smpl.c", 1229);
  if (prod_Z == ((void *)0))
    goto err;
  for (i = 0; i < num; i++) {
    prod_Z[i] = BN_new();
    if (prod_Z[i] == ((void *)0))
      goto err;
  }
  if (!BN_is_zero(points[0]->Z)) {
    if (BN_copy(prod_Z[0], points[0]->Z) == ((void *)0))
      goto err;
  } else {
    if (group->meth->field_set_to_one != 0) {
      if (!group->meth->field_set_to_one(group, prod_Z[0], ctx))
        goto err;
    } else {
      if (!(BN_set_word((prod_Z[0]), 1)))
        goto err;
    }
  }
  for (i = 1; i < num; i++) {
    if (!BN_is_zero(points[i]->Z)) {
      if (!group->meth->field_mul(group, prod_Z[i], prod_Z[i - 1], points[i]->Z, ctx))
        goto err;
    } else {
      if (BN_copy(prod_Z[i], prod_Z[i - 1]) == ((void *)0))
        goto err;
    }
  }
  if (!group->meth->field_inv(group, tmp, prod_Z[num - 1], ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_smpl.c", 1273, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (group->meth->field_encode != ((void *)0)) {
    if (!group->meth->field_encode(group, tmp, tmp, ctx))
      goto err;
    if (!group->meth->field_encode(group, tmp, tmp, ctx))
      goto err;
  }
  for (i = num - 1; i > 0; .-i) {
    if (!BN_is_zero(points[i]->Z)) {
      if (!group->meth->field_mul(group, tmp_Z, prod_Z[i - 1], tmp, ctx))
        goto err;
      if (!group->meth->field_mul(group, tmp, tmp, points[i]->Z, ctx))
        goto err;
      if (BN_copy(points[i]->Z, tmp_Z) == ((void *)0))
        goto err;
    }
  }
  if (!BN_is_zero(points[0]->Z)) {
    if (BN_copy(points[0]->Z, tmp) == ((void *)0))
      goto err;
  }
  for (i = 0; i < num; i++) {
    EC_POINT * p = points[i];
    if (!BN_is_zero(p->Z)) {
      if (!group->meth->field_sqr(group, tmp, p->Z, ctx))
        goto err;
      if (!group->meth->field_mul(group, p->X, p->X, tmp, ctx))
        goto err;
      if (!group->meth->field_mul(group, tmp, tmp, p->Z, ctx))
        goto err;
      if (!group->meth->field_mul(group, p->Y, p->Y, tmp, ctx))
        goto err;
      if (group->meth->field_set_to_one != 0) {
        if (!group->meth->field_set_to_one(group, p->Z, ctx))
          goto err;
      } else {
        if (!(BN_set_word((p->Z), 1)))
          goto err;
      }
      p->Z_is_one = 1;
    }
  }
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  if (prod_Z != ((void *)0)) {
    for (i = 0; i < num; i++) {
      if (prod_Z[i] == ((void *)0))
        break;
      BN_clear_free(prod_Z[i]);
    }
    CRYPTO_free(prod_Z, "crypto/ec/ecp_smpl.c", 1357);
  }
  return ret;
}

c_fn int ossl_ec_GFp_simple_field_mul(const EC_GROUP * group, BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx) {
  return BN_mod_mul(r, a, b, group->field, ctx);
}

c_fn int ossl_ec_GFp_simple_field_sqr(const EC_GROUP * group, BIGNUM * r, const BIGNUM * a, BN_CTX * ctx) {
  return BN_mod_sqr(r, a, group->field, ctx);
}

c_fn int ossl_ec_GFp_simple_field_inv(const EC_GROUP * group, BIGNUM * r, const BIGNUM * a, BN_CTX * ctx) {
  BIGNUM * e = ((void *)0);
  BN_CTX * new_ctx = ((void *)0);
  int ret = 0;
  if (ctx == ((void *)0) && (ctx = new_ctx = BN_CTX_secure_new_ex(group->libctx)) == ((void *)0))
    return 0;
  BN_CTX_start(ctx);
  if ((e = BN_CTX_get(ctx)) == ((void *)0))
    goto err;
  do {
    if (!BN_priv_rand_range_ex(e, group->field, 0, ctx))
      goto err;
  } while (BN_is_zero(e));
  if (!group->meth->field_mul(group, r, a, e, ctx))
    goto err;
  if (!BN_mod_inverse(r, r, group->field, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_smpl.c", 1405, __func__), ERR_set_error)((16), (165), ((void *)0));
    goto err;
  }
  if (!group->meth->field_mul(group, r, r, e, ctx))
    goto err;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GFp_simple_blind_coordinates(const EC_GROUP * group, EC_POINT * p, BN_CTX * ctx) {
  int ret = 0;
  BIGNUM * lambda = ((void *)0);
  BIGNUM * temp = ((void *)0);
  BN_CTX_start(ctx);
  lambda = BN_CTX_get(ctx);
  temp = BN_CTX_get(ctx);
  if (temp == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_smpl.c", 1438, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto end;
  }
  do {
    ERR_set_mark();
    ret = BN_priv_rand_range_ex(lambda, group->field, 0, ctx);
    ERR_pop_to_mark();
    if (ret == 0) {
      ret = 1;
      goto end;
    }
  } while (BN_is_zero(lambda));
  if ((group->meth->field_encode != ((void *)0) && !group->meth->field_encode(group, lambda, lambda, ctx)) || !group->meth->field_mul(group, p->Z, p->Z, lambda, ctx) || !group->meth->field_sqr(group, temp, lambda, ctx) || !group->meth->field_mul(group, p->X, p->X, temp, ctx) || !group->meth->field_mul(group, temp, temp, lambda, ctx) || !group->meth->field_mul(group, p->Y, p->Y, temp, ctx))
    goto end;
  p->Z_is_one = 0;
  ret = 1;
  end:
  BN_CTX_end(ctx);
  return ret;
}

c_fn int ossl_ec_GFp_simple_ladder_pre(const EC_GROUP * group, EC_POINT * r, EC_POINT * s, EC_POINT * p, BN_CTX * ctx) {
  BIGNUM * t1;
  BIGNUM * t2;
  BIGNUM * t3;
  BIGNUM * t4;
  BIGNUM * t5 = ((void *)0);
  t1 = s->Z;
  t2 = r->Z;
  t3 = s->X;
  t4 = r->X;
  t5 = s->Y;
  if (!p->Z_is_one || !group->meth->field_sqr(group, t3, p->X, ctx) || !BN_mod_sub_quick(t4, t3, group->a, group->field) || !group->meth->field_sqr(group, t4, t4, ctx) || !group->meth->field_mul(group, t5, p->X, group->b, ctx) || !BN_mod_lshift_quick(t5, t5, 3, group->field) || !BN_mod_sub_quick(r->X, t4, t5, group->field) || !BN_mod_add_quick(t1, t3, group->a, group->field) || !group->meth->field_mul(group, t2, p->X, t1, ctx) || !BN_mod_add_quick(t2, group->b, t2, group->field) || !BN_mod_lshift_quick(r->Z, t2, 2, group->field))
    return 0;
  do {
    if (!BN_priv_rand_range_ex(r->Y, group->field, 0, ctx))
      return 0;
  } while (BN_is_zero(r->Y));
  do {
    if (!BN_priv_rand_range_ex(s->Z, group->field, 0, ctx))
      return 0;
  } while (BN_is_zero(s->Z));
  if (group->meth->field_encode != ((void *)0) && (!group->meth->field_encode(group, r->Y, r->Y, ctx) || !group->meth->field_encode(group, s->Z, s->Z, ctx)))
    return 0;
  if (!group->meth->field_mul(group, r->Z, r->Z, r->Y, ctx) || !group->meth->field_mul(group, r->X, r->X, r->Y, ctx) || !group->meth->field_mul(group, s->X, p->X, s->Z, ctx))
    return 0;
  r->Z_is_one = 0;
  s->Z_is_one = 0;
  return 1;
}

c_fn int ossl_ec_GFp_simple_ladder_step(const EC_GROUP * group, EC_POINT * r, EC_POINT * s, EC_POINT * p, BN_CTX * ctx) {
  int ret = 0;
  BIGNUM * t0;
  BIGNUM * t1;
  BIGNUM * t2;
  BIGNUM * t3;
  BIGNUM * t4;
  BIGNUM * t5;
  BIGNUM * t6 = ((void *)0);
  BN_CTX_start(ctx);
  t0 = BN_CTX_get(ctx);
  t1 = BN_CTX_get(ctx);
  t2 = BN_CTX_get(ctx);
  t3 = BN_CTX_get(ctx);
  t4 = BN_CTX_get(ctx);
  t5 = BN_CTX_get(ctx);
  t6 = BN_CTX_get(ctx);
  if (t6 == ((void *)0) || !group->meth->field_mul(group, t6, r->X, s->X, ctx) || !group->meth->field_mul(group, t0, r->Z, s->Z, ctx) || !group->meth->field_mul(group, t4, r->X, s->Z, ctx) || !group->meth->field_mul(group, t3, r->Z, s->X, ctx) || !group->meth->field_mul(group, t5, group->a, t0, ctx) || !BN_mod_add_quick(t5, t6, t5, group->field) || !BN_mod_add_quick(t6, t3, t4, group->field) || !group->meth->field_mul(group, t5, t6, t5, ctx) || !group->meth->field_sqr(group, t0, t0, ctx) || !BN_mod_lshift_quick(t2, group->b, 2, group->field) || !group->meth->field_mul(group, t0, t2, t0, ctx) || !BN_mod_lshift1_quick(t5, t5, group->field) || !BN_mod_sub_quick(t3, t4, t3, group->field) || !group->meth->field_sqr(group, s->Z, t3, ctx) || !group->meth->field_mul(group, t4, s->Z, p->X, ctx) || !BN_mod_add_quick(t0, t0, t5, group->field) || !BN_mod_sub_quick(s->X, t0, t4, group->field) || !group->meth->field_sqr(group, t4, r->X, ctx) || !group->meth->field_sqr(group, t5, r->Z, ctx) || !group->meth->field_mul(group, t6, t5, group->a, ctx) || !BN_mod_add_quick(t1, r->X, r->Z, group->field) || !group->meth->field_sqr(group, t1, t1, ctx) || !BN_mod_sub_quick(t1, t1, t4, group->field) || !BN_mod_sub_quick(t1, t1, t5, group->field) || !BN_mod_sub_quick(t3, t4, t6, group->field) || !group->meth->field_sqr(group, t3, t3, ctx) || !group->meth->field_mul(group, t0, t5, t1, ctx) || !group->meth->field_mul(group, t0, t2, t0, ctx) || !BN_mod_sub_quick(r->X, t3, t0, group->field) || !BN_mod_add_quick(t3, t4, t6, group->field) || !group->meth->field_sqr(group, t4, t5, ctx) || !group->meth->field_mul(group, t4, t4, t2, ctx) || !group->meth->field_mul(group, t1, t1, t3, ctx) || !BN_mod_lshift1_quick(t1, t1, group->field) || !BN_mod_add_quick(r->Z, t4, t1, group->field))
    goto err;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn int ossl_ec_GFp_simple_ladder_post(const EC_GROUP * group, EC_POINT * r, EC_POINT * s, EC_POINT * p, BN_CTX * ctx) {
  int ret = 0;
  BIGNUM * t0;
  BIGNUM * t1;
  BIGNUM * t2;
  BIGNUM * t3;
  BIGNUM * t4;
  BIGNUM * t5;
  BIGNUM * t6 = ((void *)0);
  if (BN_is_zero(r->Z))
    return EC_POINT_set_to_infinity(group, r);
  if (BN_is_zero(s->Z)) {
    if (!EC_POINT_copy(r, p) || !EC_POINT_invert(group, r, ctx))
      return 0;
    return 1;
  }
  BN_CTX_start(ctx);
  t0 = BN_CTX_get(ctx);
  t1 = BN_CTX_get(ctx);
  t2 = BN_CTX_get(ctx);
  t3 = BN_CTX_get(ctx);
  t4 = BN_CTX_get(ctx);
  t5 = BN_CTX_get(ctx);
  t6 = BN_CTX_get(ctx);
  if (t6 == ((void *)0) || !BN_mod_lshift1_quick(t4, p->Y, group->field) || !group->meth->field_mul(group, t6, r->X, t4, ctx) || !group->meth->field_mul(group, t6, s->Z, t6, ctx) || !group->meth->field_mul(group, t5, r->Z, t6, ctx) || !BN_mod_lshift1_quick(t1, group->b, group->field) || !group->meth->field_mul(group, t1, s->Z, t1, ctx) || !group->meth->field_sqr(group, t3, r->Z, ctx) || !group->meth->field_mul(group, t2, t3, t1, ctx) || !group->meth->field_mul(group, t6, r->Z, group->a, ctx) || !group->meth->field_mul(group, t1, p->X, r->X, ctx) || !BN_mod_add_quick(t1, t1, t6, group->field) || !group->meth->field_mul(group, t1, s->Z, t1, ctx) || !group->meth->field_mul(group, t0, p->X, r->Z, ctx) || !BN_mod_add_quick(t6, r->X, t0, group->field) || !group->meth->field_mul(group, t6, t6, t1, ctx) || !BN_mod_add_quick(t6, t6, t2, group->field) || !BN_mod_sub_quick(t0, t0, r->X, group->field) || !group->meth->field_sqr(group, t0, t0, ctx) || !group->meth->field_mul(group, t0, t0, s->X, ctx) || !BN_mod_sub_quick(t0, t6, t0, group->field) || !group->meth->field_mul(group, t1, s->Z, t4, ctx) || !group->meth->field_mul(group, t1, t3, t1, ctx) || (group->meth->field_decode != ((void *)0) && !group->meth->field_decode(group, t1, t1, ctx)) || !group->meth->field_inv(group, t1, t1, ctx) || (group->meth->field_encode != ((void *)0) && !group->meth->field_encode(group, t1, t1, ctx)) || !group->meth->field_mul(group, r->X, t5, t1, ctx) || !group->meth->field_mul(group, r->Y, t0, t1, ctx))
    goto err;
  if (group->meth->field_set_to_one != ((void *)0)) {
    if (!group->meth->field_set_to_one(group, r->Z, ctx))
      goto err;
  } else {
    if (!(BN_set_word((r->Z), 1)))
      goto err;
  }
  r->Z_is_one = 1;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcpSmpl
