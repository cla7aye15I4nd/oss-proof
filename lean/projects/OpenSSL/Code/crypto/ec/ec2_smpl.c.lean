import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.Ec2Smpl

open C99

c_tu_begin sourceTU "crypto/ec/ec2_smpl.c"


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

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto void BN_zero_ex(BIGNUM * a);

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new(void);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_priv_rand_ex(BIGNUM * rnd, int bits, int top, int bottom, unsigned int strength, BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto void BN_set_negative(BIGNUM * b, int n);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto int BN_GF2m_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_GF2m_mod_inv(BIGNUM * r, const BIGNUM * b, const BIGNUM * p, BN_CTX * ctx);

c_proto int BN_GF2m_mod_div(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * p, BN_CTX * ctx);

c_proto int BN_GF2m_mod_arr(BIGNUM * r, const BIGNUM * a, const int * p);

c_proto int BN_GF2m_mod_mul_arr(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const int * p, BN_CTX * ctx);

c_proto int BN_GF2m_mod_sqr_arr(BIGNUM * r, const BIGNUM * a, const int * p, BN_CTX * ctx);

c_proto int BN_GF2m_poly2arr(const BIGNUM * a, int * p, int max);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto void bn_set_all_zero(BIGNUM * a);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_fwd struct ec_method_st;

c_typedef struct ec_method_st EC_METHOD;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto EC_POINT * EC_POINT_new(const EC_GROUP * group);

c_proto void EC_POINT_free(EC_POINT * point);

c_proto int EC_POINT_copy(EC_POINT * dst, const EC_POINT * src);

c_proto int EC_POINT_set_to_infinity(const EC_GROUP * group, EC_POINT * point);

c_proto int EC_POINT_set_affine_coordinates(const EC_GROUP * group, EC_POINT * p, const BIGNUM * x, const BIGNUM * y, BN_CTX * ctx);

c_proto int EC_POINT_get_affine_coordinates(const EC_GROUP * group, const EC_POINT * p, BIGNUM * x, BIGNUM * y, BN_CTX * ctx);

c_proto int EC_POINT_add(const EC_GROUP * group, EC_POINT * r, const EC_POINT * a, const EC_POINT * b, BN_CTX * ctx);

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

c_proto int ossl_ec_wNAF_mul(const EC_GROUP * group, EC_POINT * r, const BIGNUM * scalar, size_t num, const EC_POINT * * points, const BIGNUM * * scalars, BN_CTX * arg6);

c_proto int ossl_ec_GF2m_simple_group_init(EC_GROUP * arg0);

c_proto void ossl_ec_GF2m_simple_group_finish(EC_GROUP * arg0);

c_proto void ossl_ec_GF2m_simple_group_clear_finish(EC_GROUP * arg0);

c_proto int ossl_ec_GF2m_simple_group_copy(EC_GROUP * arg0, const EC_GROUP * arg1);

c_proto int ossl_ec_GF2m_simple_group_set_curve(EC_GROUP * arg0, const BIGNUM * p, const BIGNUM * a, const BIGNUM * b, BN_CTX * arg4);

c_proto int ossl_ec_GF2m_simple_group_get_curve(const EC_GROUP * arg0, BIGNUM * p, BIGNUM * a, BIGNUM * b, BN_CTX * arg4);

c_proto int ossl_ec_GF2m_simple_group_get_degree(const EC_GROUP * arg0);

c_proto int ossl_ec_GF2m_simple_group_check_discriminant(const EC_GROUP * arg0, BN_CTX * arg1);

c_proto int ossl_ec_GF2m_simple_point_init(EC_POINT * arg0);

c_proto void ossl_ec_GF2m_simple_point_finish(EC_POINT * arg0);

c_proto void ossl_ec_GF2m_simple_point_clear_finish(EC_POINT * arg0);

c_proto int ossl_ec_GF2m_simple_point_copy(EC_POINT * arg0, const EC_POINT * arg1);

c_proto int ossl_ec_GF2m_simple_point_set_to_infinity(const EC_GROUP * arg0, EC_POINT * arg1);

c_proto int ossl_ec_GF2m_simple_point_set_affine_coordinates(const EC_GROUP * arg0, EC_POINT * arg1, const BIGNUM * x, const BIGNUM * y, BN_CTX * arg4);

c_proto int ossl_ec_GF2m_simple_point_get_affine_coordinates(const EC_GROUP * arg0, const EC_POINT * arg1, BIGNUM * x, BIGNUM * y, BN_CTX * arg4);

c_proto int ossl_ec_GF2m_simple_add(const EC_GROUP * arg0, EC_POINT * r, const EC_POINT * a, const EC_POINT * b, BN_CTX * arg4);

c_proto int ossl_ec_GF2m_simple_dbl(const EC_GROUP * arg0, EC_POINT * r, const EC_POINT * a, BN_CTX * arg3);

c_proto int ossl_ec_GF2m_simple_invert(const EC_GROUP * arg0, EC_POINT * arg1, BN_CTX * arg2);

c_proto int ossl_ec_GF2m_simple_is_at_infinity(const EC_GROUP * arg0, const EC_POINT * arg1);

c_proto int ossl_ec_GF2m_simple_is_on_curve(const EC_GROUP * arg0, const EC_POINT * arg1, BN_CTX * arg2);

c_proto int ossl_ec_GF2m_simple_cmp(const EC_GROUP * arg0, const EC_POINT * a, const EC_POINT * b, BN_CTX * arg3);

c_proto int ossl_ec_GF2m_simple_make_affine(const EC_GROUP * arg0, EC_POINT * arg1, BN_CTX * arg2);

c_proto int ossl_ec_GF2m_simple_points_make_affine(const EC_GROUP * arg0, size_t num, EC_POINT * * arg2, BN_CTX * arg3);

c_proto int ossl_ec_GF2m_simple_field_mul(const EC_GROUP * arg0, BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * arg4);

c_proto int ossl_ec_GF2m_simple_field_sqr(const EC_GROUP * arg0, BIGNUM * r, const BIGNUM * a, BN_CTX * arg3);

c_proto int ossl_ec_GF2m_simple_field_div(const EC_GROUP * arg0, BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * arg4);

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

c_proto int ossl_ec_scalar_mul_ladder(const EC_GROUP * group, EC_POINT * r, const BIGNUM * scalar, const EC_POINT * point, BN_CTX * ctx);

c_fn int ossl_ec_GF2m_simple_group_init(EC_GROUP * group) {
  group->field = BN_new();
  group->a = BN_new();
  group->b = BN_new();
  if (group->field == ((void *)0) || group->a == ((void *)0) || group->b == ((void *)0)) {
    BN_free(group->field);
    BN_free(group->a);
    BN_free(group->b);
    return 0;
  }
  return 1;
}

c_fn void ossl_ec_GF2m_simple_group_finish(EC_GROUP * group) {
  BN_free(group->field);
  BN_free(group->a);
  BN_free(group->b);
}

c_fn void ossl_ec_GF2m_simple_group_clear_finish(EC_GROUP * group) {
  BN_clear_free(group->field);
  BN_clear_free(group->a);
  BN_clear_free(group->b);
  group->poly[0] = 0;
  group->poly[1] = 0;
  group->poly[2] = 0;
  group->poly[3] = 0;
  group->poly[4] = 0;
  group->poly[5] = -1;
}

c_fn int ossl_ec_GF2m_simple_group_copy(EC_GROUP * dest, const EC_GROUP * src) {
  if (BN_copy(dest->field, src->field) == ((void *)0))
    return 0;
  if (BN_copy(dest->a, src->a) == ((void *)0))
    return 0;
  if (BN_copy(dest->b, src->b) == ((void *)0))
    return 0;
  dest->poly[0] = src->poly[0];
  dest->poly[1] = src->poly[1];
  dest->poly[2] = src->poly[2];
  dest->poly[3] = src->poly[3];
  dest->poly[4] = src->poly[4];
  dest->poly[5] = src->poly[5];
  if (bn_wexpand(dest->a, (int)(dest->poly[0] + (8 * 8) - 1) / (8 * 8)) == ((void *)0))
    return 0;
  if (bn_wexpand(dest->b, (int)(dest->poly[0] + (8 * 8) - 1) / (8 * 8)) == ((void *)0))
    return 0;
  bn_set_all_zero(dest->a);
  bn_set_all_zero(dest->b);
  return 1;
}

c_fn int ossl_ec_GF2m_simple_group_set_curve(EC_GROUP * group, const BIGNUM * p, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx) {
  int ret = 0;
  int i;
  if (BN_copy(group->field, p) == ((void *)0))
    goto err;
  i = BN_GF2m_poly2arr(group->field, group->poly, 6) - 1;
  if ((i != 5) && (i != 3)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec2_smpl.c", 110, __func__), ERR_set_error)((16), (131), ((void *)0));
    goto err;
  }
  if (!BN_GF2m_mod_arr(group->a, a, group->poly))
    goto err;
  if (bn_wexpand(group->a, (int)(group->poly[0] + (8 * 8) - 1) / (8 * 8)) == ((void *)0))
    goto err;
  bn_set_all_zero(group->a);
  if (!BN_GF2m_mod_arr(group->b, b, group->poly))
    goto err;
  if (bn_wexpand(group->b, (int)(group->poly[0] + (8 * 8) - 1) / (8 * 8)) == ((void *)0))
    goto err;
  bn_set_all_zero(group->b);
  ret = 1;
  err:
  return ret;
}

c_fn int ossl_ec_GF2m_simple_group_get_curve(const EC_GROUP * group, BIGNUM * p, BIGNUM * a, BIGNUM * b, BN_CTX * ctx) {
  int ret = 0;
  if (p != ((void *)0)) {
    if (BN_copy(p, group->field) == ((void *)0))
      return 0;
  }
  if (a != ((void *)0)) {
    if (BN_copy(a, group->a) == ((void *)0))
      goto err;
  }
  if (b != ((void *)0)) {
    if (BN_copy(b, group->b) == ((void *)0))
      goto err;
  }
  ret = 1;
  err:
  return ret;
}

c_fn int ossl_ec_GF2m_simple_group_get_degree(const EC_GROUP * group) {
  return BN_num_bits(group->field) - 1;
}

c_fn int ossl_ec_GF2m_simple_group_check_discriminant(const EC_GROUP * group, BN_CTX * ctx) {
  int ret = 0;
  BIGNUM * b;
  BN_CTX * new_ctx = ((void *)0);
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new();
    if (ctx == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec2_smpl.c", 189, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  BN_CTX_start(ctx);
  b = BN_CTX_get(ctx);
  if (b == ((void *)0))
    goto err;
  if (!BN_GF2m_mod_arr(b, group->b, group->poly))
    goto err;
  if (BN_is_zero(b))
    goto err;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GF2m_simple_point_init(EC_POINT * point) {
  point->X = BN_new();
  point->Y = BN_new();
  point->Z = BN_new();
  if (point->X == ((void *)0) || point->Y == ((void *)0) || point->Z == ((void *)0)) {
    BN_free(point->X);
    BN_free(point->Y);
    BN_free(point->Z);
    return 0;
  }
  return 1;
}

c_fn void ossl_ec_GF2m_simple_point_finish(EC_POINT * point) {
  BN_free(point->X);
  BN_free(point->Y);
  BN_free(point->Z);
}

c_fn void ossl_ec_GF2m_simple_point_clear_finish(EC_POINT * point) {
  BN_clear_free(point->X);
  BN_clear_free(point->Y);
  BN_clear_free(point->Z);
  point->Z_is_one = 0;
}

c_fn int ossl_ec_GF2m_simple_point_copy(EC_POINT * dest, const EC_POINT * src) {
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

c_fn int ossl_ec_GF2m_simple_point_set_to_infinity(const EC_GROUP * group, EC_POINT * point) {
  point->Z_is_one = 0;
  BN_zero_ex(point->Z);
  return 1;
}

c_fn int ossl_ec_GF2m_simple_point_set_affine_coordinates(const EC_GROUP * group, EC_POINT * point, const BIGNUM * x, const BIGNUM * y, BN_CTX * ctx) {
  int ret = 0;
  if (x == ((void *)0) || y == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec2_smpl.c", 294, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (BN_copy(point->X, x) == ((void *)0))
    goto err;
  BN_set_negative(point->X, 0);
  if (BN_copy(point->Y, y) == ((void *)0))
    goto err;
  BN_set_negative(point->Y, 0);
  if (BN_copy(point->Z, BN_value_one()) == ((void *)0))
    goto err;
  BN_set_negative(point->Z, 0);
  point->Z_is_one = 1;
  ret = 1;
  err:
  return ret;
}

c_fn int ossl_ec_GF2m_simple_point_get_affine_coordinates(const EC_GROUP * group, const EC_POINT * point, BIGNUM * x, BIGNUM * y, BN_CTX * ctx) {
  int ret = 0;
  if (EC_POINT_is_at_infinity(group, point)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec2_smpl.c", 326, __func__), ERR_set_error)((16), (106), ((void *)0));
    return 0;
  }
  if (BN_cmp(point->Z, BN_value_one())) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec2_smpl.c", 331, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (x != ((void *)0)) {
    if (BN_copy(x, point->X) == ((void *)0))
      goto err;
    BN_set_negative(x, 0);
  }
  if (y != ((void *)0)) {
    if (BN_copy(y, point->Y) == ((void *)0))
      goto err;
    BN_set_negative(y, 0);
  }
  ret = 1;
  err:
  return ret;
}

c_fn int ossl_ec_GF2m_simple_add(const EC_GROUP * group, EC_POINT * r, const EC_POINT * a, const EC_POINT * b, BN_CTX * ctx) {
  BIGNUM * x0;
  BIGNUM * y0;
  BIGNUM * x1;
  BIGNUM * y1;
  BIGNUM * x2;
  BIGNUM * y2;
  BIGNUM * s;
  BIGNUM * t;
  int ret = 0;
  BN_CTX * new_ctx = ((void *)0);
  if (EC_POINT_is_at_infinity(group, a)) {
    if (!EC_POINT_copy(r, b))
      return 0;
    return 1;
  }
  if (EC_POINT_is_at_infinity(group, b)) {
    if (!EC_POINT_copy(r, a))
      return 0;
    return 1;
  }
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new();
    if (ctx == ((void *)0))
      return 0;
  }
  BN_CTX_start(ctx);
  x0 = BN_CTX_get(ctx);
  y0 = BN_CTX_get(ctx);
  x1 = BN_CTX_get(ctx);
  y1 = BN_CTX_get(ctx);
  x2 = BN_CTX_get(ctx);
  y2 = BN_CTX_get(ctx);
  s = BN_CTX_get(ctx);
  t = BN_CTX_get(ctx);
  if (t == ((void *)0))
    goto err;
  if (a->Z_is_one) {
    if (BN_copy(x0, a->X) == ((void *)0))
      goto err;
    if (BN_copy(y0, a->Y) == ((void *)0))
      goto err;
  } else {
    if (!EC_POINT_get_affine_coordinates(group, a, x0, y0, ctx))
      goto err;
  }
  if (b->Z_is_one) {
    if (BN_copy(x1, b->X) == ((void *)0))
      goto err;
    if (BN_copy(y1, b->Y) == ((void *)0))
      goto err;
  } else {
    if (!EC_POINT_get_affine_coordinates(group, b, x1, y1, ctx))
      goto err;
  }
  if (BN_ucmp((x0), (x1))) {
    if (!BN_GF2m_add(t, x0, x1))
      goto err;
    if (!BN_GF2m_add(s, y0, y1))
      goto err;
    if (!group->meth->field_div(group, s, s, t, ctx))
      goto err;
    if (!group->meth->field_sqr(group, x2, s, ctx))
      goto err;
    if (!BN_GF2m_add(x2, x2, group->a))
      goto err;
    if (!BN_GF2m_add(x2, x2, s))
      goto err;
    if (!BN_GF2m_add(x2, x2, t))
      goto err;
  } else {
    if (BN_ucmp((y0), (y1)) || BN_is_zero(x1)) {
      if (!EC_POINT_set_to_infinity(group, r))
        goto err;
      ret = 1;
      goto err;
    }
    if (!group->meth->field_div(group, s, y1, x1, ctx))
      goto err;
    if (!BN_GF2m_add(s, s, x1))
      goto err;
    if (!group->meth->field_sqr(group, x2, s, ctx))
      goto err;
    if (!BN_GF2m_add(x2, x2, s))
      goto err;
    if (!BN_GF2m_add(x2, x2, group->a))
      goto err;
  }
  if (!BN_GF2m_add(y2, x1, x2))
    goto err;
  if (!group->meth->field_mul(group, y2, y2, s, ctx))
    goto err;
  if (!BN_GF2m_add(y2, y2, x2))
    goto err;
  if (!BN_GF2m_add(y2, y2, y1))
    goto err;
  if (!EC_POINT_set_affine_coordinates(group, r, x2, y2, ctx))
    goto err;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GF2m_simple_dbl(const EC_GROUP * group, EC_POINT * r, const EC_POINT * a, BN_CTX * ctx) {
  return ossl_ec_GF2m_simple_add(group, r, a, a, ctx);
}

c_fn int ossl_ec_GF2m_simple_invert(const EC_GROUP * group, EC_POINT * point, BN_CTX * ctx) {
  if (EC_POINT_is_at_infinity(group, point) || BN_is_zero(point->Y))
    return 1;
  if (group->meth->make_affine == ((void *)0) || !group->meth->make_affine(group, point, ctx))
    return 0;
  return BN_GF2m_add(point->Y, point->X, point->Y);
}

c_fn int ossl_ec_GF2m_simple_is_at_infinity(const EC_GROUP * group, const EC_POINT * point) {
  return BN_is_zero(point->Z);
}

c_fn int ossl_ec_GF2m_simple_is_on_curve(const EC_GROUP * group, const EC_POINT * point, BN_CTX * ctx) {
  int ret = -1;
  BIGNUM * lh;
  BIGNUM * y2;
  int (*field_mul)(const EC_GROUP *, BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_sqr)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  BN_CTX * new_ctx = ((void *)0);
  if (EC_POINT_is_at_infinity(group, point))
    return 1;
  field_mul = group->meth->field_mul;
  field_sqr = group->meth->field_sqr;
  if (!point->Z_is_one)
    return -1;
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new();
    if (ctx == ((void *)0))
      return -1;
  }
  BN_CTX_start(ctx);
  y2 = BN_CTX_get(ctx);
  lh = BN_CTX_get(ctx);
  if (lh == ((void *)0))
    goto err;
  if (!BN_GF2m_add(lh, point->X, group->a))
    goto err;
  if (!field_mul(group, lh, lh, point->X, ctx))
    goto err;
  if (!BN_GF2m_add(lh, lh, point->Y))
    goto err;
  if (!field_mul(group, lh, lh, point->X, ctx))
    goto err;
  if (!BN_GF2m_add(lh, lh, group->b))
    goto err;
  if (!field_sqr(group, y2, point->Y, ctx))
    goto err;
  if (!BN_GF2m_add(lh, lh, y2))
    goto err;
  ret = BN_is_zero(lh);
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GF2m_simple_cmp(const EC_GROUP * group, const EC_POINT * a, const EC_POINT * b, BN_CTX * ctx) {
  BIGNUM * aX;
  BIGNUM * aY;
  BIGNUM * bX;
  BIGNUM * bY;
  int ret = -1;
  BN_CTX * new_ctx = ((void *)0);
  if (EC_POINT_is_at_infinity(group, a)) {
    return EC_POINT_is_at_infinity(group, b) ? 0 : 1;
  }
  if (EC_POINT_is_at_infinity(group, b))
    return 1;
  if (a->Z_is_one && b->Z_is_one) {
    return ((BN_cmp(a->X, b->X) == 0) && BN_cmp(a->Y, b->Y) == 0) ? 0 : 1;
  }
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new();
    if (ctx == ((void *)0))
      return -1;
  }
  BN_CTX_start(ctx);
  aX = BN_CTX_get(ctx);
  aY = BN_CTX_get(ctx);
  bX = BN_CTX_get(ctx);
  bY = BN_CTX_get(ctx);
  if (bY == ((void *)0))
    goto err;
  if (!EC_POINT_get_affine_coordinates(group, a, aX, aY, ctx))
    goto err;
  if (!EC_POINT_get_affine_coordinates(group, b, bX, bY, ctx))
    goto err;
  ret = ((BN_cmp(aX, bX) == 0) && BN_cmp(aY, bY) == 0) ? 0 : 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GF2m_simple_make_affine(const EC_GROUP * group, EC_POINT * point, BN_CTX * ctx) {
  BIGNUM * x;
  BIGNUM * y;
  int ret = 0;
  BN_CTX * new_ctx = ((void *)0);
  if (point->Z_is_one || EC_POINT_is_at_infinity(group, point))
    return 1;
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new();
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
  if (BN_copy(point->X, x) == ((void *)0))
    goto err;
  if (BN_copy(point->Y, y) == ((void *)0))
    goto err;
  if (!(BN_set_word((point->Z), 1)))
    goto err;
  point->Z_is_one = 1;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_GF2m_simple_points_make_affine(const EC_GROUP * group, size_t num, EC_POINT * * points, BN_CTX * ctx) {
  size_t i;
  for (i = 0; i < num; i++) {
    if (!group->meth->make_affine(group, points[i], ctx))
      return 0;
  }
  return 1;
}

c_fn int ossl_ec_GF2m_simple_field_mul(const EC_GROUP * group, BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx) {
  return BN_GF2m_mod_mul_arr(r, a, b, group->poly, ctx);
}

c_fn int ossl_ec_GF2m_simple_field_sqr(const EC_GROUP * group, BIGNUM * r, const BIGNUM * a, BN_CTX * ctx) {
  return BN_GF2m_mod_sqr_arr(r, a, group->poly, ctx);
}

c_fn int ossl_ec_GF2m_simple_field_div(const EC_GROUP * group, BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx) {
  return BN_GF2m_mod_div(r, a, b, group->field, ctx);
}

c_fn static int ec_GF2m_simple_ladder_pre(const EC_GROUP * group, EC_POINT * r, EC_POINT * s, EC_POINT * p, BN_CTX * ctx) {
  if (p->Z_is_one == 0)
    return 0;
  do {
    if (!BN_priv_rand_ex(s->Z, BN_num_bits(group->field) - 1, -1, 0, 0, ctx)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec2_smpl.c", 731, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
      return 0;
    }
  } while (BN_is_zero(s->Z));
  if ((group->meth->field_encode != ((void *)0) && !group->meth->field_encode(group, s->Z, s->Z, ctx)) || !group->meth->field_mul(group, s->X, p->X, s->Z, ctx))
    return 0;
  do {
    if (!BN_priv_rand_ex(r->Y, BN_num_bits(group->field) - 1, -1, 0, 0, ctx)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec2_smpl.c", 746, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
      return 0;
    }
  } while (BN_is_zero(r->Y));
  if ((group->meth->field_encode != ((void *)0) && !group->meth->field_encode(group, r->Y, r->Y, ctx)) || !group->meth->field_sqr(group, r->Z, p->X, ctx) || !group->meth->field_sqr(group, r->X, r->Z, ctx) || !BN_GF2m_add(r->X, r->X, group->b) || !group->meth->field_mul(group, r->Z, r->Z, r->Y, ctx) || !group->meth->field_mul(group, r->X, r->X, r->Y, ctx))
    return 0;
  s->Z_is_one = 0;
  r->Z_is_one = 0;
  return 1;
}

c_fn static int ec_GF2m_simple_ladder_step(const EC_GROUP * group, EC_POINT * r, EC_POINT * s, EC_POINT * p, BN_CTX * ctx) {
  if (!group->meth->field_mul(group, r->Y, r->Z, s->X, ctx) || !group->meth->field_mul(group, s->X, r->X, s->Z, ctx) || !group->meth->field_sqr(group, s->Y, r->Z, ctx) || !group->meth->field_sqr(group, r->Z, r->X, ctx) || !BN_GF2m_add(s->Z, r->Y, s->X) || !group->meth->field_sqr(group, s->Z, s->Z, ctx) || !group->meth->field_mul(group, s->X, r->Y, s->X, ctx) || !group->meth->field_mul(group, r->Y, s->Z, p->X, ctx) || !BN_GF2m_add(s->X, s->X, r->Y) || !group->meth->field_sqr(group, r->Y, r->Z, ctx) || !group->meth->field_mul(group, r->Z, r->Z, s->Y, ctx) || !group->meth->field_sqr(group, s->Y, s->Y, ctx) || !group->meth->field_mul(group, s->Y, s->Y, group->b, ctx) || !BN_GF2m_add(r->X, r->Y, s->Y))
    return 0;
  return 1;
}

c_fn static int ec_GF2m_simple_ladder_post(const EC_GROUP * group, EC_POINT * r, EC_POINT * s, EC_POINT * p, BN_CTX * ctx) {
  int ret = 0;
  BIGNUM * t0;
  BIGNUM * t1;
  BIGNUM * t2 = ((void *)0);
  if (BN_is_zero(r->Z))
    return EC_POINT_set_to_infinity(group, r);
  if (BN_is_zero(s->Z)) {
    if (!EC_POINT_copy(r, p) || !EC_POINT_invert(group, r, ctx)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec2_smpl.c", 813, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      return 0;
    }
    return 1;
  }
  BN_CTX_start(ctx);
  t0 = BN_CTX_get(ctx);
  t1 = BN_CTX_get(ctx);
  t2 = BN_CTX_get(ctx);
  if (t2 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec2_smpl.c", 824, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!group->meth->field_mul(group, t0, r->Z, s->Z, ctx) || !group->meth->field_mul(group, t1, p->X, r->Z, ctx) || !BN_GF2m_add(t1, r->X, t1) || !group->meth->field_mul(group, t2, p->X, s->Z, ctx) || !group->meth->field_mul(group, r->Z, r->X, t2, ctx) || !BN_GF2m_add(t2, t2, s->X) || !group->meth->field_mul(group, t1, t1, t2, ctx) || !group->meth->field_sqr(group, t2, p->X, ctx) || !BN_GF2m_add(t2, p->Y, t2) || !group->meth->field_mul(group, t2, t2, t0, ctx) || !BN_GF2m_add(t1, t2, t1) || !group->meth->field_mul(group, t2, p->X, t0, ctx) || !group->meth->field_inv(group, t2, t2, ctx) || !group->meth->field_mul(group, t1, t1, t2, ctx) || !group->meth->field_mul(group, r->X, r->Z, t2, ctx) || !BN_GF2m_add(t2, p->X, r->X) || !group->meth->field_mul(group, t2, t2, t1, ctx) || !BN_GF2m_add(r->Y, p->Y, t2) || !(BN_set_word((r->Z), 1)))
    goto err;
  r->Z_is_one = 1;
  BN_set_negative(r->X, 0);
  BN_set_negative(r->Y, 0);
  ret = 1;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn static int ec_GF2m_simple_points_mul(const EC_GROUP * group, EC_POINT * r, const BIGNUM * scalar, size_t num, const EC_POINT * * points, const BIGNUM * * scalars, BN_CTX * ctx) {
  int ret = 0;
  EC_POINT * t = ((void *)0);
  if (num > 1 || BN_is_zero(group->order) || BN_is_zero(group->cofactor))
    return ossl_ec_wNAF_mul(group, r, scalar, num, points, scalars, ctx);
  if (scalar != ((void *)0) && num == 0)
    return ossl_ec_scalar_mul_ladder(group, r, scalar, ((void *)0), ctx);
  if (scalar == ((void *)0) && num == 1)
    return ossl_ec_scalar_mul_ladder(group, r, scalars[0], points[0], ctx);
  if ((t = EC_POINT_new(group)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec2_smpl.c", 902, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!ossl_ec_scalar_mul_ladder(group, t, scalar, ((void *)0), ctx) || !ossl_ec_scalar_mul_ladder(group, r, scalars[0], points[0], ctx) || !EC_POINT_add(group, r, t, r, ctx))
    goto err;
  ret = 1;
  err:
  EC_POINT_free(t);
  return ret;
}

c_fn static int ec_GF2m_simple_field_inv(const EC_GROUP * group, BIGNUM * r, const BIGNUM * a, BN_CTX * ctx) {
  int ret;
  if (!(ret = BN_GF2m_mod_inv(r, a, group->field, ctx)))
    (ERR_new(), ERR_set_debug("crypto/ec/ec2_smpl.c", 929, __func__), ERR_set_error)((16), (165), ((void *)0));
  return ret;
}

c_fn const EC_METHOD * EC_GF2m_simple_method(void) {
  static const EC_METHOD ret = {
    1, 407, ossl_ec_GF2m_simple_group_init, ossl_ec_GF2m_simple_group_finish, ossl_ec_GF2m_simple_group_clear_finish, ossl_ec_GF2m_simple_group_copy, ossl_ec_GF2m_simple_group_set_curve, ossl_ec_GF2m_simple_group_get_curve,
    ossl_ec_GF2m_simple_group_get_degree, ossl_ec_group_simple_order_bits, ossl_ec_GF2m_simple_group_check_discriminant, ossl_ec_GF2m_simple_point_init, ossl_ec_GF2m_simple_point_finish, ossl_ec_GF2m_simple_point_clear_finish, ossl_ec_GF2m_simple_point_copy, ossl_ec_GF2m_simple_point_set_to_infinity,
    ossl_ec_GF2m_simple_point_set_affine_coordinates, ossl_ec_GF2m_simple_point_get_affine_coordinates, 0, 0, 0, ossl_ec_GF2m_simple_add, ossl_ec_GF2m_simple_dbl, ossl_ec_GF2m_simple_invert,
    ossl_ec_GF2m_simple_is_at_infinity, ossl_ec_GF2m_simple_is_on_curve, ossl_ec_GF2m_simple_cmp, ossl_ec_GF2m_simple_make_affine, ossl_ec_GF2m_simple_points_make_affine, ec_GF2m_simple_points_mul, 0, 0,
    ossl_ec_GF2m_simple_field_mul, ossl_ec_GF2m_simple_field_sqr, ossl_ec_GF2m_simple_field_div, ec_GF2m_simple_field_inv, 0, 0, 0, ossl_ec_key_simple_priv2oct,
    ossl_ec_key_simple_oct2priv, 0, ossl_ec_key_simple_generate_key, ossl_ec_key_simple_check_key, ossl_ec_key_simple_generate_public_key, 0, 0, ossl_ecdh_simple_compute_key,
    ossl_ecdsa_simple_sign_setup, ossl_ecdsa_simple_sign_sig, ossl_ecdsa_simple_verify_sig, 0, 0, ec_GF2m_simple_ladder_pre, ec_GF2m_simple_ladder_step, ec_GF2m_simple_ladder_post
  };
  return &ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.Ec2Smpl
