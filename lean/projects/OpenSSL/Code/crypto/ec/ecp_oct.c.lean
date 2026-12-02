import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcpOct

open C99

c_tu_begin sourceTU "crypto/ec/ecp_oct.c"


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

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_LIB(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return 2;
  return (errcode >> 23L) & 255;
}

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_REASON(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return errcode & ((unsigned int)2147483647);
  return errcode & 8388607;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_peek_last_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_is_odd(const BIGNUM * a);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2bin(const BIGNUM * a, unsigned char * to);

c_proto int BN_usub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_nnmod(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mod_add_quick(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m);

c_proto int BN_mod_sub_quick(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m);

c_proto int BN_mod_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mod_sqr(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mod_lshift1_quick(BIGNUM * r, const BIGNUM * a, const BIGNUM * m);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto int BN_kronecker(const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto BIGNUM * BN_mod_sqrt(BIGNUM * ret, const BIGNUM * a, const BIGNUM * n, BN_CTX * ctx);

c_fwd struct ec_method_st;

c_typedef struct ec_method_st EC_METHOD;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto int EC_POINT_set_to_infinity(const EC_GROUP * group, EC_POINT * point);

c_proto int EC_POINT_set_affine_coordinates(const EC_GROUP * group, EC_POINT * p, const BIGNUM * x, const BIGNUM * y, BN_CTX * ctx);

c_proto int EC_POINT_get_affine_coordinates(const EC_GROUP * group, const EC_POINT * p, BIGNUM * x, BIGNUM * y, BN_CTX * ctx);

c_proto int EC_POINT_set_compressed_coordinates(const EC_GROUP * group, EC_POINT * p, const BIGNUM * x, int y_bit, BN_CTX * ctx);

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

c_fn int ossl_ec_GFp_simple_set_compressed_coordinates(const EC_GROUP * group, EC_POINT * point, const BIGNUM * x_, int y_bit, BN_CTX * ctx) {
  BN_CTX * new_ctx = ((void *)0);
  BIGNUM * tmp1;
  BIGNUM * tmp2;
  BIGNUM * x;
  BIGNUM * y;
  int ret = 0;
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new_ex(group->libctx);
    if (ctx == ((void *)0))
      return 0;
  }
  y_bit = (y_bit != 0);
  BN_CTX_start(ctx);
  tmp1 = BN_CTX_get(ctx);
  tmp2 = BN_CTX_get(ctx);
  x = BN_CTX_get(ctx);
  y = BN_CTX_get(ctx);
  if (y == ((void *)0))
    goto err;
  if (!BN_nnmod(x, x_, group->field, ctx))
    goto err;
  if (group->meth->field_decode == 0) {
    if (!group->meth->field_sqr(group, tmp2, x_, ctx))
      goto err;
    if (!group->meth->field_mul(group, tmp1, tmp2, x_, ctx))
      goto err;
  } else {
    if (!BN_mod_sqr(tmp2, x_, group->field, ctx))
      goto err;
    if (!BN_mod_mul(tmp1, tmp2, x_, group->field, ctx))
      goto err;
  }
  if (group->a_is_minus3) {
    if (!BN_mod_lshift1_quick(tmp2, x, group->field))
      goto err;
    if (!BN_mod_add_quick(tmp2, tmp2, x, group->field))
      goto err;
    if (!BN_mod_sub_quick(tmp1, tmp1, tmp2, group->field))
      goto err;
  } else {
    if (group->meth->field_decode) {
      if (!group->meth->field_decode(group, tmp2, group->a, ctx))
        goto err;
      if (!BN_mod_mul(tmp2, tmp2, x, group->field, ctx))
        goto err;
    } else {
      if (!group->meth->field_mul(group, tmp2, group->a, x, ctx))
        goto err;
    }
    if (!BN_mod_add_quick(tmp1, tmp1, tmp2, group->field))
      goto err;
  }
  if (group->meth->field_decode) {
    if (!group->meth->field_decode(group, tmp2, group->b, ctx))
      goto err;
    if (!BN_mod_add_quick(tmp1, tmp1, tmp2, group->field))
      goto err;
  } else {
    if (!BN_mod_add_quick(tmp1, tmp1, group->b, group->field))
      goto err;
  }
  ERR_set_mark();
  if (!BN_mod_sqrt(y, tmp1, group->field, ctx)) {
    unsigned long err = ERR_peek_last_error();
    if (ERR_GET_LIB(err) == 3 && ERR_GET_REASON(err) == 111) {
      ERR_pop_to_mark();
      (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 112, __func__), ERR_set_error)((16), (110), ((void *)0));
    } else {
      ERR_clear_last_mark();
      (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 117, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    }
    goto err;
  }
  ERR_clear_last_mark();
  if (y_bit != BN_is_odd(y)) {
    if (BN_is_zero(y)) {
      int kron;
      kron = BN_kronecker(x, group->field, ctx);
      if (kron == -2)
        goto err;
      if (kron == 1)
        (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 132, __func__), ERR_set_error)((16), (109), ((void *)0));
      else
        (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 137, __func__), ERR_set_error)((16), (110), ((void *)0));
      goto err;
    }
    if (!BN_usub(y, group->field, y))
      goto err;
  }
  if (y_bit != BN_is_odd(y)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 144, __func__), ERR_set_error)((16), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (!EC_POINT_set_affine_coordinates(group, point, x, y, ctx))
    goto err;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn size_t ossl_ec_GFp_simple_point2oct(const EC_GROUP * group, const EC_POINT * point, point_conversion_form_t form, unsigned char * buf, size_t len, BN_CTX * ctx) {
  size_t ret;
  BN_CTX * new_ctx = ((void *)0);
  int used_ctx = 0;
  BIGNUM * x;
  BIGNUM * y;
  size_t field_len;
  size_t i;
  size_t skip;
  if ((form != POINT_CONVERSION_COMPRESSED) && (form != POINT_CONVERSION_UNCOMPRESSED) && (form != POINT_CONVERSION_HYBRID)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 172, __func__), ERR_set_error)((16), (104), ((void *)0));
    goto err;
  }
  if (EC_POINT_is_at_infinity(group, point)) {
    if (buf != ((void *)0)) {
      if (len < 1) {
        (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 180, __func__), ERR_set_error)((16), (100), ((void *)0));
        return 0;
      }
      buf[0] = 0;
    }
    return 1;
  }
  field_len = ((BN_num_bits(group->field) + 7) / 8);
  ret = (form == POINT_CONVERSION_COMPRESSED) ? 1 + field_len : 1 + 2 * field_len;
  if (buf != ((void *)0)) {
    if (len < ret) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 195, __func__), ERR_set_error)((16), (100), ((void *)0));
      goto err;
    }
    if (ctx == ((void *)0)) {
      ctx = new_ctx = BN_CTX_new_ex(group->libctx);
      if (ctx == ((void *)0))
        return 0;
    }
    BN_CTX_start(ctx);
    used_ctx = 1;
    x = BN_CTX_get(ctx);
    y = BN_CTX_get(ctx);
    if (y == ((void *)0))
      goto err;
    if (!EC_POINT_get_affine_coordinates(group, point, x, y, ctx))
      goto err;
    if ((form == POINT_CONVERSION_COMPRESSED || form == POINT_CONVERSION_HYBRID) && BN_is_odd(y))
      buf[0] = form + 1;
    else
      buf[0] = form;
    i = 1;
    skip = field_len - ((BN_num_bits(x) + 7) / 8);
    if (skip > field_len) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 226, __func__), ERR_set_error)((16), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    while (skip > 0) {
      buf[i++] = 0;
      skip.-;
    }
    skip = BN_bn2bin(x, buf + i);
    i += skip;
    if (i != 1 + field_len) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 236, __func__), ERR_set_error)((16), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (form == POINT_CONVERSION_UNCOMPRESSED || form == POINT_CONVERSION_HYBRID) {
      skip = field_len - ((BN_num_bits(y) + 7) / 8);
      if (skip > field_len) {
        (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 244, __func__), ERR_set_error)((16), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      while (skip > 0) {
        buf[i++] = 0;
        skip.-;
      }
      skip = BN_bn2bin(y, buf + i);
      i += skip;
    }
    if (i != ret) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 256, __func__), ERR_set_error)((16), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  }
  if (used_ctx)
    BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
  err:
  if (used_ctx)
    BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return 0;
}

c_fn int ossl_ec_GFp_simple_oct2point(const EC_GROUP * group, EC_POINT * point, const unsigned char * buf, size_t len, BN_CTX * ctx) {
  point_conversion_form_t form;
  int y_bit;
  BN_CTX * new_ctx = ((void *)0);
  BIGNUM * x;
  BIGNUM * y;
  int field_len;
  int enc_len;
  int ret = 0;
  if (len == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 285, __func__), ERR_set_error)((16), (100), ((void *)0));
    return 0;
  }
  form = buf[0];
  y_bit = form & 1;
  form = form & ~1U;
  if ((form != 0) && (form != POINT_CONVERSION_COMPRESSED) && (form != POINT_CONVERSION_UNCOMPRESSED) && (form != POINT_CONVERSION_HYBRID)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 294, __func__), ERR_set_error)((16), (102), ((void *)0));
    return 0;
  }
  if ((form == 0 || form == POINT_CONVERSION_UNCOMPRESSED) && y_bit) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 298, __func__), ERR_set_error)((16), (102), ((void *)0));
    return 0;
  }
  if (form == 0) {
    if (len != 1) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 304, __func__), ERR_set_error)((16), (102), ((void *)0));
      return 0;
    }
    return EC_POINT_set_to_infinity(group, point);
  }
  field_len = ((BN_num_bits(group->field) + 7) / 8);
  enc_len = (form == POINT_CONVERSION_COMPRESSED) ? 1 + field_len : 1 + 2 * field_len;
  if (len != (size_t)enc_len) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 315, __func__), ERR_set_error)((16), (102), ((void *)0));
    return 0;
  }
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
  if (!BN_bin2bn(buf + 1, field_len, x))
    goto err;
  if (BN_ucmp(x, group->field) >= 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 334, __func__), ERR_set_error)((16), (102), ((void *)0));
    goto err;
  }
  if (form == POINT_CONVERSION_COMPRESSED) {
    if (!EC_POINT_set_compressed_coordinates(group, point, x, y_bit, ctx))
      goto err;
  } else {
    if (!BN_bin2bn(buf + 1 + field_len, field_len, y))
      goto err;
    if (BN_ucmp(y, group->field) >= 0) {
      (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 345, __func__), ERR_set_error)((16), (102), ((void *)0));
      goto err;
    }
    if (form == POINT_CONVERSION_HYBRID) {
      if (y_bit != BN_is_odd(y)) {
        (ERR_new(), ERR_set_debug("crypto/ec/ecp_oct.c", 350, __func__), ERR_set_error)((16), (102), ((void *)0));
        goto err;
      }
    }
    if (!EC_POINT_set_affine_coordinates(group, point, x, y, ctx))
      goto err;
  }
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcpOct
