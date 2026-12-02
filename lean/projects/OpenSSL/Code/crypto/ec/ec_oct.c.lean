import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcOct

open C99

c_tu_begin sourceTU "crypto/ec/ec_oct.c"


c_typedef unsigned long size_t;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_fwd struct ec_method_st;

c_typedef struct ec_method_st EC_METHOD;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto int EC_POINT_set_compressed_coordinates(const EC_GROUP * group, EC_POINT * p, const BIGNUM * x, int y_bit, BN_CTX * ctx);

c_proto size_t EC_POINT_point2oct(const EC_GROUP * group, const EC_POINT * p, point_conversion_form_t form, unsigned char * buf, size_t len, BN_CTX * ctx);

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

c_fn static inline int ec_point_is_compat(const EC_POINT * point, const EC_GROUP * group) {
  return group->meth == point->meth && (group->curve_name == 0 || point->curve_name == 0 || group->curve_name == point->curve_name);
}

c_proto int ossl_ec_GFp_simple_set_compressed_coordinates(const EC_GROUP * arg0, EC_POINT * arg1, const BIGNUM * x, int y_bit, BN_CTX * arg4);

c_proto size_t ossl_ec_GFp_simple_point2oct(const EC_GROUP * arg0, const EC_POINT * arg1, point_conversion_form_t form, unsigned char * buf, size_t len, BN_CTX * arg5);

c_proto int ossl_ec_GFp_simple_oct2point(const EC_GROUP * arg0, EC_POINT * arg1, const unsigned char * buf, size_t len, BN_CTX * arg4);

c_proto int ossl_ec_GF2m_simple_set_compressed_coordinates(const EC_GROUP * arg0, EC_POINT * arg1, const BIGNUM * x, int y_bit, BN_CTX * arg4);

c_proto size_t ossl_ec_GF2m_simple_point2oct(const EC_GROUP * arg0, const EC_POINT * arg1, point_conversion_form_t form, unsigned char * buf, size_t len, BN_CTX * arg5);

c_proto int ossl_ec_GF2m_simple_oct2point(const EC_GROUP * arg0, EC_POINT * arg1, const unsigned char * buf, size_t len, BN_CTX * arg4);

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

c_fn int EC_POINT_set_compressed_coordinates(const EC_GROUP * group, EC_POINT * point, const BIGNUM * x, int y_bit, BN_CTX * ctx) {
  if (group->meth->point_set_compressed_coordinates == ((void *)0) && !(group->meth->flags & 1)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_oct.c", 29, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!ec_point_is_compat(point, group)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_oct.c", 33, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  if (group->meth->flags & 1) {
    if (group->meth->field_type == 406)
      return ossl_ec_GFp_simple_set_compressed_coordinates(group, point, x, y_bit, ctx);
    else
      return ossl_ec_GF2m_simple_set_compressed_coordinates(group, point, x, y_bit, ctx);
  }
  return group->meth->point_set_compressed_coordinates(group, point, x, y_bit, ctx);
}

c_fn int EC_POINT_set_compressed_coordinates_GFp(const EC_GROUP * group, EC_POINT * point, const BIGNUM * x, int y_bit, BN_CTX * ctx) {
  return EC_POINT_set_compressed_coordinates(group, point, x, y_bit, ctx);
}

c_fn int EC_POINT_set_compressed_coordinates_GF2m(const EC_GROUP * group, EC_POINT * point, const BIGNUM * x, int y_bit, BN_CTX * ctx) {
  return EC_POINT_set_compressed_coordinates(group, point, x, y_bit, ctx);
}

c_fn size_t EC_POINT_point2oct(const EC_GROUP * group, const EC_POINT * point, point_conversion_form_t form, unsigned char * buf, size_t len, BN_CTX * ctx) {
  if (point == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_oct.c", 78, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (group->meth->point2oct == 0 && !(group->meth->flags & 1)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_oct.c", 83, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!ec_point_is_compat(point, group)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_oct.c", 87, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  if (group->meth->flags & 1) {
    if (group->meth->field_type == 406)
      return ossl_ec_GFp_simple_point2oct(group, point, form, buf, len, ctx);
    else
      return ossl_ec_GF2m_simple_point2oct(group, point, form, buf, len, ctx);
  }
  return group->meth->point2oct(group, point, form, buf, len, ctx);
}

c_fn int EC_POINT_oct2point(const EC_GROUP * group, EC_POINT * point, const unsigned char * buf, size_t len, BN_CTX * ctx) {
  if (group->meth->oct2point == 0 && !(group->meth->flags & 1)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_oct.c", 114, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!ec_point_is_compat(point, group)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_oct.c", 118, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  if (group->meth->flags & 1) {
    if (group->meth->field_type == 406)
      return ossl_ec_GFp_simple_oct2point(group, point, buf, len, ctx);
    else
      return ossl_ec_GF2m_simple_oct2point(group, point, buf, len, ctx);
  }
  return group->meth->oct2point(group, point, buf, len, ctx);
}

c_fn size_t EC_POINT_point2buf(const EC_GROUP * group, const EC_POINT * point, point_conversion_form_t form, unsigned char * * pbuf, BN_CTX * ctx) {
  size_t len;
  unsigned char * buf;
  len = EC_POINT_point2oct(group, point, form, ((void *)0), 0, ((void *)0));
  if (len == 0)
    return 0;
  if ((buf = CRYPTO_malloc(len, "crypto/ec/ec_oct.c", 147)) == ((void *)0))
    return 0;
  len = EC_POINT_point2oct(group, point, form, buf, len, ctx);
  if (len == 0) {
    CRYPTO_free(buf, "crypto/ec/ec_oct.c", 151);
    return 0;
  }
  *pbuf = buf;
  return len;
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcOct
