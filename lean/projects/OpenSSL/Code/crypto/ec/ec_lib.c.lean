import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcLib

open C99

c_tu_begin sourceTU "crypto/ec/ec_lib.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_param_bld_st;

c_typedef struct ossl_param_bld_st OSSL_PARAM_BLD;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto int CRYPTO_set_ex_data(CRYPTO_EX_DATA * ad, int idx, void * val);

c_proto void * CRYPTO_get_ex_data(const CRYPTO_EX_DATA * ad, int idx);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_is_odd(const BIGNUM * a);

c_proto void BN_zero_ex(BIGNUM * a);

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto BN_CTX * BN_CTX_new(void);

c_proto BN_CTX * BN_CTX_secure_new(void);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto int BN_div(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_rshift1(BIGNUM * r, const BIGNUM * a);

c_proto int BN_set_bit(BIGNUM * a, int n);

c_proto BN_MONT_CTX * BN_MONT_CTX_new(void);

c_proto void BN_MONT_CTX_free(BN_MONT_CTX * mont);

c_proto int BN_MONT_CTX_set(BN_MONT_CTX * mont, const BIGNUM * mod, BN_CTX * ctx);

c_proto BN_MONT_CTX * BN_MONT_CTX_copy(BN_MONT_CTX * to, BN_MONT_CTX * from);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_get_BN(const OSSL_PARAM * p, BIGNUM * * val);

c_proto int OSSL_PARAM_get_utf8_ptr(const OSSL_PARAM * p, const char * * val);

c_global extern const char *const OSSL_PKEY_PARAM_ec_a;

c_global extern const char *const OSSL_PKEY_PARAM_ec_b;

c_global extern const char *const OSSL_PKEY_PARAM_ec_cofactor;

c_global extern const char *const OSSL_PKEY_PARAM_ec_decoded_from_explicit_params;

c_global extern const char *const OSSL_PKEY_PARAM_ec_encoding;

c_global extern const char *const OSSL_PKEY_PARAM_ec_field_type;

c_global extern const char *const OSSL_PKEY_PARAM_ec_generator;

c_global extern const char *const OSSL_PKEY_PARAM_ec_order;

c_global extern const char *const OSSL_PKEY_PARAM_ec_p;

c_global extern const char *const OSSL_PKEY_PARAM_ec_point_conversion_format;

c_global extern const char *const OSSL_PKEY_PARAM_ec_seed;

c_global extern const char *const OSSL_PKEY_PARAM_group_name;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

c_proto int ossl_ec_curve_name2nid(const char * name);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_fwd struct ec_method_st;

c_typedef struct ec_method_st EC_METHOD;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto void EC_GROUP_free(EC_GROUP * group);

c_proto int EC_GROUP_copy(EC_GROUP * dst, const EC_GROUP * src);

c_proto EC_GROUP * EC_GROUP_dup(const EC_GROUP * src);

c_proto int EC_GROUP_set_generator(EC_GROUP * group, const EC_POINT * generator, const BIGNUM * order, const BIGNUM * cofactor);

c_proto const EC_POINT * EC_GROUP_get0_generator(const EC_GROUP * group);

c_proto const BIGNUM * EC_GROUP_get0_order(const EC_GROUP * group);

c_proto const BIGNUM * EC_GROUP_get0_cofactor(const EC_GROUP * group);

c_proto int EC_GROUP_get_curve_name(const EC_GROUP * group);

c_proto int EC_GROUP_get_field_type(const EC_GROUP * group);

c_proto void EC_GROUP_set_asn1_flag(EC_GROUP * group, int flag);

c_proto void EC_GROUP_set_point_conversion_form(EC_GROUP * group, point_conversion_form_t form);

c_proto unsigned char * EC_GROUP_get0_seed(const EC_GROUP * x);

c_proto size_t EC_GROUP_set_seed(EC_GROUP * arg0, const unsigned char * arg1, size_t len);

c_proto int EC_GROUP_set_curve(EC_GROUP * group, const BIGNUM * p, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto int EC_GROUP_get_curve(const EC_GROUP * group, BIGNUM * p, BIGNUM * a, BIGNUM * b, BN_CTX * ctx);

c_proto int EC_GROUP_get_degree(const EC_GROUP * group);

c_proto EC_GROUP * EC_GROUP_new_curve_GFp(const BIGNUM * p, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto EC_GROUP * EC_GROUP_new_curve_GF2m(const BIGNUM * p, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto EC_GROUP * EC_GROUP_new_by_curve_name_ex(OSSL_LIB_CTX * libctx, const char * propq, int nid);

c_proto int EC_GROUP_check_named_curve(const EC_GROUP * group, int nist_only, BN_CTX * ctx);

c_proto EC_POINT * EC_POINT_new(const EC_GROUP * group);

c_proto void EC_POINT_free(EC_POINT * point);

c_proto void EC_POINT_clear_free(EC_POINT * point);

c_proto int EC_POINT_copy(EC_POINT * dst, const EC_POINT * src);

c_proto int EC_POINT_set_to_infinity(const EC_GROUP * group, EC_POINT * point);

c_proto int EC_POINT_set_affine_coordinates(const EC_GROUP * group, EC_POINT * p, const BIGNUM * x, const BIGNUM * y, BN_CTX * ctx);

c_proto int EC_POINT_get_affine_coordinates(const EC_GROUP * group, const EC_POINT * p, BIGNUM * x, BIGNUM * y, BN_CTX * ctx);

c_proto int EC_POINT_oct2point(const EC_GROUP * group, EC_POINT * p, const unsigned char * buf, size_t len, BN_CTX * ctx);

c_proto int EC_POINT_is_at_infinity(const EC_GROUP * group, const EC_POINT * p);

c_proto int EC_POINT_is_on_curve(const EC_GROUP * group, const EC_POINT * point, BN_CTX * ctx);

c_proto int EC_POINT_cmp(const EC_GROUP * group, const EC_POINT * a, const EC_POINT * b, BN_CTX * ctx);

c_fwd struct ECDSA_SIG_st;

c_typedef struct ECDSA_SIG_st ECDSA_SIG;

c_struct ec_params_st {
  OSSL_PARAM * group_name;
  OSSL_PARAM * encoding;
  OSSL_PARAM * pt_format;
  OSSL_PARAM * field_type;
  OSSL_PARAM * p;
  OSSL_PARAM * a;
  OSSL_PARAM * b;
  OSSL_PARAM * generator;
  OSSL_PARAM * order;
  OSSL_PARAM * cofactor;
  OSSL_PARAM * seed;
  OSSL_PARAM * decoded;
  OSSL_PARAM * pub;
  OSSL_PARAM * priv;
  OSSL_PARAM * pub_x;
  OSSL_PARAM * pub_y;
  OSSL_PARAM * encoded_pub;
  OSSL_PARAM * use_cofactor;
  OSSL_PARAM * include_public;
  OSSL_PARAM * group_check;
  OSSL_PARAM * bits;
  OSSL_PARAM * field_degree;
  OSSL_PARAM * secbits;
  OSSL_PARAM * maxsize;
  OSSL_PARAM * seccat;
  OSSL_PARAM * default_digest;
  OSSL_PARAM * char2_m;
  OSSL_PARAM * char2_type;
  OSSL_PARAM * char2_tp;
  OSSL_PARAM * char2_k1;
  OSSL_PARAM * char2_k2;
  OSSL_PARAM * char2_k3;
  OSSL_PARAM * dhkem_ikm;
};

c_typedef struct ec_params_st EC_PARAMS;

c_proto int ossl_ec_group_todata(const EC_GROUP * group, OSSL_PARAM_BLD * tmpl, OSSL_PARAM * params, OSSL_LIB_CTX * libctx, const char * propq, BN_CTX * bnctx, unsigned char * * genbuf);

c_proto int ossl_ec_group_set_params_parsed(EC_GROUP * group, const EC_PARAMS * params);

c_proto EC_GROUP * ossl_ec_group_new_from_params_parsed(const EC_PARAMS * params, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_ec_encoding_param2id(const OSSL_PARAM * p, int * id);

c_proto int ossl_ec_pt_format_param2id(const OSSL_PARAM * p, int * id);

c_pp "__attribute__((unused))"
c_fn static int ec_group_fromdata_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ec_a ? 1981 : s == OSSL_PKEY_PARAM_ec_b ? 3999 : s == OSSL_PKEY_PARAM_ec_cofactor ? 3627 : s == OSSL_PKEY_PARAM_ec_decoded_from_explicit_params ? 283 : s == OSSL_PKEY_PARAM_ec_encoding ? 1568 : s == OSSL_PKEY_PARAM_ec_field_type ? 3270 : s == OSSL_PKEY_PARAM_ec_generator ? 736 : s == OSSL_PKEY_PARAM_ec_order ? 3965 : s == OSSL_PKEY_PARAM_ec_p ? 3987 : s == OSSL_PKEY_PARAM_ec_point_conversion_format ? 2715 : s == OSSL_PKEY_PARAM_ec_seed ? 953 : s == OSSL_PKEY_PARAM_group_name ? 3983 : -1) {
        default:
          break;
        case 1981:
          goto ossl_pkey_param_ec_a;
        case 3999:
          goto ossl_pkey_param_ec_b;
        case 3627:
          goto ossl_pkey_param_ec_cofactor;
        case 283:
          goto ossl_pkey_param_ec_decoded_from_explicit_params;
        case 1568:
          goto ossl_pkey_param_ec_encoding;
        case 3270:
          goto ossl_pkey_param_ec_field_type;
        case 736:
          goto ossl_pkey_param_ec_generator;
        case 3965:
          goto ossl_pkey_param_ec_order;
        case 3987:
          goto ossl_pkey_param_ec_p;
        case 2715:
          goto ossl_pkey_param_ec_point_conversion_format;
        case 953:
          goto ossl_pkey_param_ec_seed;
        case 3983:
          goto ossl_pkey_param_group_name;
        }
      switch (s[0]) {
      default:
        break;
      case 'a':
        switch (s[1]) {
        default:
          break;
        case '\x00':
          ossl_pkey_param_ec_a:
          if (__builtin_expect(!!(r->a != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3139, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->a = (OSSL_PARAM *)p;
        }
      break;
      case 'b':
        switch (s[1]) {
        default:
          break;
        case '\x00':
          ossl_pkey_param_ec_b:
          if (__builtin_expect(!!(r->b != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3154, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->b = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ofactor", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_cofactor:
          if (__builtin_expect(!!(r->cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3166, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cofactor = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("ecoded-from-explicit", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_decoded_from_explicit_params:
          if (__builtin_expect(!!(r->decoded != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3178, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->decoded = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoding", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_encoding:
          if (__builtin_expect(!!(r->encoding != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3190, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->encoding = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        if (__builtin_expect(!!(strcmp("ield-type", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_field_type:
          if (__builtin_expect(!!(r->field_type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3202, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->field_type = (OSSL_PARAM *)p;
        }
      break;
      case 'g':
        switch (s[1]) {
        default:
          break;
        case 'e':
          if (__builtin_expect(!!(strcmp("nerator", s + 2) == 0), 1)) {
            ossl_pkey_param_ec_generator:
            if (__builtin_expect(!!(r->generator != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3218, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->generator = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("oup", s + 2) == 0), 1)) {
            ossl_pkey_param_group_name:
            if (__builtin_expect(!!(r->group_name != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3230, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->group_name = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'o':
        if (__builtin_expect(!!(strcmp("rder", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_order:
          if (__builtin_expect(!!(r->order != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3243, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->order = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'o':
          if (__builtin_expect(!!(strcmp("int-format", s + 2) == 0), 1)) {
            ossl_pkey_param_ec_point_conversion_format:
            if (__builtin_expect(!!(r->pt_format != ((void *)0)), 0)) {
              continue;
            }
            r->pt_format = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_ec_p:
          if (__builtin_expect(!!(r->p != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3268, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->p = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3280, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto int bn_mod_exp_mont_fixed_top(BIGNUM * rr, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * in_mont);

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

c_proto NISTZ256_PRE_COMP * EC_nistz256_pre_comp_dup(NISTZ256_PRE_COMP * arg0);

c_proto EC_PRE_COMP * EC_ec_pre_comp_dup(EC_PRE_COMP * arg0);

c_proto void EC_pre_comp_free(EC_GROUP * group);

c_proto void EC_nistz256_pre_comp_free(NISTZ256_PRE_COMP * arg0);

c_proto void EC_ec_pre_comp_free(EC_PRE_COMP * arg0);

c_proto int ossl_ec_wNAF_mul(const EC_GROUP * group, EC_POINT * r, const BIGNUM * scalar, size_t num, const EC_POINT * * points, const BIGNUM * * scalars, BN_CTX * arg6);

c_proto int ossl_ec_wNAF_precompute_mult(EC_GROUP * group, BN_CTX * arg1);

c_proto int ossl_ec_wNAF_have_precompute_mult(const EC_GROUP * group);

c_proto int ossl_ec_GFp_simple_set_Jprojective_coordinates_GFp(const EC_GROUP * arg0, EC_POINT * arg1, const BIGNUM * x, const BIGNUM * y, const BIGNUM * z, BN_CTX * arg5);

c_proto int ossl_ec_GFp_simple_get_Jprojective_coordinates_GFp(const EC_GROUP * arg0, const EC_POINT * arg1, BIGNUM * x, BIGNUM * y, BIGNUM * z, BN_CTX * arg5);

c_proto EC_GROUP * ossl_ec_group_new_ex(OSSL_LIB_CTX * libctx, const char * propq, const EC_METHOD * meth);

c_proto int ossl_ec_curve_nid_from_params(const EC_GROUP * group, BN_CTX * ctx);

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

c_fn EC_GROUP * ossl_ec_group_new_ex(OSSL_LIB_CTX * libctx, const char * propq, const EC_METHOD * meth) {
  EC_GROUP * ret;
  if (meth == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 37, __func__), ERR_set_error)((16), (108), ((void *)0));
    return ((void *)0);
  }
  if (meth->group_init == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 41, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/ec/ec_lib.c", 45);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->libctx = libctx;
  if (propq != ((void *)0)) {
    ret->propq = CRYPTO_strdup(propq, "crypto/ec/ec_lib.c", 51);
    if (ret->propq == ((void *)0))
      goto err;
  }
  ret->meth = meth;
  if ((ret->meth->flags & 2) == 0) {
    ret->order = BN_new();
    if (ret->order == ((void *)0))
      goto err;
    ret->cofactor = BN_new();
    if (ret->cofactor == ((void *)0))
      goto err;
  }
  ret->asn1_flag = 0;
  ret->asn1_form = POINT_CONVERSION_UNCOMPRESSED;
  if (!meth->group_init(ret))
    goto err;
  return ret;
  err:
  BN_free(ret->order);
  BN_free(ret->cofactor);
  CRYPTO_free(ret->propq, "crypto/ec/ec_lib.c", 73);
  CRYPTO_free(ret, "crypto/ec/ec_lib.c", 74);
  return ((void *)0);
}

c_fn EC_GROUP * EC_GROUP_new(const EC_METHOD * meth) {
  return ossl_ec_group_new_ex(((void *)0), ((void *)0), meth);
}

c_fn void EC_pre_comp_free(EC_GROUP * group) {
  switch (group->pre_comp_type) {
  case PCT_none:
    break;
  case PCT_nistz256:
    EC_nistz256_pre_comp_free(group->pre_comp.nistz256);
  break;
  case PCT_nistp224:
  case PCT_nistp256:
  case PCT_nistp384:
  case PCT_nistp521:
    break;
  case PCT_ec:
    EC_ec_pre_comp_free(group->pre_comp.ec);
  break;
  }
  group->pre_comp.ec = ((void *)0);
}

c_fn void EC_GROUP_free(EC_GROUP * group) {
  if (!group)
    return;
  if (group->meth->group_finish != 0)
    group->meth->group_finish(group);
  EC_pre_comp_free(group);
  BN_MONT_CTX_free(group->mont_data);
  EC_POINT_free(group->generator);
  BN_free(group->order);
  BN_free(group->cofactor);
  CRYPTO_free(group->seed, "crypto/ec/ec_lib.c", 137);
  CRYPTO_free(group->propq, "crypto/ec/ec_lib.c", 138);
  CRYPTO_free(group, "crypto/ec/ec_lib.c", 139);
}

c_fn void EC_GROUP_clear_free(EC_GROUP * group) {
  if (!group)
    return;
  if (group->meth->group_clear_finish != 0)
    group->meth->group_clear_finish(group);
  else
    if (group->meth->group_finish != 0)
      group->meth->group_finish(group);
  EC_pre_comp_free(group);
  BN_MONT_CTX_free(group->mont_data);
  EC_POINT_clear_free(group->generator);
  BN_clear_free(group->order);
  BN_clear_free(group->cofactor);
  CRYPTO_clear_free(group->seed, group->seed_len, "crypto/ec/ec_lib.c", 158);
  CRYPTO_clear_free(group, (sizeof((*group))), "crypto/ec/ec_lib.c", 159);
}

c_fn int EC_GROUP_copy(EC_GROUP * dest, const EC_GROUP * src) {
  if (dest->meth->group_copy == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 166, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (dest->meth != src->meth) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 170, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  if (dest == src)
    return 1;
  dest->libctx = src->libctx;
  dest->curve_name = src->curve_name;
  EC_pre_comp_free(dest);
  dest->pre_comp_type = src->pre_comp_type;
  switch (src->pre_comp_type) {
  case PCT_none:
    dest->pre_comp.ec = ((void *)0);
  break;
  case PCT_nistz256:
    dest->pre_comp.nistz256 = EC_nistz256_pre_comp_dup(src->pre_comp.nistz256);
  break;
  case PCT_nistp224:
  case PCT_nistp256:
  case PCT_nistp384:
  case PCT_nistp521:
    break;
  case PCT_ec:
    dest->pre_comp.ec = EC_ec_pre_comp_dup(src->pre_comp.ec);
  break;
  }
  if (src->mont_data != ((void *)0)) {
    if (dest->mont_data == ((void *)0)) {
      dest->mont_data = BN_MONT_CTX_new();
      if (dest->mont_data == ((void *)0))
        return 0;
    }
    if (!BN_MONT_CTX_copy(dest->mont_data, src->mont_data))
      return 0;
  } else {
    BN_MONT_CTX_free(dest->mont_data);
    dest->mont_data = ((void *)0);
  }
  if (src->generator != ((void *)0)) {
    if (dest->generator == ((void *)0)) {
      dest->generator = EC_POINT_new(dest);
      if (dest->generator == ((void *)0))
        return 0;
    }
    if (!EC_POINT_copy(dest->generator, src->generator))
      return 0;
  } else {
    EC_POINT_clear_free(dest->generator);
    dest->generator = ((void *)0);
  }
  if ((src->meth->flags & 2) == 0) {
    if (BN_copy(dest->order, src->order) == ((void *)0))
      return 0;
    if (BN_copy(dest->cofactor, src->cofactor) == ((void *)0))
      return 0;
  }
  dest->asn1_flag = src->asn1_flag;
  dest->asn1_form = src->asn1_form;
  dest->decoded_from_explicit_params = src->decoded_from_explicit_params;
  if (src->seed) {
    CRYPTO_free(dest->seed, "crypto/ec/ec_lib.c", 257);
    if ((dest->seed = CRYPTO_malloc(src->seed_len, "crypto/ec/ec_lib.c", 258)) == ((void *)0))
      return 0;
    if (!memcpy(dest->seed, src->seed, src->seed_len))
      return 0;
    dest->seed_len = src->seed_len;
  } else {
    CRYPTO_free(dest->seed, "crypto/ec/ec_lib.c", 264);
    dest->seed = ((void *)0);
    dest->seed_len = 0;
  }
  return dest->meth->group_copy(dest, src);
}

c_fn EC_GROUP * EC_GROUP_dup(const EC_GROUP * a) {
  EC_GROUP * t = ((void *)0);
  int ok = 0;
  if (a == ((void *)0))
    return ((void *)0);
  if ((t = ossl_ec_group_new_ex(a->libctx, a->propq, a->meth)) == ((void *)0))
    return ((void *)0);
  if (!EC_GROUP_copy(t, a))
    goto err;
  ok = 1;
  err:
  if (!ok) {
    EC_GROUP_free(t);
    return ((void *)0);
  }
  return t;
}

c_fn const EC_METHOD * EC_GROUP_method_of(const EC_GROUP * group) {
  return group->meth;
}

c_fn int EC_METHOD_get_field_type(const EC_METHOD * meth) {
  return meth->field_type;
}

c_proto static int ec_precompute_mont_data(EC_GROUP * arg0);

c_fn static int ec_guess_cofactor(EC_GROUP * group) {
  int ret = 0;
  BN_CTX * ctx = ((void *)0);
  BIGNUM * q = ((void *)0);
  if (BN_num_bits(group->order) <= (BN_num_bits(group->field) + 1) / 2 + 3) {
    BN_zero_ex(group->cofactor);
    return 1;
  }
  if ((ctx = BN_CTX_new_ex(group->libctx)) == ((void *)0))
    return 0;
  BN_CTX_start(ctx);
  if ((q = BN_CTX_get(ctx)) == ((void *)0))
    goto err;
  if (group->meth->field_type == 407) {
    BN_zero_ex(q);
    if (!BN_set_bit(q, BN_num_bits(group->field) - 1))
      goto err;
  } else {
    if (BN_copy(q, group->field) == ((void *)0))
      goto err;
  }
  if (!BN_rshift1(group->cofactor, group->order) || !BN_add(group->cofactor, group->cofactor, q) || !BN_add(group->cofactor, group->cofactor, BN_value_one()) || !BN_div(group->cofactor, ((void *)0), group->cofactor, group->order, ctx))
    goto err;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  return ret;
}

c_fn int EC_GROUP_set_generator(EC_GROUP * group, const EC_POINT * generator, const BIGNUM * order, const BIGNUM * cofactor) {
  if (generator == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 375, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (group->field == ((void *)0) || BN_is_zero(group->field) || BN_is_negative(group->field)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 382, __func__), ERR_set_error)((16), (103), ((void *)0));
    return 0;
  }
  if (order == ((void *)0) || BN_is_zero(order) || BN_is_negative(order) || BN_num_bits(order) > BN_num_bits(group->field) + 1) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 393, __func__), ERR_set_error)((16), (122), ((void *)0));
    return 0;
  }
  if (cofactor != ((void *)0) && BN_is_negative(cofactor)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 403, __func__), ERR_set_error)((16), (164), ((void *)0));
    return 0;
  }
  if (group->generator == ((void *)0)) {
    group->generator = EC_POINT_new(group);
    if (group->generator == ((void *)0))
      return 0;
  }
  if (!EC_POINT_copy(group->generator, generator))
    return 0;
  if (BN_copy(group->order, order) == ((void *)0))
    return 0;
  if (cofactor != ((void *)0) && !BN_is_zero(cofactor)) {
    if (BN_copy(group->cofactor, cofactor) == ((void *)0))
      return 0;
  } else
    if (!ec_guess_cofactor(group)) {
      BN_zero_ex(group->cofactor);
      return 0;
    }
  if (BN_is_odd(group->order)) {
    return ec_precompute_mont_data(group);
  }
  BN_MONT_CTX_free(group->mont_data);
  group->mont_data = ((void *)0);
  return 1;
}

c_fn const EC_POINT * EC_GROUP_get0_generator(const EC_GROUP * group) {
  return group->generator;
}

c_fn BN_MONT_CTX * EC_GROUP_get_mont_data(const EC_GROUP * group) {
  return group->mont_data;
}

c_fn int EC_GROUP_get_order(const EC_GROUP * group, BIGNUM * order, BN_CTX * ctx) {
  if (group->order == ((void *)0))
    return 0;
  if (BN_copy(order, group->order) == ((void *)0))
    return 0;
  return !BN_is_zero(order);
}

c_fn const BIGNUM * EC_GROUP_get0_order(const EC_GROUP * group) {
  return group->order;
}

c_fn int EC_GROUP_order_bits(const EC_GROUP * group) {
  return group->meth->group_order_bits(group);
}

c_fn int EC_GROUP_security_bits(const EC_GROUP * group) {
  int ecbits = group->meth->group_order_bits(group);
  if (ecbits >= 512)
    return 256;
  if (ecbits >= 384)
    return 192;
  if (ecbits >= 256)
    return 128;
  if (ecbits >= 224)
    return 112;
  if (ecbits >= 160)
    return 80;
  return ecbits / 2;
}

c_fn int EC_GROUP_get_cofactor(const EC_GROUP * group, BIGNUM * cofactor, BN_CTX * ctx) {
  if (group->cofactor == ((void *)0))
    return 0;
  if (BN_copy(cofactor, group->cofactor) == ((void *)0))
    return 0;
  return !BN_is_zero(group->cofactor);
}

c_fn const BIGNUM * EC_GROUP_get0_cofactor(const EC_GROUP * group) {
  return group->cofactor;
}

c_fn void EC_GROUP_set_curve_name(EC_GROUP * group, int nid) {
  group->curve_name = nid;
  group->asn1_flag = (nid != 0) ? 1 : 0;
}

c_fn int EC_GROUP_get_curve_name(const EC_GROUP * group) {
  return group->curve_name;
}

c_fn const BIGNUM * EC_GROUP_get0_field(const EC_GROUP * group) {
  return group->field;
}

c_fn int EC_GROUP_get_field_type(const EC_GROUP * group) {
  return group->meth->field_type;
}

c_fn void EC_GROUP_set_asn1_flag(EC_GROUP * group, int flag) {
  group->asn1_flag = flag;
}

c_fn int EC_GROUP_get_asn1_flag(const EC_GROUP * group) {
  return group->asn1_flag;
}

c_fn void EC_GROUP_set_point_conversion_form(EC_GROUP * group, point_conversion_form_t form) {
  group->asn1_form = form;
}

c_fn point_conversion_form_t EC_GROUP_get_point_conversion_form(const EC_GROUP * group) {
  return group->asn1_form;
}

c_fn size_t EC_GROUP_set_seed(EC_GROUP * group, const unsigned char * p, size_t len) {
  CRYPTO_free(group->seed, "crypto/ec/ec_lib.c", 561);
  group->seed = ((void *)0);
  group->seed_len = 0;
  if (!len || !p)
    return 1;
  if ((group->seed = CRYPTO_malloc(len, "crypto/ec/ec_lib.c", 568)) == ((void *)0))
    return 0;
  memcpy(group->seed, p, len);
  group->seed_len = len;
  return len;
}

c_fn unsigned char * EC_GROUP_get0_seed(const EC_GROUP * group) {
  return group->seed;
}

c_fn size_t EC_GROUP_get_seed_len(const EC_GROUP * group) {
  return group->seed_len;
}

c_fn int EC_GROUP_set_curve(EC_GROUP * group, const BIGNUM * p, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx) {
  if (group->meth->group_set_curve == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 590, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return group->meth->group_set_curve(group, p, a, b, ctx);
}

c_fn int EC_GROUP_get_curve(const EC_GROUP * group, BIGNUM * p, BIGNUM * a, BIGNUM * b, BN_CTX * ctx) {
  if (group->meth->group_get_curve == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 600, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return group->meth->group_get_curve(group, p, a, b, ctx);
}

c_fn int EC_GROUP_set_curve_GFp(EC_GROUP * group, const BIGNUM * p, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx) {
  return EC_GROUP_set_curve(group, p, a, b, ctx);
}

c_fn int EC_GROUP_get_curve_GFp(const EC_GROUP * group, BIGNUM * p, BIGNUM * a, BIGNUM * b, BN_CTX * ctx) {
  return EC_GROUP_get_curve(group, p, a, b, ctx);
}

c_fn int EC_GROUP_set_curve_GF2m(EC_GROUP * group, const BIGNUM * p, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx) {
  return EC_GROUP_set_curve(group, p, a, b, ctx);
}

c_fn int EC_GROUP_get_curve_GF2m(const EC_GROUP * group, BIGNUM * p, BIGNUM * a, BIGNUM * b, BN_CTX * ctx) {
  return EC_GROUP_get_curve(group, p, a, b, ctx);
}

c_fn int EC_GROUP_get_degree(const EC_GROUP * group) {
  if (group->meth->group_get_degree == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 637, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return group->meth->group_get_degree(group);
}

c_fn int EC_GROUP_check_discriminant(const EC_GROUP * group, BN_CTX * ctx) {
  if (group->meth->group_check_discriminant == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 646, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return group->meth->group_check_discriminant(group, ctx);
}

c_fn int EC_GROUP_cmp(const EC_GROUP * a, const EC_GROUP * b, BN_CTX * ctx) {
  int r = 0;
  BIGNUM * a1;
  BIGNUM * a2;
  BIGNUM * a3;
  BIGNUM * b1;
  BIGNUM * b2;
  BIGNUM * b3;
  BN_CTX * ctx_new = ((void *)0);
  if (EC_GROUP_get_field_type(a) != EC_GROUP_get_field_type(b))
    return 1;
  if (EC_GROUP_get_curve_name(a) && EC_GROUP_get_curve_name(b) && EC_GROUP_get_curve_name(a) != EC_GROUP_get_curve_name(b))
    return 1;
  if (a->meth->flags & 2)
    return 0;
  if (ctx == ((void *)0))
    ctx_new = ctx = BN_CTX_new();
  if (ctx == ((void *)0))
    return -1;
  BN_CTX_start(ctx);
  a1 = BN_CTX_get(ctx);
  a2 = BN_CTX_get(ctx);
  a3 = BN_CTX_get(ctx);
  b1 = BN_CTX_get(ctx);
  b2 = BN_CTX_get(ctx);
  b3 = BN_CTX_get(ctx);
  if (b3 == ((void *)0)) {
    BN_CTX_end(ctx);
    BN_CTX_free(ctx_new);
    return -1;
  }
  if (!a->meth->group_get_curve(a, a1, a2, a3, ctx) || !b->meth->group_get_curve(b, b1, b2, b3, ctx))
    r = 1;
  if (r || BN_cmp(a1, b1) != 0 || BN_cmp(a2, b2) != 0 || BN_cmp(a3, b3) != 0)
    r = 1;
  if (!r) {
    const EC_POINT * ag = EC_GROUP_get0_generator(a);
    const EC_POINT * bg = EC_GROUP_get0_generator(b);
    if (ag == ((void *)0) || bg == ((void *)0))
      r = -1;
    else
      if (EC_POINT_cmp(a, ag, bg, ctx) != 0)
        r = 1;
  }
  if (!r) {
    const BIGNUM * ao;
    const BIGNUM * bo;
    const BIGNUM * ac;
    const BIGNUM * bc;
    ao = EC_GROUP_get0_order(a);
    bo = EC_GROUP_get0_order(b);
    if (ao == ((void *)0) || bo == ((void *)0)) {
      r = -1;
      goto end;
    }
    if (BN_cmp(ao, bo) != 0) {
      r = 1;
      goto end;
    }
    ac = EC_GROUP_get0_cofactor(a);
    bc = EC_GROUP_get0_cofactor(b);
    if (!BN_is_zero(ac) && !BN_is_zero(bc) && BN_cmp(ac, bc) != 0)
      r = 1;
  }
  end:
  BN_CTX_end(ctx);
  BN_CTX_free(ctx_new);
  return r;
}

c_fn EC_POINT * EC_POINT_new(const EC_GROUP * group) {
  EC_POINT * ret;
  if (group == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 755, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (group->meth->point_init == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 759, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/ec/ec_lib.c", 763);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->meth = group->meth;
  ret->curve_name = group->curve_name;
  if (!ret->meth->point_init(ret)) {
    CRYPTO_free(ret, "crypto/ec/ec_lib.c", 771);
    return ((void *)0);
  }
  return ret;
}

c_fn void EC_POINT_free(EC_POINT * point) {
  if (point == ((void *)0))
    return;
  if (point->meth->point_finish != 0)
    point->meth->point_finish(point);
  CRYPTO_free(point, "crypto/ec/ec_lib.c", 788);
}

c_fn void EC_POINT_clear_free(EC_POINT * point) {
  if (point == ((void *)0))
    return;
  if (point->meth->point_clear_finish != 0)
    point->meth->point_clear_finish(point);
  else
    if (point->meth->point_finish != 0)
      point->meth->point_finish(point);
  CRYPTO_clear_free(point, (sizeof((*point))), "crypto/ec/ec_lib.c", 801);
}

c_fn int EC_POINT_copy(EC_POINT * dest, const EC_POINT * src) {
  if (dest->meth->point_copy == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 807, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (dest->meth != src->meth || (dest->curve_name != src->curve_name && dest->curve_name != 0 && src->curve_name != 0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 814, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  if (dest == src)
    return 1;
  return dest->meth->point_copy(dest, src);
}

c_fn EC_POINT * EC_POINT_dup(const EC_POINT * a, const EC_GROUP * group) {
  EC_POINT * t;
  int r;
  if (a == ((void *)0))
    return ((void *)0);
  t = EC_POINT_new(group);
  if (t == ((void *)0))
    return ((void *)0);
  r = EC_POINT_copy(t, a);
  if (!r) {
    EC_POINT_free(t);
    return ((void *)0);
  }
  return t;
}

c_fn const EC_METHOD * EC_POINT_method_of(const EC_POINT * point) {
  return point->meth;
}

c_fn int EC_POINT_set_to_infinity(const EC_GROUP * group, EC_POINT * point) {
  if (group->meth->point_set_to_infinity == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 851, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (group->meth != point->meth) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 855, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  return group->meth->point_set_to_infinity(group, point);
}

c_fn int EC_POINT_set_Jprojective_coordinates_GFp(const EC_GROUP * group, EC_POINT * point, const BIGNUM * x, const BIGNUM * y, const BIGNUM * z, BN_CTX * ctx) {
  if (group->meth->field_type != 406) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 868, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!ec_point_is_compat(point, group)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 872, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  return ossl_ec_GFp_simple_set_Jprojective_coordinates_GFp(group, point, x, y, z, ctx);
}

c_fn int EC_POINT_get_Jprojective_coordinates_GFp(const EC_GROUP * group, const EC_POINT * point, BIGNUM * x, BIGNUM * y, BIGNUM * z, BN_CTX * ctx) {
  if (group->meth->field_type != 406) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 885, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!ec_point_is_compat(point, group)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 889, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  return ossl_ec_GFp_simple_get_Jprojective_coordinates_GFp(group, point, x, y, z, ctx);
}

c_fn int EC_POINT_set_affine_coordinates(const EC_GROUP * group, EC_POINT * point, const BIGNUM * x, const BIGNUM * y, BN_CTX * ctx) {
  if (group->meth->point_set_affine_coordinates == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 902, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!ec_point_is_compat(point, group)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 906, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  if (!group->meth->point_set_affine_coordinates(group, point, x, y, ctx))
    return 0;
  if (EC_POINT_is_on_curve(group, point, ctx) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 913, __func__), ERR_set_error)((16), (107), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int EC_POINT_set_affine_coordinates_GFp(const EC_GROUP * group, EC_POINT * point, const BIGNUM * x, const BIGNUM * y, BN_CTX * ctx) {
  return EC_POINT_set_affine_coordinates(group, point, x, y, ctx);
}

c_fn int EC_POINT_set_affine_coordinates_GF2m(const EC_GROUP * group, EC_POINT * point, const BIGNUM * x, const BIGNUM * y, BN_CTX * ctx) {
  return EC_POINT_set_affine_coordinates(group, point, x, y, ctx);
}

c_fn int EC_POINT_get_affine_coordinates(const EC_GROUP * group, const EC_POINT * point, BIGNUM * x, BIGNUM * y, BN_CTX * ctx) {
  BN_CTX * new_ctx = ((void *)0);
  int ret = 0;
  if (group->meth->point_get_affine_coordinates == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 945, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!ec_point_is_compat(point, group)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 949, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  if (EC_POINT_is_at_infinity(group, point)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 953, __func__), ERR_set_error)((16), (106), ((void *)0));
    return 0;
  }
  if (point->Z_is_one) {
    if (group->meth->field_decode != ((void *)0)) {
      if (ctx == ((void *)0) && (ctx = new_ctx = BN_CTX_new_ex(group->libctx)) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 959, __func__), ERR_set_error)((16), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
      if ((x != ((void *)0) && !group->meth->field_decode(group, x, point->X, ctx)) || (y != ((void *)0) && !group->meth->field_decode(group, y, point->Y, ctx)))
        goto err;
    } else
      if ((x != ((void *)0) && BN_copy(x, point->X) == ((void *)0)) || (y != ((void *)0) && BN_copy(y, point->Y) == ((void *)0)))
        goto err;
    ret = 1;
  } else
    ret = group->meth->point_get_affine_coordinates(group, point, x, y, ctx);
  err:
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int EC_POINT_get_affine_coordinates_GFp(const EC_GROUP * group, const EC_POINT * point, BIGNUM * x, BIGNUM * y, BN_CTX * ctx) {
  return EC_POINT_get_affine_coordinates(group, point, x, y, ctx);
}

c_fn int EC_POINT_get_affine_coordinates_GF2m(const EC_GROUP * group, const EC_POINT * point, BIGNUM * x, BIGNUM * y, BN_CTX * ctx) {
  return EC_POINT_get_affine_coordinates(group, point, x, y, ctx);
}

c_fn int EC_POINT_add(const EC_GROUP * group, EC_POINT * r, const EC_POINT * a, const EC_POINT * b, BN_CTX * ctx) {
  if (group->meth->add == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 998, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!ec_point_is_compat(r, group) || !ec_point_is_compat(a, group) || !ec_point_is_compat(b, group)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1003, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  return group->meth->add(group, r, a, b, ctx);
}

c_fn int EC_POINT_dbl(const EC_GROUP * group, EC_POINT * r, const EC_POINT * a, BN_CTX * ctx) {
  if (group->meth->dbl == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1013, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!ec_point_is_compat(r, group) || !ec_point_is_compat(a, group)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1017, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  return group->meth->dbl(group, r, a, ctx);
}

c_fn int EC_POINT_invert(const EC_GROUP * group, EC_POINT * a, BN_CTX * ctx) {
  if (group->meth->invert == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1026, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!ec_point_is_compat(a, group)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1030, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  return group->meth->invert(group, a, ctx);
}

c_fn int EC_POINT_is_at_infinity(const EC_GROUP * group, const EC_POINT * point) {
  if (group->meth->is_at_infinity == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1039, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!ec_point_is_compat(point, group)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1043, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  return group->meth->is_at_infinity(group, point);
}

c_fn int EC_POINT_is_on_curve(const EC_GROUP * group, const EC_POINT * point, BN_CTX * ctx) {
  if (group->meth->is_on_curve == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1060, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!ec_point_is_compat(point, group)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1064, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  return group->meth->is_on_curve(group, point, ctx);
}

c_fn int EC_POINT_cmp(const EC_GROUP * group, const EC_POINT * a, const EC_POINT * b, BN_CTX * ctx) {
  if (group->meth->point_cmp == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1074, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (!ec_point_is_compat(a, group) || !ec_point_is_compat(b, group)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1078, __func__), ERR_set_error)((16), (101), ((void *)0));
    return -1;
  }
  return group->meth->point_cmp(group, a, b, ctx);
}

c_fn int EC_POINT_make_affine(const EC_GROUP * group, EC_POINT * point, BN_CTX * ctx) {
  if (group->meth->make_affine == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1088, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!ec_point_is_compat(point, group)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1092, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  return group->meth->make_affine(group, point, ctx);
}

c_fn int EC_POINTs_make_affine(const EC_GROUP * group, size_t num, EC_POINT * * points, BN_CTX * ctx) {
  size_t i;
  if (group->meth->points_make_affine == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1104, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  for (i = 0; i < num; i++) {
    if (!ec_point_is_compat(points[i], group)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1109, __func__), ERR_set_error)((16), (101), ((void *)0));
      return 0;
    }
  }
  return group->meth->points_make_affine(group, num, points, ctx);
}

c_fn int EC_POINTs_mul(const EC_GROUP * group, EC_POINT * r, const BIGNUM * scalar, size_t num, const EC_POINT * * points, const BIGNUM * * scalars, BN_CTX * ctx) {
  int ret = 0;
  size_t i = 0;
  BN_CTX * new_ctx = ((void *)0);
  if (!ec_point_is_compat(r, group)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1135, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  if (scalar == ((void *)0) && num == 0)
    return EC_POINT_set_to_infinity(group, r);
  for (i = 0; i < num; i++) {
    if (!ec_point_is_compat(points[i], group)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1144, __func__), ERR_set_error)((16), (101), ((void *)0));
      return 0;
    }
  }
  if (ctx == ((void *)0))
    ctx = new_ctx = BN_CTX_secure_new();
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1154, __func__), ERR_set_error)((16), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (group->meth->mul != ((void *)0))
    ret = group->meth->mul(group, r, scalar, num, points, scalars, ctx);
  else
    ret = ossl_ec_wNAF_mul(group, r, scalar, num, points, scalars, ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int EC_POINT_mul(const EC_GROUP * group, EC_POINT * r, const BIGNUM * g_scalar, const EC_POINT * point, const BIGNUM * p_scalar, BN_CTX * ctx) {
  int ret = 0;
  size_t num;
  BN_CTX * new_ctx = ((void *)0);
  if (!ec_point_is_compat(r, group) || (point != ((void *)0) && !ec_point_is_compat(point, group))) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1182, __func__), ERR_set_error)((16), (101), ((void *)0));
    return 0;
  }
  if (g_scalar == ((void *)0) && p_scalar == ((void *)0))
    return EC_POINT_set_to_infinity(group, r);
  if (ctx == ((void *)0))
    ctx = new_ctx = BN_CTX_secure_new();
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1194, __func__), ERR_set_error)((16), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  num = (point != ((void *)0) && p_scalar != ((void *)0)) ? 1 : 0;
  if (group->meth->mul != ((void *)0))
    ret = group->meth->mul(group, r, g_scalar, num, &point, &p_scalar, ctx);
  else
    ret = ossl_ec_wNAF_mul(group, r, g_scalar, num, &point, &p_scalar, ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int EC_GROUP_precompute_mult(EC_GROUP * group, BN_CTX * ctx) {
  if (group->meth->mul == 0)
    return ossl_ec_wNAF_precompute_mult(group, ctx);
  if (group->meth->precompute_mult != 0)
    return group->meth->precompute_mult(group, ctx);
  else
    return 1;
}

c_fn int EC_GROUP_have_precompute_mult(const EC_GROUP * group) {
  if (group->meth->mul == 0)
    return ossl_ec_wNAF_have_precompute_mult(group);
  if (group->meth->have_precompute_mult != 0)
    return group->meth->have_precompute_mult(group);
  else
    return 0;
}

c_fn static int ec_precompute_mont_data(EC_GROUP * group) {
  BN_CTX * ctx = BN_CTX_new_ex(group->libctx);
  int ret = 0;
  BN_MONT_CTX_free(group->mont_data);
  group->mont_data = ((void *)0);
  if (ctx == ((void *)0))
    goto err;
  group->mont_data = BN_MONT_CTX_new();
  if (group->mont_data == ((void *)0))
    goto err;
  if (!BN_MONT_CTX_set(group->mont_data, group->order, ctx)) {
    BN_MONT_CTX_free(group->mont_data);
    group->mont_data = ((void *)0);
    goto err;
  }
  ret = 1;
  err:
  BN_CTX_free(ctx);
  return ret;
}

c_fn int EC_KEY_set_ex_data(EC_KEY * key, int idx, void * arg) {
  return CRYPTO_set_ex_data(&key->ex_data, idx, arg);
}

c_fn void * EC_KEY_get_ex_data(const EC_KEY * key, int idx) {
  return CRYPTO_get_ex_data(&key->ex_data, idx);
}

c_fn int ossl_ec_group_simple_order_bits(const EC_GROUP * group) {
  if (group->order == ((void *)0))
    return 0;
  return BN_num_bits(group->order);
}

c_fn static int ec_field_inverse_mod_ord(const EC_GROUP * group, BIGNUM * r, const BIGNUM * x, BN_CTX * ctx) {
  BIGNUM * e = ((void *)0);
  int ret = 0;
  BN_CTX * new_ctx = ((void *)0);
  if (group->mont_data == ((void *)0))
    return 0;
  if (ctx == ((void *)0))
    ctx = new_ctx = BN_CTX_secure_new();
  if (ctx == ((void *)0))
    return 0;
  BN_CTX_start(ctx);
  if ((e = BN_CTX_get(ctx)) == ((void *)0))
    goto err;
  if (!BN_set_word(e, 2))
    goto err;
  if (!BN_sub(e, group->order, e))
    goto err;
  if (!bn_mod_exp_mont_fixed_top(r, x, e, group->order, ctx, group->mont_data))
    goto err;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(new_ctx);
  return ret;
}

c_fn int ossl_ec_group_do_inverse_ord(const EC_GROUP * group, BIGNUM * res, const BIGNUM * x, BN_CTX * ctx) {
  if (group->meth->field_inverse_mod_ord != ((void *)0))
    return group->meth->field_inverse_mod_ord(group, res, x, ctx);
  else
    return ec_field_inverse_mod_ord(group, res, x, ctx);
}

c_fn int ossl_ec_point_blind_coordinates(const EC_GROUP * group, EC_POINT * p, BN_CTX * ctx) {
  if (group->meth->blind_coordinates == ((void *)0))
    return 1;
  return group->meth->blind_coordinates(group, p, ctx);
}

c_fn int EC_GROUP_get_basis_type(const EC_GROUP * group) {
  int i;
  if (EC_GROUP_get_field_type(group) != 407)
    return 0;
  for (i = 0; i < (int)((sizeof((group->poly))) / (sizeof(((group->poly)[0])))) && group->poly[i] != 0; i++)
    continue;
  if (i == 4)
    return 683;
  else
    if (i == 2)
      return 682;
    else
      return 0;
}

c_fn int EC_GROUP_get_trinomial_basis(const EC_GROUP * group, unsigned int * k) {
  if (group == ((void *)0))
    return 0;
  if (EC_GROUP_get_field_type(group) != 407 || !((group->poly[0] != 0) && (group->poly[1] != 0) && (group->poly[2] == 0))) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1411, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (k)
    *k = group->poly[1];
  return 1;
}

c_fn int EC_GROUP_get_pentanomial_basis(const EC_GROUP * group, unsigned int * k1, unsigned int * k2, unsigned int * k3) {
  if (group == ((void *)0))
    return 0;
  if (EC_GROUP_get_field_type(group) != 407 || !((group->poly[0] != 0) && (group->poly[1] != 0) && (group->poly[2] != 0) && (group->poly[3] != 0) && (group->poly[4] == 0))) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1431, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (k1)
    *k1 = group->poly[3];
  if (k2)
    *k2 = group->poly[2];
  if (k3)
    *k3 = group->poly[1];
  return 1;
}

c_fn static EC_GROUP * ec_group_explicit_to_named(const EC_GROUP * group, OSSL_LIB_CTX * libctx, const char * propq, BN_CTX * ctx) {
  EC_GROUP * ret_group = ((void *)0);
  EC_GROUP * dup = ((void *)0);
  int curve_name_nid;
  const EC_POINT * point = EC_GROUP_get0_generator(group);
  const BIGNUM * order = EC_GROUP_get0_order(group);
  int no_seed = (EC_GROUP_get0_seed(group) == ((void *)0));
  if ((dup = EC_GROUP_dup(group)) == ((void *)0) || EC_GROUP_set_seed(dup, ((void *)0), 0) != 1 || !EC_GROUP_set_generator(dup, point, order, ((void *)0)))
    goto err;
  if ((curve_name_nid = ossl_ec_curve_nid_from_params(dup, ctx)) != 0) {
    ret_group = EC_GROUP_new_by_curve_name_ex(libctx, propq, curve_name_nid);
    if (ret_group == ((void *)0))
      goto err;
    EC_GROUP_set_asn1_flag(ret_group, 0);
    if (no_seed) {
      if (EC_GROUP_set_seed(ret_group, ((void *)0), 0) != 1)
        goto err;
    }
  } else {
    ret_group = (EC_GROUP *)group;
  }
  EC_GROUP_free(dup);
  return ret_group;
  err:
  EC_GROUP_free(dup);
  EC_GROUP_free(ret_group);
  return ((void *)0);
}

c_fn static EC_GROUP * group_new_from_name(const OSSL_PARAM * p, OSSL_LIB_CTX * libctx, const char * propq) {
  int ok = 0;
  int nid;
  const char * curve_name = ((void *)0);
  switch (p->data_type) {
  case 4:
    curve_name = p->data;
  ok = (curve_name != ((void *)0));
  break;
  case 6:
    ok = OSSL_PARAM_get_utf8_ptr(p, &curve_name);
  break;
  }
  if (ok) {
    nid = ossl_ec_curve_name2nid(curve_name);
    if (nid == 0) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1549, __func__), ERR_set_error)((16), (141), ((void *)0));
      return ((void *)0);
    } else {
      return EC_GROUP_new_by_curve_name_ex(libctx, propq, nid);
    }
  }
  return ((void *)0);
}

c_fn int ossl_ec_group_set_params_parsed(EC_GROUP * group, const EC_PARAMS * params) {
  int encoding_flag = -1;
  int format = -1;
  if (params == ((void *)0))
    return 0;
  if (params->pt_format != ((void *)0)) {
    if (!ossl_ec_pt_format_param2id(params->pt_format, &format)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1568, __func__), ERR_set_error)((16), (104), ((void *)0));
      return 0;
    }
    EC_GROUP_set_point_conversion_form(group, format);
  }
  if (params->encoding != ((void *)0)) {
    if (!ossl_ec_encoding_param2id(params->encoding, &encoding_flag)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1576, __func__), ERR_set_error)((16), (104), ((void *)0));
      return 0;
    }
    EC_GROUP_set_asn1_flag(group, encoding_flag);
  }
  if (params->seed != ((void *)0)) {
    if (params->seed->data_type != 5 || !EC_GROUP_set_seed(group, params->seed->data, params->seed->data_size)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1587, __func__), ERR_set_error)((16), (175), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn int ossl_ec_group_set_params(EC_GROUP * group, const OSSL_PARAM * params) {
  EC_PARAMS p;
  if (!ec_group_fromdata_decoder(params, &p))
    return 0;
  return ossl_ec_group_set_params_parsed(group, &p);
}

c_fn EC_GROUP * ossl_ec_group_new_from_params_parsed(const EC_PARAMS * params, OSSL_LIB_CTX * libctx, const char * propq) {
  const OSSL_PARAM * ptmp;
  EC_GROUP * group = ((void *)0);
  const OSSL_PARAM * pa;
  const OSSL_PARAM * pb;
  int ok = 0;
  EC_GROUP * named_group = ((void *)0);
  BIGNUM * p = ((void *)0);
  BIGNUM * a = ((void *)0);
  BIGNUM * b = ((void *)0);
  BIGNUM * order = ((void *)0);
  BIGNUM * cofactor = ((void *)0);
  EC_POINT * point = ((void *)0);
  int field_bits = 0;
  int is_prime_field = 1;
  BN_CTX * bnctx = ((void *)0);
  const unsigned char * buf = ((void *)0);
  if (params == ((void *)0))
    return ((void *)0);
  ptmp = params->group_name;
  if (ptmp != ((void *)0)) {
    int decoded = 0;
    if ((group = group_new_from_name(ptmp, libctx, propq)) == ((void *)0))
      return ((void *)0);
    if (!ossl_ec_group_set_params_parsed(group, params)) {
      EC_GROUP_free(group);
      return ((void *)0);
    }
    ptmp = params->decoded;
    if (ptmp != ((void *)0) && !OSSL_PARAM_get_int(ptmp, &decoded)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1641, __func__), ERR_set_error)((16), (145), ((void *)0));
      EC_GROUP_free(group);
      return ((void *)0);
    }
    group->decoded_from_explicit_params = decoded > 0;
    return group;
  }
  bnctx = BN_CTX_new_ex(libctx);
  if (bnctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1655, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    return 0;
  }
  BN_CTX_start(bnctx);
  p = BN_CTX_get(bnctx);
  a = BN_CTX_get(bnctx);
  b = BN_CTX_get(bnctx);
  order = BN_CTX_get(bnctx);
  if (order == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1665, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ptmp = params->field_type;
  if (ptmp == ((void *)0) || ptmp->data_type != 4) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1671, __func__), ERR_set_error)((16), (103), ((void *)0));
    goto err;
  }
  if (OPENSSL_strcasecmp(ptmp->data, "prime-field") == 0) {
    is_prime_field = 1;
  } else
    if (OPENSSL_strcasecmp(ptmp->data, "characteristic-two-field") == 0) {
      is_prime_field = 0;
    } else {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1682, __func__), ERR_set_error)((16), (131), ((void *)0));
      goto err;
    }
  pa = params->a;
  if (!OSSL_PARAM_get_BN(pa, &a)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1688, __func__), ERR_set_error)((16), (168), ((void *)0));
    goto err;
  }
  pb = params->b;
  if (!OSSL_PARAM_get_BN(pb, &b)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1693, __func__), ERR_set_error)((16), (169), ((void *)0));
    goto err;
  }
  ptmp = params->p;
  if (!OSSL_PARAM_get_BN(ptmp, &p)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1700, __func__), ERR_set_error)((16), (172), ((void *)0));
    goto err;
  }
  if (is_prime_field) {
    if (BN_is_negative(p) || BN_is_zero(p)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1706, __func__), ERR_set_error)((16), (172), ((void *)0));
      goto err;
    }
    field_bits = BN_num_bits(p);
    if (field_bits > 661) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1711, __func__), ERR_set_error)((16), (143), ((void *)0));
      goto err;
    }
    group = EC_GROUP_new_curve_GFp(p, a, b, bnctx);
  } else {
    group = EC_GROUP_new_curve_GF2m(p, a, b, ((void *)0));
    if (group != ((void *)0)) {
      field_bits = EC_GROUP_get_degree(group);
      if (field_bits > 661) {
        (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1727, __func__), ERR_set_error)((16), (143), ((void *)0));
        goto err;
      }
    }
  }
  if (group == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1735, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ptmp = params->seed;
  if (ptmp != ((void *)0)) {
    if (ptmp->data_type != 5) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1743, __func__), ERR_set_error)((16), (175), ((void *)0));
      goto err;
    }
    if (!EC_GROUP_set_seed(group, ptmp->data, ptmp->data_size))
      goto err;
  }
  ptmp = params->generator;
  if (ptmp == ((void *)0) || ptmp->data_type != 5 || ptmp->data_size == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1755, __func__), ERR_set_error)((16), (173), ((void *)0));
    goto err;
  }
  buf = (const unsigned char *)(ptmp->data);
  if ((point = EC_POINT_new(group)) == ((void *)0))
    goto err;
  EC_GROUP_set_point_conversion_form(group, (point_conversion_form_t)buf[0] & ~1);
  if (!EC_POINT_oct2point(group, point, buf, ptmp->data_size, bnctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1764, __func__), ERR_set_error)((16), (173), ((void *)0));
    goto err;
  }
  ptmp = params->order;
  if (!OSSL_PARAM_get_BN(ptmp, &order) || (BN_is_negative(order) || BN_is_zero(order)) || (BN_num_bits(order) > (int)field_bits + 1)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1773, __func__), ERR_set_error)((16), (122), ((void *)0));
    goto err;
  }
  ptmp = params->cofactor;
  if (ptmp != ((void *)0)) {
    cofactor = BN_CTX_get(bnctx);
    if (cofactor == ((void *)0) || !OSSL_PARAM_get_BN(ptmp, &cofactor)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1782, __func__), ERR_set_error)((16), (171), ((void *)0));
      goto err;
    }
  }
  if (!EC_GROUP_set_generator(group, point, order, cofactor)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1789, __func__), ERR_set_error)((16), (173), ((void *)0));
    goto err;
  }
  named_group = ec_group_explicit_to_named(group, libctx, propq, bnctx);
  if (named_group == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1795, __func__), ERR_set_error)((16), (174), ((void *)0));
    goto err;
  }
  if (named_group == group) {
    if (EC_GROUP_check_named_curve(group, 0, ((void *)0)) == 0) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_lib.c", 1801, __func__), ERR_set_error)((16), (129), ((void *)0));
      goto err;
    }
  } else {
    EC_GROUP_free(group);
    group = named_group;
  }
  if (!ossl_ec_group_set_params_parsed(group, params))
    goto err;
  group->decoded_from_explicit_params = 1;
  ok = 1;
  err:
  if (!ok) {
    EC_GROUP_free(group);
    group = ((void *)0);
  }
  EC_POINT_free(point);
  BN_CTX_end(bnctx);
  BN_CTX_free(bnctx);
  return group;
}

c_fn EC_GROUP * EC_GROUP_new_from_params(const OSSL_PARAM * params, OSSL_LIB_CTX * libctx, const char * propq) {
  EC_PARAMS p;
  if (!ec_group_fromdata_decoder(params, &p))
    return ((void *)0);
  return ossl_ec_group_new_from_params_parsed(&p, libctx, propq);
}

c_fn OSSL_PARAM * EC_GROUP_to_params(const EC_GROUP * group, OSSL_LIB_CTX * libctx, const char * propq, BN_CTX * bnctx) {
  OSSL_PARAM_BLD * tmpl = ((void *)0);
  BN_CTX * new_bnctx = ((void *)0);
  unsigned char * gen_buf = ((void *)0);
  OSSL_PARAM * params = ((void *)0);
  if (group == ((void *)0))
    goto err;
  tmpl = OSSL_PARAM_BLD_new();
  if (tmpl == ((void *)0))
    goto err;
  if (bnctx == ((void *)0))
    bnctx = new_bnctx = BN_CTX_new_ex(libctx);
  if (bnctx == ((void *)0))
    goto err;
  BN_CTX_start(bnctx);
  if (!ossl_ec_group_todata(group, tmpl, ((void *)0), libctx, propq, bnctx, &gen_buf))
    goto err;
  params = OSSL_PARAM_BLD_to_param(tmpl);
  err:
  OSSL_PARAM_BLD_free(tmpl);
  CRYPTO_free(gen_buf, "crypto/ec/ec_lib.c", 1882);
  BN_CTX_end(bnctx);
  BN_CTX_free(new_bnctx);
  return params;
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcLib
