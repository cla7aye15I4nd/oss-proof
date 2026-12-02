import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcBackend

open C99

c_tu_begin sourceTU "crypto/ec/ec_backend.c"


c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_typedef unsigned long size_t;

c_global extern const char *const OSSL_PKEY_PARAM_ec_a;

c_global extern const char *const OSSL_PKEY_PARAM_ec_b;

c_global extern const char *const OSSL_PKEY_PARAM_ec_cofactor;

c_global extern const char *const OSSL_PKEY_PARAM_ec_decoded_from_explicit_params;

c_global extern const char *const OSSL_PKEY_PARAM_ec_encoding;

c_global extern const char *const OSSL_PKEY_PARAM_ec_field_type;

c_global extern const char *const OSSL_PKEY_PARAM_ec_generator;

c_global extern const char *const OSSL_PKEY_PARAM_ec_group_check_type;

c_global extern const char *const OSSL_PKEY_PARAM_ec_include_public;

c_global extern const char *const OSSL_PKEY_PARAM_ec_order;

c_global extern const char *const OSSL_PKEY_PARAM_ec_p;

c_global extern const char *const OSSL_PKEY_PARAM_ec_point_conversion_format;

c_global extern const char *const OSSL_PKEY_PARAM_ec_seed;

c_global extern const char *const OSSL_PKEY_PARAM_group_name;

c_global extern const char *const OSSL_PKEY_PARAM_priv_key;

c_global extern const char *const OSSL_PKEY_PARAM_pub_key;

c_global extern const char *const OSSL_PKEY_PARAM_use_cofactor_ecdh;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_PRINTABLESTRING;

c_typedef struct asn1_string_st ASN1_T61STRING;

c_typedef struct asn1_string_st ASN1_IA5STRING;

c_typedef struct asn1_string_st ASN1_GENERALSTRING;

c_typedef struct asn1_string_st ASN1_UNIVERSALSTRING;

c_typedef struct asn1_string_st ASN1_BMPSTRING;

c_typedef struct asn1_string_st ASN1_UTCTIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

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

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_item_st;

c_typedef struct ossl_item_st OSSL_ITEM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_param_bld_st;

c_typedef struct ossl_param_bld_st OSSL_PARAM_BLD;

c_struct ossl_item_st {
  unsigned int id;
  void * ptr;
};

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

c_proto int CRYPTO_dup_ex_data(int class_index, CRYPTO_EX_DATA * to, const CRYPTO_EX_DATA * from);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_is_one(const BIGNUM * a);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_secure_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_struct asn1_type_st {
  int type;
  union {
    char * ptr;
    ASN1_BOOLEAN boolean;
    ASN1_STRING * asn1_string;
    ASN1_OBJECT * object;
    ASN1_INTEGER * integer;
    ASN1_ENUMERATED * enumerated;
    ASN1_BIT_STRING * bit_string;
    ASN1_OCTET_STRING * octet_string;
    ASN1_PRINTABLESTRING * printablestring;
    ASN1_T61STRING * t61string;
    ASN1_IA5STRING * ia5string;
    ASN1_GENERALSTRING * generalstring;
    ASN1_BMPSTRING * bmpstring;
    ASN1_UNIVERSALSTRING * universalstring;
    ASN1_UTCTIME * utctime;
    ASN1_GENERALIZEDTIME * generalizedtime;
    ASN1_VISIBLESTRING * visiblestring;
    ASN1_UTF8STRING * utf8string;
    ASN1_STRING * set;
    ASN1_STRING * sequence;
    ASN1_VALUE * asn1_value;
  } value;
};

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_get_BN(const OSSL_PARAM * p, BIGNUM * * val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_get_utf8_ptr(const OSSL_PARAM * p, const char * * val);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_proto const char * OSSL_EC_curve_nid2name(int nid);

c_fwd struct ec_method_st;

c_typedef struct ec_method_st EC_METHOD;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto void EC_GROUP_free(EC_GROUP * group);

c_proto int EC_GROUP_copy(EC_GROUP * dst, const EC_GROUP * src);

c_proto const EC_POINT * EC_GROUP_get0_generator(const EC_GROUP * group);

c_proto const BIGNUM * EC_GROUP_get0_order(const EC_GROUP * group);

c_proto const BIGNUM * EC_GROUP_get0_cofactor(const EC_GROUP * group);

c_proto int EC_GROUP_get_curve_name(const EC_GROUP * group);

c_proto int EC_GROUP_get_field_type(const EC_GROUP * group);

c_proto void EC_GROUP_set_asn1_flag(EC_GROUP * group, int flag);

c_proto int EC_GROUP_get_asn1_flag(const EC_GROUP * group);

c_proto point_conversion_form_t EC_GROUP_get_point_conversion_form(const EC_GROUP * arg0);

c_proto unsigned char * EC_GROUP_get0_seed(const EC_GROUP * x);

c_proto size_t EC_GROUP_get_seed_len(const EC_GROUP * arg0);

c_proto int EC_GROUP_get_curve(const EC_GROUP * group, BIGNUM * p, BIGNUM * a, BIGNUM * b, BN_CTX * ctx);

c_proto EC_GROUP * EC_GROUP_new_by_curve_name_ex(OSSL_LIB_CTX * libctx, const char * propq, int nid);

c_proto EC_POINT * EC_POINT_new(const EC_GROUP * group);

c_proto void EC_POINT_free(EC_POINT * point);

c_proto int EC_POINT_copy(EC_POINT * dst, const EC_POINT * src);

c_proto int EC_POINT_oct2point(const EC_GROUP * group, EC_POINT * p, const unsigned char * buf, size_t len, BN_CTX * ctx);

c_proto size_t EC_POINT_point2buf(const EC_GROUP * group, const EC_POINT * point, point_conversion_form_t form, unsigned char * * pbuf, BN_CTX * ctx);

c_proto EC_GROUP * d2i_ECPKParameters(EC_GROUP * * arg0, const unsigned char * * in, long len);

c_proto extern EC_KEY * EC_KEY_new_ex(OSSL_LIB_CTX * ctx, const char * propq);

c_proto extern void EC_KEY_set_flags(EC_KEY * key, int flags);

c_proto extern void EC_KEY_clear_flags(EC_KEY * key, int flags);

c_proto extern void EC_KEY_free(EC_KEY * key);

c_proto extern const EC_GROUP * EC_KEY_get0_group(const EC_KEY * key);

c_proto extern int EC_KEY_set_group(EC_KEY * key, const EC_GROUP * group);

c_proto extern int EC_KEY_set_private_key(EC_KEY * key, const BIGNUM * prv);

c_proto extern int EC_KEY_set_public_key(EC_KEY * key, const EC_POINT * pub);

c_proto extern unsigned int EC_KEY_get_enc_flags(const EC_KEY * key);

c_proto extern void EC_KEY_set_enc_flags(EC_KEY * eckey, unsigned int flags);

c_proto extern void EC_KEY_set_conv_form(EC_KEY * eckey, point_conversion_form_t cform);

c_proto extern EC_KEY * d2i_ECPrivateKey(EC_KEY * * key, const unsigned char * * in, long len);

c_proto extern EC_KEY * d2i_ECParameters(EC_KEY * * key, const unsigned char * * in, long len);

c_proto extern const EC_KEY_METHOD * EC_KEY_OpenSSL(void);

c_proto extern const EC_KEY_METHOD * EC_KEY_get_method(const EC_KEY * key);

c_fwd struct ECDSA_SIG_st;

c_typedef struct ECDSA_SIG_st ECDSA_SIG;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto int PKCS8_pkey_get0(const ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, const X509_ALGOR * * pa, const PKCS8_PRIV_KEY_INFO * p8);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto int bn_get_top(const BIGNUM * a);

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

c_proto OSSL_LIB_CTX * ossl_ec_key_get_libctx(const EC_KEY * eckey);

c_proto const char * ossl_ec_key_get0_propq(const EC_KEY * eckey);

c_proto int ossl_ec_group_todata_parsed(const EC_GROUP * group, OSSL_PARAM_BLD * tmpl, const EC_PARAMS * params, OSSL_LIB_CTX * libctx, const char * propq, BN_CTX * bnctx, unsigned char * * genbuf);

c_proto int ossl_ec_group_fromdata_parsed(EC_KEY * ec, const EC_PARAMS * params);

c_proto EC_GROUP * ossl_ec_group_new_from_params_parsed(const EC_PARAMS * params, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_ec_key_fromdata_parsed(EC_KEY * ecx, const EC_PARAMS * params, int include_private);

c_proto int ossl_ec_key_otherparams_fromdata_parsed(EC_KEY * ec, const EC_PARAMS * params);

c_proto EC_KEY * ossl_ec_key_param_from_x509_algor(const X509_ALGOR * palg, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_ec_set_ecdh_cofactor_mode(EC_KEY * ec, int mode);

c_proto int ossl_ec_encoding_name2id(const char * name);

c_proto int ossl_ec_pt_format_name2id(const char * name);

c_proto int ossl_ec_pt_format_param2id(const OSSL_PARAM * p, int * id);

c_proto char * ossl_ec_pt_format_id2name(int id);

c_proto int ossl_ec_set_check_group_type_from_name(EC_KEY * ec, const char * name);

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

c_pp "__attribute__((unused))"
c_fn static int ec_group_todata_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3391, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3406, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->b = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ofactor", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_cofactor:
          if (__builtin_expect(!!(r->cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3418, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cofactor = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("ecoded-from-explicit", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_decoded_from_explicit_params:
          if (__builtin_expect(!!(r->decoded != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3430, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->decoded = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoding", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_encoding:
          if (__builtin_expect(!!(r->encoding != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3442, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->encoding = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        if (__builtin_expect(!!(strcmp("ield-type", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_field_type:
          if (__builtin_expect(!!(r->field_type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3454, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3470, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->generator = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("oup", s + 2) == 0), 1)) {
            ossl_pkey_param_group_name:
            if (__builtin_expect(!!(r->group_name != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3482, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3495, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3520, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->p = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3532, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static int ec_key_fromdata_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : -1) {
        default:
          break;
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 4055:
          goto ossl_pkey_param_pub_key;
        }
      switch (s[0]) {
      default:
        break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'r':
          if (__builtin_expect(!!(strcmp("iv", s + 2) == 0), 1)) {
            ossl_pkey_param_priv_key:
            if (__builtin_expect(!!(r->priv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3594, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->priv = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3606, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pub = (OSSL_PARAM *)p;
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static int ec_key_otherparams_fromdata_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ec_group_check_type ? 2960 : s == OSSL_PKEY_PARAM_ec_include_public ? 2028 : s == OSSL_PKEY_PARAM_ec_point_conversion_format ? 2715 : s == OSSL_PKEY_PARAM_use_cofactor_ecdh ? 1164 : -1) {
        default:
          break;
        case 2960:
          goto ossl_pkey_param_ec_group_check_type;
        case 2028:
          goto ossl_pkey_param_ec_include_public;
        case 2715:
          goto ossl_pkey_param_ec_point_conversion_format;
        case 1164:
          goto ossl_pkey_param_use_cofactor_ecdh;
        }
      switch (s[0]) {
      default:
        break;
      case 'g':
        if (__builtin_expect(!!(strcmp("roup-check", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_group_check_type:
          if (__builtin_expect(!!(r->group_check != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3675, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->group_check = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nclude-public", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_include_public:
          if (__builtin_expect(!!(r->include_public != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3687, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->include_public = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("oint-format", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_point_conversion_format:
          if (__builtin_expect(!!(r->pt_format != ((void *)0)), 0)) {
            continue;
          }
          r->pt_format = (OSSL_PARAM *)p;
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se-cofactor-flag", s + 1) == 0), 1)) {
          ossl_pkey_param_use_cofactor_ecdh:
          if (__builtin_expect(!!(r->use_cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3709, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->use_cofactor = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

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

c_proto EC_GROUP * ossl_ec_group_new_ex(OSSL_LIB_CTX * libctx, const char * propq, const EC_METHOD * meth);

c_proto int ossl_ec_key_simple_generate_public_key(EC_KEY * eckey);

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

c_proto EC_KEY * ossl_ec_key_new_method_int(OSSL_LIB_CTX * libctx, const char * propq);

c_struct ECDSA_SIG_st {
  BIGNUM * r;
  BIGNUM * s;
};

c_proto int ossl_param_build_set_int(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, int num);

c_proto int ossl_param_build_set_utf8_string(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const char * buf);

c_proto int ossl_param_build_set_octet_string(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const unsigned char * data, size_t data_len);

c_proto int ossl_param_build_set_bn(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const BIGNUM * bn);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_global static const OSSL_ITEM encoding_nameid_map[2] = { { 0, "explicit" }, { 1, "named_curve" } };

c_global static const OSSL_ITEM check_group_type_nameid_map[3] = { { 0, "default" }, { 8192, "named" }, { 16384, "named-nist" } };

c_global static const OSSL_ITEM format_nameid_map[3] = { { (int)POINT_CONVERSION_UNCOMPRESSED, "uncompressed" }, { (int)POINT_CONVERSION_COMPRESSED, "compressed" }, { (int)POINT_CONVERSION_HYBRID, "hybrid" } };

c_fn int ossl_ec_encoding_name2id(const char * name) {
  size_t i;
  size_t sz;
  if (name == ((void *)0))
    return 1;
  for (i = 0, sz = ((sizeof((encoding_nameid_map))) / (sizeof(((encoding_nameid_map)[0])))); i < sz; i++) {
    if (OPENSSL_strcasecmp(name, encoding_nameid_map[i].ptr) == 0)
      return encoding_nameid_map[i].id;
  }
  return -1;
}

c_fn static char * ec_param_encoding_id2name(int id) {
  size_t i;
  size_t sz;
  for (i = 0, sz = ((sizeof((encoding_nameid_map))) / (sizeof(((encoding_nameid_map)[0])))); i < sz; i++) {
    if (id == (int)encoding_nameid_map[i].id)
      return encoding_nameid_map[i].ptr;
  }
  return ((void *)0);
}

c_fn char * ossl_ec_check_group_type_id2name(int id) {
  size_t i;
  size_t sz;
  for (i = 0, sz = ((sizeof((check_group_type_nameid_map))) / (sizeof(((check_group_type_nameid_map)[0])))); i < sz; i++) {
    if (id == (int)check_group_type_nameid_map[i].id)
      return check_group_type_nameid_map[i].ptr;
  }
  return ((void *)0);
}

c_fn static int ec_check_group_type_name2id(const char * name) {
  size_t i;
  size_t sz;
  if (name == ((void *)0))
    return 0;
  for (i = 0, sz = ((sizeof((check_group_type_nameid_map))) / (sizeof(((check_group_type_nameid_map)[0])))); i < sz; i++) {
    if (OPENSSL_strcasecmp(name, check_group_type_nameid_map[i].ptr) == 0)
      return check_group_type_nameid_map[i].id;
  }
  return -1;
}

c_fn int ossl_ec_set_check_group_type_from_name(EC_KEY * ec, const char * name) {
  int flags = ec_check_group_type_name2id(name);
  if (flags == -1)
    return 0;
  EC_KEY_clear_flags(ec, (8192 | 16384));
  EC_KEY_set_flags(ec, flags);
  return 1;
}

c_fn static int ec_set_check_group_type_from_param(EC_KEY * ec, const OSSL_PARAM * p) {
  const char * name = ((void *)0);
  int status = 0;
  switch (p->data_type) {
  case 4:
    name = p->data;
  status = (name != ((void *)0));
  break;
  case 6:
    status = OSSL_PARAM_get_utf8_ptr(p, &name);
  break;
  }
  if (status)
    return ossl_ec_set_check_group_type_from_name(ec, name);
  return 0;
}

c_fn int ossl_ec_pt_format_name2id(const char * name) {
  size_t i;
  size_t sz;
  if (name == ((void *)0))
    return (int)POINT_CONVERSION_UNCOMPRESSED;
  for (i = 0, sz = ((sizeof((format_nameid_map))) / (sizeof(((format_nameid_map)[0])))); i < sz; i++) {
    if (OPENSSL_strcasecmp(name, format_nameid_map[i].ptr) == 0)
      return format_nameid_map[i].id;
  }
  return -1;
}

c_fn char * ossl_ec_pt_format_id2name(int id) {
  size_t i;
  size_t sz;
  for (i = 0, sz = ((sizeof((format_nameid_map))) / (sizeof(((format_nameid_map)[0])))); i < sz; i++) {
    if (id == (int)format_nameid_map[i].id)
      return format_nameid_map[i].ptr;
  }
  return ((void *)0);
}

c_fn static int ec_group_explicit_todata(const EC_GROUP * group, OSSL_PARAM_BLD * tmpl, const EC_PARAMS * params, BN_CTX * bnctx, unsigned char * * genbuf) {
  int ret = 0;
  int fid;
  const char * field_type;
  OSSL_PARAM * param = ((void *)0);
  OSSL_PARAM * param_p = ((void *)0);
  OSSL_PARAM * param_a = ((void *)0);
  OSSL_PARAM * param_b = ((void *)0);
  fid = EC_GROUP_get_field_type(group);
  if (fid == 406) {
    field_type = "prime-field";
  } else
    if (fid == 407) {
      field_type = "characteristic-two-field";
    } else {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 182, __func__), ERR_set_error)((16), (103), ((void *)0));
      return 0;
    }
  if (params != ((void *)0)) {
    param_p = params->p;
    param_a = params->a;
    param_b = params->b;
  }
  if (tmpl != ((void *)0) || param_p != ((void *)0) || param_a != ((void *)0) || param_b != ((void *)0)) {
    BIGNUM * p = BN_CTX_get(bnctx);
    BIGNUM * a = BN_CTX_get(bnctx);
    BIGNUM * b = BN_CTX_get(bnctx);
    if (b == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 197, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!EC_GROUP_get_curve(group, p, a, b, bnctx)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 202, __func__), ERR_set_error)((16), (141), ((void *)0));
      goto err;
    }
    if (!ossl_param_build_set_bn(tmpl, param_p, OSSL_PKEY_PARAM_ec_p, p) || !ossl_param_build_set_bn(tmpl, param_a, OSSL_PKEY_PARAM_ec_a, a) || !ossl_param_build_set_bn(tmpl, param_b, OSSL_PKEY_PARAM_ec_b, b)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 210, __func__), ERR_set_error)((16), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  param = params == ((void *)0) ? ((void *)0) : params->order;
  if (tmpl != ((void *)0) || param != ((void *)0)) {
    const BIGNUM * order = EC_GROUP_get0_order(group);
    if (order == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 220, __func__), ERR_set_error)((16), (122), ((void *)0));
      goto err;
    }
    if (!ossl_param_build_set_bn(tmpl, param, OSSL_PKEY_PARAM_ec_order, order)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 225, __func__), ERR_set_error)((16), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  param = params == ((void *)0) ? ((void *)0) : params->field_type;
  if (tmpl != ((void *)0) || param != ((void *)0)) {
    if (!ossl_param_build_set_utf8_string(tmpl, param, OSSL_PKEY_PARAM_ec_field_type, field_type)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 235, __func__), ERR_set_error)((16), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  param = params == ((void *)0) ? ((void *)0) : params->generator;
  if (tmpl != ((void *)0) || param != ((void *)0)) {
    size_t genbuf_len;
    const EC_POINT * genpt = EC_GROUP_get0_generator(group);
    point_conversion_form_t genform = EC_GROUP_get_point_conversion_form(group);
    if (genpt == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 247, __func__), ERR_set_error)((16), (173), ((void *)0));
      goto err;
    }
    genbuf_len = EC_POINT_point2buf(group, genpt, genform, genbuf, bnctx);
    if (genbuf_len == 0) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 252, __func__), ERR_set_error)((16), (173), ((void *)0));
      goto err;
    }
    if (!ossl_param_build_set_octet_string(tmpl, param, OSSL_PKEY_PARAM_ec_generator, *genbuf, genbuf_len)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 258, __func__), ERR_set_error)((16), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  param = params == ((void *)0) ? ((void *)0) : params->cofactor;
  if (tmpl != ((void *)0) || param != ((void *)0)) {
    const BIGNUM * cofactor = EC_GROUP_get0_cofactor(group);
    if (cofactor != ((void *)0) && !ossl_param_build_set_bn(tmpl, param, OSSL_PKEY_PARAM_ec_cofactor, cofactor)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 270, __func__), ERR_set_error)((16), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  param = params == ((void *)0) ? ((void *)0) : params->seed;
  if (tmpl != ((void *)0) || param != ((void *)0)) {
    unsigned char * seed = EC_GROUP_get0_seed(group);
    size_t seed_len = EC_GROUP_get_seed_len(group);
    if (seed != ((void *)0) && seed_len > 0 && !ossl_param_build_set_octet_string(tmpl, param, OSSL_PKEY_PARAM_ec_seed, seed, seed_len)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 285, __func__), ERR_set_error)((16), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  ret = 1;
  err:
  return ret;
}

c_fn int ossl_ec_group_todata_parsed(const EC_GROUP * group, OSSL_PARAM_BLD * tmpl, const EC_PARAMS * params, OSSL_LIB_CTX * libctx, const char * propq, BN_CTX * bnctx, unsigned char * * genbuf) {
  int ret = 0;
  int curve_nid;
  int encoding_flag;
  const char * encoding_name;
  const char * pt_form_name;
  point_conversion_form_t genform;
  if (group == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 304, __func__), ERR_set_error)((16), (134), ((void *)0));
    return 0;
  }
  genform = EC_GROUP_get_point_conversion_form(group);
  pt_form_name = ossl_ec_pt_format_id2name(genform);
  if (pt_form_name == ((void *)0) || !ossl_param_build_set_utf8_string(tmpl, params == ((void *)0) ? ((void *)0) : params->pt_format, OSSL_PKEY_PARAM_ec_point_conversion_format, pt_form_name)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 314, __func__), ERR_set_error)((16), (104), ((void *)0));
    return 0;
  }
  encoding_flag = EC_GROUP_get_asn1_flag(group) & 1;
  encoding_name = ec_param_encoding_id2name(encoding_flag);
  if (encoding_name == ((void *)0) || !ossl_param_build_set_utf8_string(tmpl, params == ((void *)0) ? ((void *)0) : params->encoding, OSSL_PKEY_PARAM_ec_encoding, encoding_name)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 324, __func__), ERR_set_error)((16), (102), ((void *)0));
    return 0;
  }
  if (!ossl_param_build_set_int(tmpl, params == ((void *)0) ? ((void *)0) : params->decoded, OSSL_PKEY_PARAM_ec_decoded_from_explicit_params, group->decoded_from_explicit_params))
    return 0;
  curve_nid = EC_GROUP_get_curve_name(group);
  if (tmpl == ((void *)0) || curve_nid == 0)
    if (!ec_group_explicit_todata(group, tmpl, params, bnctx, genbuf))
      goto err;
  if (curve_nid != 0) {
    const char * curve_name = OSSL_EC_curve_nid2name(curve_nid);
    if (curve_name == ((void *)0) || !ossl_param_build_set_utf8_string(tmpl, params == ((void *)0) ? ((void *)0) : params->group_name, OSSL_PKEY_PARAM_group_name, curve_name)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 354, __func__), ERR_set_error)((16), (141), ((void *)0));
      goto err;
    }
  }
  ret = 1;
  err:
  return ret;
}

c_fn int ossl_ec_group_todata(const EC_GROUP * group, OSSL_PARAM_BLD * tmpl, OSSL_PARAM * params, OSSL_LIB_CTX * libctx, const char * propq, BN_CTX * bnctx, unsigned char * * genbuf) {
  EC_PARAMS p;
  if (params != ((void *)0)) {
    if (!ec_group_todata_decoder(params, &p))
      return 0;
    return ossl_ec_group_todata_parsed(group, tmpl, &p, libctx, propq, bnctx, genbuf);
  }
  return ossl_ec_group_todata_parsed(group, tmpl, ((void *)0), libctx, propq, bnctx, genbuf);
}

c_fn int ossl_ec_set_ecdh_cofactor_mode(EC_KEY * ec, int mode) {
  const EC_GROUP * ecg = EC_KEY_get0_group(ec);
  const BIGNUM * cofactor;
  if (mode < 0 || mode > 1)
    return 0;
  if ((cofactor = EC_GROUP_get0_cofactor(ecg)) == ((void *)0))
    return 0;
  if (BN_is_one(cofactor))
    return 1;
  if (mode == 1)
    EC_KEY_set_flags(ec, 4096);
  else
    if (mode == 0)
      EC_KEY_clear_flags(ec, 4096);
  return 1;
}

c_fn int ossl_ec_key_fromdata_parsed(EC_KEY * ec, const EC_PARAMS * params, int include_private) {
  const OSSL_PARAM * param_priv_key = ((void *)0);
  const OSSL_PARAM * param_pub_key = ((void *)0);
  BN_CTX * ctx = ((void *)0);
  BIGNUM * priv_key = ((void *)0);
  unsigned char * pub_key = ((void *)0);
  size_t pub_key_len;
  const EC_GROUP * ecg = ((void *)0);
  EC_POINT * pub_point = ((void *)0);
  int ok = 0;
  ecg = EC_KEY_get0_group(ec);
  if (ecg == ((void *)0))
    return 0;
  if (params == ((void *)0))
    return 0;
  param_pub_key = params->pub;
  if (include_private)
    param_priv_key = params->priv;
  ctx = BN_CTX_new_ex(ossl_ec_key_get_libctx(ec));
  if (ctx == ((void *)0))
    goto err;
  if (param_pub_key != ((void *)0))
    if (!OSSL_PARAM_get_octet_string(param_pub_key, (void * *)&pub_key, 0, &pub_key_len) || (pub_point = EC_POINT_new(ecg)) == ((void *)0) || !EC_POINT_oct2point(ecg, pub_point, pub_key, pub_key_len, ctx))
      goto err;
  if (param_priv_key != ((void *)0) && include_private) {
    int fixed_words;
    const BIGNUM * order;
    order = EC_GROUP_get0_order(ecg);
    if (order == ((void *)0) || BN_is_zero(order))
      goto err;
    fixed_words = bn_get_top(order) + 2;
    if ((priv_key = BN_secure_new()) == ((void *)0))
      goto err;
    if (bn_wexpand(priv_key, fixed_words) == ((void *)0))
      goto err;
    BN_set_flags(priv_key, 4);
    if (!OSSL_PARAM_get_BN(param_priv_key, &priv_key))
      goto err;
  }
  if (priv_key != ((void *)0) && !EC_KEY_set_private_key(ec, priv_key))
    goto err;
  if (pub_point != ((void *)0) && !EC_KEY_set_public_key(ec, pub_point))
    goto err;
  if (priv_key != ((void *)0) && pub_point == ((void *)0)) {
    if ((pub_point = EC_POINT_new(ecg)) == ((void *)0) || !EC_KEY_set_public_key(ec, pub_point))
      goto err;
    if (!ossl_ec_key_simple_generate_public_key(ec))
      goto err;
  }
  ok = 1;
  err:
  BN_CTX_free(ctx);
  BN_clear_free(priv_key);
  CRYPTO_free(pub_key, "crypto/ec/ec_backend.c", 531);
  EC_POINT_free(pub_point);
  return ok;
}

c_fn int ossl_ec_key_fromdata(EC_KEY * ec, const OSSL_PARAM * params, int include_private) {
  EC_PARAMS p;
  if (!ec_key_fromdata_decoder(params, &p))
    return 0;
  return ossl_ec_key_fromdata_parsed(ec, &p, include_private);
}

c_fn int ossl_ec_group_fromdata_parsed(EC_KEY * ec, const EC_PARAMS * params) {
  int ok = 0;
  EC_GROUP * group = ((void *)0);
  if (ec == ((void *)0))
    return 0;
  group = ossl_ec_group_new_from_params_parsed(params, ossl_ec_key_get_libctx(ec), ossl_ec_key_get0_propq(ec));
  if (!EC_KEY_set_group(ec, group))
    goto err;
  ok = 1;
  err:
  EC_GROUP_free(group);
  return ok;
}

c_fn int ossl_ec_group_fromdata(EC_KEY * ec, const OSSL_PARAM * params) {
  EC_PARAMS p;
  if (!ec_group_fromdata_decoder(params, &p))
    return 0;
  return ossl_ec_group_fromdata_parsed(ec, &p);
}

c_fn static int ec_key_point_format_fromdata(EC_KEY * ec, const EC_PARAMS * params) {
  int format = -1;
  if (params->pt_format != ((void *)0)) {
    if (!ossl_ec_pt_format_param2id(params->pt_format, &format)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 581, __func__), ERR_set_error)((16), (104), ((void *)0));
      return 0;
    }
    EC_KEY_set_conv_form(ec, format);
  }
  return 1;
}

c_fn static int ec_key_group_check_fromdata(EC_KEY * ec, const EC_PARAMS * params) {
  if (params->group_check != ((void *)0))
    return ec_set_check_group_type_from_param(ec, params->group_check);
  return 1;
}

c_fn static int ec_set_include_public(EC_KEY * ec, int include) {
  int flags = EC_KEY_get_enc_flags(ec);
  if (!include)
    flags |= 2;
  else
    flags &= ~2;
  EC_KEY_set_enc_flags(ec, flags);
  return 1;
}

c_fn int ossl_ec_key_otherparams_fromdata_parsed(EC_KEY * ec, const EC_PARAMS * params) {
  if (ec == ((void *)0) || params == ((void *)0))
    return 0;
  if (params->use_cofactor != ((void *)0)) {
    int mode;
    if (!OSSL_PARAM_get_int(params->use_cofactor, &mode) || !ossl_ec_set_ecdh_cofactor_mode(ec, mode))
      return 0;
  }
  if (params->include_public != ((void *)0)) {
    int include = 1;
    if (!OSSL_PARAM_get_int(params->include_public, &include) || !ec_set_include_public(ec, include))
      return 0;
  }
  if (!ec_key_point_format_fromdata(ec, params))
    return 0;
  if (!ec_key_group_check_fromdata(ec, params))
    return 0;
  return 1;
}

c_fn int ossl_ec_key_otherparams_fromdata(EC_KEY * ec, const OSSL_PARAM * params) {
  EC_PARAMS p;
  if (!ec_key_otherparams_fromdata_decoder(params, &p))
    return 0;
  return ossl_ec_key_otherparams_fromdata_parsed(ec, &p);
}

c_fn int ossl_ec_key_is_foreign(const EC_KEY * ec) {
  if (EC_KEY_get_method(ec) != EC_KEY_OpenSSL())
    return 1;
  return 0;
}

c_fn EC_KEY * ossl_ec_key_dup(const EC_KEY * src, int selection) {
  EC_KEY * ret;
  if (src == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 659, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if ((ret = ossl_ec_key_new_method_int(src->libctx, src->propq)) == ((void *)0))
    return ((void *)0);
  if (src->group != ((void *)0) && (selection & 4) != 0) {
    ret->group = ossl_ec_group_new_ex(src->libctx, src->propq, src->group->meth);
    if (ret->group == ((void *)0) || !EC_GROUP_copy(ret->group, src->group))
      goto err;
    if (src->meth != ((void *)0))
      ret->meth = src->meth;
  }
  if (src->pub_key != ((void *)0) && (selection & 2) != 0) {
    if (ret->group == ((void *)0))
      goto err;
    ret->pub_key = EC_POINT_new(ret->group);
    if (ret->pub_key == ((void *)0) || !EC_POINT_copy(ret->pub_key, src->pub_key))
      goto err;
  }
  if (src->priv_key != ((void *)0) && (selection & 1) != 0) {
    if (ret->group == ((void *)0))
      goto err;
    ret->priv_key = BN_new();
    if (ret->priv_key == ((void *)0) || BN_copy(ret->priv_key, src->priv_key) == ((void *)0))
      goto err;
    if (ret->group->meth->keycopy && ret->group->meth->keycopy(ret, src) == 0)
      goto err;
  }
  if ((selection & 128) != 0) {
    ret->enc_flag = src->enc_flag;
  }
  ret->version = src->version;
  ret->flags = src->flags;
  if (!CRYPTO_dup_ex_data(8, &ret->ex_data, &src->ex_data))
    goto err;
  if (ret->meth != ((void *)0) && ret->meth->copy != ((void *)0)) {
    if ((selection & (1 | 2)) != (1 | 2))
      goto err;
    if (ret->meth->copy(ret, src) == 0)
      goto err;
  }
  return ret;
  err:
  EC_KEY_free(ret);
  return ((void *)0);
}

c_fn int ossl_ec_encoding_param2id(const OSSL_PARAM * p, int * id) {
  const char * name = ((void *)0);
  int status = 0;
  switch (p->data_type) {
  case 4:
    name = p->data;
  status = (name != ((void *)0));
  break;
  case 6:
    status = OSSL_PARAM_get_utf8_ptr(p, &name);
  break;
  }
  if (status) {
    int i = ossl_ec_encoding_name2id(name);
    if (i >= 0) {
      *id = i;
      return 1;
    }
  }
  return 0;
}

c_fn int ossl_ec_pt_format_param2id(const OSSL_PARAM * p, int * id) {
  const char * name = ((void *)0);
  int status = 0;
  switch (p->data_type) {
  case 4:
    name = p->data;
  status = (name != ((void *)0));
  break;
  case 6:
    status = OSSL_PARAM_get_utf8_ptr(p, &name);
  break;
  }
  if (status) {
    int i = ossl_ec_pt_format_name2id(name);
    if (i >= 0) {
      *id = i;
      return 1;
    }
  }
  return 0;
}

c_fn int ossl_x509_algor_is_sm2(const X509_ALGOR * palg) {
  int ptype = 0;
  const void * pval = ((void *)0);
  X509_ALGOR_get0(((void *)0), &ptype, &pval, palg);
  if (ptype == 6)
    return OBJ_obj2nid((ASN1_OBJECT *)pval) == 1172;
  if (ptype == 16) {
    const ASN1_STRING * str = pval;
    const unsigned char * der = str->data;
    int derlen = str->length;
    EC_GROUP * group;
    int ret;
    if ((group = d2i_ECPKParameters(((void *)0), &der, derlen)) == ((void *)0))
      ret = 0;
    else
      ret = (EC_GROUP_get_curve_name(group) == 1172);
    EC_GROUP_free(group);
    return ret;
  }
  return 0;
}

c_fn EC_KEY * ossl_ec_key_param_from_x509_algor(const X509_ALGOR * palg, OSSL_LIB_CTX * libctx, const char * propq) {
  int ptype = 0;
  const void * pval = ((void *)0);
  EC_KEY * eckey = ((void *)0);
  EC_GROUP * group = ((void *)0);
  X509_ALGOR_get0(((void *)0), &ptype, &pval, palg);
  if ((eckey = EC_KEY_new_ex(libctx, propq)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 826, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto ecerr;
  }
  if (ptype == 16) {
    const ASN1_STRING * pstr = pval;
    const unsigned char * pm = pstr->data;
    int pmlen = pstr->length;
    if (d2i_ECParameters(&eckey, &pm, pmlen) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 836, __func__), ERR_set_error)((16), (142), ((void *)0));
      goto ecerr;
    }
  } else
    if (ptype == 6) {
      const ASN1_OBJECT * poid = pval;
      group = EC_GROUP_new_by_curve_name_ex(libctx, propq, OBJ_obj2nid(poid));
      if (group == ((void *)0))
        goto ecerr;
      EC_GROUP_set_asn1_flag(group, 1);
      if (EC_KEY_set_group(eckey, group) == 0)
        goto ecerr;
      EC_GROUP_free(group);
    } else {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 854, __func__), ERR_set_error)((16), (142), ((void *)0));
      goto ecerr;
    }
  return eckey;
  ecerr:
  EC_KEY_free(eckey);
  EC_GROUP_free(group);
  return ((void *)0);
}

c_fn EC_KEY * ossl_ec_key_from_pkcs8(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq) {
  const unsigned char * p = ((void *)0);
  int pklen;
  EC_KEY * eckey = ((void *)0);
  const X509_ALGOR * palg;
  if (!PKCS8_pkey_get0(((void *)0), &p, &pklen, &palg, p8inf))
    return 0;
  eckey = ossl_ec_key_param_from_x509_algor(palg, libctx, propq);
  if (eckey == ((void *)0))
    goto err;
  if (!d2i_ECPrivateKey(&eckey, &p, pklen)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_backend.c", 882, __func__), ERR_set_error)((16), (142), ((void *)0));
    goto err;
  }
  return eckey;
  err:
  EC_KEY_free(eckey);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcBackend
