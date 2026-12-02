import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKeymgmt.EcKmgmt

open C99

c_tu_begin sourceTU "providers/implementations/keymgmt/ec_kmgmt.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_param_bld_st;

c_typedef struct ossl_param_bld_st OSSL_PARAM_BLD;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto BIGNUM * BN_new(void);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_get_BN(const OSSL_PARAM * p, BIGNUM * * val);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_proto int OSSL_PARAM_get_octet_ptr(const OSSL_PARAM * p, const void * * val, size_t * used_len);

c_proto void OSSL_PARAM_free(OSSL_PARAM * p);

c_proto void OSSL_PARAM_clear_free(OSSL_PARAM * p);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_ex_fn(void *, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_init_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_template_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_settable_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_get_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_gettable_params_fn(void *, void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_fn(void *, OSSL_CALLBACK *, void *);

c_typedef_fn void OSSL_FUNC_keymgmt_gen_cleanup_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_load_fn(const void *, size_t);

c_typedef_fn void OSSL_FUNC_keymgmt_free_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_get_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gettable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_settable_params_fn(void *);

c_typedef_fn const char * OSSL_FUNC_keymgmt_query_operation_name_fn(int);

c_typedef_fn int OSSL_FUNC_keymgmt_has_fn(const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_validate_fn(const void *, int, int);

c_typedef_fn int OSSL_FUNC_keymgmt_match_fn(const void *, const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_import_types_fn(int);

c_typedef_fn int OSSL_FUNC_keymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_export_types_fn(int);

c_typedef_fn void * OSSL_FUNC_keymgmt_dup_fn(const void *, int);

c_global extern const char *const OSSL_PKEY_PARAM_bits;

c_global extern const char *const OSSL_PKEY_PARAM_default_digest;

c_global extern const char *const OSSL_PKEY_PARAM_dhkem_ikm;

c_global extern const char *const OSSL_PKEY_PARAM_ec_a;

c_global extern const char *const OSSL_PKEY_PARAM_ec_b;

c_global extern const char *const OSSL_PKEY_PARAM_ec_char2_m;

c_global extern const char *const OSSL_PKEY_PARAM_ec_char2_pp_k1;

c_global extern const char *const OSSL_PKEY_PARAM_ec_char2_pp_k2;

c_global extern const char *const OSSL_PKEY_PARAM_ec_char2_pp_k3;

c_global extern const char *const OSSL_PKEY_PARAM_ec_char2_tp_basis;

c_global extern const char *const OSSL_PKEY_PARAM_ec_char2_type;

c_global extern const char *const OSSL_PKEY_PARAM_ec_cofactor;

c_global extern const char *const OSSL_PKEY_PARAM_ec_decoded_from_explicit_params;

c_global extern const char *const OSSL_PKEY_PARAM_ec_encoding;

c_global extern const char *const OSSL_PKEY_PARAM_ec_field_degree;

c_global extern const char *const OSSL_PKEY_PARAM_ec_field_type;

c_global extern const char *const OSSL_PKEY_PARAM_ec_generator;

c_global extern const char *const OSSL_PKEY_PARAM_ec_group_check_type;

c_global extern const char *const OSSL_PKEY_PARAM_ec_include_public;

c_global extern const char *const OSSL_PKEY_PARAM_ec_order;

c_global extern const char *const OSSL_PKEY_PARAM_ec_p;

c_global extern const char *const OSSL_PKEY_PARAM_ec_point_conversion_format;

c_global extern const char *const OSSL_PKEY_PARAM_ec_pub_x;

c_global extern const char *const OSSL_PKEY_PARAM_ec_pub_y;

c_global extern const char *const OSSL_PKEY_PARAM_ec_seed;

c_global extern const char *const OSSL_PKEY_PARAM_encoded_public_key;

c_global extern const char *const OSSL_PKEY_PARAM_group_name;

c_global extern const char *const OSSL_PKEY_PARAM_max_size;

c_global extern const char *const OSSL_PKEY_PARAM_priv_key;

c_global extern const char *const OSSL_PKEY_PARAM_pub_key;

c_global extern const char *const OSSL_PKEY_PARAM_security_bits;

c_global extern const char *const OSSL_PKEY_PARAM_security_category;

c_global extern const char *const OSSL_PKEY_PARAM_use_cofactor_ecdh;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto void EC_GROUP_free(EC_GROUP * group);

c_proto EC_GROUP * EC_GROUP_dup(const EC_GROUP * src);

c_proto int EC_GROUP_order_bits(const EC_GROUP * group);

c_proto int EC_GROUP_security_bits(const EC_GROUP * group);

c_proto int EC_GROUP_get_curve_name(const EC_GROUP * group);

c_proto int EC_GROUP_get_field_type(const EC_GROUP * group);

c_proto void EC_GROUP_set_asn1_flag(EC_GROUP * group, int flag);

c_proto void EC_GROUP_set_point_conversion_form(EC_GROUP * group, point_conversion_form_t form);

c_proto int EC_GROUP_get_degree(const EC_GROUP * group);

c_proto int EC_GROUP_check(const EC_GROUP * group, BN_CTX * ctx);

c_proto int EC_GROUP_cmp(const EC_GROUP * a, const EC_GROUP * b, BN_CTX * ctx);

c_proto EC_GROUP * EC_GROUP_new_from_params(const OSSL_PARAM * params, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int EC_GROUP_check_named_curve(const EC_GROUP * group, int nist_only, BN_CTX * ctx);

c_proto int EC_POINT_get_affine_coordinates(const EC_GROUP * group, const EC_POINT * p, BIGNUM * x, BIGNUM * y, BN_CTX * ctx);

c_proto size_t EC_POINT_point2oct(const EC_GROUP * group, const EC_POINT * p, point_conversion_form_t form, unsigned char * buf, size_t len, BN_CTX * ctx);

c_proto size_t EC_POINT_point2buf(const EC_GROUP * group, const EC_POINT * point, point_conversion_form_t form, unsigned char * * pbuf, BN_CTX * ctx);

c_proto int EC_POINT_cmp(const EC_GROUP * group, const EC_POINT * a, const EC_POINT * b, BN_CTX * ctx);

c_proto int EC_GROUP_get_basis_type(const EC_GROUP * arg0);

c_proto int EC_GROUP_get_trinomial_basis(const EC_GROUP * arg0, unsigned int * k);

c_proto int EC_GROUP_get_pentanomial_basis(const EC_GROUP * arg0, unsigned int * k1, unsigned int * k2, unsigned int * k3);

c_proto extern EC_KEY * EC_KEY_new_ex(OSSL_LIB_CTX * ctx, const char * propq);

c_proto extern int EC_KEY_get_flags(const EC_KEY * key);

c_proto extern int EC_KEY_decoded_from_explicit_params(const EC_KEY * key);

c_proto extern EC_KEY * EC_KEY_new_by_curve_name_ex(OSSL_LIB_CTX * ctx, const char * propq, int nid);

c_proto extern void EC_KEY_free(EC_KEY * key);

c_proto extern int EC_KEY_up_ref(EC_KEY * key);

c_proto extern const EC_GROUP * EC_KEY_get0_group(const EC_KEY * key);

c_proto extern int EC_KEY_set_group(EC_KEY * key, const EC_GROUP * group);

c_proto extern const BIGNUM * EC_KEY_get0_private_key(const EC_KEY * key);

c_proto extern const EC_POINT * EC_KEY_get0_public_key(const EC_KEY * key);

c_proto extern unsigned int EC_KEY_get_enc_flags(const EC_KEY * key);

c_proto extern point_conversion_form_t EC_KEY_get_conv_form(const EC_KEY * key);

c_proto extern void EC_KEY_set_conv_form(EC_KEY * eckey, point_conversion_form_t cform);

c_proto extern int EC_KEY_generate_key(EC_KEY * key);

c_proto extern int EC_KEY_oct2key(EC_KEY * key, const unsigned char * buf, size_t len, BN_CTX * ctx);

c_proto extern int ECDSA_size(const EC_KEY * eckey);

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

c_proto int ossl_ec_key_public_check(const EC_KEY * eckey, BN_CTX * ctx);

c_proto int ossl_ec_key_public_check_quick(const EC_KEY * eckey, BN_CTX * ctx);

c_proto int ossl_ec_key_private_check(const EC_KEY * eckey);

c_proto int ossl_ec_key_pairwise_check(const EC_KEY * eckey, BN_CTX * ctx);

c_proto OSSL_LIB_CTX * ossl_ec_key_get_libctx(const EC_KEY * eckey);

c_proto const char * ossl_ec_key_get0_propq(const EC_KEY * eckey);

c_proto int ossl_ec_group_todata(const EC_GROUP * group, OSSL_PARAM_BLD * tmpl, OSSL_PARAM * params, OSSL_LIB_CTX * libctx, const char * propq, BN_CTX * bnctx, unsigned char * * genbuf);

c_proto int ossl_ec_group_todata_parsed(const EC_GROUP * group, OSSL_PARAM_BLD * tmpl, const EC_PARAMS * params, OSSL_LIB_CTX * libctx, const char * propq, BN_CTX * bnctx, unsigned char * * genbuf);

c_proto int ossl_ec_group_fromdata_parsed(EC_KEY * ec, const EC_PARAMS * params);

c_proto int ossl_ec_group_set_params_parsed(EC_GROUP * group, const EC_PARAMS * params);

c_proto int ossl_ec_key_fromdata_parsed(EC_KEY * ecx, const EC_PARAMS * params, int include_private);

c_proto int ossl_ec_key_otherparams_fromdata_parsed(EC_KEY * ec, const EC_PARAMS * params);

c_proto EC_KEY * ossl_ec_key_dup(const EC_KEY * key, int selection);

c_proto int ossl_ec_set_ecdh_cofactor_mode(EC_KEY * ec, int mode);

c_proto int ossl_ec_encoding_name2id(const char * name);

c_proto int ossl_ec_pt_format_name2id(const char * name);

c_proto char * ossl_ec_check_group_type_id2name(int flags);

c_proto int ossl_ec_set_check_group_type_from_name(EC_KEY * ec, const char * name);

c_proto int ossl_ec_generate_key_dhkem(EC_KEY * eckey, const unsigned char * ikm, size_t ikmlen);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_imexport_types_1_list[2] = { { (("priv")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int ec_imexport_types_1_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_priv_key ? 4042 : -1) {
        default:
          break;
        case 4042:
          goto ossl_pkey_param_priv_key;
        }
      if (__builtin_expect(!!(strcmp("priv", s + 0) == 0), 1)) {
        ossl_pkey_param_priv_key:
        if (__builtin_expect(!!(r->priv != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 69, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->priv = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_imexport_types_2_list[2] = { { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int ec_imexport_types_2_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_pub_key ? 4055 : -1) {
        default:
          break;
        case 4055:
          goto ossl_pkey_param_pub_key;
        }
      if (__builtin_expect(!!(strcmp("pub", s + 0) == 0), 1)) {
        ossl_pkey_param_pub_key:
        if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 116, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->pub = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_imexport_types_3_list[3] = { { (("priv")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int ec_imexport_types_3_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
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
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 176, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->priv = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 188, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
c_global static const OSSL_PARAM ec_imexport_types_4_list[13] = {
  { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("encoding")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("point-format")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("field-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("a")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("b")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("generator")), (5), ((((void *)0))), (0), ((size_t)-1) },
  { (("order")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("cofactor")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("decoded-from-explicit")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int ec_imexport_types_4_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 299, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 314, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->b = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ofactor", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_cofactor:
          if (__builtin_expect(!!(r->cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 326, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cofactor = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("ecoded-from-explicit", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_decoded_from_explicit_params:
          if (__builtin_expect(!!(r->decoded != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 338, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->decoded = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoding", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_encoding:
          if (__builtin_expect(!!(r->encoding != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 350, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->encoding = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        if (__builtin_expect(!!(strcmp("ield-type", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_field_type:
          if (__builtin_expect(!!(r->field_type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 362, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 378, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->generator = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("oup", s + 2) == 0), 1)) {
            ossl_pkey_param_group_name:
            if (__builtin_expect(!!(r->group_name != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 390, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 403, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 428, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->p = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 440, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_imexport_types_5_list[14] = {
  { (("priv")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("encoding")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("point-format")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("field-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("a")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("b")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("generator")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("order")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("cofactor")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("decoded-from-explicit")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int ec_imexport_types_5_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ec_a ? 1981 : s == OSSL_PKEY_PARAM_ec_b ? 3999 : s == OSSL_PKEY_PARAM_ec_cofactor ? 3627 : s == OSSL_PKEY_PARAM_ec_decoded_from_explicit_params ? 283 : s == OSSL_PKEY_PARAM_ec_encoding ? 1568 : s == OSSL_PKEY_PARAM_ec_field_type ? 3270 : s == OSSL_PKEY_PARAM_ec_generator ? 736 : s == OSSL_PKEY_PARAM_ec_order ? 3965 : s == OSSL_PKEY_PARAM_ec_p ? 3987 : s == OSSL_PKEY_PARAM_ec_point_conversion_format ? 2715 : s == OSSL_PKEY_PARAM_ec_seed ? 953 : s == OSSL_PKEY_PARAM_group_name ? 3983 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : -1) {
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
        case 4042:
          goto ossl_pkey_param_priv_key;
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 555, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 570, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->b = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ofactor", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_cofactor:
          if (__builtin_expect(!!(r->cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 582, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cofactor = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("ecoded-from-explicit", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_decoded_from_explicit_params:
          if (__builtin_expect(!!(r->decoded != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 594, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->decoded = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoding", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_encoding:
          if (__builtin_expect(!!(r->encoding != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 606, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->encoding = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        if (__builtin_expect(!!(strcmp("ield-type", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_field_type:
          if (__builtin_expect(!!(r->field_type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 618, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 634, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->generator = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("oup", s + 2) == 0), 1)) {
            ossl_pkey_param_group_name:
            if (__builtin_expect(!!(r->group_name != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 646, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 659, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
        case 'r':
          if (__builtin_expect(!!(strcmp("iv", s + 2) == 0), 1)) {
            ossl_pkey_param_priv_key:
            if (__builtin_expect(!!(r->priv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 685, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->priv = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_ec_p:
          if (__builtin_expect(!!(r->p != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 696, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->p = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 708, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_imexport_types_6_list[14] = {
  { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("encoding")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("point-format")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("field-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("a")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("b")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("generator")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("order")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("cofactor")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("decoded-from-explicit")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int ec_imexport_types_6_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ec_a ? 1981 : s == OSSL_PKEY_PARAM_ec_b ? 3999 : s == OSSL_PKEY_PARAM_ec_cofactor ? 3627 : s == OSSL_PKEY_PARAM_ec_decoded_from_explicit_params ? 283 : s == OSSL_PKEY_PARAM_ec_encoding ? 1568 : s == OSSL_PKEY_PARAM_ec_field_type ? 3270 : s == OSSL_PKEY_PARAM_ec_generator ? 736 : s == OSSL_PKEY_PARAM_ec_order ? 3965 : s == OSSL_PKEY_PARAM_ec_p ? 3987 : s == OSSL_PKEY_PARAM_ec_point_conversion_format ? 2715 : s == OSSL_PKEY_PARAM_ec_seed ? 953 : s == OSSL_PKEY_PARAM_group_name ? 3983 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : -1) {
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
        case 4055:
          goto ossl_pkey_param_pub_key;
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 823, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 838, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->b = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ofactor", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_cofactor:
          if (__builtin_expect(!!(r->cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 850, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cofactor = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("ecoded-from-explicit", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_decoded_from_explicit_params:
          if (__builtin_expect(!!(r->decoded != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 862, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->decoded = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoding", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_encoding:
          if (__builtin_expect(!!(r->encoding != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 874, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->encoding = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        if (__builtin_expect(!!(strcmp("ield-type", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_field_type:
          if (__builtin_expect(!!(r->field_type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 886, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 902, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->generator = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("oup", s + 2) == 0), 1)) {
            ossl_pkey_param_group_name:
            if (__builtin_expect(!!(r->group_name != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 914, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 927, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 953, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pub = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_ec_p:
          if (__builtin_expect(!!(r->p != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 964, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->p = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 976, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_imexport_types_7_list[15] = {
  { (("priv")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("encoding")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("point-format")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("field-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("a")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("b")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("generator")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("order")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("cofactor")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("decoded-from-explicit")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int ec_imexport_types_7_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ec_a ? 1981 : s == OSSL_PKEY_PARAM_ec_b ? 3999 : s == OSSL_PKEY_PARAM_ec_cofactor ? 3627 : s == OSSL_PKEY_PARAM_ec_decoded_from_explicit_params ? 283 : s == OSSL_PKEY_PARAM_ec_encoding ? 1568 : s == OSSL_PKEY_PARAM_ec_field_type ? 3270 : s == OSSL_PKEY_PARAM_ec_generator ? 736 : s == OSSL_PKEY_PARAM_ec_order ? 3965 : s == OSSL_PKEY_PARAM_ec_p ? 3987 : s == OSSL_PKEY_PARAM_ec_point_conversion_format ? 2715 : s == OSSL_PKEY_PARAM_ec_seed ? 953 : s == OSSL_PKEY_PARAM_group_name ? 3983 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : -1) {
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
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 4055:
          goto ossl_pkey_param_pub_key;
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1096, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1111, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->b = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ofactor", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_cofactor:
          if (__builtin_expect(!!(r->cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1123, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cofactor = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("ecoded-from-explicit", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_decoded_from_explicit_params:
          if (__builtin_expect(!!(r->decoded != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1135, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->decoded = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoding", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_encoding:
          if (__builtin_expect(!!(r->encoding != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1147, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->encoding = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        if (__builtin_expect(!!(strcmp("ield-type", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_field_type:
          if (__builtin_expect(!!(r->field_type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1159, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1175, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->generator = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("oup", s + 2) == 0), 1)) {
            ossl_pkey_param_group_name:
            if (__builtin_expect(!!(r->group_name != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1187, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1200, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
        case 'r':
          if (__builtin_expect(!!(strcmp("iv", s + 2) == 0), 1)) {
            ossl_pkey_param_priv_key:
            if (__builtin_expect(!!(r->priv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1226, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->priv = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1238, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pub = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_ec_p:
          if (__builtin_expect(!!(r->p != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1249, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->p = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1261, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_imexport_types_8_list[4] = { { (("use-cofactor-flag")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("include-public")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("group-check")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int ec_imexport_types_8_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ec_group_check_type ? 2960 : s == OSSL_PKEY_PARAM_ec_include_public ? 2028 : s == OSSL_PKEY_PARAM_use_cofactor_ecdh ? 1164 : -1) {
        default:
          break;
        case 2960:
          goto ossl_pkey_param_ec_group_check_type;
        case 2028:
          goto ossl_pkey_param_ec_include_public;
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1323, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->group_check = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nclude-public", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_include_public:
          if (__builtin_expect(!!(r->include_public != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1335, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->include_public = (OSSL_PARAM *)p;
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se-cofactor-flag", s + 1) == 0), 1)) {
          ossl_pkey_param_use_cofactor_ecdh:
          if (__builtin_expect(!!(r->use_cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1347, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->use_cofactor = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_imexport_types_9_list[5] = { { (("priv")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("use-cofactor-flag")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("include-public")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("group-check")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int ec_imexport_types_9_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ec_group_check_type ? 2960 : s == OSSL_PKEY_PARAM_ec_include_public ? 2028 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_use_cofactor_ecdh ? 1164 : -1) {
        default:
          break;
        case 2960:
          goto ossl_pkey_param_ec_group_check_type;
        case 2028:
          goto ossl_pkey_param_ec_include_public;
        case 4042:
          goto ossl_pkey_param_priv_key;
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1414, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->group_check = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nclude-public", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_include_public:
          if (__builtin_expect(!!(r->include_public != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1426, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->include_public = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("riv", s + 1) == 0), 1)) {
          ossl_pkey_param_priv_key:
          if (__builtin_expect(!!(r->priv != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1438, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->priv = (OSSL_PARAM *)p;
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se-cofactor-flag", s + 1) == 0), 1)) {
          ossl_pkey_param_use_cofactor_ecdh:
          if (__builtin_expect(!!(r->use_cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1450, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->use_cofactor = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_imexport_types_10_list[5] = { { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("use-cofactor-flag")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("include-public")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("group-check")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int ec_imexport_types_10_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ec_group_check_type ? 2960 : s == OSSL_PKEY_PARAM_ec_include_public ? 2028 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : s == OSSL_PKEY_PARAM_use_cofactor_ecdh ? 1164 : -1) {
        default:
          break;
        case 2960:
          goto ossl_pkey_param_ec_group_check_type;
        case 2028:
          goto ossl_pkey_param_ec_include_public;
        case 4055:
          goto ossl_pkey_param_pub_key;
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1517, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->group_check = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nclude-public", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_include_public:
          if (__builtin_expect(!!(r->include_public != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1529, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->include_public = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("ub", s + 1) == 0), 1)) {
          ossl_pkey_param_pub_key:
          if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1541, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->pub = (OSSL_PARAM *)p;
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se-cofactor-flag", s + 1) == 0), 1)) {
          ossl_pkey_param_use_cofactor_ecdh:
          if (__builtin_expect(!!(r->use_cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1553, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->use_cofactor = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_imexport_types_11_list[6] = { { (("priv")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("use-cofactor-flag")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("include-public")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("group-check")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int ec_imexport_types_11_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ec_group_check_type ? 2960 : s == OSSL_PKEY_PARAM_ec_include_public ? 2028 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : s == OSSL_PKEY_PARAM_use_cofactor_ecdh ? 1164 : -1) {
        default:
          break;
        case 2960:
          goto ossl_pkey_param_ec_group_check_type;
        case 2028:
          goto ossl_pkey_param_ec_include_public;
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 4055:
          goto ossl_pkey_param_pub_key;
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1625, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->group_check = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nclude-public", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_include_public:
          if (__builtin_expect(!!(r->include_public != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1637, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->include_public = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'r':
          if (__builtin_expect(!!(strcmp("iv", s + 2) == 0), 1)) {
            ossl_pkey_param_priv_key:
            if (__builtin_expect(!!(r->priv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1653, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->priv = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1665, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pub = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se-cofactor-flag", s + 1) == 0), 1)) {
          ossl_pkey_param_use_cofactor_ecdh:
          if (__builtin_expect(!!(r->use_cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1678, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->use_cofactor = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_imexport_types_12_list[16] = {
  { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("encoding")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("point-format")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("field-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("a")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("b")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("generator")), (5), ((((void *)0))), (0), ((size_t)-1) },
  { (("order")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("cofactor")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("decoded-from-explicit")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("use-cofactor-flag")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("include-public")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("group-check")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int ec_imexport_types_12_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ec_a ? 1981 : s == OSSL_PKEY_PARAM_ec_b ? 3999 : s == OSSL_PKEY_PARAM_ec_cofactor ? 3627 : s == OSSL_PKEY_PARAM_ec_decoded_from_explicit_params ? 283 : s == OSSL_PKEY_PARAM_ec_encoding ? 1568 : s == OSSL_PKEY_PARAM_ec_field_type ? 3270 : s == OSSL_PKEY_PARAM_ec_generator ? 736 : s == OSSL_PKEY_PARAM_ec_group_check_type ? 2960 : s == OSSL_PKEY_PARAM_ec_include_public ? 2028 : s == OSSL_PKEY_PARAM_ec_order ? 3965 : s == OSSL_PKEY_PARAM_ec_p ? 3987 : s == OSSL_PKEY_PARAM_ec_point_conversion_format ? 2715 : s == OSSL_PKEY_PARAM_ec_seed ? 953 : s == OSSL_PKEY_PARAM_group_name ? 3983 : s == OSSL_PKEY_PARAM_use_cofactor_ecdh ? 1164 : -1) {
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
        case 2960:
          goto ossl_pkey_param_ec_group_check_type;
        case 2028:
          goto ossl_pkey_param_ec_include_public;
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
        case 1164:
          goto ossl_pkey_param_use_cofactor_ecdh;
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1803, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1818, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->b = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ofactor", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_cofactor:
          if (__builtin_expect(!!(r->cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1830, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cofactor = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("ecoded-from-explicit", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_decoded_from_explicit_params:
          if (__builtin_expect(!!(r->decoded != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1842, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->decoded = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoding", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_encoding:
          if (__builtin_expect(!!(r->encoding != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1854, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->encoding = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        if (__builtin_expect(!!(strcmp("ield-type", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_field_type:
          if (__builtin_expect(!!(r->field_type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1866, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1882, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->generator = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'o':
            switch (s[3]) {
            default:
              break;
            case 'u':
              switch (s[4]) {
              default:
                break;
              case 'p':
                switch (s[5]) {
                default:
                  break;
                case '-':
                  if (__builtin_expect(!!(strcmp("check", s + 6) == 0), 1)) {
                    ossl_pkey_param_ec_group_check_type:
                    if (__builtin_expect(!!(r->group_check != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1910, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->group_check = (OSSL_PARAM *)p;
                  }
                break;
                case '\x00':
                  ossl_pkey_param_group_name:
                  if (__builtin_expect(!!(r->group_name != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1921, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                r->group_name = (OSSL_PARAM *)p;
                }
              }
            }
          }
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nclude-public", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_include_public:
          if (__builtin_expect(!!(r->include_public != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1937, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->include_public = (OSSL_PARAM *)p;
        }
      break;
      case 'o':
        if (__builtin_expect(!!(strcmp("rder", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_order:
          if (__builtin_expect(!!(r->order != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1949, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1974, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->p = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1986, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se-cofactor-flag", s + 1) == 0), 1)) {
          ossl_pkey_param_use_cofactor_ecdh:
          if (__builtin_expect(!!(r->use_cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 1998, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->use_cofactor = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_imexport_types_13_list[17] = {
  { (("priv")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("encoding")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("point-format")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("field-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("a")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("b")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("generator")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("order")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("cofactor")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("decoded-from-explicit")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("use-cofactor-flag")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("include-public")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("group-check")), (4), ((((void *)0))), (0), ((size_t)-1) },
  { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int ec_imexport_types_13_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ec_a ? 1981 : s == OSSL_PKEY_PARAM_ec_b ? 3999 : s == OSSL_PKEY_PARAM_ec_cofactor ? 3627 : s == OSSL_PKEY_PARAM_ec_decoded_from_explicit_params ? 283 : s == OSSL_PKEY_PARAM_ec_encoding ? 1568 : s == OSSL_PKEY_PARAM_ec_field_type ? 3270 : s == OSSL_PKEY_PARAM_ec_generator ? 736 : s == OSSL_PKEY_PARAM_ec_group_check_type ? 2960 : s == OSSL_PKEY_PARAM_ec_include_public ? 2028 : s == OSSL_PKEY_PARAM_ec_order ? 3965 : s == OSSL_PKEY_PARAM_ec_p ? 3987 : s == OSSL_PKEY_PARAM_ec_point_conversion_format ? 2715 : s == OSSL_PKEY_PARAM_ec_seed ? 953 : s == OSSL_PKEY_PARAM_group_name ? 3983 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_use_cofactor_ecdh ? 1164 : -1) {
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
        case 2960:
          goto ossl_pkey_param_ec_group_check_type;
        case 2028:
          goto ossl_pkey_param_ec_include_public;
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
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 1164:
          goto ossl_pkey_param_use_cofactor_ecdh;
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2128, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2143, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->b = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ofactor", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_cofactor:
          if (__builtin_expect(!!(r->cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2155, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cofactor = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("ecoded-from-explicit", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_decoded_from_explicit_params:
          if (__builtin_expect(!!(r->decoded != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2167, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->decoded = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoding", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_encoding:
          if (__builtin_expect(!!(r->encoding != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2179, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->encoding = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        if (__builtin_expect(!!(strcmp("ield-type", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_field_type:
          if (__builtin_expect(!!(r->field_type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2191, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2207, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->generator = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'o':
            switch (s[3]) {
            default:
              break;
            case 'u':
              switch (s[4]) {
              default:
                break;
              case 'p':
                switch (s[5]) {
                default:
                  break;
                case '-':
                  if (__builtin_expect(!!(strcmp("check", s + 6) == 0), 1)) {
                    ossl_pkey_param_ec_group_check_type:
                    if (__builtin_expect(!!(r->group_check != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2235, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->group_check = (OSSL_PARAM *)p;
                  }
                break;
                case '\x00':
                  ossl_pkey_param_group_name:
                  if (__builtin_expect(!!(r->group_name != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2246, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                r->group_name = (OSSL_PARAM *)p;
                }
              }
            }
          }
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nclude-public", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_include_public:
          if (__builtin_expect(!!(r->include_public != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2262, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->include_public = (OSSL_PARAM *)p;
        }
      break;
      case 'o':
        if (__builtin_expect(!!(strcmp("rder", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_order:
          if (__builtin_expect(!!(r->order != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2274, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
        case 'r':
          if (__builtin_expect(!!(strcmp("iv", s + 2) == 0), 1)) {
            ossl_pkey_param_priv_key:
            if (__builtin_expect(!!(r->priv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2300, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->priv = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_ec_p:
          if (__builtin_expect(!!(r->p != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2311, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->p = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2323, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se-cofactor-flag", s + 1) == 0), 1)) {
          ossl_pkey_param_use_cofactor_ecdh:
          if (__builtin_expect(!!(r->use_cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2335, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->use_cofactor = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_imexport_types_14_list[17] = {
  { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("encoding")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("point-format")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("field-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("a")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("b")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("generator")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("order")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("cofactor")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("decoded-from-explicit")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("use-cofactor-flag")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("include-public")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("group-check")), (4), ((((void *)0))), (0), ((size_t)-1) },
  { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int ec_imexport_types_14_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ec_a ? 1981 : s == OSSL_PKEY_PARAM_ec_b ? 3999 : s == OSSL_PKEY_PARAM_ec_cofactor ? 3627 : s == OSSL_PKEY_PARAM_ec_decoded_from_explicit_params ? 283 : s == OSSL_PKEY_PARAM_ec_encoding ? 1568 : s == OSSL_PKEY_PARAM_ec_field_type ? 3270 : s == OSSL_PKEY_PARAM_ec_generator ? 736 : s == OSSL_PKEY_PARAM_ec_group_check_type ? 2960 : s == OSSL_PKEY_PARAM_ec_include_public ? 2028 : s == OSSL_PKEY_PARAM_ec_order ? 3965 : s == OSSL_PKEY_PARAM_ec_p ? 3987 : s == OSSL_PKEY_PARAM_ec_point_conversion_format ? 2715 : s == OSSL_PKEY_PARAM_ec_seed ? 953 : s == OSSL_PKEY_PARAM_group_name ? 3983 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : s == OSSL_PKEY_PARAM_use_cofactor_ecdh ? 1164 : -1) {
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
        case 2960:
          goto ossl_pkey_param_ec_group_check_type;
        case 2028:
          goto ossl_pkey_param_ec_include_public;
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
        case 4055:
          goto ossl_pkey_param_pub_key;
        case 1164:
          goto ossl_pkey_param_use_cofactor_ecdh;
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2465, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2480, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->b = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ofactor", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_cofactor:
          if (__builtin_expect(!!(r->cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2492, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cofactor = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("ecoded-from-explicit", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_decoded_from_explicit_params:
          if (__builtin_expect(!!(r->decoded != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2504, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->decoded = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoding", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_encoding:
          if (__builtin_expect(!!(r->encoding != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2516, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->encoding = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        if (__builtin_expect(!!(strcmp("ield-type", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_field_type:
          if (__builtin_expect(!!(r->field_type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2528, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2544, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->generator = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'o':
            switch (s[3]) {
            default:
              break;
            case 'u':
              switch (s[4]) {
              default:
                break;
              case 'p':
                switch (s[5]) {
                default:
                  break;
                case '-':
                  if (__builtin_expect(!!(strcmp("check", s + 6) == 0), 1)) {
                    ossl_pkey_param_ec_group_check_type:
                    if (__builtin_expect(!!(r->group_check != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2572, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->group_check = (OSSL_PARAM *)p;
                  }
                break;
                case '\x00':
                  ossl_pkey_param_group_name:
                  if (__builtin_expect(!!(r->group_name != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2583, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                r->group_name = (OSSL_PARAM *)p;
                }
              }
            }
          }
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nclude-public", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_include_public:
          if (__builtin_expect(!!(r->include_public != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2599, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->include_public = (OSSL_PARAM *)p;
        }
      break;
      case 'o':
        if (__builtin_expect(!!(strcmp("rder", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_order:
          if (__builtin_expect(!!(r->order != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2611, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2637, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pub = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_ec_p:
          if (__builtin_expect(!!(r->p != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2648, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->p = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2660, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se-cofactor-flag", s + 1) == 0), 1)) {
          ossl_pkey_param_use_cofactor_ecdh:
          if (__builtin_expect(!!(r->use_cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2672, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->use_cofactor = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_imexport_types_15_list[18] = {
  { (("priv")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("encoding")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("point-format")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("field-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("a")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("b")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("generator")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("order")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("cofactor")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("decoded-from-explicit")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("use-cofactor-flag")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("include-public")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) },
  { (("group-check")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int ec_imexport_types_15_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ec_a ? 1981 : s == OSSL_PKEY_PARAM_ec_b ? 3999 : s == OSSL_PKEY_PARAM_ec_cofactor ? 3627 : s == OSSL_PKEY_PARAM_ec_decoded_from_explicit_params ? 283 : s == OSSL_PKEY_PARAM_ec_encoding ? 1568 : s == OSSL_PKEY_PARAM_ec_field_type ? 3270 : s == OSSL_PKEY_PARAM_ec_generator ? 736 : s == OSSL_PKEY_PARAM_ec_group_check_type ? 2960 : s == OSSL_PKEY_PARAM_ec_include_public ? 2028 : s == OSSL_PKEY_PARAM_ec_order ? 3965 : s == OSSL_PKEY_PARAM_ec_p ? 3987 : s == OSSL_PKEY_PARAM_ec_point_conversion_format ? 2715 : s == OSSL_PKEY_PARAM_ec_seed ? 953 : s == OSSL_PKEY_PARAM_group_name ? 3983 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : s == OSSL_PKEY_PARAM_use_cofactor_ecdh ? 1164 : -1) {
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
        case 2960:
          goto ossl_pkey_param_ec_group_check_type;
        case 2028:
          goto ossl_pkey_param_ec_include_public;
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
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 4055:
          goto ossl_pkey_param_pub_key;
        case 1164:
          goto ossl_pkey_param_use_cofactor_ecdh;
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2807, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2822, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->b = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ofactor", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_cofactor:
          if (__builtin_expect(!!(r->cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2834, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cofactor = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("ecoded-from-explicit", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_decoded_from_explicit_params:
          if (__builtin_expect(!!(r->decoded != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2846, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->decoded = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoding", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_encoding:
          if (__builtin_expect(!!(r->encoding != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2858, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->encoding = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        if (__builtin_expect(!!(strcmp("ield-type", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_field_type:
          if (__builtin_expect(!!(r->field_type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2870, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2886, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->generator = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'o':
            switch (s[3]) {
            default:
              break;
            case 'u':
              switch (s[4]) {
              default:
                break;
              case 'p':
                switch (s[5]) {
                default:
                  break;
                case '-':
                  if (__builtin_expect(!!(strcmp("check", s + 6) == 0), 1)) {
                    ossl_pkey_param_ec_group_check_type:
                    if (__builtin_expect(!!(r->group_check != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2914, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->group_check = (OSSL_PARAM *)p;
                  }
                break;
                case '\x00':
                  ossl_pkey_param_group_name:
                  if (__builtin_expect(!!(r->group_name != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2925, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                r->group_name = (OSSL_PARAM *)p;
                }
              }
            }
          }
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nclude-public", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_include_public:
          if (__builtin_expect(!!(r->include_public != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2941, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->include_public = (OSSL_PARAM *)p;
        }
      break;
      case 'o':
        if (__builtin_expect(!!(strcmp("rder", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_order:
          if (__builtin_expect(!!(r->order != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2953, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
        case 'r':
          if (__builtin_expect(!!(strcmp("iv", s + 2) == 0), 1)) {
            ossl_pkey_param_priv_key:
            if (__builtin_expect(!!(r->priv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2979, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->priv = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 2991, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pub = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_ec_p:
          if (__builtin_expect(!!(r->p != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3002, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->p = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3014, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se-cofactor-flag", s + 1) == 0), 1)) {
          ossl_pkey_param_use_cofactor_ecdh:
          if (__builtin_expect(!!(r->use_cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3026, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->use_cofactor = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_get_params_list[33] = {
  { (("bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("field-degree")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("max-size")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-category")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("default-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("encoded-pub-key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("qx")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("qy")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("encoding")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("point-format")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("field-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("a")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("b")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("generator")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("order")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("cofactor")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("decoded-from-explicit")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("m")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("basis-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("tp")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) },
  { (("k1")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("k2")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("k3")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("priv")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("use-cofactor-flag")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("include-public")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("group-check")), (4), ((((void *)0))), (0), ((size_t)-1) },
  { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int ec_get_params_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_bits ? 681 : s == OSSL_PKEY_PARAM_default_digest ? 2013 : s == OSSL_PKEY_PARAM_ec_a ? 1981 : s == OSSL_PKEY_PARAM_ec_b ? 3999 : s == OSSL_PKEY_PARAM_ec_char2_m ? 1252 : s == OSSL_PKEY_PARAM_ec_char2_pp_k1 ? 4101 : s == OSSL_PKEY_PARAM_ec_char2_pp_k2 ? 4104 : s == OSSL_PKEY_PARAM_ec_char2_pp_k3 ? 4107 : s == OSSL_PKEY_PARAM_ec_char2_tp_basis ? 4110 : s == OSSL_PKEY_PARAM_ec_char2_type ? 3259 : s == OSSL_PKEY_PARAM_ec_cofactor ? 3627 : s == OSSL_PKEY_PARAM_ec_decoded_from_explicit_params ? 283 : s == OSSL_PKEY_PARAM_ec_encoding ? 1568 : s == OSSL_PKEY_PARAM_ec_field_degree ? 2702 : s == OSSL_PKEY_PARAM_ec_field_type ? 3270 : s == OSSL_PKEY_PARAM_ec_generator ? 736 : s == OSSL_PKEY_PARAM_ec_group_check_type ? 2960 : s == OSSL_PKEY_PARAM_ec_include_public ? 2028 : s == OSSL_PKEY_PARAM_ec_order ? 3965 : s == OSSL_PKEY_PARAM_ec_p ? 3987 : s == OSSL_PKEY_PARAM_ec_point_conversion_format ? 2715 : s == OSSL_PKEY_PARAM_ec_pub_x ? 4113 : s == OSSL_PKEY_PARAM_ec_pub_y ? 4116 : s == OSSL_PKEY_PARAM_ec_seed ? 953 : s == OSSL_PKEY_PARAM_encoded_public_key ? 1690 : s == OSSL_PKEY_PARAM_group_name ? 3983 : s == OSSL_PKEY_PARAM_max_size ? 3645 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : s == OSSL_PKEY_PARAM_security_bits ? 2439 : s == OSSL_PKEY_PARAM_security_category ? 1110 : s == OSSL_PKEY_PARAM_use_cofactor_ecdh ? 1164 : -1) {
        default:
          break;
        case 681:
          goto ossl_pkey_param_bits;
        case 2013:
          goto ossl_pkey_param_default_digest;
        case 1981:
          goto ossl_pkey_param_ec_a;
        case 3999:
          goto ossl_pkey_param_ec_b;
        case 1252:
          goto ossl_pkey_param_ec_char2_m;
        case 4101:
          goto ossl_pkey_param_ec_char2_pp_k1;
        case 4104:
          goto ossl_pkey_param_ec_char2_pp_k2;
        case 4107:
          goto ossl_pkey_param_ec_char2_pp_k3;
        case 4110:
          goto ossl_pkey_param_ec_char2_tp_basis;
        case 3259:
          goto ossl_pkey_param_ec_char2_type;
        case 3627:
          goto ossl_pkey_param_ec_cofactor;
        case 283:
          goto ossl_pkey_param_ec_decoded_from_explicit_params;
        case 1568:
          goto ossl_pkey_param_ec_encoding;
        case 2702:
          goto ossl_pkey_param_ec_field_degree;
        case 3270:
          goto ossl_pkey_param_ec_field_type;
        case 736:
          goto ossl_pkey_param_ec_generator;
        case 2960:
          goto ossl_pkey_param_ec_group_check_type;
        case 2028:
          goto ossl_pkey_param_ec_include_public;
        case 3965:
          goto ossl_pkey_param_ec_order;
        case 3987:
          goto ossl_pkey_param_ec_p;
        case 2715:
          goto ossl_pkey_param_ec_point_conversion_format;
        case 4113:
          goto ossl_pkey_param_ec_pub_x;
        case 4116:
          goto ossl_pkey_param_ec_pub_y;
        case 953:
          goto ossl_pkey_param_ec_seed;
        case 1690:
          goto ossl_pkey_param_encoded_public_key;
        case 3983:
          goto ossl_pkey_param_group_name;
        case 3645:
          goto ossl_pkey_param_max_size;
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 4055:
          goto ossl_pkey_param_pub_key;
        case 2439:
          goto ossl_pkey_param_security_bits;
        case 1110:
          goto ossl_pkey_param_security_category;
        case 1164:
          goto ossl_pkey_param_use_cofactor_ecdh;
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4324, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->a = (OSSL_PARAM *)p;
        }
      break;
      case 'b':
        switch (s[1]) {
        default:
          break;
        case 'a':
          if (__builtin_expect(!!(strcmp("sis-type", s + 2) == 0), 1)) {
            ossl_pkey_param_ec_char2_type:
            if (__builtin_expect(!!(r->char2_type != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4341, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->char2_type = (OSSL_PARAM *)p;
          }
        break;
        case 'i':
          if (__builtin_expect(!!(strcmp("ts", s + 2) == 0), 1)) {
            ossl_pkey_param_bits:
            if (__builtin_expect(!!(r->bits != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4354, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->bits = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_ec_b:
          if (__builtin_expect(!!(r->b != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4365, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->b = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ofactor", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_cofactor:
          if (__builtin_expect(!!(r->cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4377, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cofactor = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 'c':
            if (__builtin_expect(!!(strcmp("oded-from-explicit", s + 3) == 0), 1)) {
              ossl_pkey_param_ec_decoded_from_explicit_params:
              if (__builtin_expect(!!(r->decoded != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4397, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->decoded = (OSSL_PARAM *)p;
            }
          break;
          case 'f':
            if (__builtin_expect(!!(strcmp("ault-digest", s + 3) == 0), 1)) {
              ossl_pkey_param_default_digest:
              if (__builtin_expect(!!(r->default_digest != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4409, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->default_digest = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'e':
        switch (s[1]) {
        default:
          break;
        case 'n':
          switch (s[2]) {
          default:
            break;
          case 'c':
            switch (s[3]) {
            default:
              break;
            case 'o':
              switch (s[4]) {
              default:
                break;
              case 'd':
                switch (s[5]) {
                default:
                  break;
                case 'e':
                  if (__builtin_expect(!!(strcmp("d-pub-key", s + 6) == 0), 1)) {
                    ossl_pkey_param_encoded_public_key:
                    if (__builtin_expect(!!(r->encoded_pub != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4443, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->encoded_pub = (OSSL_PARAM *)p;
                  }
                break;
                case 'i':
                  if (__builtin_expect(!!(strcmp("ng", s + 6) == 0), 1)) {
                    ossl_pkey_param_ec_encoding:
                    if (__builtin_expect(!!(r->encoding != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4455, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->encoding = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      break;
      case 'f':
        switch (s[1]) {
        default:
          break;
        case 'i':
          switch (s[2]) {
          default:
            break;
          case 'e':
            switch (s[3]) {
            default:
              break;
            case 'l':
              switch (s[4]) {
              default:
                break;
              case 'd':
                switch (s[5]) {
                default:
                  break;
                case '-':
                  switch (s[6]) {
                  default:
                    break;
                  case 'd':
                    if (__builtin_expect(!!(strcmp("egree", s + 7) == 0), 1)) {
                      ossl_pkey_param_ec_field_degree:
                      if (__builtin_expect(!!(r->field_degree != ((void *)0)), 0)) {
                        (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4496, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                        return 0;
                      }
                      r->field_degree = (OSSL_PARAM *)p;
                    }
                  break;
                  case 't':
                    if (__builtin_expect(!!(strcmp("ype", s + 7) == 0), 1)) {
                      ossl_pkey_param_ec_field_type:
                      if (__builtin_expect(!!(r->field_type != ((void *)0)), 0)) {
                        (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4508, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                        return 0;
                      }
                      r->field_type = (OSSL_PARAM *)p;
                    }
                  }
                }
              }
            }
          }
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
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4530, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->generator = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'o':
            switch (s[3]) {
            default:
              break;
            case 'u':
              switch (s[4]) {
              default:
                break;
              case 'p':
                switch (s[5]) {
                default:
                  break;
                case '-':
                  if (__builtin_expect(!!(strcmp("check", s + 6) == 0), 1)) {
                    ossl_pkey_param_ec_group_check_type:
                    if (__builtin_expect(!!(r->group_check != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4558, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->group_check = (OSSL_PARAM *)p;
                  }
                break;
                case '\x00':
                  ossl_pkey_param_group_name:
                  if (__builtin_expect(!!(r->group_name != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4569, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                r->group_name = (OSSL_PARAM *)p;
                }
              }
            }
          }
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nclude-public", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_include_public:
          if (__builtin_expect(!!(r->include_public != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4585, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->include_public = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        switch (s[1]) {
        default:
          break;
        case '1':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            ossl_pkey_param_ec_char2_pp_k1:
            if (__builtin_expect(!!(r->char2_k1 != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4605, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
          r->char2_k1 = (OSSL_PARAM *)p;
          break;
          }
        break;
        case '2':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            ossl_pkey_param_ec_char2_pp_k2:
            if (__builtin_expect(!!(r->char2_k2 != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4623, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
          r->char2_k2 = (OSSL_PARAM *)p;
          break;
          }
        break;
        case '3':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            ossl_pkey_param_ec_char2_pp_k3:
            if (__builtin_expect(!!(r->char2_k3 != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4641, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
          r->char2_k3 = (OSSL_PARAM *)p;
          break;
          }
        break;
        }
      break;
      case 'm':
        switch (s[1]) {
        default:
          break;
        case 'a':
          if (__builtin_expect(!!(strcmp("x-size", s + 2) == 0), 1)) {
            ossl_pkey_param_max_size:
            if (__builtin_expect(!!(r->maxsize != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4661, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->maxsize = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_ec_char2_m:
          if (__builtin_expect(!!(r->char2_m != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4673, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->char2_m = (OSSL_PARAM *)p;
        break;
        }
      break;
      case 'o':
        if (__builtin_expect(!!(strcmp("rder", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_order:
          if (__builtin_expect(!!(r->order != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4687, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
        case 'r':
          if (__builtin_expect(!!(strcmp("iv", s + 2) == 0), 1)) {
            ossl_pkey_param_priv_key:
            if (__builtin_expect(!!(r->priv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4713, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->priv = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4725, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pub = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_ec_p:
          if (__builtin_expect(!!(r->p != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4736, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->p = (OSSL_PARAM *)p;
        }
      break;
      case 'q':
        switch (s[1]) {
        default:
          break;
        case 'x':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            ossl_pkey_param_ec_pub_x:
            if (__builtin_expect(!!(r->pub_x != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4755, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
          r->pub_x = (OSSL_PARAM *)p;
          }
        break;
        case 'y':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            ossl_pkey_param_ec_pub_y:
            if (__builtin_expect(!!(r->pub_y != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4770, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
          r->pub_y = (OSSL_PARAM *)p;
          }
        }
      break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 'c':
            switch (s[3]) {
            default:
              break;
            case 'u':
              switch (s[4]) {
              default:
                break;
              case 'r':
                switch (s[5]) {
                default:
                  break;
                case 'i':
                  switch (s[6]) {
                  default:
                    break;
                  case 't':
                    switch (s[7]) {
                    default:
                      break;
                    case 'y':
                      switch (s[8]) {
                      default:
                        break;
                      case '-':
                        switch (s[9]) {
                        default:
                          break;
                        case 'b':
                          if (__builtin_expect(!!(strcmp("its", s + 10) == 0), 1)) {
                            ossl_pkey_param_security_bits:
                            if (__builtin_expect(!!(r->secbits != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4819, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                            r->secbits = (OSSL_PARAM *)p;
                          }
                        break;
                        case 'c':
                          if (__builtin_expect(!!(strcmp("ategory", s + 10) == 0), 1)) {
                            ossl_pkey_param_security_category:
                            if (__builtin_expect(!!(r->seccat != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4831, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                            r->seccat = (OSSL_PARAM *)p;
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          break;
          case 'e':
            if (__builtin_expect(!!(strcmp("d", s + 3) == 0), 1)) {
              ossl_pkey_param_ec_seed:
              if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4850, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->seed = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 't':
        if (__builtin_expect(!!(strcmp("p", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_char2_tp_basis:
          if (__builtin_expect(!!(r->char2_tp != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4865, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->char2_tp = (OSSL_PARAM *)p;
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se-cofactor-flag", s + 1) == 0), 1)) {
          ossl_pkey_param_use_cofactor_ecdh:
          if (__builtin_expect(!!(r->use_cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4878, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->use_cofactor = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM sm2_get_params_list[23] = {
  { (("bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("field-degree")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("max-size")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("default-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("encoded-pub-key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("encoding")), (4), ((((void *)0))), (0), ((size_t)-1) },
  { (("point-format")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("field-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("a")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("b")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("generator")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("order")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("cofactor")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("decoded-from-explicit")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("priv")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("qx")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("qy")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int sm2_get_params_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_bits ? 681 : s == OSSL_PKEY_PARAM_default_digest ? 2013 : s == OSSL_PKEY_PARAM_ec_a ? 1981 : s == OSSL_PKEY_PARAM_ec_b ? 3999 : s == OSSL_PKEY_PARAM_ec_cofactor ? 3627 : s == OSSL_PKEY_PARAM_ec_decoded_from_explicit_params ? 283 : s == OSSL_PKEY_PARAM_ec_encoding ? 1568 : s == OSSL_PKEY_PARAM_ec_field_degree ? 2702 : s == OSSL_PKEY_PARAM_ec_field_type ? 3270 : s == OSSL_PKEY_PARAM_ec_generator ? 736 : s == OSSL_PKEY_PARAM_ec_order ? 3965 : s == OSSL_PKEY_PARAM_ec_p ? 3987 : s == OSSL_PKEY_PARAM_ec_point_conversion_format ? 2715 : s == OSSL_PKEY_PARAM_ec_pub_x ? 4113 : s == OSSL_PKEY_PARAM_ec_pub_y ? 4116 : s == OSSL_PKEY_PARAM_ec_seed ? 953 : s == OSSL_PKEY_PARAM_encoded_public_key ? 1690 : s == OSSL_PKEY_PARAM_group_name ? 3983 : s == OSSL_PKEY_PARAM_max_size ? 3645 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : s == OSSL_PKEY_PARAM_security_bits ? 2439 : -1) {
        default:
          break;
        case 681:
          goto ossl_pkey_param_bits;
        case 2013:
          goto ossl_pkey_param_default_digest;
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
        case 2702:
          goto ossl_pkey_param_ec_field_degree;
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
        case 4113:
          goto ossl_pkey_param_ec_pub_x;
        case 4116:
          goto ossl_pkey_param_ec_pub_y;
        case 953:
          goto ossl_pkey_param_ec_seed;
        case 1690:
          goto ossl_pkey_param_encoded_public_key;
        case 3983:
          goto ossl_pkey_param_group_name;
        case 3645:
          goto ossl_pkey_param_max_size;
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 4055:
          goto ossl_pkey_param_pub_key;
        case 2439:
          goto ossl_pkey_param_security_bits;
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5039, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->a = (OSSL_PARAM *)p;
        }
      break;
      case 'b':
        switch (s[1]) {
        default:
          break;
        case 'i':
          if (__builtin_expect(!!(strcmp("ts", s + 2) == 0), 1)) {
            ossl_pkey_param_bits:
            if (__builtin_expect(!!(r->bits != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5055, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->bits = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_ec_b:
          if (__builtin_expect(!!(r->b != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5066, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->b = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ofactor", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_cofactor:
          if (__builtin_expect(!!(r->cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5078, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cofactor = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 'c':
            if (__builtin_expect(!!(strcmp("oded-from-explicit", s + 3) == 0), 1)) {
              ossl_pkey_param_ec_decoded_from_explicit_params:
              if (__builtin_expect(!!(r->decoded != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5098, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->decoded = (OSSL_PARAM *)p;
            }
          break;
          case 'f':
            if (__builtin_expect(!!(strcmp("ault-digest", s + 3) == 0), 1)) {
              ossl_pkey_param_default_digest:
              if (__builtin_expect(!!(r->default_digest != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5110, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->default_digest = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'e':
        switch (s[1]) {
        default:
          break;
        case 'n':
          switch (s[2]) {
          default:
            break;
          case 'c':
            switch (s[3]) {
            default:
              break;
            case 'o':
              switch (s[4]) {
              default:
                break;
              case 'd':
                switch (s[5]) {
                default:
                  break;
                case 'e':
                  if (__builtin_expect(!!(strcmp("d-pub-key", s + 6) == 0), 1)) {
                    ossl_pkey_param_encoded_public_key:
                    if (__builtin_expect(!!(r->encoded_pub != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5144, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->encoded_pub = (OSSL_PARAM *)p;
                  }
                break;
                case 'i':
                  if (__builtin_expect(!!(strcmp("ng", s + 6) == 0), 1)) {
                    ossl_pkey_param_ec_encoding:
                    if (__builtin_expect(!!(r->encoding != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5156, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->encoding = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      break;
      case 'f':
        switch (s[1]) {
        default:
          break;
        case 'i':
          switch (s[2]) {
          default:
            break;
          case 'e':
            switch (s[3]) {
            default:
              break;
            case 'l':
              switch (s[4]) {
              default:
                break;
              case 'd':
                switch (s[5]) {
                default:
                  break;
                case '-':
                  switch (s[6]) {
                  default:
                    break;
                  case 'd':
                    if (__builtin_expect(!!(strcmp("egree", s + 7) == 0), 1)) {
                      ossl_pkey_param_ec_field_degree:
                      if (__builtin_expect(!!(r->field_degree != ((void *)0)), 0)) {
                        (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5197, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                        return 0;
                      }
                      r->field_degree = (OSSL_PARAM *)p;
                    }
                  break;
                  case 't':
                    if (__builtin_expect(!!(strcmp("ype", s + 7) == 0), 1)) {
                      ossl_pkey_param_ec_field_type:
                      if (__builtin_expect(!!(r->field_type != ((void *)0)), 0)) {
                        (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5209, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                        return 0;
                      }
                      r->field_type = (OSSL_PARAM *)p;
                    }
                  }
                }
              }
            }
          }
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
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5231, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->generator = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("oup", s + 2) == 0), 1)) {
            ossl_pkey_param_group_name:
            if (__builtin_expect(!!(r->group_name != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5243, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->group_name = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ax-size", s + 1) == 0), 1)) {
          ossl_pkey_param_max_size:
          if (__builtin_expect(!!(r->maxsize != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5256, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->maxsize = (OSSL_PARAM *)p;
        }
      break;
      case 'o':
        if (__builtin_expect(!!(strcmp("rder", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_order:
          if (__builtin_expect(!!(r->order != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5268, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
        case 'r':
          if (__builtin_expect(!!(strcmp("iv", s + 2) == 0), 1)) {
            ossl_pkey_param_priv_key:
            if (__builtin_expect(!!(r->priv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5294, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->priv = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5306, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pub = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_ec_p:
          if (__builtin_expect(!!(r->p != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5317, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->p = (OSSL_PARAM *)p;
        }
      break;
      case 'q':
        switch (s[1]) {
        default:
          break;
        case 'x':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            ossl_pkey_param_ec_pub_x:
            if (__builtin_expect(!!(r->pub_x != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5336, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
          r->pub_x = (OSSL_PARAM *)p;
          }
        break;
        case 'y':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            ossl_pkey_param_ec_pub_y:
            if (__builtin_expect(!!(r->pub_y != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5351, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
          r->pub_y = (OSSL_PARAM *)p;
          }
        }
      break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 'c':
            if (__builtin_expect(!!(strcmp("urity-bits", s + 3) == 0), 1)) {
              ossl_pkey_param_security_bits:
              if (__builtin_expect(!!(r->secbits != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5372, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->secbits = (OSSL_PARAM *)p;
            }
          break;
          case 'e':
            if (__builtin_expect(!!(strcmp("d", s + 3) == 0), 1)) {
              ossl_pkey_param_ec_seed:
              if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5384, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->seed = (OSSL_PARAM *)p;
            }
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_set_params_list[8] = { { (("use-cofactor-flag")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("encoded-pub-key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("encoding")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("point-format")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("include-public")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("group-check")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int ec_set_params_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ec_encoding ? 1568 : s == OSSL_PKEY_PARAM_ec_group_check_type ? 2960 : s == OSSL_PKEY_PARAM_ec_include_public ? 2028 : s == OSSL_PKEY_PARAM_ec_point_conversion_format ? 2715 : s == OSSL_PKEY_PARAM_ec_seed ? 953 : s == OSSL_PKEY_PARAM_encoded_public_key ? 1690 : s == OSSL_PKEY_PARAM_use_cofactor_ecdh ? 1164 : -1) {
        default:
          break;
        case 1568:
          goto ossl_pkey_param_ec_encoding;
        case 2960:
          goto ossl_pkey_param_ec_group_check_type;
        case 2028:
          goto ossl_pkey_param_ec_include_public;
        case 2715:
          goto ossl_pkey_param_ec_point_conversion_format;
        case 953:
          goto ossl_pkey_param_ec_seed;
        case 1690:
          goto ossl_pkey_param_encoded_public_key;
        case 1164:
          goto ossl_pkey_param_use_cofactor_ecdh;
        }
      switch (s[0]) {
      default:
        break;
      case 'e':
        switch (s[1]) {
        default:
          break;
        case 'n':
          switch (s[2]) {
          default:
            break;
          case 'c':
            switch (s[3]) {
            default:
              break;
            case 'o':
              switch (s[4]) {
              default:
                break;
              case 'd':
                switch (s[5]) {
                default:
                  break;
                case 'e':
                  if (__builtin_expect(!!(strcmp("d-pub-key", s + 6) == 0), 1)) {
                    ossl_pkey_param_encoded_public_key:
                    if (__builtin_expect(!!(r->encoded_pub != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5489, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->encoded_pub = (OSSL_PARAM *)p;
                  }
                break;
                case 'i':
                  if (__builtin_expect(!!(strcmp("ng", s + 6) == 0), 1)) {
                    ossl_pkey_param_ec_encoding:
                    if (__builtin_expect(!!(r->encoding != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5501, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->encoding = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      break;
      case 'g':
        if (__builtin_expect(!!(strcmp("roup-check", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_group_check_type:
          if (__builtin_expect(!!(r->group_check != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5518, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->group_check = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nclude-public", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_include_public:
          if (__builtin_expect(!!(r->include_public != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5530, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5552, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se-cofactor-flag", s + 1) == 0), 1)) {
          ossl_pkey_param_use_cofactor_ecdh:
          if (__builtin_expect(!!(r->use_cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5564, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->use_cofactor = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM sm2_set_params_list[8] = { { (("use-cofactor-flag")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("encoded-pub-key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("encoding")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("point-format")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("include-public")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("group-check")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int sm2_set_params_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ec_encoding ? 1568 : s == OSSL_PKEY_PARAM_ec_group_check_type ? 2960 : s == OSSL_PKEY_PARAM_ec_include_public ? 2028 : s == OSSL_PKEY_PARAM_ec_point_conversion_format ? 2715 : s == OSSL_PKEY_PARAM_ec_seed ? 953 : s == OSSL_PKEY_PARAM_encoded_public_key ? 1690 : s == OSSL_PKEY_PARAM_use_cofactor_ecdh ? 1164 : -1) {
        default:
          break;
        case 1568:
          goto ossl_pkey_param_ec_encoding;
        case 2960:
          goto ossl_pkey_param_ec_group_check_type;
        case 2028:
          goto ossl_pkey_param_ec_include_public;
        case 2715:
          goto ossl_pkey_param_ec_point_conversion_format;
        case 953:
          goto ossl_pkey_param_ec_seed;
        case 1690:
          goto ossl_pkey_param_encoded_public_key;
        case 1164:
          goto ossl_pkey_param_use_cofactor_ecdh;
        }
      switch (s[0]) {
      default:
        break;
      case 'e':
        switch (s[1]) {
        default:
          break;
        case 'n':
          switch (s[2]) {
          default:
            break;
          case 'c':
            switch (s[3]) {
            default:
              break;
            case 'o':
              switch (s[4]) {
              default:
                break;
              case 'd':
                switch (s[5]) {
                default:
                  break;
                case 'e':
                  if (__builtin_expect(!!(strcmp("d-pub-key", s + 6) == 0), 1)) {
                    ossl_pkey_param_encoded_public_key:
                    if (__builtin_expect(!!(r->encoded_pub != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5667, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->encoded_pub = (OSSL_PARAM *)p;
                  }
                break;
                case 'i':
                  if (__builtin_expect(!!(strcmp("ng", s + 6) == 0), 1)) {
                    ossl_pkey_param_ec_encoding:
                    if (__builtin_expect(!!(r->encoding != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5679, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->encoding = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      break;
      case 'g':
        if (__builtin_expect(!!(strcmp("roup-check", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_group_check_type:
          if (__builtin_expect(!!(r->group_check != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5696, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->group_check = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nclude-public", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_include_public:
          if (__builtin_expect(!!(r->include_public != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5708, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5730, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se-cofactor-flag", s + 1) == 0), 1)) {
          ossl_pkey_param_use_cofactor_ecdh:
          if (__builtin_expect(!!(r->use_cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5742, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->use_cofactor = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_gen_set_params_list[15] = {
  { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("use-cofactor-flag")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("encoding")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("point-format")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("field-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("group-check")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("a")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("b")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("generator")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("order")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("cofactor")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("dhkem-ikm")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int ec_gen_set_params_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_dhkem_ikm ? 3488 : s == OSSL_PKEY_PARAM_ec_a ? 1981 : s == OSSL_PKEY_PARAM_ec_b ? 3999 : s == OSSL_PKEY_PARAM_ec_cofactor ? 3627 : s == OSSL_PKEY_PARAM_ec_encoding ? 1568 : s == OSSL_PKEY_PARAM_ec_field_type ? 3270 : s == OSSL_PKEY_PARAM_ec_generator ? 736 : s == OSSL_PKEY_PARAM_ec_group_check_type ? 2960 : s == OSSL_PKEY_PARAM_ec_order ? 3965 : s == OSSL_PKEY_PARAM_ec_p ? 3987 : s == OSSL_PKEY_PARAM_ec_point_conversion_format ? 2715 : s == OSSL_PKEY_PARAM_ec_seed ? 953 : s == OSSL_PKEY_PARAM_group_name ? 3983 : s == OSSL_PKEY_PARAM_use_cofactor_ecdh ? 1164 : -1) {
        default:
          break;
        case 3488:
          goto ossl_pkey_param_dhkem_ikm;
        case 1981:
          goto ossl_pkey_param_ec_a;
        case 3999:
          goto ossl_pkey_param_ec_b;
        case 3627:
          goto ossl_pkey_param_ec_cofactor;
        case 1568:
          goto ossl_pkey_param_ec_encoding;
        case 3270:
          goto ossl_pkey_param_ec_field_type;
        case 736:
          goto ossl_pkey_param_ec_generator;
        case 2960:
          goto ossl_pkey_param_ec_group_check_type;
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
        case 1164:
          goto ossl_pkey_param_use_cofactor_ecdh;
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5885, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5900, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->b = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ofactor", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_cofactor:
          if (__builtin_expect(!!(r->cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5912, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cofactor = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("hkem-ikm", s + 1) == 0), 1)) {
          ossl_pkey_param_dhkem_ikm:
          if (__builtin_expect(!!(r->dhkem_ikm != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5925, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->dhkem_ikm = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoding", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_encoding:
          if (__builtin_expect(!!(r->encoding != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5938, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->encoding = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        if (__builtin_expect(!!(strcmp("ield-type", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_field_type:
          if (__builtin_expect(!!(r->field_type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5950, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5966, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->generator = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'o':
            switch (s[3]) {
            default:
              break;
            case 'u':
              switch (s[4]) {
              default:
                break;
              case 'p':
                switch (s[5]) {
                default:
                  break;
                case '-':
                  if (__builtin_expect(!!(strcmp("check", s + 6) == 0), 1)) {
                    ossl_pkey_param_ec_group_check_type:
                    if (__builtin_expect(!!(r->group_check != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 5994, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->group_check = (OSSL_PARAM *)p;
                  }
                break;
                case '\x00':
                  ossl_pkey_param_group_name:
                  if (__builtin_expect(!!(r->group_name != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 6005, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                r->group_name = (OSSL_PARAM *)p;
                }
              }
            }
          }
        }
      break;
      case 'k':
        break;
      case 'o':
        if (__builtin_expect(!!(strcmp("rder", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_order:
          if (__builtin_expect(!!(r->order != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 6035, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 6060, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->p = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 6072, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se-cofactor-flag", s + 1) == 0), 1)) {
          ossl_pkey_param_use_cofactor_ecdh:
          if (__builtin_expect(!!(r->use_cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 6084, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->use_cofactor = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM sm2_gen_set_params_list[12] = {
  { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("encoding")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("point-format")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("field-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("p")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("a")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("b")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("generator")), (5), ((((void *)0))), (0), ((size_t)-1) },
  { (("order")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("cofactor")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int sm2_gen_set_params_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ec_a ? 1981 : s == OSSL_PKEY_PARAM_ec_b ? 3999 : s == OSSL_PKEY_PARAM_ec_cofactor ? 3627 : s == OSSL_PKEY_PARAM_ec_encoding ? 1568 : s == OSSL_PKEY_PARAM_ec_field_type ? 3270 : s == OSSL_PKEY_PARAM_ec_generator ? 736 : s == OSSL_PKEY_PARAM_ec_order ? 3965 : s == OSSL_PKEY_PARAM_ec_p ? 3987 : s == OSSL_PKEY_PARAM_ec_point_conversion_format ? 2715 : s == OSSL_PKEY_PARAM_ec_seed ? 953 : s == OSSL_PKEY_PARAM_group_name ? 3983 : -1) {
        default:
          break;
        case 1981:
          goto ossl_pkey_param_ec_a;
        case 3999:
          goto ossl_pkey_param_ec_b;
        case 3627:
          goto ossl_pkey_param_ec_cofactor;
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 6190, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 6205, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->b = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ofactor", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_cofactor:
          if (__builtin_expect(!!(r->cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 6217, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cofactor = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoding", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_encoding:
          if (__builtin_expect(!!(r->encoding != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 6229, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->encoding = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        if (__builtin_expect(!!(strcmp("ield-type", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_field_type:
          if (__builtin_expect(!!(r->field_type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 6241, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 6257, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->generator = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("oup", s + 2) == 0), 1)) {
            ossl_pkey_param_group_name:
            if (__builtin_expect(!!(r->group_name != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 6269, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 6282, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 6307, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->p = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 6319, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ec_gen_get_params_list[1] = { { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int ec_gen_get_params_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (-1) {
        default:
          break;
        }
      ;
    }
  return 1;
}

c_proto int ossl_prov_is_running(void);

c_fn static inline int ossl_param_is_empty(const OSSL_PARAM * params) {
  return params == ((void *)0) || params->key == ((void *)0);
}

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

c_proto int OSSL_PARAM_BLD_push_BN(OSSL_PARAM_BLD * bld, const char * key, const BIGNUM * bn);

c_proto int OSSL_PARAM_BLD_push_utf8_string(OSSL_PARAM_BLD * bld, const char * key, const char * buf, size_t bsize);

c_proto int OSSL_PARAM_BLD_push_octet_string(OSSL_PARAM_BLD * bld, const char * key, const void * buf, size_t bsize);

c_proto OSSL_LIB_CTX * ossl_lib_ctx_get_concrete(OSSL_LIB_CTX * ctx);

c_proto int ossl_param_build_set_int(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, int num);

c_proto int ossl_param_build_set_utf8_string(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const char * buf);

c_proto int ossl_param_build_set_octet_string(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const unsigned char * data, size_t data_len);

c_proto int ossl_param_build_set_bn(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const BIGNUM * bn);

c_proto int ossl_param_build_set_bn_pad(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const BIGNUM * bn, size_t sz);

c_proto int ossl_sm2_key_private_check(const EC_KEY * eckey);

c_proto static void * ec_newdata(void * arg0);

c_proto static void * ec_newdata_ex(void * arg0, const OSSL_PARAM * arg1);

c_proto static void * ec_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static int ec_gen_set_template(void * arg0, void * arg1);

c_proto static int ec_gen_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ec_gen_settable_params(void * arg0, void * arg1);

c_proto static int ec_gen_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ec_gen_gettable_params(void * arg0, void * arg1);

c_proto static void * ec_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_proto static void ec_gen_cleanup(void * arg0);

c_proto static void * ec_load(const void * arg0, size_t arg1);

c_proto static void ec_freedata(void * arg0);

c_proto static int ec_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ec_gettable_params(void * arg0);

c_proto static int ec_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ec_settable_params(void * arg0);

c_proto static int ec_has(const void * arg0, int arg1);

c_proto static int ec_match(const void * arg0, const void * arg1, int arg2);

c_proto static int ec_validate(const void * arg0, int arg1, int arg2);

c_proto static int ec_import(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static const OSSL_PARAM * ec_import_types(int arg0);

c_proto static int ec_export(void * arg0, int arg1, OSSL_CALLBACK * arg2, void * arg3);

c_proto static const OSSL_PARAM * ec_export_types(int arg0);

c_proto static const char * ec_query_operation_name(int arg0);

c_proto static void * ec_dup(const void * arg0, int arg1);

c_proto static void * sm2_newdata(void * arg0);

c_proto static void * sm2_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static int sm2_gen_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * sm2_gen_settable_params(void * arg0, void * arg1);

c_proto static void * sm2_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_proto static int sm2_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * sm2_gettable_params(void * arg0);

c_proto static const OSSL_PARAM * sm2_settable_params(void * arg0);

c_proto static int sm2_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static int sm2_import(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static const OSSL_PARAM * sm2_import_types(int arg0);

c_proto static const OSSL_PARAM * sm2_export_types(int arg0);

c_proto static const char * sm2_query_operation_name(int arg0);

c_proto static const char * curve_sm2_query_operation_name(int arg0);

c_proto static int sm2_validate(const void * arg0, int arg1, int arg2);

c_fn static const char * ec_query_operation_name(int operation_id) {
  switch (operation_id) {
  case 11:
    return "ECDH";
  case 12:
    return "ECDSA";
  }
  return ((void *)0);
}

c_fn static const char * sm2_query_operation_name(int operation_id) {
  switch (operation_id) {
  case 12:
    return "SM2";
  }
  return ((void *)0);
}

c_fn static const char * curve_sm2_query_operation_name(int operation_id) {
  switch (operation_id) {
  case 11:
    return "ECDH";
  }
  return ((void *)0);
}

c_fn static inline int key_to_params(const EC_KEY * eckey, OSSL_PARAM_BLD * tmpl, const EC_PARAMS * params, int include_private, unsigned char * * pub_key) {
  BIGNUM * x = ((void *)0);
  BIGNUM * y = ((void *)0);
  const BIGNUM * priv_key = ((void *)0);
  const EC_POINT * pub_point = ((void *)0);
  const EC_GROUP * ecg = ((void *)0);
  size_t pub_key_len = 0;
  int ret = 0;
  BN_CTX * bnctx = ((void *)0);
  if (eckey == ((void *)0) || (ecg = EC_KEY_get0_group(eckey)) == ((void *)0))
    return 0;
  priv_key = EC_KEY_get0_private_key(eckey);
  pub_point = EC_KEY_get0_public_key(eckey);
  if (pub_point != ((void *)0)) {
    OSSL_PARAM * p = ((void *)0);
    OSSL_PARAM * px = ((void *)0);
    OSSL_PARAM * py = ((void *)0);
    bnctx = BN_CTX_new_ex(ossl_ec_key_get_libctx(eckey));
    if (bnctx == ((void *)0))
      goto err;
    if (tmpl == ((void *)0) && params != ((void *)0)) {
      p = params->pub;
      px = params->pub_x;
      py = params->pub_y;
    }
    if (p != ((void *)0) || tmpl != ((void *)0)) {
      point_conversion_form_t format = EC_KEY_get_conv_form(eckey);
      if ((pub_key_len = EC_POINT_point2buf(ecg, pub_point, format, pub_key, bnctx)) == 0 || !ossl_param_build_set_octet_string(tmpl, p, OSSL_PKEY_PARAM_pub_key, *pub_key, pub_key_len))
        goto err;
    }
    if (px != ((void *)0) || py != ((void *)0)) {
      if (px != ((void *)0)) {
        x = BN_CTX_get(bnctx);
        if (x == ((void *)0))
          goto err;
      }
      if (py != ((void *)0)) {
        y = BN_CTX_get(bnctx);
        if (y == ((void *)0))
          goto err;
      }
      if (!EC_POINT_get_affine_coordinates(ecg, pub_point, x, y, bnctx))
        goto err;
      if (px != ((void *)0) && !ossl_param_build_set_bn(tmpl, px, OSSL_PKEY_PARAM_ec_pub_x, x))
        goto err;
      if (py != ((void *)0) && !ossl_param_build_set_bn(tmpl, py, OSSL_PKEY_PARAM_ec_pub_y, y))
        goto err;
    }
  }
  if (priv_key != ((void *)0) && include_private) {
    size_t sz;
    int ecbits;
    ecbits = EC_GROUP_order_bits(ecg);
    if (ecbits <= 0)
      goto err;
    sz = (ecbits + 7) / 8;
    if (!ossl_param_build_set_bn_pad(tmpl, params == ((void *)0) ? ((void *)0) : params->priv, OSSL_PKEY_PARAM_priv_key, priv_key, sz))
      goto err;
  }
  ret = 1;
  err:
  BN_CTX_free(bnctx);
  return ret;
}

c_fn static inline int otherparams_to_params(const EC_KEY * ec, OSSL_PARAM_BLD * tmpl, const EC_PARAMS * params) {
  int ecdh_cofactor_mode = 0;
  int group_check = 0;
  const char * name = ((void *)0);
  if (ec == ((void *)0))
    return 0;
  group_check = EC_KEY_get_flags(ec) & (8192 | 16384);
  name = ossl_ec_check_group_type_id2name(group_check);
  if (name != ((void *)0) && !ossl_param_build_set_utf8_string(tmpl, params == ((void *)0) ? ((void *)0) : params->group_check, OSSL_PKEY_PARAM_ec_group_check_type, name))
    return 0;
  if ((EC_KEY_get_enc_flags(ec) & 2) != 0 && !ossl_param_build_set_int(tmpl, params == ((void *)0) ? ((void *)0) : params->include_public, OSSL_PKEY_PARAM_ec_include_public, 0))
    return 0;
  ecdh_cofactor_mode = (EC_KEY_get_flags(ec) & 4096) ? 1 : 0;
  return ossl_param_build_set_int(tmpl, params == ((void *)0) ? ((void *)0) : params->use_cofactor, OSSL_PKEY_PARAM_use_cofactor_ecdh, ecdh_cofactor_mode);
}

c_fn static void * ec_newdata_ex(void * provctx, const OSSL_PARAM * params) {
  EC_KEY * eckey = ((void *)0);
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((provctx));
  if (!ossl_prov_is_running())
    return ((void *)0);
  const OSSL_PARAM * p = ((void *)0);
  if (params != ((void *)0))
    p = OSSL_PARAM_locate_const(params, "legacy-object");
  if (p != ((void *)0) && OSSL_PARAM_get_octet_ptr(p, (const void * *)&eckey, ((void *)0)) && eckey != ((void *)0)) {
    if (EC_GROUP_check_named_curve(EC_KEY_get0_group(eckey), 0, ((void *)0)) == 0)
      return ((void *)0);
    if (ossl_lib_ctx_get_concrete(ossl_ec_key_get_libctx(eckey)) != ossl_lib_ctx_get_concrete(libctx))
      eckey = ((void *)0);
    else
      if (!EC_KEY_up_ref(eckey))
        return ((void *)0);
  }
  if (eckey == ((void *)0))
    eckey = EC_KEY_new_ex(libctx, ((void *)0));
  return eckey;
}

c_fn static void * ec_newdata(void * provctx) {
  return ec_newdata_ex(provctx, ((void *)0));
}

c_fn static void * sm2_newdata(void * provctx) {
  if (!ossl_prov_is_running())
    return ((void *)0);
  return EC_KEY_new_by_curve_name_ex(ossl_prov_ctx_get0_libctx((provctx)), ((void *)0), 1172);
}

c_fn static void ec_freedata(void * keydata) {
  EC_KEY_free(keydata);
}

c_fn static int ec_has(const void * keydata, int selection) {
  const EC_KEY * ec = keydata;
  int ok = 1;
  if (!ossl_prov_is_running() || ec == ((void *)0))
    return 0;
  if ((selection & ((1 | 2) | (4 | 128))) == 0)
    return 1;
  if ((selection & 2) != 0)
    ok = ok && (EC_KEY_get0_public_key(ec) != ((void *)0));
  if ((selection & 1) != 0)
    ok = ok && (EC_KEY_get0_private_key(ec) != ((void *)0));
  if ((selection & 4) != 0)
    ok = ok && (EC_KEY_get0_group(ec) != ((void *)0));
  return ok;
}

c_fn static int ec_match(const void * keydata1, const void * keydata2, int selection) {
  const EC_KEY * ec1 = keydata1;
  const EC_KEY * ec2 = keydata2;
  const EC_GROUP * group_a = EC_KEY_get0_group(ec1);
  const EC_GROUP * group_b = EC_KEY_get0_group(ec2);
  BN_CTX * ctx = ((void *)0);
  int ok = 1;
  if (!ossl_prov_is_running())
    return 0;
  ctx = BN_CTX_new_ex(ossl_ec_key_get_libctx(ec1));
  if (ctx == ((void *)0))
    return 0;
  if ((selection & 4) != 0)
    ok = ok && group_a != ((void *)0) && group_b != ((void *)0) && EC_GROUP_cmp(group_a, group_b, ctx) == 0;
  if ((selection & (1 | 2)) != 0) {
    int key_checked = 0;
    if ((selection & 2) != 0) {
      const EC_POINT * pa = EC_KEY_get0_public_key(ec1);
      const EC_POINT * pb = EC_KEY_get0_public_key(ec2);
      if (pa != ((void *)0) && pb != ((void *)0)) {
        ok = ok && EC_POINT_cmp(group_b, pa, pb, ctx) == 0;
        key_checked = 1;
      }
    }
    if (!key_checked && (selection & 1) != 0) {
      const BIGNUM * pa = EC_KEY_get0_private_key(ec1);
      const BIGNUM * pb = EC_KEY_get0_private_key(ec2);
      if (pa != ((void *)0) && pb != ((void *)0)) {
        ok = ok && BN_cmp(pa, pb) == 0;
        key_checked = 1;
      }
    }
    ok = ok && key_checked;
  }
  BN_CTX_free(ctx);
  return ok;
}

c_fn static int common_check_sm2(const EC_KEY * ec, int sm2_wanted) {
  const EC_GROUP * ecg = ((void *)0);
  if ((ecg = EC_KEY_get0_group(ec)) == ((void *)0) || (sm2_wanted ^ (EC_GROUP_get_curve_name(ecg) == 1172)))
    return 0;
  return 1;
}

c_typedef int (*ec_import_decoder_fn)(const OSSL_PARAM *, EC_PARAMS *);

c_global static const ec_import_decoder_fn ec_import_decoders[16] = {
  ((void *)0), ec_imexport_types_1_decoder, ec_imexport_types_2_decoder, ec_imexport_types_3_decoder, ec_imexport_types_4_decoder, ec_imexport_types_5_decoder, ec_imexport_types_6_decoder, ec_imexport_types_7_decoder,
  ec_imexport_types_8_decoder, ec_imexport_types_9_decoder, ec_imexport_types_10_decoder, ec_imexport_types_11_decoder, ec_imexport_types_12_decoder, ec_imexport_types_13_decoder, ec_imexport_types_14_decoder, ec_imexport_types_15_decoder
};

c_fn static int ec_imexport_type_select(int selection) {
  int type_select = 0;
  if ((selection & 1) != 0)
    type_select += 1;
  if ((selection & 2) != 0)
    type_select += 2;
  if ((selection & 4) != 0)
    type_select += 4;
  if ((selection & 128) != 0)
    type_select += 8;
  return type_select;
}

c_fn static int common_import(void * keydata, int selection, const OSSL_PARAM * params, const ec_import_decoder_fn * decoders, int sm2_wanted) {
  EC_KEY * ec = keydata;
  EC_PARAMS p;
  int ok = 1;
  if (!ossl_prov_is_running() || ec == ((void *)0))
    return 0;
  if ((selection & 4) == 0)
    return 0;
  if (!decoders[ec_imexport_type_select(selection)](params, &p))
    return 0;
  ok = ok && ossl_ec_group_fromdata_parsed(ec, &p);
  if (!common_check_sm2(ec, sm2_wanted))
    return 0;
  if ((selection & (1 | 2)) != 0) {
    int include_private = selection & 1 ? 1 : 0;
    ok = ok && ossl_ec_key_fromdata_parsed(ec, &p, include_private);
  }
  if ((selection & 128) != 0)
    ok = ok && ossl_ec_key_otherparams_fromdata_parsed(ec, &p);
  return ok;
}

c_fn static int ec_import(void * keydata, int selection, const OSSL_PARAM * params) {
  return common_import(keydata, selection, params, ec_import_decoders, 0);
}

c_fn static int sm2_import(void * keydata, int selection, const OSSL_PARAM * params) {
  return common_import(keydata, selection, params, ec_import_decoders, 1);
}

c_fn static int ec_export(void * keydata, int selection, OSSL_CALLBACK * param_cb, void * cbarg) {
  EC_KEY * ec = keydata;
  OSSL_PARAM_BLD * tmpl = ((void *)0);
  OSSL_PARAM * params = ((void *)0);
  unsigned char * pub_key = ((void *)0);
  unsigned char * genbuf = ((void *)0);
  BN_CTX * bnctx = ((void *)0);
  int ok = 1;
  if (!ossl_prov_is_running() || ec == ((void *)0))
    return 0;
  if ((selection & 4) == 0)
    return 0;
  if ((selection & 1) != 0 && (selection & 2) == 0)
    return 0;
  if ((bnctx = BN_CTX_new_ex(ossl_ec_key_get_libctx(ec))) == ((void *)0))
    return 0;
  BN_CTX_start(bnctx);
  if ((tmpl = OSSL_PARAM_BLD_new()) == ((void *)0)) {
    ok = 0;
    goto end;
  }
  ok = ossl_ec_group_todata(EC_KEY_get0_group(ec), tmpl, ((void *)0), ossl_ec_key_get_libctx(ec), ossl_ec_key_get0_propq(ec), bnctx, &genbuf);
  if ((selection & (1 | 2)) != 0) {
    int include_private = selection & 1 ? 1 : 0;
    ok = ok && key_to_params(ec, tmpl, ((void *)0), include_private, &pub_key);
  }
  if ((selection & 128) != 0)
    ok = ok && otherparams_to_params(ec, tmpl, ((void *)0));
  if (!ok || (params = OSSL_PARAM_BLD_to_param(tmpl)) == ((void *)0)) {
    ok = 0;
    goto end;
  }
  ok = param_cb(params, cbarg);
  OSSL_PARAM_clear_free(params);
  end:
  OSSL_PARAM_BLD_free(tmpl);
  CRYPTO_free(pub_key, "providers/implementations/keymgmt/ec_kmgmt.c", 589);
  CRYPTO_free(genbuf, "providers/implementations/keymgmt/ec_kmgmt.c", 590);
  BN_CTX_end(bnctx);
  BN_CTX_free(bnctx);
  return ok;
}

c_global static const OSSL_PARAM *const ec_types[16] = {
  ((void *)0), ec_imexport_types_1_list, ec_imexport_types_2_list, ec_imexport_types_3_list, ec_imexport_types_4_list, ec_imexport_types_5_list, ec_imexport_types_6_list, ec_imexport_types_7_list,
  ec_imexport_types_8_list, ec_imexport_types_9_list, ec_imexport_types_10_list, ec_imexport_types_11_list, ec_imexport_types_12_list, ec_imexport_types_13_list, ec_imexport_types_14_list, ec_imexport_types_15_list
};

c_fn static const OSSL_PARAM * ec_import_types(int selection) {
  return ec_types[ec_imexport_type_select(selection)];
}

c_fn static const OSSL_PARAM * ec_export_types(int selection) {
  return ec_types[ec_imexport_type_select(selection)];
}

c_fn static const OSSL_PARAM * sm2_import_types(int selection) {
  return ec_types[ec_imexport_type_select(selection)];
}

c_fn static const OSSL_PARAM * sm2_export_types(int selection) {
  return ec_types[ec_imexport_type_select(selection)];
}

c_fn static int ec_get_ecm_params(const EC_GROUP * group, const EC_PARAMS * params) {
  int ret = 0;
  int m;
  unsigned int k1 = 0;
  unsigned int k2 = 0;
  unsigned int k3 = 0;
  int basis_nid;
  const char * basis_name = ((void *)0);
  int fid = EC_GROUP_get_field_type(group);
  if (fid != 407)
    return 1;
  basis_nid = EC_GROUP_get_basis_type(group);
  if (basis_nid == 682)
    basis_name = "tpBasis";
  else
    if (basis_nid == 683)
      basis_name = "ppBasis";
    else
      goto err;
  m = EC_GROUP_get_degree(group);
  if (!ossl_param_build_set_int(((void *)0), params->char2_m, OSSL_PKEY_PARAM_ec_char2_m, m) || !ossl_param_build_set_utf8_string(((void *)0), params->char2_type, OSSL_PKEY_PARAM_ec_char2_type, basis_name))
    goto err;
  if (basis_nid == 682) {
    if (!EC_GROUP_get_trinomial_basis(group, &k1) || !ossl_param_build_set_int(((void *)0), params->char2_tp, OSSL_PKEY_PARAM_ec_char2_tp_basis, (int)k1))
      goto err;
  } else {
    if (!EC_GROUP_get_pentanomial_basis(group, &k1, &k2, &k3) || !ossl_param_build_set_int(((void *)0), params->char2_k1, OSSL_PKEY_PARAM_ec_char2_pp_k1, (int)k1) || !ossl_param_build_set_int(((void *)0), params->char2_k2, OSSL_PKEY_PARAM_ec_char2_pp_k2, (int)k2) || !ossl_param_build_set_int(((void *)0), params->char2_k3, OSSL_PKEY_PARAM_ec_char2_pp_k3, (int)k3))
      goto err;
  }
  ret = 1;
  err:
  return ret;
}

c_fn static int common_get_params(void * key, OSSL_PARAM * params, int sm2) {
  int ret = 0;
  EC_KEY * eck = key;
  EC_PARAMS p;
  const EC_GROUP * ecg = ((void *)0);
  unsigned char * pub_key = ((void *)0);
  unsigned char * genbuf = ((void *)0);
  OSSL_LIB_CTX * libctx;
  const char * propq;
  BN_CTX * bnctx = ((void *)0);
  ecg = EC_KEY_get0_group(eck);
  if (ecg == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ec_kmgmt.c", 703, __func__), ERR_set_error)((57), (177), ((void *)0));
    return 0;
  }
  if (!(sm2 ? sm2_get_params_decoder(params, &p) : ec_get_params_decoder(params, &p)))
    return 0;
  libctx = ossl_ec_key_get_libctx(eck);
  propq = ossl_ec_key_get0_propq(eck);
  bnctx = BN_CTX_new_ex(libctx);
  if (bnctx == ((void *)0))
    return 0;
  BN_CTX_start(bnctx);
  if (p.maxsize != ((void *)0) && !OSSL_PARAM_set_int(p.maxsize, ECDSA_size(eck)))
    goto err;
  if (p.bits != ((void *)0) && !OSSL_PARAM_set_int(p.bits, EC_GROUP_order_bits(ecg)))
    goto err;
  if (p.field_degree != ((void *)0) && !OSSL_PARAM_set_int(p.field_degree, EC_GROUP_get_degree(ecg)))
    goto err;
  if (p.secbits != ((void *)0) && !OSSL_PARAM_set_int(p.secbits, EC_GROUP_security_bits(ecg)))
    goto err;
  if (p.seccat != ((void *)0))
    if (!OSSL_PARAM_set_int(p.seccat, 0))
      goto err;
  if (p.decoded != ((void *)0)) {
    int explicitparams = EC_KEY_decoded_from_explicit_params(eck);
    if (explicitparams < 0 || !OSSL_PARAM_set_int(p.decoded, explicitparams))
      goto err;
  }
  if (!sm2) {
    if (p.default_digest != ((void *)0) && !OSSL_PARAM_set_utf8_string(p.default_digest, "SHA256"))
      goto err;
  } else {
    if (p.default_digest != ((void *)0) && !OSSL_PARAM_set_utf8_string(p.default_digest, "SM3"))
      goto err;
  }
  if (!sm2 && p.use_cofactor != ((void *)0)) {
    int ecdh_cofactor_mode = 0;
    ecdh_cofactor_mode = (EC_KEY_get_flags(eck) & 4096) ? 1 : 0;
    if (!OSSL_PARAM_set_int(p.use_cofactor, ecdh_cofactor_mode))
      goto err;
  }
  if (p.encoded_pub != ((void *)0)) {
    const EC_POINT * ecp = EC_KEY_get0_public_key(key);
    if (ecp == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ec_kmgmt.c", 762, __func__), ERR_set_error)((57), (220), ((void *)0));
      goto err;
    }
    p.encoded_pub->return_size = EC_POINT_point2oct(ecg, ecp, POINT_CONVERSION_UNCOMPRESSED, p.encoded_pub->data, p.encoded_pub->data_size, bnctx);
    if (p.encoded_pub->return_size == 0)
      goto err;
  }
  ret = ec_get_ecm_params(ecg, &p) && ossl_ec_group_todata_parsed(ecg, ((void *)0), &p, libctx, propq, bnctx, &genbuf) && key_to_params(eck, ((void *)0), &p, 1, &pub_key) && otherparams_to_params(eck, ((void *)0), &p);
  err:
  CRYPTO_free(genbuf, "providers/implementations/keymgmt/ec_kmgmt.c", 782);
  CRYPTO_free(pub_key, "providers/implementations/keymgmt/ec_kmgmt.c", 783);
  BN_CTX_end(bnctx);
  BN_CTX_free(bnctx);
  return ret;
}

c_fn static int ec_get_params(void * key, OSSL_PARAM * params) {
  return common_get_params(key, params, 0);
}

c_fn static const OSSL_PARAM * ec_gettable_params(void * provctx) {
  return ec_get_params_list;
}

c_fn static const OSSL_PARAM * ec_settable_params(void * provctx) {
  return ec_set_params_list;
}

c_fn static int common_set_params(void * key, const EC_PARAMS * params) {
  EC_KEY * eck = key;
  if (key == ((void *)0))
    return 0;
  if (!ossl_ec_group_set_params_parsed((EC_GROUP *)EC_KEY_get0_group(key), params))
    return 0;
  if (params->encoded_pub != ((void *)0)) {
    BN_CTX * ctx = BN_CTX_new_ex(ossl_ec_key_get_libctx(key));
    int ret = 1;
    if (ctx == ((void *)0) || params->encoded_pub->data_type != 5 || !EC_KEY_oct2key(key, params->encoded_pub->data, params->encoded_pub->data_size, ctx))
      ret = 0;
    BN_CTX_free(ctx);
    if (!ret)
      return 0;
  }
  return ossl_ec_key_otherparams_fromdata_parsed(eck, params);
}

c_fn static int ec_set_params(void * key, const OSSL_PARAM * params) {
  EC_PARAMS p;
  if (key == ((void *)0))
    return 0;
  if (ossl_param_is_empty(params))
    return 1;
  if (!ec_set_params_decoder(params, &p))
    return 0;
  return common_set_params(key, &p);
}

c_fn static int sm2_get_params(void * key, OSSL_PARAM * params) {
  return common_get_params(key, params, 1);
}

c_fn static const OSSL_PARAM * sm2_gettable_params(void * provctx) {
  return sm2_get_params_list;
}

c_fn static const OSSL_PARAM * sm2_settable_params(void * provctx) {
  return sm2_set_params_list;
}

c_fn static int sm2_set_params(void * key, const OSSL_PARAM * params) {
  EC_PARAMS p;
  if (key == ((void *)0))
    return 0;
  if (ossl_param_is_empty(params))
    return 1;
  if (!sm2_set_params_decoder(params, &p))
    return 0;
  return common_set_params(key, &p);
}

c_fn static int sm2_validate(const void * keydata, int selection, int checktype) {
  const EC_KEY * eck = keydata;
  int ok = 1;
  BN_CTX * ctx = ((void *)0);
  if (!ossl_prov_is_running())
    return 0;
  if ((selection & ((1 | 2) | (4 | 128))) == 0)
    return 1;
  ctx = BN_CTX_new_ex(ossl_ec_key_get_libctx(eck));
  if (ctx == ((void *)0))
    return 0;
  if ((selection & 4) != 0)
    ok = ok && EC_GROUP_check(EC_KEY_get0_group(eck), ctx);
  if ((selection & 2) != 0) {
    if (checktype == 1)
      ok = ok && ossl_ec_key_public_check_quick(eck, ctx);
    else
      ok = ok && ossl_ec_key_public_check(eck, ctx);
  }
  if ((selection & 1) != 0)
    ok = ok && ossl_sm2_key_private_check(eck);
  if ((selection & (1 | 2)) == (1 | 2))
    ok = ok && ossl_ec_key_pairwise_check(eck, ctx);
  BN_CTX_free(ctx);
  return ok;
}

c_fn static int ec_validate(const void * keydata, int selection, int checktype) {
  const EC_KEY * eck = keydata;
  int ok = 1;
  BN_CTX * ctx = ((void *)0);
  if (!ossl_prov_is_running())
    return 0;
  if ((selection & ((1 | 2) | (4 | 128))) == 0)
    return 1;
  ctx = BN_CTX_new_ex(ossl_ec_key_get_libctx(eck));
  if (ctx == ((void *)0))
    return 0;
  if ((selection & 4) != 0) {
    int flags = EC_KEY_get_flags(eck);
    if ((flags & 8192) != 0)
      ok = ok && EC_GROUP_check_named_curve(EC_KEY_get0_group(eck), (flags & 16384) != 0, ctx) > 0;
    else
      ok = ok && EC_GROUP_check(EC_KEY_get0_group(eck), ctx);
  }
  if ((selection & 2) != 0) {
    if (checktype == 1)
      ok = ok && ossl_ec_key_public_check_quick(eck, ctx);
    else
      ok = ok && ossl_ec_key_public_check(eck, ctx);
  }
  if ((selection & 1) != 0)
    ok = ok && ossl_ec_key_private_check(eck);
  if ((selection & (1 | 2)) == (1 | 2))
    ok = ok && ossl_ec_key_pairwise_check(eck, ctx);
  BN_CTX_free(ctx);
  return ok;
}

c_struct ec_gen_ctx {
  OSSL_LIB_CTX * libctx;
  char * group_name;
  char * encoding;
  char * pt_format;
  char * group_check;
  char * field_type;
  BIGNUM * p;
  BIGNUM * a;
  BIGNUM * b;
  BIGNUM * order;
  BIGNUM * cofactor;
  unsigned char * gen;
  unsigned char * seed;
  size_t gen_len;
  size_t seed_len;
  int selection;
  int ecdh_mode;
  EC_GROUP * gen_group;
  unsigned char * dhkem_ikm;
  size_t dhkem_ikmlen;
};

c_fn static void * ec_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((provctx));
  struct ec_gen_ctx * gctx = ((void *)0);
  if (!ossl_prov_is_running() || (selection & (((1 | 2) | (4 | 128)))) == 0)
    return ((void *)0);
  if ((gctx = CRYPTO_zalloc((sizeof((*gctx))), "providers/implementations/keymgmt/ec_kmgmt.c", 982)) != ((void *)0)) {
    gctx->libctx = libctx;
    gctx->selection = selection;
    gctx->ecdh_mode = 0;
    if (!ec_gen_set_params(gctx, params)) {
      ec_gen_cleanup(gctx);
      gctx = ((void *)0);
    }
  }
  return gctx;
}

c_fn static void * sm2_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  struct ec_gen_ctx * gctx = ec_gen_init(provctx, selection, ((void *)0));
  if (gctx != ((void *)0)) {
    if (!sm2_gen_set_params(gctx, params))
      goto err;
    if (gctx->group_name != ((void *)0))
      return gctx;
    if ((gctx->group_name = CRYPTO_strdup("sm2", "providers/implementations/keymgmt/ec_kmgmt.c", 1007)) != ((void *)0))
      return gctx;
  }
  err:
  ec_gen_cleanup(gctx);
  return ((void *)0);
}

c_fn static int ec_gen_set_group(void * genctx, const EC_GROUP * src) {
  struct ec_gen_ctx * gctx = genctx;
  EC_GROUP * group;
  group = EC_GROUP_dup(src);
  if (group == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ec_kmgmt.c", 1024, __func__), ERR_set_error)((57), (176), ((void *)0));
    return 0;
  }
  EC_GROUP_free(gctx->gen_group);
  gctx->gen_group = group;
  return 1;
}

c_fn static int ec_gen_set_template(void * genctx, void * templ) {
  struct ec_gen_ctx * gctx = genctx;
  EC_KEY * ec = templ;
  const EC_GROUP * ec_group;
  if (!ossl_prov_is_running() || gctx == ((void *)0) || ec == ((void *)0))
    return 0;
  if ((ec_group = EC_KEY_get0_group(ec)) == ((void *)0))
    return 0;
  return ec_gen_set_group(gctx, ec_group);
}

c_fn static int ec_gen_set_params_parsed(struct ec_gen_ctx * gctx, const EC_PARAMS * p) {
  int ret = 0;
  if (gctx == ((void *)0) || p == ((void *)0))
    goto err;
  if (!1)
    goto err;
  if ((p->use_cofactor) != ((void *)0) && !OSSL_PARAM_get_int(p->use_cofactor, &gctx->ecdh_mode))
    goto err;
  ;
  if ((p->group_name) != ((void *)0)) {
    if ((p->group_name)->data_type != 4)
      goto err;
    CRYPTO_free(gctx->group_name, "providers/implementations/keymgmt/ec_kmgmt.c", 1091);
    gctx->group_name = CRYPTO_strdup((p->group_name)->data, "providers/implementations/keymgmt/ec_kmgmt.c", 1091);
    if (gctx->group_name == ((void *)0))
      goto err;
  }
  ;
  if ((p->field_type) != ((void *)0)) {
    if ((p->field_type)->data_type != 4)
      goto err;
    CRYPTO_free(gctx->field_type, "providers/implementations/keymgmt/ec_kmgmt.c", 1092);
    gctx->field_type = CRYPTO_strdup((p->field_type)->data, "providers/implementations/keymgmt/ec_kmgmt.c", 1092);
    if (gctx->field_type == ((void *)0))
      goto err;
  }
  ;
  if ((p->encoding) != ((void *)0)) {
    if ((p->encoding)->data_type != 4)
      goto err;
    CRYPTO_free(gctx->encoding, "providers/implementations/keymgmt/ec_kmgmt.c", 1093);
    gctx->encoding = CRYPTO_strdup((p->encoding)->data, "providers/implementations/keymgmt/ec_kmgmt.c", 1093);
    if (gctx->encoding == ((void *)0))
      goto err;
  }
  ;
  if ((p->pt_format) != ((void *)0)) {
    if ((p->pt_format)->data_type != 4)
      goto err;
    CRYPTO_free(gctx->pt_format, "providers/implementations/keymgmt/ec_kmgmt.c", 1094);
    gctx->pt_format = CRYPTO_strdup((p->pt_format)->data, "providers/implementations/keymgmt/ec_kmgmt.c", 1094);
    if (gctx->pt_format == ((void *)0))
      goto err;
  }
  ;
  if ((p->group_check) != ((void *)0)) {
    if ((p->group_check)->data_type != 4)
      goto err;
    CRYPTO_free(gctx->group_check, "providers/implementations/keymgmt/ec_kmgmt.c", 1095);
    gctx->group_check = CRYPTO_strdup((p->group_check)->data, "providers/implementations/keymgmt/ec_kmgmt.c", 1095);
    if (gctx->group_check == ((void *)0))
      goto err;
  }
  ;
  if ((p->p) != ((void *)0)) {
    if (gctx->p == ((void *)0))
      gctx->p = BN_new();
    if (gctx->p == ((void *)0) || !OSSL_PARAM_get_BN(p->p, &gctx->p))
      goto err;
  }
  ;
  if ((p->a) != ((void *)0)) {
    if (gctx->a == ((void *)0))
      gctx->a = BN_new();
    if (gctx->a == ((void *)0) || !OSSL_PARAM_get_BN(p->a, &gctx->a))
      goto err;
  }
  ;
  if ((p->b) != ((void *)0)) {
    if (gctx->b == ((void *)0))
      gctx->b = BN_new();
    if (gctx->b == ((void *)0) || !OSSL_PARAM_get_BN(p->b, &gctx->b))
      goto err;
  }
  ;
  if ((p->order) != ((void *)0)) {
    if (gctx->order == ((void *)0))
      gctx->order = BN_new();
    if (gctx->order == ((void *)0) || !OSSL_PARAM_get_BN(p->order, &gctx->order))
      goto err;
  }
  ;
  if ((p->cofactor) != ((void *)0)) {
    if (gctx->cofactor == ((void *)0))
      gctx->cofactor = BN_new();
    if (gctx->cofactor == ((void *)0) || !OSSL_PARAM_get_BN(p->cofactor, &gctx->cofactor))
      goto err;
  }
  ;
  if ((p->seed) != ((void *)0)) {
    if ((p->seed)->data_type != 5)
      goto err;
    CRYPTO_free(gctx->seed, "providers/implementations/keymgmt/ec_kmgmt.c", 1103);
    gctx->seed_len = (p->seed)->data_size;
    gctx->seed = CRYPTO_memdup(((p->seed)->data), (p->seed)->data_size, "providers/implementations/keymgmt/ec_kmgmt.c", 1103);
    if (gctx->seed == ((void *)0))
      goto err;
  }
  ;
  if ((p->generator) != ((void *)0)) {
    if ((p->generator)->data_type != 5)
      goto err;
    CRYPTO_free(gctx->gen, "providers/implementations/keymgmt/ec_kmgmt.c", 1104);
    gctx->gen_len = (p->generator)->data_size;
    gctx->gen = CRYPTO_memdup(((p->generator)->data), (p->generator)->data_size, "providers/implementations/keymgmt/ec_kmgmt.c", 1104);
    if (gctx->gen == ((void *)0))
      goto err;
  }
  ;
  if ((p->dhkem_ikm) != ((void *)0)) {
    if ((p->dhkem_ikm)->data_type != 5)
      goto err;
    CRYPTO_free(gctx->dhkem_ikm, "providers/implementations/keymgmt/ec_kmgmt.c", 1106);
    gctx->dhkem_ikmlen = (p->dhkem_ikm)->data_size;
    gctx->dhkem_ikm = CRYPTO_memdup(((p->dhkem_ikm)->data), (p->dhkem_ikm)->data_size, "providers/implementations/keymgmt/ec_kmgmt.c", 1106);
    if (gctx->dhkem_ikm == ((void *)0))
      goto err;
  }
  ;
  ret = 1;
  err:
  return ret;
}

c_fn static int ec_gen_set_params(void * genctx, const OSSL_PARAM * params) {
  EC_PARAMS p;
  if (!ec_gen_set_params_decoder(params, &p))
    return 0;
  return ec_gen_set_params_parsed(genctx, &p);
}

c_fn static int sm2_gen_set_params(void * genctx, const OSSL_PARAM * params) {
  EC_PARAMS p;
  if (!sm2_gen_set_params_decoder(params, &p))
    return 0;
  return ec_gen_set_params_parsed(genctx, &p);
}

c_fn static int ec_gen_set_group_from_params(struct ec_gen_ctx * gctx) {
  int ret = 0;
  OSSL_PARAM_BLD * bld;
  OSSL_PARAM * params = ((void *)0);
  EC_GROUP * group = ((void *)0);
  bld = OSSL_PARAM_BLD_new();
  if (bld == ((void *)0))
    return 0;
  if (gctx->encoding != ((void *)0) && !OSSL_PARAM_BLD_push_utf8_string(bld, OSSL_PKEY_PARAM_ec_encoding, gctx->encoding, 0))
    goto err;
  if (gctx->pt_format != ((void *)0) && !OSSL_PARAM_BLD_push_utf8_string(bld, OSSL_PKEY_PARAM_ec_point_conversion_format, gctx->pt_format, 0))
    goto err;
  if (gctx->group_name != ((void *)0)) {
    if (!OSSL_PARAM_BLD_push_utf8_string(bld, OSSL_PKEY_PARAM_group_name, gctx->group_name, 0))
      goto err;
    goto build;
  } else
    if (gctx->field_type != ((void *)0)) {
      if (!OSSL_PARAM_BLD_push_utf8_string(bld, OSSL_PKEY_PARAM_ec_field_type, gctx->field_type, 0))
        goto err;
    } else {
      goto err;
    }
  if (gctx->p == ((void *)0) || gctx->a == ((void *)0) || gctx->b == ((void *)0) || gctx->order == ((void *)0) || !OSSL_PARAM_BLD_push_BN(bld, OSSL_PKEY_PARAM_ec_p, gctx->p) || !OSSL_PARAM_BLD_push_BN(bld, OSSL_PKEY_PARAM_ec_a, gctx->a) || !OSSL_PARAM_BLD_push_BN(bld, OSSL_PKEY_PARAM_ec_b, gctx->b) || !OSSL_PARAM_BLD_push_BN(bld, OSSL_PKEY_PARAM_ec_order, gctx->order))
    goto err;
  if (gctx->cofactor != ((void *)0) && !OSSL_PARAM_BLD_push_BN(bld, OSSL_PKEY_PARAM_ec_cofactor, gctx->cofactor))
    goto err;
  if (gctx->seed != ((void *)0) && !OSSL_PARAM_BLD_push_octet_string(bld, OSSL_PKEY_PARAM_ec_seed, gctx->seed, gctx->seed_len))
    goto err;
  if (gctx->gen == ((void *)0) || !OSSL_PARAM_BLD_push_octet_string(bld, OSSL_PKEY_PARAM_ec_generator, gctx->gen, gctx->gen_len))
    goto err;
  build:
  params = OSSL_PARAM_BLD_to_param(bld);
  if (params == ((void *)0))
    goto err;
  group = EC_GROUP_new_from_params(params, gctx->libctx, ((void *)0));
  if (group == ((void *)0))
    goto err;
  EC_GROUP_free(gctx->gen_group);
  gctx->gen_group = group;
  ret = 1;
  err:
  OSSL_PARAM_free(params);
  OSSL_PARAM_BLD_free(bld);
  return ret;
}

c_fn static const OSSL_PARAM * ec_gen_settable_params(void * genctx, void * provctx) {
  return ec_gen_set_params_list;
}

c_fn static const OSSL_PARAM * sm2_gen_settable_params(void * genctx, void * provctx) {
  return sm2_gen_set_params_list;
}

c_fn static const OSSL_PARAM * ec_gen_gettable_params(void * genctx, void * provctx) {
  return ec_gen_get_params_list;
}

c_fn static int ec_gen_get_params(void * genctx, OSSL_PARAM * params) {
  struct ec_gen_ctx * gctx = genctx;
  EC_PARAMS p;
  if (gctx == ((void *)0) || !ec_gen_get_params_decoder(params, &p))
    return 0;
  if (!1)
    return 0;
  return 1;
}

c_fn static int ec_gen_assign_group(EC_KEY * ec, EC_GROUP * group) {
  if (group == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ec_kmgmt.c", 1251, __func__), ERR_set_error)((57), (177), ((void *)0));
    return 0;
  }
  return EC_KEY_set_group(ec, group) > 0;
}

c_fn static void * ec_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  struct ec_gen_ctx * gctx = genctx;
  EC_KEY * ec = ((void *)0);
  int ret = 0;
  if (!ossl_prov_is_running() || gctx == ((void *)0) || (ec = EC_KEY_new_ex(gctx->libctx, ((void *)0))) == ((void *)0))
    return ((void *)0);
  if (gctx->gen_group == ((void *)0)) {
    if (!ec_gen_set_group_from_params(gctx))
      goto err;
  } else {
    if (gctx->encoding != ((void *)0)) {
      int flags = ossl_ec_encoding_name2id(gctx->encoding);
      if (flags < 0)
        goto err;
      EC_GROUP_set_asn1_flag(gctx->gen_group, flags);
    }
    if (gctx->pt_format != ((void *)0)) {
      int format = ossl_ec_pt_format_name2id(gctx->pt_format);
      if (format < 0)
        goto err;
      EC_GROUP_set_point_conversion_form(gctx->gen_group, format);
    }
  }
  ret = ec_gen_assign_group(ec, gctx->gen_group);
  if ((gctx->selection & (1 | 2)) != 0) {
    EC_KEY_set_conv_form(ec, POINT_CONVERSION_UNCOMPRESSED);
    if (gctx->dhkem_ikm != ((void *)0) && gctx->dhkem_ikmlen != 0)
      ret = ret && ossl_ec_generate_key_dhkem(ec, gctx->dhkem_ikm, gctx->dhkem_ikmlen);
    else
      ret = ret && EC_KEY_generate_key(ec);
  }
  if (gctx->ecdh_mode != -1)
    ret = ret && ossl_ec_set_ecdh_cofactor_mode(ec, gctx->ecdh_mode);
  if (gctx->group_check != ((void *)0))
    ret = ret && ossl_ec_set_check_group_type_from_name(ec, gctx->group_check);
  if (ret > 0)
    return ec;
  err:
  EC_KEY_free(ec);
  return ((void *)0);
}

c_fn static void * sm2_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  struct ec_gen_ctx * gctx = genctx;
  EC_KEY * ec = ((void *)0);
  int ret = 1;
  if (gctx == ((void *)0) || (ec = EC_KEY_new_ex(gctx->libctx, ((void *)0))) == ((void *)0))
    return ((void *)0);
  if (gctx->gen_group == ((void *)0)) {
    if (!ec_gen_set_group_from_params(gctx))
      goto err;
  } else {
    if (gctx->encoding) {
      int flags = ossl_ec_encoding_name2id(gctx->encoding);
      if (flags < 0)
        goto err;
      EC_GROUP_set_asn1_flag(gctx->gen_group, flags);
    }
    if (gctx->pt_format != ((void *)0)) {
      int format = ossl_ec_pt_format_name2id(gctx->pt_format);
      if (format < 0)
        goto err;
      EC_GROUP_set_point_conversion_form(gctx->gen_group, format);
    }
  }
  ret = ec_gen_assign_group(ec, gctx->gen_group);
  if ((gctx->selection & (1 | 2)) != 0) {
    EC_KEY_set_conv_form(ec, POINT_CONVERSION_UNCOMPRESSED);
    ret = ret && EC_KEY_generate_key(ec);
  }
  if (ret)
    return ec;
  err:
  EC_KEY_free(ec);
  return ((void *)0);
}

c_fn static void ec_gen_cleanup(void * genctx) {
  struct ec_gen_ctx * gctx = genctx;
  if (gctx == ((void *)0))
    return;
  CRYPTO_clear_free(gctx->dhkem_ikm, gctx->dhkem_ikmlen, "providers/implementations/keymgmt/ec_kmgmt.c", 1408);
  EC_GROUP_free(gctx->gen_group);
  BN_free(gctx->p);
  BN_free(gctx->a);
  BN_free(gctx->b);
  BN_free(gctx->order);
  BN_free(gctx->cofactor);
  CRYPTO_free(gctx->group_name, "providers/implementations/keymgmt/ec_kmgmt.c", 1415);
  CRYPTO_free(gctx->field_type, "providers/implementations/keymgmt/ec_kmgmt.c", 1416);
  CRYPTO_free(gctx->pt_format, "providers/implementations/keymgmt/ec_kmgmt.c", 1417);
  CRYPTO_free(gctx->encoding, "providers/implementations/keymgmt/ec_kmgmt.c", 1418);
  CRYPTO_free(gctx->seed, "providers/implementations/keymgmt/ec_kmgmt.c", 1419);
  CRYPTO_free(gctx->gen, "providers/implementations/keymgmt/ec_kmgmt.c", 1420);
  CRYPTO_free(gctx->group_check, "providers/implementations/keymgmt/ec_kmgmt.c", 1421);
  CRYPTO_free(gctx, "providers/implementations/keymgmt/ec_kmgmt.c", 1422);
}

c_fn static void * common_load(const void * reference, size_t reference_sz, int sm2_wanted) {
  EC_KEY * ec = ((void *)0);
  if (ossl_prov_is_running() && reference_sz == (sizeof((ec)))) {
    ec = *(EC_KEY * *)reference;
    if (!common_check_sm2(ec, sm2_wanted))
      return ((void *)0);
    *(EC_KEY * *)reference = ((void *)0);
    return ec;
  }
  return ((void *)0);
}

c_fn static void * ec_load(const void * reference, size_t reference_sz) {
  return common_load(reference, reference_sz, 0);
}

c_fn static void * sm2_load(const void * reference, size_t reference_sz) {
  return common_load(reference, reference_sz, 1);
}

c_fn static void * ec_dup(const void * keydata_from, int selection) {
  if (ossl_prov_is_running())
    return ossl_ec_key_dup(keydata_from, selection);
  return ((void *)0);
}

c_global const OSSL_DISPATCH ossl_ec_keymgmt_functions[26] = {
  { 1, (void (*)(void))ec_newdata }, { 17, (void (*)(void))ec_newdata_ex }, { 2, (void (*)(void))ec_gen_init }, { 3, (void (*)(void))ec_gen_set_template }, { 4, (void (*)(void))ec_gen_set_params }, { 5, (void (*)(void))ec_gen_settable_params }, { 15, (void (*)(void))ec_gen_get_params }, { 16, (void (*)(void))ec_gen_gettable_params },
  { 6, (void (*)(void))ec_gen }, { 7, (void (*)(void))ec_gen_cleanup }, { 8, (void (*)(void))ec_load }, { 10, (void (*)(void))ec_freedata }, { 11, (void (*)(void))ec_get_params }, { 12, (void (*)(void))ec_gettable_params }, { 13, (void (*)(void))ec_set_params }, { 14, (void (*)(void))ec_settable_params },
  { 21, (void (*)(void))ec_has }, { 23, (void (*)(void))ec_match }, { 22, (void (*)(void))ec_validate }, { 40, (void (*)(void))ec_import }, { 41, (void (*)(void))ec_import_types }, { 42, (void (*)(void))ec_export }, { 43, (void (*)(void))ec_export_types }, { 20, (void (*)(void))ec_query_operation_name },
  { 44, (void (*)(void))ec_dup }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_sm2_keymgmt_functions[23] = {
  { 1, (void (*)(void))sm2_newdata }, { 2, (void (*)(void))sm2_gen_init }, { 3, (void (*)(void))ec_gen_set_template }, { 4, (void (*)(void))sm2_gen_set_params }, { 5, (void (*)(void))sm2_gen_settable_params }, { 6, (void (*)(void))sm2_gen }, { 7, (void (*)(void))ec_gen_cleanup }, { 8, (void (*)(void))sm2_load },
  { 10, (void (*)(void))ec_freedata }, { 11, (void (*)(void))sm2_get_params }, { 12, (void (*)(void))sm2_gettable_params }, { 13, (void (*)(void))sm2_set_params }, { 14, (void (*)(void))sm2_settable_params }, { 21, (void (*)(void))ec_has }, { 23, (void (*)(void))ec_match }, { 22, (void (*)(void))sm2_validate },
  { 40, (void (*)(void))sm2_import }, { 41, (void (*)(void))sm2_import_types }, { 42, (void (*)(void))ec_export }, { 43, (void (*)(void))sm2_export_types }, { 20, (void (*)(void))sm2_query_operation_name }, { 44, (void (*)(void))ec_dup }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_curve_sm2_keymgmt_functions[23] = {
  { 1, (void (*)(void))sm2_newdata }, { 2, (void (*)(void))sm2_gen_init }, { 3, (void (*)(void))ec_gen_set_template }, { 4, (void (*)(void))sm2_gen_set_params }, { 5, (void (*)(void))sm2_gen_settable_params }, { 6, (void (*)(void))sm2_gen }, { 7, (void (*)(void))ec_gen_cleanup }, { 8, (void (*)(void))sm2_load },
  { 10, (void (*)(void))ec_freedata }, { 11, (void (*)(void))sm2_get_params }, { 12, (void (*)(void))sm2_gettable_params }, { 13, (void (*)(void))sm2_set_params }, { 14, (void (*)(void))sm2_settable_params }, { 21, (void (*)(void))ec_has }, { 23, (void (*)(void))ec_match }, { 22, (void (*)(void))sm2_validate },
  { 40, (void (*)(void))sm2_import }, { 41, (void (*)(void))sm2_import_types }, { 42, (void (*)(void))ec_export }, { 43, (void (*)(void))sm2_export_types }, { 20, (void (*)(void))curve_sm2_query_operation_name }, { 44, (void (*)(void))ec_dup }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKeymgmt.EcKmgmt
