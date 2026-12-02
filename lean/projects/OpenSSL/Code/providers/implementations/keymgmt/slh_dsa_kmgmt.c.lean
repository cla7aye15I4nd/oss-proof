import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKeymgmt.SlhDsaKmgmt

open C99

c_tu_begin sourceTU "providers/implementations/keymgmt/slh_dsa_kmgmt.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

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

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_set_octet_string(OSSL_PARAM * p, const void * val, size_t len);

c_proto void OSSL_PARAM_clear_free(OSSL_PARAM * p);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_init_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_settable_params_fn(void *, void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_fn(void *, OSSL_CALLBACK *, void *);

c_typedef_fn void OSSL_FUNC_keymgmt_gen_cleanup_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_load_fn(const void *, size_t);

c_typedef_fn void OSSL_FUNC_keymgmt_free_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_get_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gettable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_has_fn(const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_validate_fn(const void *, int, int);

c_typedef_fn int OSSL_FUNC_keymgmt_match_fn(const void *, const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_import_types_fn(int);

c_typedef_fn int OSSL_FUNC_keymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_dup_fn(const void *, int);

c_global extern const char *const OSSL_PKEY_PARAM_bits;

c_global extern const char *const OSSL_PKEY_PARAM_mandatory_digest;

c_global extern const char *const OSSL_PKEY_PARAM_max_size;

c_global extern const char *const OSSL_PKEY_PARAM_priv_key;

c_global extern const char *const OSSL_PKEY_PARAM_properties;

c_global extern const char *const OSSL_PKEY_PARAM_pub_key;

c_global extern const char *const OSSL_PKEY_PARAM_security_bits;

c_global extern const char *const OSSL_PKEY_PARAM_security_category;

c_global extern const char *const OSSL_PKEY_PARAM_slh_dsa_seed;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

c_fwd struct slh_dsa_hash_ctx_st;

c_typedef struct slh_dsa_hash_ctx_st SLH_DSA_HASH_CTX;

c_fwd struct slh_dsa_key_st;

c_typedef struct slh_dsa_key_st SLH_DSA_KEY;

c_proto SLH_DSA_KEY * ossl_slh_dsa_key_new(OSSL_LIB_CTX * libctx, const char * propq, const char * alg);

c_proto void ossl_slh_dsa_key_free(SLH_DSA_KEY * key);

c_proto SLH_DSA_KEY * ossl_slh_dsa_key_dup(const SLH_DSA_KEY * src, int selection);

c_proto int ossl_slh_dsa_key_equal(const SLH_DSA_KEY * key1, const SLH_DSA_KEY * key2, int selection);

c_proto int ossl_slh_dsa_key_has(const SLH_DSA_KEY * key, int selection);

c_proto int ossl_slh_dsa_key_pairwise_check(const SLH_DSA_KEY * key);

c_proto int ossl_slh_dsa_key_fromdata(SLH_DSA_KEY * key, const OSSL_PARAM * pub, const OSSL_PARAM * param_priv, int include_private);

c_proto int ossl_slh_dsa_generate_key(SLH_DSA_HASH_CTX * ctx, SLH_DSA_KEY * out, OSSL_LIB_CTX * libctx, const uint8_t * entropy, size_t entropy_len);

c_proto const uint8_t * ossl_slh_dsa_key_get_pub(const SLH_DSA_KEY * key);

c_proto const uint8_t * ossl_slh_dsa_key_get_priv(const SLH_DSA_KEY * key);

c_proto size_t ossl_slh_dsa_key_get_pub_len(const SLH_DSA_KEY * key);

c_proto size_t ossl_slh_dsa_key_get_priv_len(const SLH_DSA_KEY * key);

c_proto size_t ossl_slh_dsa_key_get_n(const SLH_DSA_KEY * key);

c_proto int ossl_slh_dsa_key_get_security_category(const SLH_DSA_KEY * key);

c_proto size_t ossl_slh_dsa_key_get_sig_len(const SLH_DSA_KEY * key);

c_proto SLH_DSA_HASH_CTX * ossl_slh_dsa_hash_ctx_new(const SLH_DSA_KEY * key);

c_proto void ossl_slh_dsa_hash_ctx_free(SLH_DSA_HASH_CTX * ctx);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto int ossl_param_build_set_octet_string(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const unsigned char * data, size_t data_len);

c_proto int ossl_prov_is_running(void);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM slh_dsa_import_list[3] = { { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct slh_dsa_import_st {
  OSSL_PARAM * priv;
  OSSL_PARAM * pub;
};

c_pp "__attribute__((unused))"
c_fn static int slh_dsa_import_decoder(const OSSL_PARAM * p, struct slh_dsa_import_st * r) {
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
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/slh_dsa_kmgmt.inc", 68, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->priv = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/slh_dsa_kmgmt.inc", 80, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
c_global static const OSSL_PARAM slh_dsa_get_params_list[8] = { { (("bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("max-size")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-category")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("mandatory-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct slh_dsa_get_params_st {
  OSSL_PARAM * bits;
  OSSL_PARAM * mandgst;
  OSSL_PARAM * maxsize;
  OSSL_PARAM * priv;
  OSSL_PARAM * pub;
  OSSL_PARAM * secbits;
  OSSL_PARAM * seccat;
};

c_pp "__attribute__((unused))"
c_fn static int slh_dsa_get_params_decoder(const OSSL_PARAM * p, struct slh_dsa_get_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_bits ? 681 : s == OSSL_PKEY_PARAM_mandatory_digest ? 1356 : s == OSSL_PKEY_PARAM_max_size ? 3645 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : s == OSSL_PKEY_PARAM_security_bits ? 2439 : s == OSSL_PKEY_PARAM_security_category ? 1110 : -1) {
        default:
          break;
        case 681:
          goto ossl_pkey_param_bits;
        case 1356:
          goto ossl_pkey_param_mandatory_digest;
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
        }
      switch (s[0]) {
      default:
        break;
      case 'b':
        if (__builtin_expect(!!(strcmp("its", s + 1) == 0), 1)) {
          ossl_pkey_param_bits:
          if (__builtin_expect(!!(r->bits != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/slh_dsa_kmgmt.inc", 163, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bits = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        switch (s[1]) {
        default:
          break;
        case 'a':
          switch (s[2]) {
          default:
            break;
          case 'n':
            if (__builtin_expect(!!(strcmp("datory-digest", s + 3) == 0), 1)) {
              ossl_pkey_param_mandatory_digest:
              if (__builtin_expect(!!(r->mandgst != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/slh_dsa_kmgmt.inc", 183, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->mandgst = (OSSL_PARAM *)p;
            }
          break;
          case 'x':
            if (__builtin_expect(!!(strcmp("-size", s + 3) == 0), 1)) {
              ossl_pkey_param_max_size:
              if (__builtin_expect(!!(r->maxsize != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/slh_dsa_kmgmt.inc", 195, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->maxsize = (OSSL_PARAM *)p;
            }
          }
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
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/slh_dsa_kmgmt.inc", 213, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->priv = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/slh_dsa_kmgmt.inc", 225, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pub = (OSSL_PARAM *)p;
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
                              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/slh_dsa_kmgmt.inc", 274, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                            r->secbits = (OSSL_PARAM *)p;
                          }
                        break;
                        case 'c':
                          if (__builtin_expect(!!(strcmp("ategory", s + 10) == 0), 1)) {
                            ossl_pkey_param_security_category:
                            if (__builtin_expect(!!(r->seccat != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/slh_dsa_kmgmt.inc", 286, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM slh_dsa_gen_set_params_list[3] = { { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct slh_dsa_gen_set_params_st {
  OSSL_PARAM * propq;
  OSSL_PARAM * seed;
};

c_pp "__attribute__((unused))"
c_fn static int slh_dsa_gen_set_params_decoder(const OSSL_PARAM * p, struct slh_dsa_gen_set_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_properties ? 1599 : s == OSSL_PKEY_PARAM_slh_dsa_seed ? 953 : -1) {
        default:
          break;
        case 1599:
          goto ossl_pkey_param_properties;
        case 953:
          goto ossl_pkey_param_slh_dsa_seed;
        }
      switch (s[0]) {
      default:
        break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_pkey_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/slh_dsa_kmgmt.inc", 352, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_slh_dsa_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/slh_dsa_kmgmt.inc", 364, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void slh_dsa_free_key(void * arg0);

c_proto static int slh_dsa_has(const void * arg0, int arg1);

c_proto static int slh_dsa_match(const void * arg0, const void * arg1, int arg2);

c_proto static int slh_dsa_import(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static int slh_dsa_export(void * arg0, int arg1, OSSL_CALLBACK * arg2, void * arg3);

c_proto static const OSSL_PARAM * slh_dsa_imexport_types(int arg0);

c_proto static void * slh_dsa_load(const void * arg0, size_t arg1);

c_proto static int slh_dsa_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * slh_dsa_gettable_params(void * arg0);

c_proto static int slh_dsa_validate(const void * arg0, int arg1, int arg2);

c_proto static void * slh_dsa_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_gen_cleanup(void * arg0);

c_proto static int slh_dsa_gen_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * slh_dsa_gen_settable_params(void * arg0, void * arg1);

c_proto static void * slh_dsa_dup_key(const void * arg0, int arg1);

c_fn static int slh_dsa_self_check(OSSL_LIB_CTX * libctx) {
  if (!ossl_prov_is_running())
    return 0;
  return 1;
}

c_struct slh_dsa_gen_ctx {
  SLH_DSA_HASH_CTX * ctx;
  OSSL_LIB_CTX * libctx;
  char * propq;
  uint8_t entropy[96];
  size_t entropy_len;
};

c_fn static void * slh_dsa_new_key(void * provctx, const char * alg) {
  if (!slh_dsa_self_check(ossl_prov_ctx_get0_libctx((provctx))))
    return 0;
  return ossl_slh_dsa_key_new(ossl_prov_ctx_get0_libctx((provctx)), ((void *)0), alg);
}

c_fn static void slh_dsa_free_key(void * keydata) {
  ossl_slh_dsa_key_free((SLH_DSA_KEY *)keydata);
}

c_fn static void * slh_dsa_dup_key(const void * keydata_from, int selection) {
  if (ossl_prov_is_running())
    return ossl_slh_dsa_key_dup(keydata_from, selection);
  return ((void *)0);
}

c_fn static int slh_dsa_has(const void * keydata, int selection) {
  const SLH_DSA_KEY * key = keydata;
  if (!ossl_prov_is_running() || key == ((void *)0))
    return 0;
  if ((selection & ((1 | 2))) == 0)
    return 1;
  return ossl_slh_dsa_key_has(key, selection);
}

c_fn static int slh_dsa_match(const void * keydata1, const void * keydata2, int selection) {
  const SLH_DSA_KEY * key1 = keydata1;
  const SLH_DSA_KEY * key2 = keydata2;
  if (!ossl_prov_is_running())
    return 0;
  if (key1 == ((void *)0) || key2 == ((void *)0))
    return 0;
  return ossl_slh_dsa_key_equal(key1, key2, selection);
}

c_fn static int slh_dsa_validate(const void * key_data, int selection, int check_type) {
  const SLH_DSA_KEY * key = key_data;
  if (!slh_dsa_has(key, selection))
    return 0;
  if ((selection & (1 | 2)) == (1 | 2))
    return ossl_slh_dsa_key_pairwise_check(key);
  return 1;
}

c_fn static int slh_dsa_import(void * keydata, int selection, const OSSL_PARAM * params) {
  SLH_DSA_KEY * key = keydata;
  int include_priv;
  struct slh_dsa_import_st p;
  if (!ossl_prov_is_running() || key == ((void *)0) || !slh_dsa_import_decoder(params, &p))
    return 0;
  if (ossl_slh_dsa_key_has(key, 2)) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/slh_dsa_kmgmt.c", 139, __func__), ERR_set_error)(57, 266, "Keys are immutable once key material has been loaded or generated");
    return 0;
  }
  if ((selection & ((1 | 2))) == 0)
    return 0;
  include_priv = ((selection & 1) != 0);
  return ossl_slh_dsa_key_fromdata(key, p.pub, p.priv, include_priv);
}

c_fn static const OSSL_PARAM * slh_dsa_imexport_types(int selection) {
  if ((selection & ((1 | 2))) == 0)
    return ((void *)0);
  return slh_dsa_import_list;
}

c_fn static const OSSL_PARAM * slh_dsa_gettable_params(void * provctx) {
  return slh_dsa_get_params_list;
}

c_fn static int key_to_params(SLH_DSA_KEY * key, OSSL_PARAM_BLD * tmpl, int selection) {
  if (key == ((void *)0) || ossl_slh_dsa_key_get_pub(key) == ((void *)0))
    return 0;
  if (((selection & 1) != 0) && ossl_slh_dsa_key_get_priv(key) != ((void *)0))
    if (ossl_param_build_set_octet_string(tmpl, ((void *)0), OSSL_PKEY_PARAM_priv_key, ossl_slh_dsa_key_get_priv(key), ossl_slh_dsa_key_get_priv_len(key)) != 1)
      return 0;
  if ((selection & 2) == 0)
    return 1;
  return ossl_param_build_set_octet_string(tmpl, ((void *)0), OSSL_PKEY_PARAM_pub_key, ossl_slh_dsa_key_get_pub(key), ossl_slh_dsa_key_get_pub_len(key));
}

c_fn static int slh_dsa_get_params(void * keydata, OSSL_PARAM * params) {
  SLH_DSA_KEY * key = keydata;
  struct slh_dsa_get_params_st p;
  const uint8_t * pub;
  const uint8_t * priv;
  if (key == ((void *)0) || !slh_dsa_get_params_decoder(params, &p))
    return 0;
  if (p.bits != ((void *)0) && !OSSL_PARAM_set_size_t(p.bits, 8 * ossl_slh_dsa_key_get_pub_len(key)))
    return 0;
  if (p.secbits != ((void *)0) && !OSSL_PARAM_set_size_t(p.secbits, 8 * ossl_slh_dsa_key_get_n(key)))
    return 0;
  if (p.maxsize != ((void *)0) && !OSSL_PARAM_set_size_t(p.maxsize, ossl_slh_dsa_key_get_sig_len(key)))
    return 0;
  if (p.seccat != ((void *)0) && !OSSL_PARAM_set_int(p.seccat, ossl_slh_dsa_key_get_security_category(key)))
    return 0;
  priv = ossl_slh_dsa_key_get_priv(key);
  if (priv != ((void *)0)) {
    if (p.priv != ((void *)0) && !OSSL_PARAM_set_octet_string(p.priv, priv, ossl_slh_dsa_key_get_priv_len(key)))
      return 0;
  }
  pub = ossl_slh_dsa_key_get_pub(key);
  if (pub != ((void *)0)) {
    if (p.pub != ((void *)0) && !OSSL_PARAM_set_octet_string(p.pub, pub, ossl_slh_dsa_key_get_pub_len(key)))
      return 0;
  }
  if (p.mandgst != ((void *)0) && !OSSL_PARAM_set_utf8_string(p.mandgst, ""))
    return 0;
  return 1;
}

c_fn static int slh_dsa_export(void * keydata, int selection, OSSL_CALLBACK * param_cb, void * cbarg) {
  SLH_DSA_KEY * key = keydata;
  OSSL_PARAM_BLD * tmpl;
  OSSL_PARAM * params = ((void *)0);
  int ret = 0;
  if (!ossl_prov_is_running() || key == ((void *)0))
    return 0;
  if ((selection & (1 | 2)) == 0)
    return 0;
  tmpl = OSSL_PARAM_BLD_new();
  if (tmpl == ((void *)0))
    return 0;
  if (!key_to_params(key, tmpl, selection))
    goto err;
  params = OSSL_PARAM_BLD_to_param(tmpl);
  if (params == ((void *)0))
    goto err;
  ret = param_cb(params, cbarg);
  OSSL_PARAM_clear_free(params);
  err:
  OSSL_PARAM_BLD_free(tmpl);
  return ret;
}

c_fn static void * slh_dsa_load(const void * reference, size_t reference_sz) {
  SLH_DSA_KEY * key = ((void *)0);
  if (ossl_prov_is_running() && reference_sz == (sizeof((key)))) {
    key = *(SLH_DSA_KEY * *)reference;
    *(SLH_DSA_KEY * *)reference = ((void *)0);
    return key;
  }
  return ((void *)0);
}

c_fn static void * slh_dsa_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((provctx));
  struct slh_dsa_gen_ctx * gctx = ((void *)0);
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((gctx = CRYPTO_zalloc((sizeof((*gctx))), "providers/implementations/keymgmt/slh_dsa_kmgmt.c", 290)) != ((void *)0)) {
    gctx->libctx = libctx;
    if (!slh_dsa_gen_set_params(gctx, params)) {
      CRYPTO_free(gctx, "providers/implementations/keymgmt/slh_dsa_kmgmt.c", 293);
      gctx = ((void *)0);
    }
  }
  return gctx;
}

c_fn static void * slh_dsa_gen(void * genctx, const char * alg) {
  struct slh_dsa_gen_ctx * gctx = genctx;
  SLH_DSA_KEY * key = ((void *)0);
  SLH_DSA_HASH_CTX * ctx = ((void *)0);
  if (!slh_dsa_self_check(gctx->libctx))
    return ((void *)0);
  key = ossl_slh_dsa_key_new(gctx->libctx, gctx->propq, alg);
  if (key == ((void *)0))
    return ((void *)0);
  ctx = ossl_slh_dsa_hash_ctx_new(key);
  if (ctx == ((void *)0))
    goto err;
  if (!ossl_slh_dsa_generate_key(ctx, key, gctx->libctx, gctx->entropy, gctx->entropy_len))
    goto err;
  ossl_slh_dsa_hash_ctx_free(ctx);
  return key;
  err:
  ossl_slh_dsa_hash_ctx_free(ctx);
  ossl_slh_dsa_key_free(key);
  return ((void *)0);
}

c_fn static int slh_dsa_gen_set_params(void * genctx, const OSSL_PARAM * params) {
  struct slh_dsa_gen_ctx * gctx = genctx;
  struct slh_dsa_gen_set_params_st p;
  if (gctx == ((void *)0) || !slh_dsa_gen_set_params_decoder(params, &p))
    return 0;
  if (p.seed != ((void *)0)) {
    void * vp = gctx->entropy;
    size_t len = (sizeof((gctx->entropy)));
    if (!OSSL_PARAM_get_octet_string(p.seed, &vp, len, &(gctx->entropy_len))) {
      gctx->entropy_len = 0;
      return 0;
    }
  }
  if (p.propq != ((void *)0)) {
    if (p.propq->data_type != 4)
      return 0;
    CRYPTO_free(gctx->propq, "providers/implementations/keymgmt/slh_dsa_kmgmt.c", 416);
    gctx->propq = CRYPTO_strdup(p.propq->data, "providers/implementations/keymgmt/slh_dsa_kmgmt.c", 417);
    if (gctx->propq == ((void *)0))
      return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * slh_dsa_gen_settable_params(void * genctx, void * provctx) {
  return slh_dsa_gen_set_params_list;
}

c_fn static void slh_dsa_gen_cleanup(void * genctx) {
  struct slh_dsa_gen_ctx * gctx = genctx;
  if (gctx == ((void *)0))
    return;
  OPENSSL_cleanse(gctx->entropy, (sizeof((gctx->entropy))));
  CRYPTO_free(gctx->propq, "providers/implementations/keymgmt/slh_dsa_kmgmt.c", 438);
  CRYPTO_free(gctx, "providers/implementations/keymgmt/slh_dsa_kmgmt.c", 439);
}

c_proto static void * slh_dsa_sha2_128s_new_key(void * arg0);

c_proto static void * slh_dsa_sha2_128s_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_fn static void * slh_dsa_sha2_128s_new_key(void * provctx) {
  return slh_dsa_new_key(provctx, "SLH-DSA-SHA2-128s");
}

c_fn static void * slh_dsa_sha2_128s_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  return slh_dsa_gen(genctx, "SLH-DSA-SHA2-128s");
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_keymgmt_functions[19] = {
  { 1, (void (*)(void))slh_dsa_sha2_128s_new_key }, { 10, (void (*)(void))slh_dsa_free_key }, { 44, (void (*)(void))slh_dsa_dup_key }, { 21, (void (*)(void))slh_dsa_has }, { 23, (void (*)(void))slh_dsa_match }, { 40, (void (*)(void))slh_dsa_import }, { 41, (void (*)(void))slh_dsa_imexport_types }, { 42, (void (*)(void))slh_dsa_export },
  { 43, (void (*)(void))slh_dsa_imexport_types }, { 8, (void (*)(void))slh_dsa_load }, { 11, (void (*)(void))slh_dsa_get_params }, { 12, (void (*)(void))slh_dsa_gettable_params }, { 22, (void (*)(void))slh_dsa_validate }, { 2, (void (*)(void))slh_dsa_gen_init }, { 6, (void (*)(void))slh_dsa_sha2_128s_gen }, { 7, (void (*)(void))slh_dsa_gen_cleanup },
  { 4, (void (*)(void))slh_dsa_gen_set_params }, { 5, (void (*)(void))slh_dsa_gen_settable_params }, { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_128f_new_key(void * arg0);

c_proto static void * slh_dsa_sha2_128f_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_fn static void * slh_dsa_sha2_128f_new_key(void * provctx) {
  return slh_dsa_new_key(provctx, "SLH-DSA-SHA2-128f");
}

c_fn static void * slh_dsa_sha2_128f_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  return slh_dsa_gen(genctx, "SLH-DSA-SHA2-128f");
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_keymgmt_functions[19] = {
  { 1, (void (*)(void))slh_dsa_sha2_128f_new_key }, { 10, (void (*)(void))slh_dsa_free_key }, { 44, (void (*)(void))slh_dsa_dup_key }, { 21, (void (*)(void))slh_dsa_has }, { 23, (void (*)(void))slh_dsa_match }, { 40, (void (*)(void))slh_dsa_import }, { 41, (void (*)(void))slh_dsa_imexport_types }, { 42, (void (*)(void))slh_dsa_export },
  { 43, (void (*)(void))slh_dsa_imexport_types }, { 8, (void (*)(void))slh_dsa_load }, { 11, (void (*)(void))slh_dsa_get_params }, { 12, (void (*)(void))slh_dsa_gettable_params }, { 22, (void (*)(void))slh_dsa_validate }, { 2, (void (*)(void))slh_dsa_gen_init }, { 6, (void (*)(void))slh_dsa_sha2_128f_gen }, { 7, (void (*)(void))slh_dsa_gen_cleanup },
  { 4, (void (*)(void))slh_dsa_gen_set_params }, { 5, (void (*)(void))slh_dsa_gen_settable_params }, { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_192s_new_key(void * arg0);

c_proto static void * slh_dsa_sha2_192s_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_fn static void * slh_dsa_sha2_192s_new_key(void * provctx) {
  return slh_dsa_new_key(provctx, "SLH-DSA-SHA2-192s");
}

c_fn static void * slh_dsa_sha2_192s_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  return slh_dsa_gen(genctx, "SLH-DSA-SHA2-192s");
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_keymgmt_functions[19] = {
  { 1, (void (*)(void))slh_dsa_sha2_192s_new_key }, { 10, (void (*)(void))slh_dsa_free_key }, { 44, (void (*)(void))slh_dsa_dup_key }, { 21, (void (*)(void))slh_dsa_has }, { 23, (void (*)(void))slh_dsa_match }, { 40, (void (*)(void))slh_dsa_import }, { 41, (void (*)(void))slh_dsa_imexport_types }, { 42, (void (*)(void))slh_dsa_export },
  { 43, (void (*)(void))slh_dsa_imexport_types }, { 8, (void (*)(void))slh_dsa_load }, { 11, (void (*)(void))slh_dsa_get_params }, { 12, (void (*)(void))slh_dsa_gettable_params }, { 22, (void (*)(void))slh_dsa_validate }, { 2, (void (*)(void))slh_dsa_gen_init }, { 6, (void (*)(void))slh_dsa_sha2_192s_gen }, { 7, (void (*)(void))slh_dsa_gen_cleanup },
  { 4, (void (*)(void))slh_dsa_gen_set_params }, { 5, (void (*)(void))slh_dsa_gen_settable_params }, { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_192f_new_key(void * arg0);

c_proto static void * slh_dsa_sha2_192f_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_fn static void * slh_dsa_sha2_192f_new_key(void * provctx) {
  return slh_dsa_new_key(provctx, "SLH-DSA-SHA2-192f");
}

c_fn static void * slh_dsa_sha2_192f_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  return slh_dsa_gen(genctx, "SLH-DSA-SHA2-192f");
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_keymgmt_functions[19] = {
  { 1, (void (*)(void))slh_dsa_sha2_192f_new_key }, { 10, (void (*)(void))slh_dsa_free_key }, { 44, (void (*)(void))slh_dsa_dup_key }, { 21, (void (*)(void))slh_dsa_has }, { 23, (void (*)(void))slh_dsa_match }, { 40, (void (*)(void))slh_dsa_import }, { 41, (void (*)(void))slh_dsa_imexport_types }, { 42, (void (*)(void))slh_dsa_export },
  { 43, (void (*)(void))slh_dsa_imexport_types }, { 8, (void (*)(void))slh_dsa_load }, { 11, (void (*)(void))slh_dsa_get_params }, { 12, (void (*)(void))slh_dsa_gettable_params }, { 22, (void (*)(void))slh_dsa_validate }, { 2, (void (*)(void))slh_dsa_gen_init }, { 6, (void (*)(void))slh_dsa_sha2_192f_gen }, { 7, (void (*)(void))slh_dsa_gen_cleanup },
  { 4, (void (*)(void))slh_dsa_gen_set_params }, { 5, (void (*)(void))slh_dsa_gen_settable_params }, { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_256s_new_key(void * arg0);

c_proto static void * slh_dsa_sha2_256s_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_fn static void * slh_dsa_sha2_256s_new_key(void * provctx) {
  return slh_dsa_new_key(provctx, "SLH-DSA-SHA2-256s");
}

c_fn static void * slh_dsa_sha2_256s_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  return slh_dsa_gen(genctx, "SLH-DSA-SHA2-256s");
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_keymgmt_functions[19] = {
  { 1, (void (*)(void))slh_dsa_sha2_256s_new_key }, { 10, (void (*)(void))slh_dsa_free_key }, { 44, (void (*)(void))slh_dsa_dup_key }, { 21, (void (*)(void))slh_dsa_has }, { 23, (void (*)(void))slh_dsa_match }, { 40, (void (*)(void))slh_dsa_import }, { 41, (void (*)(void))slh_dsa_imexport_types }, { 42, (void (*)(void))slh_dsa_export },
  { 43, (void (*)(void))slh_dsa_imexport_types }, { 8, (void (*)(void))slh_dsa_load }, { 11, (void (*)(void))slh_dsa_get_params }, { 12, (void (*)(void))slh_dsa_gettable_params }, { 22, (void (*)(void))slh_dsa_validate }, { 2, (void (*)(void))slh_dsa_gen_init }, { 6, (void (*)(void))slh_dsa_sha2_256s_gen }, { 7, (void (*)(void))slh_dsa_gen_cleanup },
  { 4, (void (*)(void))slh_dsa_gen_set_params }, { 5, (void (*)(void))slh_dsa_gen_settable_params }, { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_256f_new_key(void * arg0);

c_proto static void * slh_dsa_sha2_256f_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_fn static void * slh_dsa_sha2_256f_new_key(void * provctx) {
  return slh_dsa_new_key(provctx, "SLH-DSA-SHA2-256f");
}

c_fn static void * slh_dsa_sha2_256f_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  return slh_dsa_gen(genctx, "SLH-DSA-SHA2-256f");
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_keymgmt_functions[19] = {
  { 1, (void (*)(void))slh_dsa_sha2_256f_new_key }, { 10, (void (*)(void))slh_dsa_free_key }, { 44, (void (*)(void))slh_dsa_dup_key }, { 21, (void (*)(void))slh_dsa_has }, { 23, (void (*)(void))slh_dsa_match }, { 40, (void (*)(void))slh_dsa_import }, { 41, (void (*)(void))slh_dsa_imexport_types }, { 42, (void (*)(void))slh_dsa_export },
  { 43, (void (*)(void))slh_dsa_imexport_types }, { 8, (void (*)(void))slh_dsa_load }, { 11, (void (*)(void))slh_dsa_get_params }, { 12, (void (*)(void))slh_dsa_gettable_params }, { 22, (void (*)(void))slh_dsa_validate }, { 2, (void (*)(void))slh_dsa_gen_init }, { 6, (void (*)(void))slh_dsa_sha2_256f_gen }, { 7, (void (*)(void))slh_dsa_gen_cleanup },
  { 4, (void (*)(void))slh_dsa_gen_set_params }, { 5, (void (*)(void))slh_dsa_gen_settable_params }, { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_128s_new_key(void * arg0);

c_proto static void * slh_dsa_shake_128s_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_fn static void * slh_dsa_shake_128s_new_key(void * provctx) {
  return slh_dsa_new_key(provctx, "SLH-DSA-SHAKE-128s");
}

c_fn static void * slh_dsa_shake_128s_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  return slh_dsa_gen(genctx, "SLH-DSA-SHAKE-128s");
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_128s_keymgmt_functions[19] = {
  { 1, (void (*)(void))slh_dsa_shake_128s_new_key }, { 10, (void (*)(void))slh_dsa_free_key }, { 44, (void (*)(void))slh_dsa_dup_key }, { 21, (void (*)(void))slh_dsa_has }, { 23, (void (*)(void))slh_dsa_match }, { 40, (void (*)(void))slh_dsa_import }, { 41, (void (*)(void))slh_dsa_imexport_types }, { 42, (void (*)(void))slh_dsa_export },
  { 43, (void (*)(void))slh_dsa_imexport_types }, { 8, (void (*)(void))slh_dsa_load }, { 11, (void (*)(void))slh_dsa_get_params }, { 12, (void (*)(void))slh_dsa_gettable_params }, { 22, (void (*)(void))slh_dsa_validate }, { 2, (void (*)(void))slh_dsa_gen_init }, { 6, (void (*)(void))slh_dsa_shake_128s_gen }, { 7, (void (*)(void))slh_dsa_gen_cleanup },
  { 4, (void (*)(void))slh_dsa_gen_set_params }, { 5, (void (*)(void))slh_dsa_gen_settable_params }, { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_128f_new_key(void * arg0);

c_proto static void * slh_dsa_shake_128f_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_fn static void * slh_dsa_shake_128f_new_key(void * provctx) {
  return slh_dsa_new_key(provctx, "SLH-DSA-SHAKE-128f");
}

c_fn static void * slh_dsa_shake_128f_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  return slh_dsa_gen(genctx, "SLH-DSA-SHAKE-128f");
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_128f_keymgmt_functions[19] = {
  { 1, (void (*)(void))slh_dsa_shake_128f_new_key }, { 10, (void (*)(void))slh_dsa_free_key }, { 44, (void (*)(void))slh_dsa_dup_key }, { 21, (void (*)(void))slh_dsa_has }, { 23, (void (*)(void))slh_dsa_match }, { 40, (void (*)(void))slh_dsa_import }, { 41, (void (*)(void))slh_dsa_imexport_types }, { 42, (void (*)(void))slh_dsa_export },
  { 43, (void (*)(void))slh_dsa_imexport_types }, { 8, (void (*)(void))slh_dsa_load }, { 11, (void (*)(void))slh_dsa_get_params }, { 12, (void (*)(void))slh_dsa_gettable_params }, { 22, (void (*)(void))slh_dsa_validate }, { 2, (void (*)(void))slh_dsa_gen_init }, { 6, (void (*)(void))slh_dsa_shake_128f_gen }, { 7, (void (*)(void))slh_dsa_gen_cleanup },
  { 4, (void (*)(void))slh_dsa_gen_set_params }, { 5, (void (*)(void))slh_dsa_gen_settable_params }, { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_192s_new_key(void * arg0);

c_proto static void * slh_dsa_shake_192s_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_fn static void * slh_dsa_shake_192s_new_key(void * provctx) {
  return slh_dsa_new_key(provctx, "SLH-DSA-SHAKE-192s");
}

c_fn static void * slh_dsa_shake_192s_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  return slh_dsa_gen(genctx, "SLH-DSA-SHAKE-192s");
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_192s_keymgmt_functions[19] = {
  { 1, (void (*)(void))slh_dsa_shake_192s_new_key }, { 10, (void (*)(void))slh_dsa_free_key }, { 44, (void (*)(void))slh_dsa_dup_key }, { 21, (void (*)(void))slh_dsa_has }, { 23, (void (*)(void))slh_dsa_match }, { 40, (void (*)(void))slh_dsa_import }, { 41, (void (*)(void))slh_dsa_imexport_types }, { 42, (void (*)(void))slh_dsa_export },
  { 43, (void (*)(void))slh_dsa_imexport_types }, { 8, (void (*)(void))slh_dsa_load }, { 11, (void (*)(void))slh_dsa_get_params }, { 12, (void (*)(void))slh_dsa_gettable_params }, { 22, (void (*)(void))slh_dsa_validate }, { 2, (void (*)(void))slh_dsa_gen_init }, { 6, (void (*)(void))slh_dsa_shake_192s_gen }, { 7, (void (*)(void))slh_dsa_gen_cleanup },
  { 4, (void (*)(void))slh_dsa_gen_set_params }, { 5, (void (*)(void))slh_dsa_gen_settable_params }, { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_192f_new_key(void * arg0);

c_proto static void * slh_dsa_shake_192f_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_fn static void * slh_dsa_shake_192f_new_key(void * provctx) {
  return slh_dsa_new_key(provctx, "SLH-DSA-SHAKE-192f");
}

c_fn static void * slh_dsa_shake_192f_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  return slh_dsa_gen(genctx, "SLH-DSA-SHAKE-192f");
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_192f_keymgmt_functions[19] = {
  { 1, (void (*)(void))slh_dsa_shake_192f_new_key }, { 10, (void (*)(void))slh_dsa_free_key }, { 44, (void (*)(void))slh_dsa_dup_key }, { 21, (void (*)(void))slh_dsa_has }, { 23, (void (*)(void))slh_dsa_match }, { 40, (void (*)(void))slh_dsa_import }, { 41, (void (*)(void))slh_dsa_imexport_types }, { 42, (void (*)(void))slh_dsa_export },
  { 43, (void (*)(void))slh_dsa_imexport_types }, { 8, (void (*)(void))slh_dsa_load }, { 11, (void (*)(void))slh_dsa_get_params }, { 12, (void (*)(void))slh_dsa_gettable_params }, { 22, (void (*)(void))slh_dsa_validate }, { 2, (void (*)(void))slh_dsa_gen_init }, { 6, (void (*)(void))slh_dsa_shake_192f_gen }, { 7, (void (*)(void))slh_dsa_gen_cleanup },
  { 4, (void (*)(void))slh_dsa_gen_set_params }, { 5, (void (*)(void))slh_dsa_gen_settable_params }, { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_256s_new_key(void * arg0);

c_proto static void * slh_dsa_shake_256s_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_fn static void * slh_dsa_shake_256s_new_key(void * provctx) {
  return slh_dsa_new_key(provctx, "SLH-DSA-SHAKE-256s");
}

c_fn static void * slh_dsa_shake_256s_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  return slh_dsa_gen(genctx, "SLH-DSA-SHAKE-256s");
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_256s_keymgmt_functions[19] = {
  { 1, (void (*)(void))slh_dsa_shake_256s_new_key }, { 10, (void (*)(void))slh_dsa_free_key }, { 44, (void (*)(void))slh_dsa_dup_key }, { 21, (void (*)(void))slh_dsa_has }, { 23, (void (*)(void))slh_dsa_match }, { 40, (void (*)(void))slh_dsa_import }, { 41, (void (*)(void))slh_dsa_imexport_types }, { 42, (void (*)(void))slh_dsa_export },
  { 43, (void (*)(void))slh_dsa_imexport_types }, { 8, (void (*)(void))slh_dsa_load }, { 11, (void (*)(void))slh_dsa_get_params }, { 12, (void (*)(void))slh_dsa_gettable_params }, { 22, (void (*)(void))slh_dsa_validate }, { 2, (void (*)(void))slh_dsa_gen_init }, { 6, (void (*)(void))slh_dsa_shake_256s_gen }, { 7, (void (*)(void))slh_dsa_gen_cleanup },
  { 4, (void (*)(void))slh_dsa_gen_set_params }, { 5, (void (*)(void))slh_dsa_gen_settable_params }, { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_256f_new_key(void * arg0);

c_proto static void * slh_dsa_shake_256f_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_fn static void * slh_dsa_shake_256f_new_key(void * provctx) {
  return slh_dsa_new_key(provctx, "SLH-DSA-SHAKE-256f");
}

c_fn static void * slh_dsa_shake_256f_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  return slh_dsa_gen(genctx, "SLH-DSA-SHAKE-256f");
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_256f_keymgmt_functions[19] = {
  { 1, (void (*)(void))slh_dsa_shake_256f_new_key }, { 10, (void (*)(void))slh_dsa_free_key }, { 44, (void (*)(void))slh_dsa_dup_key }, { 21, (void (*)(void))slh_dsa_has }, { 23, (void (*)(void))slh_dsa_match }, { 40, (void (*)(void))slh_dsa_import }, { 41, (void (*)(void))slh_dsa_imexport_types }, { 42, (void (*)(void))slh_dsa_export },
  { 43, (void (*)(void))slh_dsa_imexport_types }, { 8, (void (*)(void))slh_dsa_load }, { 11, (void (*)(void))slh_dsa_get_params }, { 12, (void (*)(void))slh_dsa_gettable_params }, { 22, (void (*)(void))slh_dsa_validate }, { 2, (void (*)(void))slh_dsa_gen_init }, { 6, (void (*)(void))slh_dsa_shake_256f_gen }, { 7, (void (*)(void))slh_dsa_gen_cleanup },
  { 4, (void (*)(void))slh_dsa_gen_set_params }, { 5, (void (*)(void))slh_dsa_gen_settable_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKeymgmt.SlhDsaKmgmt
