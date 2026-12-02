import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKeymgmt.MlDsaKmgmt

open C99

c_tu_begin sourceTU "providers/implementations/keymgmt/ml_dsa_kmgmt.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_get_utf8_string(const OSSL_PARAM * p, char * * val, size_t max_len);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_set_octet_string(OSSL_PARAM * p, const void * val, size_t len);

c_proto int OSSL_PARAM_get_octet_string_ptr(const OSSL_PARAM * p, const void * * val, size_t * used_len);

c_typedef void (*OSSL_FUNC)(void);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_init_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_settable_params_fn(void *, void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_fn(void *, OSSL_CALLBACK *, void *);

c_typedef_fn void OSSL_FUNC_keymgmt_gen_cleanup_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_load_fn(const void *, size_t);

c_typedef_fn void OSSL_FUNC_keymgmt_free_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gettable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_has_fn(const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_validate_fn(const void *, int, int);

c_typedef_fn int OSSL_FUNC_keymgmt_match_fn(const void *, const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_import_types_fn(int);

c_typedef_fn int OSSL_FUNC_keymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_export_types_fn(int);

c_typedef_fn void * OSSL_FUNC_keymgmt_dup_fn(const void *, int);

c_global extern const char *const OSSL_PKEY_PARAM_bits;

c_global extern const char *const OSSL_PKEY_PARAM_mandatory_digest;

c_global extern const char *const OSSL_PKEY_PARAM_max_size;

c_global extern const char *const OSSL_PKEY_PARAM_ml_dsa_prefer_seed;

c_global extern const char *const OSSL_PKEY_PARAM_ml_dsa_retain_seed;

c_global extern const char *const OSSL_PKEY_PARAM_ml_dsa_seed;

c_global extern const char *const OSSL_PKEY_PARAM_priv_key;

c_global extern const char *const OSSL_PKEY_PARAM_properties;

c_global extern const char *const OSSL_PKEY_PARAM_pub_key;

c_global extern const char *const OSSL_PKEY_PARAM_security_bits;

c_global extern const char *const OSSL_PKEY_PARAM_security_category;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_struct ml_dsa_params_st {
  const char * alg;
  int evp_type;
  int tau;
  int bit_strength;
  int gamma1;
  int gamma2;
  size_t k;
  size_t l;
  int eta;
  int beta;
  int omega;
  int security_category;
  size_t sk_len;
  size_t pk_len;
  size_t sig_len;
};

c_typedef struct ml_dsa_params_st ML_DSA_PARAMS;

c_fwd struct ml_dsa_key_st;

c_typedef struct ml_dsa_key_st ML_DSA_KEY;

c_proto const ML_DSA_PARAMS * ossl_ml_dsa_key_params(const ML_DSA_KEY * key);

c_proto ML_DSA_KEY * ossl_ml_dsa_key_new(OSSL_LIB_CTX * libctx, const char * propq, int evp_type);

c_proto void ossl_ml_dsa_key_reset(ML_DSA_KEY * key);

c_proto int ossl_ml_dsa_key_fetch_digests(ML_DSA_KEY * key, const char * propq);

c_proto void ossl_ml_dsa_key_free(ML_DSA_KEY * key);

c_proto ML_DSA_KEY * ossl_ml_dsa_key_dup(const ML_DSA_KEY * src, int selection);

c_proto int ossl_ml_dsa_key_equal(const ML_DSA_KEY * key1, const ML_DSA_KEY * key2, int selection);

c_proto int ossl_ml_dsa_key_has(const ML_DSA_KEY * key, int selection);

c_proto int ossl_ml_dsa_key_pairwise_check(const ML_DSA_KEY * key);

c_proto int ossl_ml_dsa_generate_key(ML_DSA_KEY * out);

c_proto const uint8_t * ossl_ml_dsa_key_get_pub(const ML_DSA_KEY * key);

c_proto size_t ossl_ml_dsa_key_get_pub_len(const ML_DSA_KEY * key);

c_proto const uint8_t * ossl_ml_dsa_key_get_priv(const ML_DSA_KEY * key);

c_proto size_t ossl_ml_dsa_key_get_priv_len(const ML_DSA_KEY * key);

c_proto const uint8_t * ossl_ml_dsa_key_get_seed(const ML_DSA_KEY * key);

c_proto int ossl_ml_dsa_key_get_prov_flags(const ML_DSA_KEY * key);

c_proto int ossl_ml_dsa_set_prekey(ML_DSA_KEY * key, int flags_set, int flags_clr, const uint8_t * seed, size_t seed_len, const uint8_t * sk, size_t sk_len);

c_proto size_t ossl_ml_dsa_key_get_collision_strength_bits(const ML_DSA_KEY * key);

c_proto int ossl_ml_dsa_key_get_security_category(const ML_DSA_KEY * key);

c_proto size_t ossl_ml_dsa_key_get_sig_len(const ML_DSA_KEY * key);

c_proto int ossl_ml_dsa_pk_decode(ML_DSA_KEY * key, const uint8_t * in, size_t in_len);

c_proto int ossl_ml_dsa_sk_decode(ML_DSA_KEY * key, const uint8_t * in, size_t in_len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ossl_prov_is_running(void);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto int ossl_prov_ctx_get_bool_param(PROV_CTX * ctx, const char * name, int defval);

c_proto ML_DSA_KEY * ossl_prov_ml_dsa_new(PROV_CTX * provctx, const char * propq, int evp_type);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ml_dsa_import_params_list[5] = { { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ml_dsa_import_params_st {
  OSSL_PARAM * privkey;
  OSSL_PARAM * propq;
  OSSL_PARAM * pubkey;
  OSSL_PARAM * seed;
};

c_pp "__attribute__((unused))"
c_fn static int ml_dsa_import_params_decoder(const OSSL_PARAM * p, struct ml_dsa_import_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ml_dsa_seed ? 953 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_properties ? 1599 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : -1) {
        default:
          break;
        case 953:
          goto ossl_pkey_param_ml_dsa_seed;
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 1599:
          goto ossl_pkey_param_properties;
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
          switch (s[2]) {
          default:
            break;
          case 'i':
            if (__builtin_expect(!!(strcmp("v", s + 3) == 0), 1)) {
              ossl_pkey_param_priv_key:
              if (__builtin_expect(!!(r->privkey != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_dsa_kmgmt.inc", 82, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->privkey = (OSSL_PARAM *)p;
            }
          break;
          case 'o':
            if (__builtin_expect(!!(strcmp("perties", s + 3) == 0), 1)) {
              ossl_pkey_param_properties:
              if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_dsa_kmgmt.inc", 94, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->propq = (OSSL_PARAM *)p;
            }
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pubkey != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_dsa_kmgmt.inc", 107, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pubkey = (OSSL_PARAM *)p;
          }
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ml_dsa_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_dsa_kmgmt.inc", 120, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ml_dsa_export_params_list[4] = { { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ml_dsa_get_params_list[9] = {
  { (("bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("max-size")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-category")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("mandatory-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) },
  { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_struct ml_dsa_get_params_st {
  OSSL_PARAM * bits;
  OSSL_PARAM * dgstp;
  OSSL_PARAM * maxsize;
  OSSL_PARAM * privkey;
  OSSL_PARAM * pubkey;
  OSSL_PARAM * secbits;
  OSSL_PARAM * seccat;
  OSSL_PARAM * seed;
};

c_pp "__attribute__((unused))"
c_fn static int ml_dsa_get_params_decoder(const OSSL_PARAM * p, struct ml_dsa_get_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_bits ? 681 : s == OSSL_PKEY_PARAM_mandatory_digest ? 1356 : s == OSSL_PKEY_PARAM_max_size ? 3645 : s == OSSL_PKEY_PARAM_ml_dsa_seed ? 953 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : s == OSSL_PKEY_PARAM_security_bits ? 2439 : s == OSSL_PKEY_PARAM_security_category ? 1110 : -1) {
        default:
          break;
        case 681:
          goto ossl_pkey_param_bits;
        case 1356:
          goto ossl_pkey_param_mandatory_digest;
        case 3645:
          goto ossl_pkey_param_max_size;
        case 953:
          goto ossl_pkey_param_ml_dsa_seed;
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
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_dsa_kmgmt.inc", 298, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              if (__builtin_expect(!!(r->dgstp != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_dsa_kmgmt.inc", 318, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->dgstp = (OSSL_PARAM *)p;
            }
          break;
          case 'x':
            if (__builtin_expect(!!(strcmp("-size", s + 3) == 0), 1)) {
              ossl_pkey_param_max_size:
              if (__builtin_expect(!!(r->maxsize != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_dsa_kmgmt.inc", 330, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            if (__builtin_expect(!!(r->privkey != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_dsa_kmgmt.inc", 348, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->privkey = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pubkey != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_dsa_kmgmt.inc", 360, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pubkey = (OSSL_PARAM *)p;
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
                              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_dsa_kmgmt.inc", 409, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                            r->secbits = (OSSL_PARAM *)p;
                          }
                        break;
                        case 'c':
                          if (__builtin_expect(!!(strcmp("ategory", s + 10) == 0), 1)) {
                            ossl_pkey_param_security_category:
                            if (__builtin_expect(!!(r->seccat != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_dsa_kmgmt.inc", 421, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              ossl_pkey_param_ml_dsa_seed:
              if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_dsa_kmgmt.inc", 440, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
c_global static const OSSL_PARAM ml_dsa_gen_set_params_list[3] = { { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ml_dsa_gen_set_params_st {
  OSSL_PARAM * propq;
  OSSL_PARAM * seed;
};

c_pp "__attribute__((unused))"
c_fn static int ml_dsa_gen_set_params_decoder(const OSSL_PARAM * p, struct ml_dsa_gen_set_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ml_dsa_seed ? 953 : s == OSSL_PKEY_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 953:
          goto ossl_pkey_param_ml_dsa_seed;
        case 1599:
          goto ossl_pkey_param_properties;
        }
      switch (s[0]) {
      default:
        break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_pkey_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_dsa_kmgmt.inc", 499, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ml_dsa_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_dsa_kmgmt.inc", 511, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_struct ml_dsa_new_key_ex_params_st {
  OSSL_PARAM * propq;
};

c_pp "__attribute__((unused))"
c_fn static int ml_dsa_new_key_ex_params_decoder(const OSSL_PARAM * p, struct ml_dsa_new_key_ex_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 1599:
          goto ossl_pkey_param_properties;
        }
      if (__builtin_expect(!!(strcmp("properties", s + 0) == 0), 1)) {
        ossl_pkey_param_properties:
        if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_dsa_kmgmt.inc", 559, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->propq = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_proto static void ml_dsa_free_key(void * arg0);

c_proto static int ml_dsa_has(const void * arg0, int arg1);

c_proto static int ml_dsa_match(const void * arg0, const void * arg1, int arg2);

c_proto static int ml_dsa_import(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static int ml_dsa_export(void * arg0, int arg1, OSSL_CALLBACK * arg2, void * arg3);

c_proto static const OSSL_PARAM * ml_dsa_import_types(int arg0);

c_proto static const OSSL_PARAM * ml_dsa_export_types(int arg0);

c_proto static void * ml_dsa_dup_key(const void * arg0, int arg1);

c_proto static const OSSL_PARAM * ml_dsa_gettable_params(void * arg0);

c_proto static int ml_dsa_validate(const void * arg0, int arg1, int arg2);

c_proto static void * ml_dsa_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_gen_cleanup(void * arg0);

c_proto static int ml_dsa_gen_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ml_dsa_gen_settable_params(void * arg0, void * arg1);

c_proto static void * ml_dsa_load(const void * arg0, size_t arg1);

c_struct ml_dsa_gen_ctx {
  PROV_CTX * provctx;
  char * propq;
  uint8_t entropy[32];
  size_t entropy_len;
};

c_fn ML_DSA_KEY * ossl_prov_ml_dsa_new(PROV_CTX * ctx, const char * propq, int evp_type) {
  ML_DSA_KEY * key;
  if (!ossl_prov_is_running())
    return 0;
  key = ossl_ml_dsa_key_new(ossl_prov_ctx_get0_libctx((ctx)), propq, evp_type);
  if (key != ((void *)0)) {
    int flags_set = 0;
    int flags_clr = 0;
    if (ossl_prov_ctx_get_bool_param(ctx, OSSL_PKEY_PARAM_ml_dsa_retain_seed, 1))
      flags_set |= (1 << 1);
    else
      flags_clr = (1 << 1);
    if (ossl_prov_ctx_get_bool_param(ctx, OSSL_PKEY_PARAM_ml_dsa_prefer_seed, 1))
      flags_set |= (1 << 0);
    else
      flags_clr |= (1 << 0);
    ossl_ml_dsa_set_prekey(key, flags_set, flags_clr, ((void *)0), 0, ((void *)0), 0);
  }
  return key;
}

c_fn static ML_DSA_KEY * ossl_prov_ml_dsa_new_ex(PROV_CTX * ctx, const OSSL_PARAM * params, int evp_type) {
  struct ml_dsa_new_key_ex_params_st p;
  const char * propq = ((void *)0);
  if (!ml_dsa_new_key_ex_params_decoder(params, &p))
    return 0;
  if (p.propq != ((void *)0)) {
    if (p.propq->data_type != 4)
      return 0;
    propq = p.propq->data;
  }
  return ossl_prov_ml_dsa_new(ctx, propq, evp_type);
}

c_fn static void ml_dsa_free_key(void * keydata) {
  ossl_ml_dsa_key_free((ML_DSA_KEY *)keydata);
}

c_fn static void * ml_dsa_dup_key(const void * keydata_from, int selection) {
  if (ossl_prov_is_running())
    return ossl_ml_dsa_key_dup(keydata_from, selection);
  return ((void *)0);
}

c_fn static int ml_dsa_has(const void * keydata, int selection) {
  const ML_DSA_KEY * key = keydata;
  if (!ossl_prov_is_running() || key == ((void *)0))
    return 0;
  if ((selection & (1 | 2)) == 0)
    return 1;
  return ossl_ml_dsa_key_has(key, selection);
}

c_fn static int ml_dsa_match(const void * keydata1, const void * keydata2, int selection) {
  const ML_DSA_KEY * key1 = keydata1;
  const ML_DSA_KEY * key2 = keydata2;
  if (!ossl_prov_is_running())
    return 0;
  if (key1 == ((void *)0) || key2 == ((void *)0))
    return 0;
  return ossl_ml_dsa_key_equal(key1, key2, selection);
}

c_fn static int ml_dsa_validate(const void * key_data, int selection, int check_type) {
  const ML_DSA_KEY * key = key_data;
  if (!ml_dsa_has(key, selection))
    return 0;
  if ((selection & (1 | 2)) == (1 | 2))
    return ossl_ml_dsa_key_pairwise_check(key);
  return 1;
}

c_fn static int ml_dsa_key_fromdata(ML_DSA_KEY * key, const OSSL_PARAM * params, int include_private) {
  const ML_DSA_PARAMS * key_params = ossl_ml_dsa_key_params(key);
  const uint8_t * pk = ((void *)0);
  const uint8_t * sk = ((void *)0);
  const uint8_t * seed = ((void *)0);
  size_t pk_len = 0;
  size_t sk_len = 0;
  size_t seed_len = 0;
  struct ml_dsa_import_params_st p;
  if (!ml_dsa_import_params_decoder(params, &p))
    return 0;
  if (p.pubkey != ((void *)0)) {
    if (!OSSL_PARAM_get_octet_string_ptr(p.pubkey, (const void * *)&pk, &pk_len))
      return 0;
    if (pk_len != 0 && pk_len != key_params->pk_len) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_dsa_kmgmt.c", 238, __func__), ERR_set_error)(57, 105, "Invalid %s public key length", key_params->alg);
      return 0;
    }
  }
  if (p.seed != ((void *)0) && include_private) {
    if (!OSSL_PARAM_get_octet_string_ptr(p.seed, (const void * *)&seed, &seed_len))
      return 0;
    if (seed_len != 0 && seed_len != 32) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_dsa_kmgmt.c", 250, __func__), ERR_set_error)((57), (154), ((void *)0));
      return 0;
    }
  }
  if (p.privkey != ((void *)0) && include_private) {
    if (!OSSL_PARAM_get_octet_string_ptr(p.privkey, (const void * *)&sk, &sk_len))
      return 0;
    if (sk_len != 0 && sk_len != key_params->sk_len) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_dsa_kmgmt.c", 261, __func__), ERR_set_error)(57, 105, "Invalid %s private key length", key_params->alg);
      return 0;
    }
  }
  if (seed_len == 0 && pk_len == 0 && sk_len == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_dsa_kmgmt.c", 270, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  if (p.propq != ((void *)0)) {
    if (p.propq->data_type != 4)
      return 0;
    if (!ossl_ml_dsa_key_fetch_digests(key, p.propq->data))
      return 0;
  }
  if (seed_len != 0 && (sk_len == 0 || (ossl_ml_dsa_key_get_prov_flags(key) & (1 << 0)))) {
    if (!ossl_ml_dsa_set_prekey(key, 0, 0, seed, seed_len, sk, sk_len))
      return 0;
    if (!ossl_ml_dsa_generate_key(key)) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_dsa_kmgmt.c", 286, __func__), ERR_set_error)((57), (121), ((void *)0));
      return 0;
    }
  } else
    if (sk_len > 0) {
      if (!ossl_ml_dsa_sk_decode(key, sk, sk_len))
        return 0;
    } else
      if (pk_len > 0) {
        if (!ossl_ml_dsa_pk_decode(key, pk, pk_len))
          return 0;
      }
  if (pk_len == 0 || seed_len + sk_len == 0 || memcmp(ossl_ml_dsa_key_get_pub(key), pk, pk_len) == 0)
    return 1;
  (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_dsa_kmgmt.c", 302, __func__), ERR_set_error)(57, 158, "explicit %s public key does not match private", key_params->alg);
  ossl_ml_dsa_key_reset(key);
  return 0;
}

c_fn static int ml_dsa_import(void * keydata, int selection, const OSSL_PARAM * params) {
  ML_DSA_KEY * key = keydata;
  int include_priv;
  int res;
  if (!ossl_prov_is_running() || key == ((void *)0))
    return 0;
  if (ossl_ml_dsa_key_has(key, 2)) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_dsa_kmgmt.c", 323, __func__), ERR_set_error)(57, 266, "Keys are immutable once key material has been loaded or generated");
    return 0;
  }
  if ((selection & (1 | 2)) == 0)
    return 0;
  include_priv = ((selection & 1) != 0);
  res = ml_dsa_key_fromdata(key, params, include_priv);
  return res;
}

c_fn static const OSSL_PARAM * ml_dsa_import_types(int selection) {
  if ((selection & (1 | 2)) == 0)
    return ((void *)0);
  return ml_dsa_import_params_list;
}

c_fn static const OSSL_PARAM * ml_dsa_export_types(int selection) {
  if ((selection & (1 | 2)) == 0)
    return ((void *)0);
  return ml_dsa_export_params_list;
}

c_fn static const OSSL_PARAM * ml_dsa_gettable_params(void * provctx) {
  return ml_dsa_get_params_list;
}

c_fn static int ml_dsa_get_params(void * keydata, OSSL_PARAM * params) {
  ML_DSA_KEY * key = keydata;
  const uint8_t * d;
  size_t len;
  struct ml_dsa_get_params_st p;
  if (key == ((void *)0) || !ml_dsa_get_params_decoder(params, &p))
    return 0;
  if (p.bits != ((void *)0) && !OSSL_PARAM_set_size_t(p.bits, 8 * ossl_ml_dsa_key_get_pub_len(key)))
    return 0;
  if (p.secbits != ((void *)0) && !OSSL_PARAM_set_size_t(p.secbits, ossl_ml_dsa_key_get_collision_strength_bits(key)))
    return 0;
  if (p.maxsize != ((void *)0) && !OSSL_PARAM_set_size_t(p.maxsize, ossl_ml_dsa_key_get_sig_len(key)))
    return 0;
  if (p.seccat != ((void *)0) && !OSSL_PARAM_set_int(p.seccat, ossl_ml_dsa_key_get_security_category(key)))
    return 0;
  if (p.seed != ((void *)0)) {
    d = ossl_ml_dsa_key_get_seed(key);
    if (d != ((void *)0) && !OSSL_PARAM_set_octet_string(p.seed, d, 32))
      return 0;
  }
  if (p.privkey != ((void *)0)) {
    d = ossl_ml_dsa_key_get_priv(key);
    if (d != ((void *)0)) {
      len = ossl_ml_dsa_key_get_priv_len(key);
      if (!OSSL_PARAM_set_octet_string(p.privkey, d, len))
        return 0;
    }
  }
  if (p.pubkey != ((void *)0)) {
    d = ossl_ml_dsa_key_get_pub(key);
    if (d != ((void *)0)) {
      len = ossl_ml_dsa_key_get_pub_len(key);
      if (!OSSL_PARAM_set_octet_string(p.pubkey, d, len))
        return 0;
    }
  }
  if (p.dgstp != ((void *)0) && !OSSL_PARAM_set_utf8_string(p.dgstp, ""))
    return 0;
  return 1;
}

c_fn static int ml_dsa_export(void * keydata, int selection, OSSL_CALLBACK * param_cb, void * cbarg) {
  ML_DSA_KEY * key = keydata;
  OSSL_PARAM params[4];
  const uint8_t * buf;
  int include_private;
  int pnum = 0;
  if (!ossl_prov_is_running() || key == ((void *)0))
    return 0;
  if ((selection & (1 | 2)) == 0)
    return 0;
  include_private = ((selection & 1) != 0);
  if (include_private) {
    if ((buf = ossl_ml_dsa_key_get_seed(key)) != ((void *)0)) {
      params[pnum++] = OSSL_PARAM_construct_octet_string(OSSL_PKEY_PARAM_ml_dsa_seed, (void *)buf, 32);
    }
    if ((buf = ossl_ml_dsa_key_get_priv(key)) != ((void *)0)) {
      params[pnum++] = OSSL_PARAM_construct_octet_string(OSSL_PKEY_PARAM_priv_key, (void *)buf, ossl_ml_dsa_key_get_priv_len(key));
    }
  }
  if (((selection & 2) != 0) && ((buf = ossl_ml_dsa_key_get_pub(key)) != ((void *)0))) {
    params[pnum++] = OSSL_PARAM_construct_octet_string(OSSL_PKEY_PARAM_pub_key, (void *)buf, ossl_ml_dsa_key_get_pub_len(key));
  }
  if (pnum == 0)
    return 0;
  params[pnum] = OSSL_PARAM_construct_end();
  return param_cb(params, cbarg);
}

c_fn static void * ml_dsa_load(const void * reference, size_t reference_sz) {
  ML_DSA_KEY * key = ((void *)0);
  const ML_DSA_PARAMS * key_params;
  const uint8_t * sk;
  const uint8_t * seed;
  if (ossl_prov_is_running() && reference_sz == (sizeof((key)))) {
    key = *(ML_DSA_KEY * *)reference;
    *(ML_DSA_KEY * *)reference = ((void *)0);
    if (key == ((void *)0) || ossl_ml_dsa_key_get_pub(key) != ((void *)0))
      return key;
    sk = ossl_ml_dsa_key_get_priv(key);
    seed = ossl_ml_dsa_key_get_seed(key);
    if (seed != ((void *)0) && (sk == ((void *)0) || (ossl_ml_dsa_key_get_prov_flags(key) & (1 << 0)))) {
      if (ossl_ml_dsa_generate_key(key))
        return key;
    } else
      if (sk != ((void *)0)) {
        if (ossl_ml_dsa_sk_decode(key, sk, ossl_ml_dsa_key_get_priv_len(key)))
          return key;
        key_params = ossl_ml_dsa_key_params(key);
        (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_dsa_kmgmt.c", 488, __func__), ERR_set_error)(57, 158, "error parsing %s private key", key_params->alg);
      } else {
        return key;
      }
  }
  ossl_ml_dsa_key_free(key);
  return ((void *)0);
}

c_fn static void * ml_dsa_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  struct ml_dsa_gen_ctx * gctx = ((void *)0);
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((gctx = CRYPTO_zalloc((sizeof((*gctx))), "providers/implementations/keymgmt/ml_dsa_kmgmt.c", 509)) != ((void *)0)) {
    gctx->provctx = provctx;
    if (!ml_dsa_gen_set_params(gctx, params)) {
      CRYPTO_free(gctx, "providers/implementations/keymgmt/ml_dsa_kmgmt.c", 512);
      gctx = ((void *)0);
    }
  }
  return gctx;
}

c_fn static void * ml_dsa_gen(void * genctx, int evp_type) {
  struct ml_dsa_gen_ctx * gctx = genctx;
  ML_DSA_KEY * key = ((void *)0);
  if (!ossl_prov_is_running())
    return ((void *)0);
  key = ossl_prov_ml_dsa_new(gctx->provctx, gctx->propq, evp_type);
  if (key == ((void *)0))
    return ((void *)0);
  if (gctx->entropy_len != 0 && !ossl_ml_dsa_set_prekey(key, 0, 0, gctx->entropy, gctx->entropy_len, ((void *)0), 0))
    goto err;
  if (!ossl_ml_dsa_generate_key(key)) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_dsa_kmgmt.c", 534, __func__), ERR_set_error)((57), (121), ((void *)0));
    goto err;
  }
  return key;
  err:
  ossl_ml_dsa_key_free(key);
  return ((void *)0);
}

c_fn static int ml_dsa_gen_set_params(void * genctx, const OSSL_PARAM * params) {
  struct ml_dsa_gen_ctx * gctx = genctx;
  struct ml_dsa_gen_set_params_st p;
  if (gctx == ((void *)0) || !ml_dsa_gen_set_params_decoder(params, &p))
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
    CRYPTO_free(gctx->propq, "providers/implementations/keymgmt/ml_dsa_kmgmt.c", 566);
    gctx->propq = ((void *)0);
    if (!OSSL_PARAM_get_utf8_string(p.propq, &gctx->propq, 0))
      return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * ml_dsa_gen_settable_params(void * genctx, void * provctx) {
  return ml_dsa_gen_set_params_list;
}

c_fn static void ml_dsa_gen_cleanup(void * genctx) {
  struct ml_dsa_gen_ctx * gctx = genctx;
  if (gctx == ((void *)0))
    return;
  OPENSSL_cleanse(gctx->entropy, (sizeof((gctx->entropy))));
  CRYPTO_free(gctx->propq, "providers/implementations/keymgmt/ml_dsa_kmgmt.c", 588);
  CRYPTO_free(gctx, "providers/implementations/keymgmt/ml_dsa_kmgmt.c", 589);
}

c_proto static void * ml_dsa_44_new_key(void * arg0);

c_proto static void * ml_dsa_44_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_fn static void * ml_dsa_44_new_key(void * provctx) {
  return ossl_prov_ml_dsa_new(provctx, ((void *)0), 1457);
}

c_fn static void * ml_dsa_44_new_key_ex(void * provctx, const OSSL_PARAM * params) {
  return ossl_prov_ml_dsa_new_ex(provctx, params, 1457);
}

c_fn static void * ml_dsa_44_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  return ml_dsa_gen(genctx, 1457);
}

c_global const OSSL_DISPATCH ossl_ml_dsa_44_keymgmt_functions[20] = {
  { 1, (void (*)(void))ml_dsa_44_new_key }, { 17, (void (*)(void))ml_dsa_44_new_key_ex }, { 10, (void (*)(void))ml_dsa_free_key }, { 21, (void (*)(void))ml_dsa_has }, { 23, (void (*)(void))ml_dsa_match }, { 40, (void (*)(void))ml_dsa_import }, { 41, (void (*)(void))ml_dsa_import_types }, { 42, (void (*)(void))ml_dsa_export },
  { 43, (void (*)(void))ml_dsa_export_types }, { 8, (OSSL_FUNC)ml_dsa_load }, { 11, (void (*)(void))ml_dsa_get_params }, { 12, (void (*)(void))ml_dsa_gettable_params }, { 22, (void (*)(void))ml_dsa_validate }, { 2, (void (*)(void))ml_dsa_gen_init }, { 6, (void (*)(void))ml_dsa_44_gen }, { 7, (void (*)(void))ml_dsa_gen_cleanup },
  { 4, (void (*)(void))ml_dsa_gen_set_params }, { 5, (void (*)(void))ml_dsa_gen_settable_params }, { 44, (void (*)(void))ml_dsa_dup_key }, { 0, ((void *)0) }
};

c_proto static void * ml_dsa_65_new_key(void * arg0);

c_proto static void * ml_dsa_65_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_fn static void * ml_dsa_65_new_key(void * provctx) {
  return ossl_prov_ml_dsa_new(provctx, ((void *)0), 1458);
}

c_fn static void * ml_dsa_65_new_key_ex(void * provctx, const OSSL_PARAM * params) {
  return ossl_prov_ml_dsa_new_ex(provctx, params, 1458);
}

c_fn static void * ml_dsa_65_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  return ml_dsa_gen(genctx, 1458);
}

c_global const OSSL_DISPATCH ossl_ml_dsa_65_keymgmt_functions[20] = {
  { 1, (void (*)(void))ml_dsa_65_new_key }, { 17, (void (*)(void))ml_dsa_65_new_key_ex }, { 10, (void (*)(void))ml_dsa_free_key }, { 21, (void (*)(void))ml_dsa_has }, { 23, (void (*)(void))ml_dsa_match }, { 40, (void (*)(void))ml_dsa_import }, { 41, (void (*)(void))ml_dsa_import_types }, { 42, (void (*)(void))ml_dsa_export },
  { 43, (void (*)(void))ml_dsa_export_types }, { 8, (OSSL_FUNC)ml_dsa_load }, { 11, (void (*)(void))ml_dsa_get_params }, { 12, (void (*)(void))ml_dsa_gettable_params }, { 22, (void (*)(void))ml_dsa_validate }, { 2, (void (*)(void))ml_dsa_gen_init }, { 6, (void (*)(void))ml_dsa_65_gen }, { 7, (void (*)(void))ml_dsa_gen_cleanup },
  { 4, (void (*)(void))ml_dsa_gen_set_params }, { 5, (void (*)(void))ml_dsa_gen_settable_params }, { 44, (void (*)(void))ml_dsa_dup_key }, { 0, ((void *)0) }
};

c_proto static void * ml_dsa_87_new_key(void * arg0);

c_proto static void * ml_dsa_87_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_fn static void * ml_dsa_87_new_key(void * provctx) {
  return ossl_prov_ml_dsa_new(provctx, ((void *)0), 1459);
}

c_fn static void * ml_dsa_87_new_key_ex(void * provctx, const OSSL_PARAM * params) {
  return ossl_prov_ml_dsa_new_ex(provctx, params, 1459);
}

c_fn static void * ml_dsa_87_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  return ml_dsa_gen(genctx, 1459);
}

c_global const OSSL_DISPATCH ossl_ml_dsa_87_keymgmt_functions[20] = {
  { 1, (void (*)(void))ml_dsa_87_new_key }, { 17, (void (*)(void))ml_dsa_87_new_key_ex }, { 10, (void (*)(void))ml_dsa_free_key }, { 21, (void (*)(void))ml_dsa_has }, { 23, (void (*)(void))ml_dsa_match }, { 40, (void (*)(void))ml_dsa_import }, { 41, (void (*)(void))ml_dsa_import_types }, { 42, (void (*)(void))ml_dsa_export },
  { 43, (void (*)(void))ml_dsa_export_types }, { 8, (OSSL_FUNC)ml_dsa_load }, { 11, (void (*)(void))ml_dsa_get_params }, { 12, (void (*)(void))ml_dsa_gettable_params }, { 22, (void (*)(void))ml_dsa_validate }, { 2, (void (*)(void))ml_dsa_gen_init }, { 6, (void (*)(void))ml_dsa_87_gen }, { 7, (void (*)(void))ml_dsa_gen_cleanup },
  { 4, (void (*)(void))ml_dsa_gen_set_params }, { 5, (void (*)(void))ml_dsa_gen_settable_params }, { 44, (void (*)(void))ml_dsa_dup_key }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKeymgmt.MlDsaKmgmt
