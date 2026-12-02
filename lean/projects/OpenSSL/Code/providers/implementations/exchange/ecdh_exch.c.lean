import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsExchange.EcdhExch

open C99

c_tu_begin sourceTU "providers/implementations/exchange/ecdh_exch.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_pp "void * CRYPTO_secure_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int BN_is_one(const BIGNUM * a);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_get_utf8_string(const OSSL_PARAM * p, char * * val, size_t max_len);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_set_octet_ptr(OSSL_PARAM * p, const void * val, size_t used_len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_skeymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keyexch_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_keyexch_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keyexch_derive_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_keyexch_set_peer_fn(void *, void *);

c_typedef_fn void OSSL_FUNC_keyexch_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_keyexch_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_keyexch_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keyexch_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_keyexch_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keyexch_gettable_ctx_params_fn(void *, void *);

c_typedef_fn void * OSSL_FUNC_keyexch_derive_skey_fn(void *, const char *, void *, OSSL_FUNC_skeymgmt_import_fn *, size_t, const OSSL_PARAM *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_xof(const EVP_MD * md);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_MD_up_ref(EVP_MD * md);

c_proto void EVP_MD_free(EVP_MD * md);

c_global extern const char *const OSSL_EXCHANGE_PARAM_ec_ecdh_cofactor_mode;

c_global extern const char *const OSSL_EXCHANGE_PARAM_kdf_digest;

c_global extern const char *const OSSL_EXCHANGE_PARAM_kdf_digest_props;

c_global extern const char *const OSSL_EXCHANGE_PARAM_kdf_outlen;

c_global extern const char *const OSSL_EXCHANGE_PARAM_kdf_type;

c_global extern const char *const OSSL_EXCHANGE_PARAM_kdf_ukm;

c_global extern const char *const OSSL_SKEY_PARAM_raw_bytes;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto const BIGNUM * EC_GROUP_get0_cofactor(const EC_GROUP * group);

c_proto int EC_GROUP_get_degree(const EC_GROUP * group);

c_proto int EC_GROUP_cmp(const EC_GROUP * a, const EC_GROUP * b, BN_CTX * ctx);

c_proto extern int EC_KEY_get_flags(const EC_KEY * key);

c_proto extern void EC_KEY_set_flags(EC_KEY * key, int flags);

c_proto extern void EC_KEY_clear_flags(EC_KEY * key, int flags);

c_proto extern void EC_KEY_free(EC_KEY * key);

c_proto extern EC_KEY * EC_KEY_dup(const EC_KEY * src);

c_proto extern int EC_KEY_up_ref(EC_KEY * key);

c_proto extern const EC_GROUP * EC_KEY_get0_group(const EC_KEY * key);

c_proto extern const EC_POINT * EC_KEY_get0_public_key(const EC_KEY * key);

c_proto extern int ECDH_compute_key(void * out, size_t outlen, const EC_POINT * pub_key, const EC_KEY * ecdh, void * (*KDF)(const void *, size_t, void *, size_t *));

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto int ossl_prov_is_running(void);

c_proto int ossl_ecdh_kdf_X9_63(unsigned char * out, size_t outlen, const unsigned char * Z, size_t Zlen, const unsigned char * sinfo, size_t sinfolen, const EVP_MD * md, OSSL_LIB_CTX * libctx, const char * propq);

c_proto OSSL_LIB_CTX * ossl_ec_key_get_libctx(const EC_KEY * eckey);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ecdh_set_ctx_params_list[7] = { { (("ecdh-cofactor-mode")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("kdf-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("kdf-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("kdf-digest-props")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("kdf-outlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("kdf-ukm")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ecdh_set_ctx_params_st {
  OSSL_PARAM * digest;
  OSSL_PARAM * kdf;
  OSSL_PARAM * len;
  OSSL_PARAM * mode;
  OSSL_PARAM * propq;
  OSSL_PARAM * ukm;
};

c_pp "__attribute__((unused))"
c_fn static int ecdh_set_ctx_params_decoder(const OSSL_PARAM * p, struct ecdh_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_EXCHANGE_PARAM_ec_ecdh_cofactor_mode ? 920 : s == OSSL_EXCHANGE_PARAM_kdf_digest ? 3149 : s == OSSL_EXCHANGE_PARAM_kdf_digest_props ? 1339 : s == OSSL_EXCHANGE_PARAM_kdf_outlen ? 3160 : s == OSSL_EXCHANGE_PARAM_kdf_type ? 3582 : s == OSSL_EXCHANGE_PARAM_kdf_ukm ? 3706 : -1) {
        default:
          break;
        case 920:
          goto ossl_exchange_param_ec_ecdh_cofactor_mode;
        case 3149:
          goto ossl_exchange_param_kdf_digest;
        case 1339:
          goto ossl_exchange_param_kdf_digest_props;
        case 3160:
          goto ossl_exchange_param_kdf_outlen;
        case 3582:
          goto ossl_exchange_param_kdf_type;
        case 3706:
          goto ossl_exchange_param_kdf_ukm;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        break;
      case 'e':
        switch (s[1]) {
        default:
          break;
        case 'c':
          switch (s[2]) {
          default:
            break;
          case 'd':
            switch (s[3]) {
            default:
              break;
            case 'h':
              switch (s[4]) {
              default:
                break;
              case '-':
                switch (s[5]) {
                default:
                  break;
                case 'c':
                  switch (s[6]) {
                  default:
                    break;
                  case 'o':
                    switch (s[7]) {
                    default:
                      break;
                    case 'f':
                      switch (s[8]) {
                      default:
                        break;
                      case 'a':
                        switch (s[9]) {
                        default:
                          break;
                        case 'c':
                          switch (s[10]) {
                          default:
                            break;
                          case 't':
                            switch (s[11]) {
                            default:
                              break;
                            case 'o':
                              switch (s[12]) {
                              default:
                                break;
                              case 'r':
                                switch (s[13]) {
                                default:
                                  break;
                                case '-':
                                  switch (s[14]) {
                                  default:
                                    break;
                                  case 'c':
                                    break;
                                  case 'm':
                                    if (__builtin_expect(!!(strcmp("ode", s + 15) == 0), 1)) {
                                      ossl_exchange_param_ec_ecdh_cofactor_mode:
                                      if (__builtin_expect(!!(r->mode != ((void *)0)), 0)) {
                                        (ERR_new(), ERR_set_debug("./providers/implementations/exchange/ecdh_exch.inc", 207, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                        return 0;
                                      }
                                      r->mode = (OSSL_PARAM *)p;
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
            }
          }
        }
      break;
      case 'k':
        switch (s[1]) {
        default:
          break;
        case 'd':
          switch (s[2]) {
          default:
            break;
          case 'f':
            switch (s[3]) {
            default:
              break;
            case '-':
              switch (s[4]) {
              default:
                break;
              case 'd':
                switch (s[5]) {
                default:
                  break;
                case 'i':
                  switch (s[6]) {
                  default:
                    break;
                  case 'g':
                    switch (s[7]) {
                    default:
                      break;
                    case 'e':
                      switch (s[8]) {
                      default:
                        break;
                      case 's':
                        switch (s[9]) {
                        default:
                          break;
                        case 't':
                          switch (s[10]) {
                          default:
                            break;
                          case '-':
                            if (__builtin_expect(!!(strcmp("props", s + 11) == 0), 1)) {
                              ossl_exchange_param_kdf_digest_props:
                              if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("./providers/implementations/exchange/ecdh_exch.inc", 273, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                              r->propq = (OSSL_PARAM *)p;
                            }
                          break;
                          case '\x00':
                            ossl_exchange_param_kdf_digest:
                            if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("./providers/implementations/exchange/ecdh_exch.inc", 284, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                          r->digest = (OSSL_PARAM *)p;
                          }
                        }
                      }
                    }
                  }
                }
              break;
              case 'o':
                if (__builtin_expect(!!(strcmp("utlen", s + 5) == 0), 1)) {
                  ossl_exchange_param_kdf_outlen:
                  if (__builtin_expect(!!(r->len != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/exchange/ecdh_exch.inc", 301, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->len = (OSSL_PARAM *)p;
                }
              break;
              case 't':
                if (__builtin_expect(!!(strcmp("ype", s + 5) == 0), 1)) {
                  ossl_exchange_param_kdf_type:
                  if (__builtin_expect(!!(r->kdf != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/exchange/ecdh_exch.inc", 313, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->kdf = (OSSL_PARAM *)p;
                }
              break;
              case 'u':
                if (__builtin_expect(!!(strcmp("km", s + 5) == 0), 1)) {
                  ossl_exchange_param_kdf_ukm:
                  if (__builtin_expect(!!(r->ukm != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/exchange/ecdh_exch.inc", 325, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->ukm = (OSSL_PARAM *)p;
                }
              }
            }
          }
        break;
        case 'e':
          break;
        }
      break;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ecdh_get_ctx_params_list[6] = { { (("ecdh-cofactor-mode")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("kdf-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("kdf-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("kdf-outlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("kdf-ukm")), (7), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ecdh_get_ctx_params_st {
  OSSL_PARAM * digest;
  OSSL_PARAM * kdf;
  OSSL_PARAM * len;
  OSSL_PARAM * mode;
  OSSL_PARAM * ukm;
};

c_pp "__attribute__((unused))"
c_fn static int ecdh_get_ctx_params_decoder(const OSSL_PARAM * p, struct ecdh_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_EXCHANGE_PARAM_ec_ecdh_cofactor_mode ? 920 : s == OSSL_EXCHANGE_PARAM_kdf_digest ? 3149 : s == OSSL_EXCHANGE_PARAM_kdf_outlen ? 3160 : s == OSSL_EXCHANGE_PARAM_kdf_type ? 3582 : s == OSSL_EXCHANGE_PARAM_kdf_ukm ? 3706 : -1) {
        default:
          break;
        case 920:
          goto ossl_exchange_param_ec_ecdh_cofactor_mode;
        case 3149:
          goto ossl_exchange_param_kdf_digest;
        case 3160:
          goto ossl_exchange_param_kdf_outlen;
        case 3582:
          goto ossl_exchange_param_kdf_type;
        case 3706:
          goto ossl_exchange_param_kdf_ukm;
        }
      switch (s[0]) {
      default:
        break;
      case 'e':
        if (__builtin_expect(!!(strcmp("cdh-cofactor-mode", s + 1) == 0), 1)) {
          ossl_exchange_param_ec_ecdh_cofactor_mode:
          if (__builtin_expect(!!(r->mode != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/exchange/ecdh_exch.inc", 430, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->mode = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        break;
      case 'k':
        switch (s[1]) {
        default:
          break;
        case 'd':
          switch (s[2]) {
          default:
            break;
          case 'f':
            switch (s[3]) {
            default:
              break;
            case '-':
              switch (s[4]) {
              default:
                break;
              case 'd':
                if (__builtin_expect(!!(strcmp("igest", s + 5) == 0), 1)) {
                  ossl_exchange_param_kdf_digest:
                  if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/exchange/ecdh_exch.inc", 472, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->digest = (OSSL_PARAM *)p;
                }
              break;
              case 'o':
                if (__builtin_expect(!!(strcmp("utlen", s + 5) == 0), 1)) {
                  ossl_exchange_param_kdf_outlen:
                  if (__builtin_expect(!!(r->len != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/exchange/ecdh_exch.inc", 484, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->len = (OSSL_PARAM *)p;
                }
              break;
              case 't':
                if (__builtin_expect(!!(strcmp("ype", s + 5) == 0), 1)) {
                  ossl_exchange_param_kdf_type:
                  if (__builtin_expect(!!(r->kdf != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/exchange/ecdh_exch.inc", 496, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->kdf = (OSSL_PARAM *)p;
                }
              break;
              case 'u':
                if (__builtin_expect(!!(strcmp("km", s + 5) == 0), 1)) {
                  ossl_exchange_param_kdf_ukm:
                  if (__builtin_expect(!!(r->ukm != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/exchange/ecdh_exch.inc", 508, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->ukm = (OSSL_PARAM *)p;
                }
              }
            }
          }
        }
      }
    }
  return 1;
}

c_proto static void * ecdh_newctx(void * arg0);

c_proto static int ecdh_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdh_set_peer(void * arg0, void * arg1);

c_proto static int ecdh_derive(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static void * ecdh_derive_skey(void * arg0, const char * arg1, void * arg2, OSSL_FUNC_skeymgmt_import_fn * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static void ecdh_freectx(void * arg0);

c_proto static void * ecdh_dupctx(void * arg0);

c_proto static int ecdh_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ecdh_settable_ctx_params(void * arg0, void * arg1);

c_proto static int ecdh_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ecdh_gettable_ctx_params(void * arg0, void * arg1);

c_enum kdf_type { PROV_ECDH_KDF_NONE = 0, PROV_ECDH_KDF_X9_63 };

c_typedef struct {
  OSSL_LIB_CTX * libctx;
  EC_KEY * k;
  EC_KEY * peerk;
  int cofactor_mode;
  enum kdf_type kdf_type;
  EVP_MD * kdf_md;
  unsigned char * kdf_ukm;
  size_t kdf_ukmlen;
  size_t kdf_outlen;
} PROV_ECDH_CTX;

c_fn static void * ecdh_newctx(void * provctx) {
  PROV_ECDH_CTX * pectx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  pectx = CRYPTO_zalloc((sizeof((*pectx))), "providers/implementations/exchange/ecdh_exch.c", 100);
  if (pectx == ((void *)0))
    return ((void *)0);
  pectx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  pectx->cofactor_mode = -1;
  pectx->kdf_type = PROV_ECDH_KDF_NONE;
  return (void *)pectx;
}

c_fn static int ecdh_init(void * vpecdhctx, void * vecdh, const OSSL_PARAM * params) {
  PROV_ECDH_CTX * pecdhctx = (PROV_ECDH_CTX *)vpecdhctx;
  if (!ossl_prov_is_running() || pecdhctx == ((void *)0) || vecdh == ((void *)0) || (EC_KEY_get0_group(vecdh) == ((void *)0)) || !EC_KEY_up_ref(vecdh))
    return 0;
  EC_KEY_free(pecdhctx->k);
  pecdhctx->k = vecdh;
  pecdhctx->cofactor_mode = -1;
  pecdhctx->kdf_type = PROV_ECDH_KDF_NONE;
  if (!ecdh_set_ctx_params(pecdhctx, params))
    return 0;
  return 1;
}

c_fn static int ecdh_match_params(const EC_KEY * priv, const EC_KEY * peer) {
  int ret;
  BN_CTX * ctx = ((void *)0);
  const EC_GROUP * group_priv = EC_KEY_get0_group(priv);
  const EC_GROUP * group_peer = EC_KEY_get0_group(peer);
  ctx = BN_CTX_new_ex(ossl_ec_key_get_libctx(priv));
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/exchange/ecdh_exch.c", 148, __func__), ERR_set_error)((57), ((3 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ret = group_priv != ((void *)0) && group_peer != ((void *)0) && EC_GROUP_cmp(group_priv, group_peer, ctx) == 0;
  if (!ret)
    (ERR_new(), ERR_set_debug("providers/implementations/exchange/ecdh_exch.c", 155, __func__), ERR_set_error)((57), (203), ((void *)0));
  BN_CTX_free(ctx);
  return ret;
}

c_fn static int ecdh_set_peer(void * vpecdhctx, void * vecdh) {
  PROV_ECDH_CTX * pecdhctx = (PROV_ECDH_CTX *)vpecdhctx;
  if (!ossl_prov_is_running() || pecdhctx == ((void *)0) || vecdh == ((void *)0) || !ecdh_match_params(pecdhctx->k, vecdh))
    return 0;
  if (!EC_KEY_up_ref(vecdh))
    return 0;
  EC_KEY_free(pecdhctx->peerk);
  pecdhctx->peerk = vecdh;
  return 1;
}

c_fn static void ecdh_freectx(void * vpecdhctx) {
  PROV_ECDH_CTX * pecdhctx = (PROV_ECDH_CTX *)vpecdhctx;
  EC_KEY_free(pecdhctx->k);
  EC_KEY_free(pecdhctx->peerk);
  EVP_MD_free(pecdhctx->kdf_md);
  CRYPTO_clear_free(pecdhctx->kdf_ukm, pecdhctx->kdf_ukmlen, "providers/implementations/exchange/ecdh_exch.c", 192);
  CRYPTO_free(pecdhctx, "providers/implementations/exchange/ecdh_exch.c", 194);
}

c_fn static void * ecdh_dupctx(void * vpecdhctx) {
  PROV_ECDH_CTX * srcctx = (PROV_ECDH_CTX *)vpecdhctx;
  PROV_ECDH_CTX * dstctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  dstctx = CRYPTO_zalloc((sizeof((*srcctx))), "providers/implementations/exchange/ecdh_exch.c", 205);
  if (dstctx == ((void *)0))
    return ((void *)0);
  *dstctx = *srcctx;
  dstctx->k = ((void *)0);
  dstctx->peerk = ((void *)0);
  dstctx->kdf_md = ((void *)0);
  dstctx->kdf_ukm = ((void *)0);
  if (srcctx->k != ((void *)0) && !EC_KEY_up_ref(srcctx->k))
    goto err;
  else
    dstctx->k = srcctx->k;
  if (srcctx->peerk != ((void *)0) && !EC_KEY_up_ref(srcctx->peerk))
    goto err;
  else
    dstctx->peerk = srcctx->peerk;
  if (srcctx->kdf_md != ((void *)0) && !EVP_MD_up_ref(srcctx->kdf_md))
    goto err;
  else
    dstctx->kdf_md = srcctx->kdf_md;
  if (srcctx->kdf_ukm != ((void *)0) && srcctx->kdf_ukmlen > 0) {
    dstctx->kdf_ukm = CRYPTO_memdup((srcctx->kdf_ukm), srcctx->kdf_ukmlen, "providers/implementations/exchange/ecdh_exch.c", 238);
    if (dstctx->kdf_ukm == ((void *)0))
      goto err;
  }
  return dstctx;
  err:
  ecdh_freectx(dstctx);
  return ((void *)0);
}

c_fn static int ecdh_set_ctx_params(void * vpecdhctx, const OSSL_PARAM * params) {
  char name[80] = { '\x00' };
  char * str = ((void *)0);
  PROV_ECDH_CTX * pectx = (PROV_ECDH_CTX *)vpecdhctx;
  struct ecdh_set_ctx_params_st p;
  if (pectx == ((void *)0) || !ecdh_set_ctx_params_decoder(params, &p))
    return 0;
  if (!1)
    return 0;
  if (!1)
    return 0;
  if (!1)
    return 0;
  if (p.mode != ((void *)0)) {
    int mode;
    if (!OSSL_PARAM_get_int(p.mode, &mode))
      return 0;
    if (mode < -1 || mode > 1)
      return 0;
    pectx->cofactor_mode = mode;
  }
  if (p.kdf != ((void *)0)) {
    str = name;
    if (!OSSL_PARAM_get_utf8_string(p.kdf, &str, (sizeof((name)))))
      return 0;
    if (name[0] == '\x00')
      pectx->kdf_type = PROV_ECDH_KDF_NONE;
    else
      if (strcmp(name, "X963KDF") == 0)
        pectx->kdf_type = PROV_ECDH_KDF_X9_63;
      else
        return 0;
  }
  if (p.digest != ((void *)0)) {
    char mdprops[80] = { '\x00' };
    str = name;
    if (!OSSL_PARAM_get_utf8_string(p.digest, &str, (sizeof((name)))))
      return 0;
    str = mdprops;
    if (p.propq != ((void *)0)) {
      if (!OSSL_PARAM_get_utf8_string(p.propq, &str, (sizeof((mdprops)))))
        return 0;
    }
    EVP_MD_free(pectx->kdf_md);
    pectx->kdf_md = EVP_MD_fetch(pectx->libctx, name, mdprops);
    if (pectx->kdf_md == ((void *)0))
      return 0;
    if (EVP_MD_xof(pectx->kdf_md)) {
      (ERR_new(), ERR_set_debug("providers/implementations/exchange/ecdh_exch.c", 311, __func__), ERR_set_error)((57), (183), ((void *)0));
      return 0;
    }
  }
  if (p.len != ((void *)0)) {
    size_t outlen;
    if (!OSSL_PARAM_get_size_t(p.len, &outlen))
      return 0;
    pectx->kdf_outlen = outlen;
  }
  if (p.ukm != ((void *)0)) {
    void * tmp_ukm = ((void *)0);
    size_t tmp_ukmlen;
    if (!OSSL_PARAM_get_octet_string(p.ukm, &tmp_ukm, 0, &tmp_ukmlen))
      return 0;
    CRYPTO_free(pectx->kdf_ukm, "providers/implementations/exchange/ecdh_exch.c", 339);
    pectx->kdf_ukm = tmp_ukm;
    pectx->kdf_ukmlen = tmp_ukmlen;
  }
  return 1;
}

c_fn static const OSSL_PARAM * ecdh_settable_ctx_params(void * vpecdhctx, void * provctx) {
  return ecdh_set_ctx_params_list;
}

c_fn static int ecdh_get_ctx_params(void * vpecdhctx, OSSL_PARAM * params) {
  PROV_ECDH_CTX * pectx = (PROV_ECDH_CTX *)vpecdhctx;
  struct ecdh_get_ctx_params_st p;
  if (pectx == ((void *)0) || !ecdh_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.mode != ((void *)0)) {
    int mode = pectx->cofactor_mode;
    if (mode == -1) {
      mode = EC_KEY_get_flags(pectx->k) & 4096 ? 1 : 0;
    }
    if (!OSSL_PARAM_set_int(p.mode, mode))
      return 0;
  }
  if (p.kdf != ((void *)0)) {
    const char * kdf_type = ((void *)0);
    switch (pectx->kdf_type) {
    case PROV_ECDH_KDF_NONE:
      kdf_type = "";
    break;
    case PROV_ECDH_KDF_X9_63:
      kdf_type = "X963KDF";
    break;
    default:
      return 0;
    }
    if (!OSSL_PARAM_set_utf8_string(p.kdf, kdf_type))
      return 0;
  }
  if (p.digest != ((void *)0) && !OSSL_PARAM_set_utf8_string(p.digest, pectx->kdf_md == ((void *)0) ? "" : EVP_MD_get0_name(pectx->kdf_md))) {
    return 0;
  }
  if (p.len != ((void *)0) && !OSSL_PARAM_set_size_t(p.len, pectx->kdf_outlen))
    return 0;
  if (p.ukm != ((void *)0) && !OSSL_PARAM_set_octet_ptr(p.ukm, pectx->kdf_ukm, pectx->kdf_ukmlen))
    return 0;
  if (!1)
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * ecdh_gettable_ctx_params(void * vpecdhctx, void * provctx) {
  return ecdh_get_ctx_params_list;
}

c_fn static inline size_t ecdh_size(const EC_KEY * k) {
  size_t degree = 0;
  const EC_GROUP * group;
  if (k == ((void *)0) || (group = EC_KEY_get0_group(k)) == ((void *)0))
    return 0;
  degree = EC_GROUP_get_degree(group);
  return (degree + 7) / 8;
}

c_fn static inline int ecdh_plain_derive(void * vpecdhctx, unsigned char * secret, size_t * psecretlen, size_t outlen) {
  PROV_ECDH_CTX * pecdhctx = (PROV_ECDH_CTX *)vpecdhctx;
  int retlen;
  int ret = 0;
  size_t ecdhsize;
  size_t size;
  const EC_POINT * ppubkey = ((void *)0);
  EC_KEY * privk = ((void *)0);
  const EC_GROUP * group;
  const BIGNUM * cofactor;
  int key_cofactor_mode;
  int has_cofactor;
  if (pecdhctx->k == ((void *)0) || pecdhctx->peerk == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/exchange/ecdh_exch.c", 446, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  ecdhsize = ecdh_size(pecdhctx->k);
  if (secret == ((void *)0)) {
    *psecretlen = ecdhsize;
    return 1;
  }
  if ((group = EC_KEY_get0_group(pecdhctx->k)) == ((void *)0) || (cofactor = EC_GROUP_get0_cofactor(group)) == ((void *)0))
    return 0;
  has_cofactor = !BN_is_one(cofactor);
  size = outlen < ecdhsize ? outlen : ecdhsize;
  key_cofactor_mode = (EC_KEY_get_flags(pecdhctx->k) & 4096) ? 1 : 0;
  if (pecdhctx->cofactor_mode != -1 && pecdhctx->cofactor_mode != key_cofactor_mode && has_cofactor) {
    if ((privk = EC_KEY_dup(pecdhctx->k)) == ((void *)0))
      return 0;
    if (pecdhctx->cofactor_mode == 1) {
      EC_KEY_set_flags(privk, 4096);
    } else {
      EC_KEY_clear_flags(privk, 4096);
    }
  } else {
    privk = pecdhctx->k;
  }
  ppubkey = EC_KEY_get0_public_key(pecdhctx->peerk);
  retlen = ECDH_compute_key(secret, size, ppubkey, privk, ((void *)0));
  if (retlen <= 0)
    goto end;
  *psecretlen = retlen;
  ret = 1;
  end:
  if (privk != pecdhctx->k)
    EC_KEY_free(privk);
  return ret;
}

c_fn static inline int ecdh_X9_63_kdf_derive(void * vpecdhctx, unsigned char * secret, size_t * psecretlen, size_t outlen) {
  PROV_ECDH_CTX * pecdhctx = (PROV_ECDH_CTX *)vpecdhctx;
  unsigned char * stmp = ((void *)0);
  size_t stmplen;
  int ret = 0;
  if (secret == ((void *)0)) {
    *psecretlen = pecdhctx->kdf_outlen;
    return 1;
  }
  if (pecdhctx->kdf_outlen > outlen) {
    (ERR_new(), ERR_set_debug("providers/implementations/exchange/ecdh_exch.c", 547, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (!ecdh_plain_derive(vpecdhctx, ((void *)0), &stmplen, 0))
    return 0;
  if ((stmp = CRYPTO_secure_malloc(stmplen, "providers/implementations/exchange/ecdh_exch.c", 552)) == ((void *)0))
    return 0;
  if (!ecdh_plain_derive(vpecdhctx, stmp, &stmplen, stmplen))
    goto err;
  if (!ossl_ecdh_kdf_X9_63(secret, pecdhctx->kdf_outlen, stmp, stmplen, pecdhctx->kdf_ukm, pecdhctx->kdf_ukmlen, pecdhctx->kdf_md, pecdhctx->libctx, ((void *)0)))
    goto err;
  *psecretlen = pecdhctx->kdf_outlen;
  ret = 1;
  err:
  CRYPTO_secure_clear_free(stmp, stmplen, "providers/implementations/exchange/ecdh_exch.c", 569);
  return ret;
}

c_fn static int ecdh_derive(void * vpecdhctx, unsigned char * secret, size_t * psecretlen, size_t outlen) {
  PROV_ECDH_CTX * pecdhctx = (PROV_ECDH_CTX *)vpecdhctx;
  switch (pecdhctx->kdf_type) {
  case PROV_ECDH_KDF_NONE:
    return ecdh_plain_derive(vpecdhctx, secret, psecretlen, outlen);
  case PROV_ECDH_KDF_X9_63:
    return ecdh_X9_63_kdf_derive(vpecdhctx, secret, psecretlen, outlen);
  default:
    break;
  }
  return 0;
}

c_fn static void * ecdh_derive_skey(void * vpecdhctx, const char * key_type, void * provctx, OSSL_FUNC_skeymgmt_import_fn * import, size_t outlen, const OSSL_PARAM * params_in) {
  unsigned char * secret = ((void *)0);
  size_t secretlen = 0;
  void * ret = ((void *)0);
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  if (import == ((void *)0) || outlen == 0)
    return ((void *)0);
  if (ecdh_derive(vpecdhctx, secret, &secretlen, outlen) == 0)
    return ((void *)0);
  if ((secret = CRYPTO_malloc(secretlen, "providers/implementations/exchange/ecdh_exch.c", 604)) == ((void *)0))
    return ((void *)0);
  if (ecdh_derive(vpecdhctx, secret, &secretlen, outlen) == 0 || secretlen != outlen) {
    CRYPTO_clear_free(secret, secretlen, "providers/implementations/exchange/ecdh_exch.c", 609);
    return ((void *)0);
  }
  params[0] = OSSL_PARAM_construct_octet_string(OSSL_SKEY_PARAM_raw_bytes, (void *)secret, outlen);
  ret = import(provctx, 2, params);
  CRYPTO_clear_free(secret, secretlen, "providers/implementations/exchange/ecdh_exch.c", 618);
  return ret;
}

c_global const OSSL_DISPATCH ossl_ecdh_keyexch_functions[12] = {
  { 1, (void (*)(void))ecdh_newctx }, { 2, (void (*)(void))ecdh_init }, { 3, (void (*)(void))ecdh_derive }, { 11, (void (*)(void))ecdh_derive_skey }, { 4, (void (*)(void))ecdh_set_peer }, { 5, (void (*)(void))ecdh_freectx }, { 6, (void (*)(void))ecdh_dupctx }, { 7, (void (*)(void))ecdh_set_ctx_params },
  { 8, (void (*)(void))ecdh_settable_ctx_params }, { 9, (void (*)(void))ecdh_get_ctx_params }, { 10, (void (*)(void))ecdh_gettable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsExchange.EcdhExch
