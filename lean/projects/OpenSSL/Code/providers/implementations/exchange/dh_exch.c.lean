import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsExchange.DhExch

open C99

c_tu_begin sourceTU "providers/implementations/exchange/dh_exch.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct dh_st;

c_typedef struct dh_st DH;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_pp "void * CRYPTO_secure_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_uint(const OSSL_PARAM * p, unsigned int * val);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_get_utf8_string(const OSSL_PARAM * p, char * * val, size_t max_len);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_set_octet_ptr(OSSL_PARAM * p, const void * val, size_t used_len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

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

c_global extern const char *const OSSL_EXCHANGE_PARAM_kdf_digest;

c_global extern const char *const OSSL_EXCHANGE_PARAM_kdf_digest_props;

c_global extern const char *const OSSL_EXCHANGE_PARAM_kdf_outlen;

c_global extern const char *const OSSL_EXCHANGE_PARAM_kdf_type;

c_global extern const char *const OSSL_EXCHANGE_PARAM_kdf_ukm;

c_global extern const char *const OSSL_EXCHANGE_PARAM_pad;

c_global extern const char *const OSSL_KDF_PARAM_cek_alg;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto extern void DH_free(DH * dh);

c_proto extern int DH_up_ref(DH * dh);

c_proto extern int DH_size(const DH * dh);

c_proto extern int DH_compute_key(unsigned char * key, const BIGNUM * pub_key, DH * dh);

c_proto extern int DH_compute_key_padded(unsigned char * key, const BIGNUM * pub_key, DH * dh);

c_proto extern void DH_get0_key(const DH * dh, const BIGNUM * * pub_key, const BIGNUM * * priv_key);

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

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_xof(const EVP_MD * md);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_MD_up_ref(EVP_MD * md);

c_proto void EVP_MD_free(EVP_MD * md);

c_struct ffc_params_st {
  BIGNUM * p;
  BIGNUM * q;
  BIGNUM * g;
  BIGNUM * j;
  unsigned char * seed;
  size_t seedlen;
  int pcounter;
  int nid;
  int gindex;
  int h;
  unsigned int flags;
  const char * mdname;
  const char * mdprops;
  int keylength;
};

c_typedef struct ffc_params_st FFC_PARAMS;

c_proto int ossl_ffc_params_cmp(const FFC_PARAMS * a, const FFC_PARAMS * b, int ignore_q);

c_proto FFC_PARAMS * ossl_dh_get0_params(DH * dh);

c_proto int ossl_dh_kdf_X9_42_asn1(unsigned char * out, size_t outlen, const unsigned char * Z, size_t Zlen, const char * cek_alg, const unsigned char * ukm, size_t ukmlen, const EVP_MD * md, OSSL_LIB_CTX * libctx, const char * propq);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM dh_set_ctx_params_list[8] = { { (("pad")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("kdf-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("kdf-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("kdf-digest-props")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("kdf-outlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("kdf-ukm")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("cekalg")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct dh_set_ctx_params_st {
  OSSL_PARAM * cekalg;
  OSSL_PARAM * digest;
  OSSL_PARAM * kdf;
  OSSL_PARAM * len;
  OSSL_PARAM * pad;
  OSSL_PARAM * propq;
  OSSL_PARAM * ukm;
};

c_pp "__attribute__((unused))"
c_fn static int dh_set_ctx_params_decoder(const OSSL_PARAM * p, struct dh_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_EXCHANGE_PARAM_kdf_digest ? 3149 : s == OSSL_EXCHANGE_PARAM_kdf_digest_props ? 1339 : s == OSSL_EXCHANGE_PARAM_kdf_outlen ? 3160 : s == OSSL_EXCHANGE_PARAM_kdf_type ? 3582 : s == OSSL_EXCHANGE_PARAM_kdf_ukm ? 3706 : s == OSSL_EXCHANGE_PARAM_pad ? 3364 : s == OSSL_KDF_PARAM_cek_alg ? 3851 : -1) {
        default:
          break;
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
        case 3364:
          goto ossl_exchange_param_pad;
        case 3851:
          goto ossl_kdf_param_cek_alg;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ekalg", s + 1) == 0), 1)) {
          ossl_kdf_param_cek_alg:
          if (__builtin_expect(!!(r->cekalg != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/exchange/dh_exch.inc", 115, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cekalg = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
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
                                (ERR_new(), ERR_set_debug("./providers/implementations/exchange/dh_exch.inc", 181, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                              r->propq = (OSSL_PARAM *)p;
                            }
                          break;
                          case '\x00':
                            ossl_exchange_param_kdf_digest:
                            if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("./providers/implementations/exchange/dh_exch.inc", 192, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                    (ERR_new(), ERR_set_debug("./providers/implementations/exchange/dh_exch.inc", 209, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->len = (OSSL_PARAM *)p;
                }
              break;
              case 't':
                if (__builtin_expect(!!(strcmp("ype", s + 5) == 0), 1)) {
                  ossl_exchange_param_kdf_type:
                  if (__builtin_expect(!!(r->kdf != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/exchange/dh_exch.inc", 221, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->kdf = (OSSL_PARAM *)p;
                }
              break;
              case 'u':
                if (__builtin_expect(!!(strcmp("km", s + 5) == 0), 1)) {
                  ossl_exchange_param_kdf_ukm:
                  if (__builtin_expect(!!(r->ukm != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/exchange/dh_exch.inc", 233, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
      case 'p':
        if (__builtin_expect(!!(strcmp("ad", s + 1) == 0), 1)) {
          ossl_exchange_param_pad:
          if (__builtin_expect(!!(r->pad != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/exchange/dh_exch.inc", 264, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->pad = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM dh_get_ctx_params_list[6] = { { (("kdf-type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("kdf-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("kdf-outlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("kdf-ukm")), (7), ((((void *)0))), (0), ((size_t)-1) }, { (("cekalg")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct dh_get_ctx_params_st {
  OSSL_PARAM * cekalg;
  OSSL_PARAM * digest;
  OSSL_PARAM * kdf;
  OSSL_PARAM * len;
  OSSL_PARAM * ukm;
};

c_pp "__attribute__((unused))"
c_fn static int dh_get_ctx_params_decoder(const OSSL_PARAM * p, struct dh_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_EXCHANGE_PARAM_kdf_digest ? 3149 : s == OSSL_EXCHANGE_PARAM_kdf_outlen ? 3160 : s == OSSL_EXCHANGE_PARAM_kdf_type ? 3582 : s == OSSL_EXCHANGE_PARAM_kdf_ukm ? 3706 : s == OSSL_KDF_PARAM_cek_alg ? 3851 : -1) {
        default:
          break;
        case 3149:
          goto ossl_exchange_param_kdf_digest;
        case 3160:
          goto ossl_exchange_param_kdf_outlen;
        case 3582:
          goto ossl_exchange_param_kdf_type;
        case 3706:
          goto ossl_exchange_param_kdf_ukm;
        case 3851:
          goto ossl_kdf_param_cek_alg;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ekalg", s + 1) == 0), 1)) {
          ossl_kdf_param_cek_alg:
          if (__builtin_expect(!!(r->cekalg != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/exchange/dh_exch.inc", 349, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cekalg = (OSSL_PARAM *)p;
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
                    (ERR_new(), ERR_set_debug("./providers/implementations/exchange/dh_exch.inc", 391, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->digest = (OSSL_PARAM *)p;
                }
              break;
              case 'o':
                if (__builtin_expect(!!(strcmp("utlen", s + 5) == 0), 1)) {
                  ossl_exchange_param_kdf_outlen:
                  if (__builtin_expect(!!(r->len != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/exchange/dh_exch.inc", 403, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->len = (OSSL_PARAM *)p;
                }
              break;
              case 't':
                if (__builtin_expect(!!(strcmp("ype", s + 5) == 0), 1)) {
                  ossl_exchange_param_kdf_type:
                  if (__builtin_expect(!!(r->kdf != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/exchange/dh_exch.inc", 415, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->kdf = (OSSL_PARAM *)p;
                }
              break;
              case 'u':
                if (__builtin_expect(!!(strcmp("km", s + 5) == 0), 1)) {
                  ossl_exchange_param_kdf_ukm:
                  if (__builtin_expect(!!(r->ukm != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/exchange/dh_exch.inc", 427, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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

c_proto static void * dh_newctx(void * arg0);

c_proto static int dh_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int dh_set_peer(void * arg0, void * arg1);

c_proto static int dh_derive(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static void dh_freectx(void * arg0);

c_proto static void * dh_dupctx(void * arg0);

c_proto static int dh_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * dh_settable_ctx_params(void * arg0, void * arg1);

c_proto static int dh_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * dh_gettable_ctx_params(void * arg0, void * arg1);

c_enum kdf_type { PROV_DH_KDF_NONE = 0, PROV_DH_KDF_X9_42_ASN1 };

c_typedef struct {
  OSSL_LIB_CTX * libctx;
  DH * dh;
  DH * dhpeer;
  unsigned int pad : 1;
  enum kdf_type kdf_type;
  EVP_MD * kdf_md;
  unsigned char * kdf_ukm;
  size_t kdf_ukmlen;
  size_t kdf_outlen;
  char * kdf_cekalg;
} PROV_DH_CTX;

c_fn static void * dh_newctx(void * provctx) {
  PROV_DH_CTX * pdhctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  pdhctx = CRYPTO_zalloc((sizeof(PROV_DH_CTX)), "providers/implementations/exchange/dh_exch.c", 98);
  if (pdhctx == ((void *)0))
    return ((void *)0);
  pdhctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  pdhctx->kdf_type = PROV_DH_KDF_NONE;
  return pdhctx;
}

c_fn static int dh_init(void * vpdhctx, void * vdh, const OSSL_PARAM * params) {
  PROV_DH_CTX * pdhctx = (PROV_DH_CTX *)vpdhctx;
  if (!ossl_prov_is_running() || pdhctx == ((void *)0) || vdh == ((void *)0) || !DH_up_ref(vdh))
    return 0;
  DH_free(pdhctx->dh);
  pdhctx->dh = vdh;
  pdhctx->kdf_type = PROV_DH_KDF_NONE;
  if (!dh_set_ctx_params(pdhctx, params))
    return 0;
  return 1;
}

c_fn static int dh_match_params(DH * priv, DH * peer) {
  int ret;
  int ignore_q = 1;
  FFC_PARAMS * dhparams_priv = ossl_dh_get0_params(priv);
  FFC_PARAMS * dhparams_peer = ossl_dh_get0_params(peer);
  if (dhparams_priv != ((void *)0) && dhparams_priv->q != ((void *)0))
    ignore_q = 0;
  ret = dhparams_priv != ((void *)0) && dhparams_peer != ((void *)0) && ossl_ffc_params_cmp(dhparams_priv, dhparams_peer, ignore_q);
  if (!ret)
    (ERR_new(), ERR_set_debug("providers/implementations/exchange/dh_exch.c", 168, __func__), ERR_set_error)((57), (203), ((void *)0));
  return ret;
}

c_fn static int dh_set_peer(void * vpdhctx, void * vdh) {
  PROV_DH_CTX * pdhctx = (PROV_DH_CTX *)vpdhctx;
  if (!ossl_prov_is_running() || pdhctx == ((void *)0) || vdh == ((void *)0) || !dh_match_params(vdh, pdhctx->dh) || !DH_up_ref(vdh))
    return 0;
  DH_free(pdhctx->dhpeer);
  pdhctx->dhpeer = vdh;
  return 1;
}

c_fn static int dh_plain_derive(void * vpdhctx, unsigned char * secret, size_t * secretlen, size_t outlen, unsigned int pad) {
  PROV_DH_CTX * pdhctx = (PROV_DH_CTX *)vpdhctx;
  int ret;
  size_t dhsize;
  const BIGNUM * pub_key = ((void *)0);
  if (pdhctx->dh == ((void *)0) || pdhctx->dhpeer == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/exchange/dh_exch.c", 197, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  dhsize = (size_t)DH_size(pdhctx->dh);
  if (secret == ((void *)0)) {
    *secretlen = dhsize;
    return 1;
  }
  if (outlen < dhsize) {
    (ERR_new(), ERR_set_debug("providers/implementations/exchange/dh_exch.c", 207, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  DH_get0_key(pdhctx->dhpeer, &pub_key, ((void *)0));
  if (pad)
    ret = DH_compute_key_padded(secret, pub_key, pdhctx->dh);
  else
    ret = DH_compute_key(secret, pub_key, pdhctx->dh);
  if (ret <= 0)
    return 0;
  *secretlen = ret;
  return 1;
}

c_fn static int dh_X9_42_kdf_derive(void * vpdhctx, unsigned char * secret, size_t * secretlen, size_t outlen) {
  PROV_DH_CTX * pdhctx = (PROV_DH_CTX *)vpdhctx;
  unsigned char * stmp = ((void *)0);
  size_t stmplen;
  int ret = 0;
  if (secret == ((void *)0)) {
    *secretlen = pdhctx->kdf_outlen;
    return 1;
  }
  if (pdhctx->kdf_outlen > outlen) {
    (ERR_new(), ERR_set_debug("providers/implementations/exchange/dh_exch.c", 237, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (!dh_plain_derive(pdhctx, ((void *)0), &stmplen, 0, 1))
    return 0;
  if ((stmp = CRYPTO_secure_malloc(stmplen, "providers/implementations/exchange/dh_exch.c", 242)) == ((void *)0))
    return 0;
  if (!dh_plain_derive(pdhctx, stmp, &stmplen, stmplen, 1))
    goto err;
  if (pdhctx->kdf_type == PROV_DH_KDF_X9_42_ASN1) {
    if (!ossl_dh_kdf_X9_42_asn1(secret, pdhctx->kdf_outlen, stmp, stmplen, pdhctx->kdf_cekalg, pdhctx->kdf_ukm, pdhctx->kdf_ukmlen, pdhctx->kdf_md, pdhctx->libctx, ((void *)0)))
      goto err;
  }
  *secretlen = pdhctx->kdf_outlen;
  ret = 1;
  err:
  CRYPTO_secure_clear_free(stmp, stmplen, "providers/implementations/exchange/dh_exch.c", 261);
  return ret;
}

c_fn static int dh_derive(void * vpdhctx, unsigned char * secret, size_t * psecretlen, size_t outlen) {
  PROV_DH_CTX * pdhctx = (PROV_DH_CTX *)vpdhctx;
  if (!ossl_prov_is_running())
    return 0;
  switch (pdhctx->kdf_type) {
  case PROV_DH_KDF_NONE:
    return dh_plain_derive(pdhctx, secret, psecretlen, outlen, pdhctx->pad);
  case PROV_DH_KDF_X9_42_ASN1:
    return dh_X9_42_kdf_derive(pdhctx, secret, psecretlen, outlen);
  default:
    break;
  }
  return 0;
}

c_fn static void dh_freectx(void * vpdhctx) {
  PROV_DH_CTX * pdhctx = (PROV_DH_CTX *)vpdhctx;
  CRYPTO_free(pdhctx->kdf_cekalg, "providers/implementations/exchange/dh_exch.c", 289);
  DH_free(pdhctx->dh);
  DH_free(pdhctx->dhpeer);
  EVP_MD_free(pdhctx->kdf_md);
  CRYPTO_clear_free(pdhctx->kdf_ukm, pdhctx->kdf_ukmlen, "providers/implementations/exchange/dh_exch.c", 293);
  CRYPTO_free(pdhctx, "providers/implementations/exchange/dh_exch.c", 295);
}

c_fn static void * dh_dupctx(void * vpdhctx) {
  PROV_DH_CTX * srcctx = (PROV_DH_CTX *)vpdhctx;
  PROV_DH_CTX * dstctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  dstctx = CRYPTO_zalloc((sizeof((*srcctx))), "providers/implementations/exchange/dh_exch.c", 306);
  if (dstctx == ((void *)0))
    return ((void *)0);
  *dstctx = *srcctx;
  dstctx->dh = ((void *)0);
  dstctx->dhpeer = ((void *)0);
  dstctx->kdf_md = ((void *)0);
  dstctx->kdf_ukm = ((void *)0);
  dstctx->kdf_cekalg = ((void *)0);
  if (srcctx->dh != ((void *)0) && !DH_up_ref(srcctx->dh))
    goto err;
  else
    dstctx->dh = srcctx->dh;
  if (srcctx->dhpeer != ((void *)0) && !DH_up_ref(srcctx->dhpeer))
    goto err;
  else
    dstctx->dhpeer = srcctx->dhpeer;
  if (srcctx->kdf_md != ((void *)0) && !EVP_MD_up_ref(srcctx->kdf_md))
    goto err;
  else
    dstctx->kdf_md = srcctx->kdf_md;
  if (srcctx->kdf_ukm != ((void *)0) && srcctx->kdf_ukmlen > 0) {
    dstctx->kdf_ukm = CRYPTO_memdup((srcctx->kdf_ukm), srcctx->kdf_ukmlen, "providers/implementations/exchange/dh_exch.c", 335);
    if (dstctx->kdf_ukm == ((void *)0))
      goto err;
  }
  if (srcctx->kdf_cekalg != ((void *)0)) {
    dstctx->kdf_cekalg = CRYPTO_strdup(srcctx->kdf_cekalg, "providers/implementations/exchange/dh_exch.c", 341);
    if (dstctx->kdf_cekalg == ((void *)0))
      goto err;
  }
  return dstctx;
  err:
  dh_freectx(dstctx);
  return ((void *)0);
}

c_fn static int dh_set_ctx_params(void * vpdhctx, const OSSL_PARAM * params) {
  PROV_DH_CTX * pdhctx = (PROV_DH_CTX *)vpdhctx;
  struct dh_set_ctx_params_st p;
  unsigned int pad;
  char name[80] = { '\x00' };
  char * str = ((void *)0);
  if (pdhctx == ((void *)0) || !dh_set_ctx_params_decoder(params, &p))
    return 0;
  if (!1)
    return 0;
  if (!1)
    return 0;
  if (p.kdf != ((void *)0)) {
    str = name;
    if (!OSSL_PARAM_get_utf8_string(p.kdf, &str, (sizeof((name)))))
      return 0;
    if (name[0] == '\x00')
      pdhctx->kdf_type = PROV_DH_KDF_NONE;
    else
      if (strcmp(name, "X942KDF-ASN1") == 0)
        pdhctx->kdf_type = PROV_DH_KDF_X9_42_ASN1;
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
    EVP_MD_free(pdhctx->kdf_md);
    pdhctx->kdf_md = EVP_MD_fetch(pdhctx->libctx, name, mdprops);
    if (pdhctx->kdf_md == ((void *)0))
      return 0;
    if (EVP_MD_xof(pdhctx->kdf_md)) {
      (ERR_new(), ERR_set_debug("providers/implementations/exchange/dh_exch.c", 400, __func__), ERR_set_error)((57), (183), ((void *)0));
      return 0;
    }
  }
  if (p.len != ((void *)0)) {
    size_t outlen;
    if (!OSSL_PARAM_get_size_t(p.len, &outlen))
      return 0;
    pdhctx->kdf_outlen = outlen;
  }
  if (p.ukm != ((void *)0)) {
    void * tmp_ukm = ((void *)0);
    size_t tmp_ukmlen;
    CRYPTO_free(pdhctx->kdf_ukm, "providers/implementations/exchange/dh_exch.c", 424);
    pdhctx->kdf_ukm = ((void *)0);
    pdhctx->kdf_ukmlen = 0;
    if (p.ukm->data != ((void *)0) && p.ukm->data_size != 0) {
      if (!OSSL_PARAM_get_octet_string(p.ukm, &tmp_ukm, 0, &tmp_ukmlen))
        return 0;
      pdhctx->kdf_ukm = tmp_ukm;
      pdhctx->kdf_ukmlen = tmp_ukmlen;
    }
  }
  if (p.pad != ((void *)0)) {
    if (!OSSL_PARAM_get_uint(p.pad, &pad))
      return 0;
    pdhctx->pad = pad ? 1 : 0;
  }
  if (p.cekalg != ((void *)0)) {
    str = name;
    CRYPTO_free(pdhctx->kdf_cekalg, "providers/implementations/exchange/dh_exch.c", 445);
    pdhctx->kdf_cekalg = ((void *)0);
    if (p.cekalg->data != ((void *)0) && p.cekalg->data_size != 0) {
      if (!OSSL_PARAM_get_utf8_string(p.cekalg, &str, (sizeof((name)))))
        return 0;
      pdhctx->kdf_cekalg = CRYPTO_strdup(name, "providers/implementations/exchange/dh_exch.c", 450);
      if (pdhctx->kdf_cekalg == ((void *)0))
        return 0;
    }
  }
  return 1;
}

c_fn static const OSSL_PARAM * dh_settable_ctx_params(void * vpdhctx, void * provctx) {
  return dh_set_ctx_params_list;
}

c_fn static const OSSL_PARAM * dh_gettable_ctx_params(void * vpdhctx, void * provctx) {
  return dh_get_ctx_params_list;
}

c_fn static int dh_get_ctx_params(void * vpdhctx, OSSL_PARAM * params) {
  PROV_DH_CTX * pdhctx = (PROV_DH_CTX *)vpdhctx;
  struct dh_get_ctx_params_st p;
  if (pdhctx == ((void *)0) || !dh_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.kdf != ((void *)0)) {
    const char * kdf_type = ((void *)0);
    switch (pdhctx->kdf_type) {
    case PROV_DH_KDF_NONE:
      kdf_type = "";
    break;
    case PROV_DH_KDF_X9_42_ASN1:
      kdf_type = "X942KDF-ASN1";
    break;
    default:
      return 0;
    }
    if (!OSSL_PARAM_set_utf8_string(p.kdf, kdf_type))
      return 0;
  }
  if (p.digest != ((void *)0) && !OSSL_PARAM_set_utf8_string(p.digest, pdhctx->kdf_md == ((void *)0) ? "" : EVP_MD_get0_name(pdhctx->kdf_md))) {
    return 0;
  }
  if (p.len != ((void *)0) && !OSSL_PARAM_set_size_t(p.len, pdhctx->kdf_outlen))
    return 0;
  if (p.ukm != ((void *)0) && !OSSL_PARAM_set_octet_ptr(p.ukm, pdhctx->kdf_ukm, pdhctx->kdf_ukmlen))
    return 0;
  if (p.cekalg != ((void *)0) && !OSSL_PARAM_set_utf8_string(p.cekalg, pdhctx->kdf_cekalg == ((void *)0) ? "" : pdhctx->kdf_cekalg))
    return 0;
  if (!1)
    return 0;
  return 1;
}

c_global const OSSL_DISPATCH ossl_dh_keyexch_functions[11] = {
  { 1, (void (*)(void))dh_newctx }, { 2, (void (*)(void))dh_init }, { 3, (void (*)(void))dh_derive }, { 4, (void (*)(void))dh_set_peer }, { 5, (void (*)(void))dh_freectx }, { 6, (void (*)(void))dh_dupctx }, { 7, (void (*)(void))dh_set_ctx_params }, { 8, (void (*)(void))dh_settable_ctx_params },
  { 9, (void (*)(void))dh_get_ctx_params }, { 10, (void (*)(void))dh_gettable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsExchange.DhExch
