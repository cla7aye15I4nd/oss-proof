import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKdfs.Ikev2kdf

open C99

c_tu_begin sourceTU "providers/implementations/kdfs/ikev2kdf.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef unsigned char __uint8_t;

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_mac_st;

c_typedef struct evp_mac_st EVP_MAC;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kdf_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_kdf_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_freectx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_reset_fn(void *);

c_typedef_fn int OSSL_FUNC_kdf_derive_fn(void *, unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_kdf_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_is_a(const EVP_MD * md, const char * name);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto EVP_MAC * EVP_MAC_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto void EVP_MAC_free(EVP_MAC * mac);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_new(EVP_MAC * mac);

c_proto void EVP_MAC_CTX_free(EVP_MAC_CTX * ctx);

c_proto int EVP_MAC_init(EVP_MAC_CTX * ctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto int EVP_MAC_update(EVP_MAC_CTX * ctx, const unsigned char * data, size_t datalen);

c_proto int EVP_MAC_final(EVP_MAC_CTX * ctx, unsigned char * out, size_t * outl, size_t outsize);

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_ikev2kdf_ni;

c_global extern const char *const OSSL_KDF_PARAM_ikev2kdf_nr;

c_global extern const char *const OSSL_KDF_PARAM_ikev2kdf_spii;

c_global extern const char *const OSSL_KDF_PARAM_ikev2kdf_spir;

c_global extern const char *const OSSL_KDF_PARAM_key;

c_global extern const char *const OSSL_KDF_PARAM_mode;

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_global extern const char *const OSSL_KDF_PARAM_secret;

c_global extern const char *const OSSL_KDF_PARAM_seed;

c_global extern const char *const OSSL_KDF_PARAM_size;

c_global extern const char *const OSSL_MAC_PARAM_digest;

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

c_typedef struct {
  const EVP_MD * md;
  EVP_MD * alloc_md;
} PROV_DIGEST;

c_proto int ossl_prov_digest_load(PROV_DIGEST * pd, const OSSL_PARAM * digest, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx);

c_proto void ossl_prov_digest_reset(PROV_DIGEST * pd);

c_proto int ossl_prov_digest_copy(PROV_DIGEST * dst, const PROV_DIGEST * src);

c_proto const EVP_MD * ossl_prov_digest_md(const PROV_DIGEST * pd);

c_proto int ossl_prov_memdup(const void * src, size_t src_len, unsigned char * * dest, size_t * dest_len);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ikev2_set_ctx_params_list[11] = {
  { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("ni")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("nr")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("spii")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("spir")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) },
  { (("secret")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("mode")), (1), ((((void *)0))), ((sizeof(int32_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_struct ikev2_set_ctx_params_st {
  OSSL_PARAM * digest;
  OSSL_PARAM * mode;
  OSSL_PARAM * ni;
  OSSL_PARAM * nr;
  OSSL_PARAM * propq;
  OSSL_PARAM * secret;
  OSSL_PARAM * seedkey;
  OSSL_PARAM * sk_d;
  OSSL_PARAM * spii;
  OSSL_PARAM * spir;
};

c_pp "__attribute__((unused))"
c_fn static int ikev2_set_ctx_params_decoder(const OSSL_PARAM * p, struct ikev2_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_digest ? 1366 : s == OSSL_KDF_PARAM_ikev2kdf_ni ? 4095 : s == OSSL_KDF_PARAM_ikev2kdf_nr ? 4098 : s == OSSL_KDF_PARAM_ikev2kdf_spii ? 4012 : s == OSSL_KDF_PARAM_ikev2kdf_spir ? 4017 : s == OSSL_KDF_PARAM_key ? 1142 : s == OSSL_KDF_PARAM_mode ? 934 : s == OSSL_KDF_PARAM_properties ? 1599 : s == OSSL_KDF_PARAM_secret ? 3872 : s == OSSL_KDF_PARAM_seed ? 953 : -1) {
        default:
          break;
        case 1366:
          goto ossl_kdf_param_digest;
        case 4095:
          goto ossl_kdf_param_ikev2kdf_ni;
        case 4098:
          goto ossl_kdf_param_ikev2kdf_nr;
        case 4012:
          goto ossl_kdf_param_ikev2kdf_spii;
        case 4017:
          goto ossl_kdf_param_ikev2kdf_spir;
        case 1142:
          goto ossl_kdf_param_key;
        case 934:
          goto ossl_kdf_param_mode;
        case 1599:
          goto ossl_kdf_param_properties;
        case 3872:
          goto ossl_kdf_param_secret;
        case 953:
          goto ossl_kdf_param_seed;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_kdf_param_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/ikev2kdf.inc", 104, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("ey", s + 1) == 0), 1)) {
          ossl_kdf_param_key:
          if (__builtin_expect(!!(r->sk_d != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/ikev2kdf.inc", 116, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->sk_d = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ode", s + 1) == 0), 1)) {
          ossl_kdf_param_mode:
          if (__builtin_expect(!!(r->mode != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/ikev2kdf.inc", 128, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->mode = (OSSL_PARAM *)p;
        }
      break;
      case 'n':
        switch (s[1]) {
        default:
          break;
        case 'i':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            ossl_kdf_param_ikev2kdf_ni:
            if (__builtin_expect(!!(r->ni != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/ikev2kdf.inc", 147, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
          r->ni = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            ossl_kdf_param_ikev2kdf_nr:
            if (__builtin_expect(!!(r->nr != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/ikev2kdf.inc", 162, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
          r->nr = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_kdf_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/ikev2kdf.inc", 175, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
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
            if (__builtin_expect(!!(strcmp("ret", s + 3) == 0), 1)) {
              ossl_kdf_param_secret:
              if (__builtin_expect(!!(r->secret != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/ikev2kdf.inc", 195, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->secret = (OSSL_PARAM *)p;
            }
          break;
          case 'e':
            if (__builtin_expect(!!(strcmp("d", s + 3) == 0), 1)) {
              ossl_kdf_param_seed:
              if (__builtin_expect(!!(r->seedkey != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/ikev2kdf.inc", 207, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->seedkey = (OSSL_PARAM *)p;
            }
          }
        break;
        case 'p':
          switch (s[2]) {
          default:
            break;
          case 'i':
            switch (s[3]) {
            default:
              break;
            case 'i':
              switch (s[4]) {
              default:
                break;
              case '\x00':
                ossl_kdf_param_ikev2kdf_spii:
                if (__builtin_expect(!!(r->spii != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/ikev2kdf.inc", 231, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
              r->spii = (OSSL_PARAM *)p;
              }
            break;
            case 'r':
              switch (s[4]) {
              default:
                break;
              case '\x00':
                ossl_kdf_param_ikev2kdf_spir:
                if (__builtin_expect(!!(r->spir != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/ikev2kdf.inc", 246, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
              r->spir = (OSSL_PARAM *)p;
              }
            }
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ikev2_get_ctx_params_list[2] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ikev2_get_ctx_params_st {
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int ikev2_get_ctx_params_decoder(const OSSL_PARAM * p, struct ikev2_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_size ? 2294 : -1) {
        default:
          break;
        case 2294:
          goto ossl_kdf_param_size;
        }
      switch (s[0]) {
      default:
        break;
      case 'f':
        break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_kdf_param_size:
          if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/ikev2kdf.inc", 321, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void * kdf_ikev2kdf_new(void * arg0);

c_proto static void * kdf_ikev2kdf_dup(void * arg0);

c_proto static void kdf_ikev2kdf_free(void * arg0);

c_proto static void kdf_ikev2kdf_reset(void * arg0);

c_proto static int kdf_ikev2kdf_derive(void * arg0, unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static const OSSL_PARAM * kdf_ikev2kdf_settable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_ikev2kdf_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * kdf_ikev2kdf_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_ikev2kdf_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int IKEV2_GEN(OSSL_LIB_CTX * libctx, unsigned char * seedkey, const size_t keylen, char * md_name, const unsigned char * ni, const size_t ni_len, const unsigned char * nr, const size_t nr_len, const unsigned char * shared_secret, const size_t shared_secret_len);

c_proto static int IKEV2_REKEY(OSSL_LIB_CTX * libctx, unsigned char * seedkey, const size_t keylen, char * md_name, const unsigned char * ni, const size_t ni_len, const unsigned char * nr, const size_t nr_len, const unsigned char * shared_secret, const size_t shared_secret_len, const unsigned char * sk_d, const size_t skd_len);

c_proto static int IKEV2_DKM(OSSL_LIB_CTX * libctx, unsigned char * dkm, const size_t len_out, const EVP_MD * evp_md, const unsigned char * seedkey, const size_t seedkey_len, const unsigned char * ni, const size_t ni_len, const unsigned char * nr, const size_t nr_len, const unsigned char * spii, const size_t spii_len, const unsigned char * spir, const size_t spir_len, const unsigned char * shared_secret, const size_t shared_secret_len);

c_typedef struct {
  OSSL_LIB_CTX * libctx;
  PROV_DIGEST digest;
  uint8_t * secret;
  size_t secret_len;
  uint8_t * seedkey;
  size_t seedkey_len;
  uint8_t * ni;
  size_t ni_len;
  uint8_t * nr;
  size_t nr_len;
  uint8_t * spii;
  size_t spii_len;
  uint8_t * spir;
  size_t spir_len;
  uint8_t * sk_d;
  size_t sk_d_len;
  int mode;
} KDF_IKEV2KDF;

c_fn static void * kdf_ikev2kdf_new(void * provctx) {
  KDF_IKEV2KDF * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kdfs/ikev2kdf.c", 97)) != ((void *)0))
    ctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  return ctx;
}

c_fn static void * kdf_ikev2kdf_dup(void * vctx) {
  KDF_IKEV2KDF * src = (KDF_IKEV2KDF *)vctx;
  KDF_IKEV2KDF * dest = ((void *)0);
  dest = CRYPTO_zalloc((sizeof((*src))), "providers/implementations/kdfs/ikev2kdf.c", 107);
  if (dest != ((void *)0)) {
    dest->libctx = src->libctx;
    if ((src->secret != ((void *)0)) && (!ossl_prov_memdup(src->secret, src->secret_len, &dest->secret, &dest->secret_len)))
      goto err;
    if ((src->seedkey != ((void *)0)) && (!ossl_prov_memdup(src->seedkey, src->seedkey_len, &dest->seedkey, &dest->seedkey_len)))
      goto err;
    if ((src->ni != ((void *)0)) && (!ossl_prov_memdup(src->ni, src->ni_len, &dest->ni, &dest->ni_len)))
      goto err;
    if ((src->nr != ((void *)0)) && (!ossl_prov_memdup(src->nr, src->nr_len, &dest->nr, &dest->nr_len)))
      goto err;
    if ((src->spii != ((void *)0)) && (!ossl_prov_memdup(src->spii, src->spii_len, &dest->spii, &dest->spii_len)))
      goto err;
    if ((src->spir != ((void *)0)) && (!ossl_prov_memdup(src->spir, src->spir_len, &dest->spir, &dest->spir_len)))
      goto err;
    if ((src->sk_d != ((void *)0)) && (!ossl_prov_memdup(src->sk_d, src->sk_d_len, &dest->sk_d, &dest->sk_d_len)))
      goto err;
    if (!ossl_prov_digest_copy(&dest->digest, &src->digest))
      goto err;
    dest->mode = src->mode;
  }
  return dest;
  err:
  kdf_ikev2kdf_free(dest);
  return ((void *)0);
}

c_fn static void kdf_ikev2kdf_free(void * vctx) {
  KDF_IKEV2KDF * ctx = (KDF_IKEV2KDF *)vctx;
  if (ctx != ((void *)0)) {
    kdf_ikev2kdf_reset(ctx);
    CRYPTO_free(ctx, "providers/implementations/kdfs/ikev2kdf.c", 155);
  }
}

c_fn static void kdf_ikev2kdf_reset(void * vctx) {
  KDF_IKEV2KDF * ctx = (KDF_IKEV2KDF *)vctx;
  OSSL_LIB_CTX * libctx = ctx->libctx;
  ossl_prov_digest_reset(&ctx->digest);
  CRYPTO_clear_free(ctx->secret, ctx->secret_len, "providers/implementations/kdfs/ikev2kdf.c", 165);
  CRYPTO_clear_free(ctx->seedkey, ctx->seedkey_len, "providers/implementations/kdfs/ikev2kdf.c", 166);
  CRYPTO_clear_free(ctx->sk_d, ctx->sk_d_len, "providers/implementations/kdfs/ikev2kdf.c", 167);
  CRYPTO_clear_free(ctx->ni, ctx->ni_len, "providers/implementations/kdfs/ikev2kdf.c", 168);
  CRYPTO_clear_free(ctx->nr, ctx->nr_len, "providers/implementations/kdfs/ikev2kdf.c", 169);
  CRYPTO_clear_free(ctx->spii, ctx->spii_len, "providers/implementations/kdfs/ikev2kdf.c", 170);
  CRYPTO_clear_free(ctx->spir, ctx->spir_len, "providers/implementations/kdfs/ikev2kdf.c", 171);
  memset(ctx, 0, (sizeof((*ctx))));
  ctx->libctx = libctx;
}

c_fn static int ikev2kdf_set_membuf(unsigned char * * dst, size_t * dst_len, const OSSL_PARAM * p) {
  CRYPTO_clear_free(*dst, *dst_len, "providers/implementations/kdfs/ikev2kdf.c", 179);
  *dst = ((void *)0);
  *dst_len = 0;
  return OSSL_PARAM_get_octet_string(p, (void * *)dst, 0, dst_len);
}

c_fn static int ikev2_common_check_ctx_params(KDF_IKEV2KDF * ctx) {
  if (ctx->ni == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 188, __func__), ERR_set_error)((57), (263), ((void *)0));
    return 0;
  }
  if (ctx->nr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 193, __func__), ERR_set_error)((57), (263), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int ikev2_check_secret_and_pad(KDF_IKEV2KDF * ctx) {
  size_t pad_len = 0;
  uint8_t * new_secret = ((void *)0);
  if (ctx->secret_len == 0)
    return 1;
  if ((ctx->secret_len < 28) || (ctx->secret_len > 1024)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 225, __func__), ERR_set_error)((57), (265), ((void *)0));
    return 0;
  }
  if ((ctx->secret_len == 32) || (ctx->secret_len == 48) || (ctx->secret_len == 66) || (ctx->secret_len == 128) || (ctx->secret_len == 256) || (ctx->secret_len == 384) || (ctx->secret_len == 512) || (ctx->secret_len == 768) || (ctx->secret_len == 1024))
    return 1;
  if (ctx->secret_len < 32)
    pad_len = 32 - ctx->secret_len;
  else
    if ((ctx->secret_len > 32) && (ctx->secret_len < 48))
      pad_len = 48 - ctx->secret_len;
    else
      if ((ctx->secret_len > 48) && (ctx->secret_len < 66))
        pad_len = 66 - ctx->secret_len;
      else
        if ((ctx->secret_len > 66) && (ctx->secret_len < 128))
          pad_len = 128 - ctx->secret_len;
        else
          if ((ctx->secret_len > 128) && (ctx->secret_len < 256))
            pad_len = 256 - ctx->secret_len;
          else
            if ((ctx->secret_len > 256) && (ctx->secret_len < 384))
              pad_len = 384 - ctx->secret_len;
            else
              if ((ctx->secret_len > 384) && (ctx->secret_len < 512))
                pad_len = 512 - ctx->secret_len;
              else
                if ((ctx->secret_len > 512) && (ctx->secret_len < 768))
                  pad_len = 768 - ctx->secret_len;
                else
                  if (ctx->secret_len > 768)
                    pad_len = 1024 - ctx->secret_len;
  new_secret = CRYPTO_zalloc(ctx->secret_len + pad_len, "providers/implementations/kdfs/ikev2kdf.c", 266);
  if (new_secret == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 268, __func__), ERR_set_error)((57), ((256 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  memcpy(new_secret + pad_len, ctx->secret, ctx->secret_len);
  CRYPTO_clear_free(ctx->secret, ctx->secret_len, "providers/implementations/kdfs/ikev2kdf.c", 272);
  ctx->secret = new_secret;
  ctx->secret_len += pad_len;
  return 1;
}

c_fn static int kdf_ikev2kdf_derive(void * vctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  KDF_IKEV2KDF * ctx = (KDF_IKEV2KDF *)vctx;
  const EVP_MD * md;
  size_t md_size;
  int value = 0;
  if (!ossl_prov_is_running() || !kdf_ikev2kdf_set_ctx_params(ctx, params))
    return 0;
  md = ossl_prov_digest_md(&ctx->digest);
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 291, __func__), ERR_set_error)((57), (129), ((void *)0));
    return 0;
  }
  value = EVP_MD_get_size(md);
  if (value <= 0)
    return 0;
  md_size = (size_t)value;
  if (!ikev2_common_check_ctx_params(ctx))
    return 0;
  switch (ctx->mode) {
  case 0:
    if ((ctx->secret == ((void *)0)) || (ctx->secret_len == 0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 305, __func__), ERR_set_error)((57), (132), ((void *)0));
      return 0;
    }
  if (keylen != md_size) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 309, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  if (!ikev2_check_secret_and_pad(ctx))
    return 0;
  return (IKEV2_GEN(ctx->libctx, key, keylen, (char *)EVP_MD_get0_name(md), ctx->ni, ctx->ni_len, ctx->nr, ctx->nr_len, ctx->secret, ctx->secret_len));
  case 1:
    if ((ctx->spii != ((void *)0)) && (ctx->spii_len != 0) && (ctx->spir != ((void *)0)) && (ctx->spir_len != 0) && (ctx->secret == ((void *)0)) && (ctx->secret_len == 0)) {
      if ((ctx->seedkey == ((void *)0)) || (ctx->seedkey_len == 0)) {
        (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 335, __func__), ERR_set_error)((57), (128), ((void *)0));
        return 0;
      }
      if (ctx->seedkey_len != md_size) {
        (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 339, __func__), ERR_set_error)((57), (105), ((void *)0));
        return 0;
      }
      if ((keylen < md_size) || (keylen > 2048)) {
        (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 343, __func__), ERR_set_error)((57), (105), ((void *)0));
        return 0;
      }
      return (IKEV2_DKM(ctx->libctx, key, keylen, md, ctx->seedkey, ctx->seedkey_len, ctx->ni, ctx->ni_len, ctx->nr, ctx->nr_len, ctx->spii, ctx->spii_len, ctx->spir, ctx->spir_len, ((void *)0), 0));
    } else
      if ((ctx->spii == ((void *)0)) && (ctx->spir == ((void *)0)) && (ctx->spii_len == 0) && (ctx->spir_len == 0)) {
        if ((ctx->sk_d == ((void *)0)) || (ctx->sk_d_len == 0)) {
          (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 354, __func__), ERR_set_error)((57), (262), ((void *)0));
          return 0;
        }
        if ((keylen < md_size) || (keylen > 2048)) {
          (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 358, __func__), ERR_set_error)((57), (105), ((void *)0));
          return 0;
        }
        if ((ctx->secret != ((void *)0) && ctx->secret_len == 0) || (ctx->secret == ((void *)0) && ctx->secret_len != 0)) {
          (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 364, __func__), ERR_set_error)((57), (132), ((void *)0));
          return 0;
        }
        if (!ikev2_check_secret_and_pad(ctx))
          return 0;
        return (IKEV2_DKM(ctx->libctx, key, keylen, md, ctx->sk_d, ctx->sk_d_len, ctx->ni, ctx->ni_len, ctx->nr, ctx->nr_len, ((void *)0), 0, ((void *)0), 0, ctx->secret, ctx->secret_len));
      } else {
        (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 375, __func__), ERR_set_error)((57), (261), ((void *)0));
        return 0;
      }
  case 2:
    if ((ctx->secret == ((void *)0)) || (ctx->secret_len == 0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 380, __func__), ERR_set_error)((57), (132), ((void *)0));
      return 0;
    }
  if ((ctx->sk_d == ((void *)0)) || (ctx->sk_d_len == 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 384, __func__), ERR_set_error)((57), (262), ((void *)0));
    return 0;
  }
  if (ctx->sk_d_len != md_size) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 388, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  if (keylen != md_size) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 392, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  if (!ikev2_check_secret_and_pad(ctx))
    return 0;
  return (IKEV2_REKEY(ctx->libctx, key, keylen, (char *)EVP_MD_get0_name(md), ctx->ni, ctx->ni_len, ctx->nr, ctx->nr_len, ctx->secret, ctx->secret_len, ctx->sk_d, ctx->sk_d_len));
  default:
    ;
  }
  return 0;
}

c_fn static int kdf_ikev2kdf_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct ikev2_set_ctx_params_st p;
  KDF_IKEV2KDF * ctx = vctx;
  const EVP_MD * md;
  if (params == ((void *)0))
    return 1;
  if (ctx == ((void *)0) || !ikev2_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.digest != ((void *)0)) {
    if (!ossl_prov_digest_load(&ctx->digest, p.digest, p.propq, ctx->libctx))
      return 0;
    md = ossl_prov_digest_md(&ctx->digest);
    if (md == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 424, __func__), ERR_set_error)((57), (129), ((void *)0));
      return 0;
    }
    if (!EVP_MD_is_a(md, "SHA1") && !EVP_MD_is_a(md, "SHA224") && !EVP_MD_is_a(md, "SHA256") && !EVP_MD_is_a(md, "SHA384") && !EVP_MD_is_a(md, "SHA512"))
      return 0;
  }
  if (p.ni != ((void *)0)) {
    if (!ikev2kdf_set_membuf(&ctx->ni, &ctx->ni_len, p.ni))
      return 0;
    if ((ctx->ni_len < 8) || (ctx->ni_len > 256)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 440, __func__), ERR_set_error)((57), (264), ((void *)0));
      return 0;
    }
  }
  if (p.nr != ((void *)0)) {
    if (!ikev2kdf_set_membuf(&ctx->nr, &ctx->nr_len, p.nr))
      return 0;
    if ((ctx->nr_len < 8) || (ctx->nr_len > 256)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 449, __func__), ERR_set_error)((57), (264), ((void *)0));
      return 0;
    }
  }
  if (p.spii != ((void *)0))
    if (!ikev2kdf_set_membuf(&ctx->spii, &ctx->spii_len, p.spii))
      return 0;
  if (p.spir != ((void *)0))
    if (!ikev2kdf_set_membuf(&ctx->spir, &ctx->spir_len, p.spir))
      return 0;
  if (p.secret != ((void *)0))
    if (!ikev2kdf_set_membuf(&ctx->secret, &ctx->secret_len, p.secret))
      return 0;
  if (p.seedkey != ((void *)0))
    if (!ikev2kdf_set_membuf(&ctx->seedkey, &ctx->seedkey_len, p.seedkey))
      return 0;
  if (p.sk_d != ((void *)0))
    if (!ikev2kdf_set_membuf(&ctx->sk_d, &ctx->sk_d_len, p.sk_d))
      return 0;
  if (p.mode != ((void *)0)) {
    if (!OSSL_PARAM_get_int(p.mode, &ctx->mode))
      return 0;
    if ((ctx->mode != 0) && (ctx->mode != 1) && (ctx->mode != 2)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 474, __func__), ERR_set_error)((57), (125), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn static const OSSL_PARAM * kdf_ikev2kdf_settable_ctx_params(void * ctx, void * p_ctx) {
  return ikev2_set_ctx_params_list;
}

c_fn static int kdf_ikev2kdf_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  struct ikev2_get_ctx_params_st p;
  KDF_IKEV2KDF * ctx = vctx;
  if (ctx == ((void *)0) || !ikev2_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0)) {
    int sz = 0;
    const EVP_MD * md = ((void *)0);
    md = ossl_prov_digest_md(&ctx->digest);
    if (md == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/ikev2kdf.c", 501, __func__), ERR_set_error)((57), (129), ((void *)0));
      return 0;
    }
    sz = EVP_MD_get_size(md);
    if (sz <= 0)
      return 0;
    if (!OSSL_PARAM_set_size_t(p.size, (size_t)sz))
      return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * kdf_ikev2kdf_gettable_ctx_params(void * ctx, void * p_ctx) {
  return ikev2_get_ctx_params_list;
}

c_global const OSSL_DISPATCH ossl_kdf_ikev2kdf_functions[10] = {
  { 1, (void (*)(void))kdf_ikev2kdf_new }, { 2, (void (*)(void))kdf_ikev2kdf_dup }, { 3, (void (*)(void))kdf_ikev2kdf_free }, { 4, (void (*)(void))kdf_ikev2kdf_reset }, { 5, (void (*)(void))kdf_ikev2kdf_derive }, { 8, (void (*)(void))kdf_ikev2kdf_settable_ctx_params }, { 11, (void (*)(void))kdf_ikev2kdf_set_ctx_params }, { 7, (void (*)(void))kdf_ikev2kdf_gettable_ctx_params },
  { 10, (void (*)(void))kdf_ikev2kdf_get_ctx_params }, { 0, ((void *)0) }
};

c_fn static int IKEV2_GEN(OSSL_LIB_CTX * libctx, unsigned char * seedkey, const size_t keylen, char * md_name, const unsigned char * ni, const size_t ni_len, const unsigned char * nr, const size_t nr_len, const unsigned char * shared_secret, const size_t shared_secret_len) {
  EVP_MAC_CTX * ctx = ((void *)0);
  EVP_MAC * mac = ((void *)0);
  size_t outl = 0;
  int ret = 0;
  unsigned char * nonce = ((void *)0);
  OSSL_PARAM params[2] = { OSSL_PARAM_construct_utf8_string(OSSL_MAC_PARAM_digest, md_name, 0), OSSL_PARAM_construct_end() };
  nonce = CRYPTO_malloc(ni_len + nr_len, "providers/implementations/kdfs/ikev2kdf.c", 570);
  if (nonce == ((void *)0))
    return ret;
  memcpy(nonce, ni, ni_len);
  memcpy(nonce + ni_len, nr, nr_len);
  mac = EVP_MAC_fetch(libctx, (char *)"HMAC", ((void *)0));
  if ((mac == ((void *)0)) || ((ctx = EVP_MAC_CTX_new(mac)) == ((void *)0)) || (!EVP_MAC_init(ctx, nonce, ni_len + nr_len, params)) || (!EVP_MAC_update(ctx, shared_secret, shared_secret_len)) || (!EVP_MAC_final(ctx, seedkey, &outl, keylen)) || (outl != keylen))
    goto err;
  ret = 1;
  err:
  CRYPTO_clear_free(nonce, ni_len + nr_len, "providers/implementations/kdfs/ikev2kdf.c", 587);
  EVP_MAC_CTX_free(ctx);
  EVP_MAC_free(mac);
  return ret;
}

c_fn static int IKEV2_REKEY(OSSL_LIB_CTX * libctx, unsigned char * seedkey, const size_t keylen, char * md_name, const unsigned char * ni, const size_t ni_len, const unsigned char * nr, const size_t nr_len, const unsigned char * shared_secret, const size_t shared_secret_len, const unsigned char * sk_d, const size_t sk_d_len) {
  EVP_MAC_CTX * ctx = ((void *)0);
  EVP_MAC * mac = ((void *)0);
  size_t outl = 0;
  int ret = 0;
  OSSL_PARAM params[2] = { OSSL_PARAM_construct_utf8_string(OSSL_MAC_PARAM_digest, md_name, 0), OSSL_PARAM_construct_end() };
  mac = EVP_MAC_fetch(libctx, "HMAC", ((void *)0));
  if ((mac == ((void *)0)) || ((ctx = EVP_MAC_CTX_new(mac)) == ((void *)0)) || (!EVP_MAC_init(ctx, sk_d, sk_d_len, params)) || (!EVP_MAC_update(ctx, shared_secret, shared_secret_len)) || (!EVP_MAC_update(ctx, ni, ni_len)) || (!EVP_MAC_update(ctx, nr, nr_len)) || (!EVP_MAC_final(ctx, seedkey, &outl, keylen)) || (outl != keylen))
    goto err;
  ret = 1;
  err:
  EVP_MAC_CTX_free(ctx);
  EVP_MAC_free(mac);
  return ret;
}

c_fn static int IKEV2_DKM(OSSL_LIB_CTX * libctx, unsigned char * dkm, const size_t len_out, const EVP_MD * evp_md, const unsigned char * seedkey, const size_t seedkey_len, const unsigned char * ni, const size_t ni_len, const unsigned char * nr, const size_t nr_len, const unsigned char * spii, const size_t spii_len, const unsigned char * spir, const size_t spir_len, const unsigned char * shared_secret, const size_t shared_secret_len) {
  EVP_MAC_CTX * ctx = ((void *)0);
  EVP_MAC * mac = ((void *)0);
  size_t outl = 0;
  size_t hmac_len = 0;
  size_t ii;
  unsigned char * hmac = ((void *)0);
  int ret = 0;
  size_t md_size = 0;
  int value = 0;
  unsigned char counter = 1;
  OSSL_PARAM params[2] = { OSSL_PARAM_construct_utf8_string(OSSL_MAC_PARAM_digest, (char *)EVP_MD_get0_name(evp_md), 0), OSSL_PARAM_construct_end() };
  value = EVP_MD_get_size(evp_md);
  if (value <= 0)
    return 0;
  md_size = (size_t)value;
  hmac_len = ((len_out + md_size - 1) / md_size) * md_size;
  hmac = CRYPTO_malloc(hmac_len, "providers/implementations/kdfs/ikev2kdf.c", 712);
  if (hmac == ((void *)0))
    return 0;
  mac = EVP_MAC_fetch(libctx, "HMAC", ((void *)0));
  if ((mac == ((void *)0)) || ((ctx = EVP_MAC_CTX_new(mac)) == ((void *)0)))
    goto err;
  for (ii = 0; ii < len_out; ii += md_size) {
    if (!EVP_MAC_init(ctx, seedkey, seedkey_len, params))
      goto err;
    if (ii != 0)
      if (!EVP_MAC_update(ctx, &hmac[ii - md_size], md_size))
        goto err;
    if (shared_secret != ((void *)0))
      if (!EVP_MAC_update(ctx, shared_secret, shared_secret_len))
        goto err;
    if (!EVP_MAC_update(ctx, ni, ni_len) || !EVP_MAC_update(ctx, nr, nr_len))
      goto err;
    if (spii != ((void *)0))
      if (!EVP_MAC_update(ctx, spii, spii_len) || !EVP_MAC_update(ctx, spir, spir_len))
        goto err;
    if (!EVP_MAC_update(ctx, &counter, 1))
      goto err;
    if (!EVP_MAC_final(ctx, &hmac[ii], &outl, md_size))
      goto err;
    counter++;
  }
  memcpy(dkm, hmac, len_out);
  ret = 1;
  err:
  CRYPTO_clear_free(hmac, hmac_len, "providers/implementations/kdfs/ikev2kdf.c", 751);
  EVP_MAC_CTX_free(ctx);
  EVP_MAC_free(mac);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKdfs.Ikev2kdf
