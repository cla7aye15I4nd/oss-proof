import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKdfs.Sshkdf

open C99

c_tu_begin sourceTU "providers/implementations/kdfs/sshkdf.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_get_utf8_string_ptr(const OSSL_PARAM * p, const char * * val);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_squeeze_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_digest_fn(void *, const unsigned char *, size_t, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_digest_copyctx_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_serialize_fn(void *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_digest_deserialize_fn(void *, const unsigned char *, size_t);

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

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto int EVP_MD_xof(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_key;

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_global extern const char *const OSSL_KDF_PARAM_size;

c_global extern const char *const OSSL_KDF_PARAM_sshkdf_session_id;

c_global extern const char *const OSSL_KDF_PARAM_sshkdf_type;

c_global extern const char *const OSSL_KDF_PARAM_sshkdf_xcghash;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct evp_md_st {
  int type;
  int pkey_type;
  int md_size;
  unsigned long flags;
  int origin;
  int block_size;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_digest_newctx_fn * newctx;
  OSSL_FUNC_digest_init_fn * dinit;
  OSSL_FUNC_digest_update_fn * dupdate;
  OSSL_FUNC_digest_final_fn * dfinal;
  OSSL_FUNC_digest_squeeze_fn * dsqueeze;
  OSSL_FUNC_digest_digest_fn * digest;
  OSSL_FUNC_digest_freectx_fn * freectx;
  OSSL_FUNC_digest_copyctx_fn * copyctx;
  OSSL_FUNC_digest_dupctx_fn * dupctx;
  OSSL_FUNC_digest_get_params_fn * get_params;
  OSSL_FUNC_digest_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_digest_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_digest_gettable_params_fn * gettable_params;
  OSSL_FUNC_digest_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_digest_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_digest_serialize_fn * serialize;
  OSSL_FUNC_digest_deserialize_fn * deserialize;
};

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
c_global static const OSSL_PARAM sshkdf_set_ctx_params_list[7] = { { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("xcghash")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("session_id")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("type")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct sshkdf_set_ctx_params_st {
  OSSL_PARAM * digest;
  OSSL_PARAM * key;
  OSSL_PARAM * propq;
  OSSL_PARAM * sid;
  OSSL_PARAM * type;
  OSSL_PARAM * xcg;
};

c_pp "__attribute__((unused))"
c_fn static int sshkdf_set_ctx_params_decoder(const OSSL_PARAM * p, struct sshkdf_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_digest ? 1366 : s == OSSL_KDF_PARAM_key ? 1142 : s == OSSL_KDF_PARAM_properties ? 1599 : s == OSSL_KDF_PARAM_sshkdf_session_id ? 3171 : s == OSSL_KDF_PARAM_sshkdf_type ? 188 : s == OSSL_KDF_PARAM_sshkdf_xcghash ? 3722 : -1) {
        default:
          break;
        case 1366:
          goto ossl_kdf_param_digest;
        case 1142:
          goto ossl_kdf_param_key;
        case 1599:
          goto ossl_kdf_param_properties;
        case 3171:
          goto ossl_kdf_param_sshkdf_session_id;
        case 188:
          goto ossl_kdf_param_sshkdf_type;
        case 3722:
          goto ossl_kdf_param_sshkdf_xcghash;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        switch (s[1]) {
        default:
          break;
        case 'i':
          switch (s[2]) {
          default:
            break;
          case 'g':
            switch (s[3]) {
            default:
              break;
            case 'e':
              switch (s[4]) {
              default:
                break;
              case 's':
                switch (s[5]) {
                default:
                  break;
                case 't':
                  switch (s[6]) {
                  default:
                    break;
                  case '-':
                    break;
                  case '\x00':
                    ossl_kdf_param_digest:
                    if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/sshkdf.inc", 147, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
      case 'k':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 'y':
            switch (s[3]) {
            default:
              break;
            case '-':
              break;
            case '\x00':
              ossl_kdf_param_key:
              if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/sshkdf.inc", 189, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->key = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_kdf_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/sshkdf.inc", 203, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("ession_id", s + 1) == 0), 1)) {
          ossl_kdf_param_sshkdf_session_id:
          if (__builtin_expect(!!(r->sid != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/sshkdf.inc", 215, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->sid = (OSSL_PARAM *)p;
        }
      break;
      case 't':
        if (__builtin_expect(!!(strcmp("ype", s + 1) == 0), 1)) {
          ossl_kdf_param_sshkdf_type:
          if (__builtin_expect(!!(r->type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/sshkdf.inc", 227, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->type = (OSSL_PARAM *)p;
        }
      break;
      case 'x':
        if (__builtin_expect(!!(strcmp("cghash", s + 1) == 0), 1)) {
          ossl_kdf_param_sshkdf_xcghash:
          if (__builtin_expect(!!(r->xcg != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/sshkdf.inc", 239, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->xcg = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM sshkdf_get_ctx_params_list[2] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct sshkdf_get_ctx_params_st {
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int sshkdf_get_ctx_params_decoder(const OSSL_PARAM * p, struct sshkdf_get_ctx_params_st * r) {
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
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/sshkdf.inc", 318, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void * kdf_sshkdf_new(void * arg0);

c_proto static void * kdf_sshkdf_dup(void * arg0);

c_proto static void kdf_sshkdf_free(void * arg0);

c_proto static void kdf_sshkdf_reset(void * arg0);

c_proto static int kdf_sshkdf_derive(void * arg0, unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static const OSSL_PARAM * kdf_sshkdf_settable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_sshkdf_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * kdf_sshkdf_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_sshkdf_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int SSHKDF(const EVP_MD * evp_md, const unsigned char * key, size_t key_len, const unsigned char * xcghash, size_t xcghash_len, const unsigned char * session_id, size_t session_id_len, char type, unsigned char * okey, size_t okey_len);

c_typedef struct {
  void * provctx;
  PROV_DIGEST digest;
  unsigned char * key;
  size_t key_len;
  unsigned char * xcghash;
  size_t xcghash_len;
  char type;
  unsigned char * session_id;
  size_t session_id_len;
} KDF_SSHKDF;

c_fn static void * kdf_sshkdf_new(void * provctx) {
  KDF_SSHKDF * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kdfs/sshkdf.c", 75)) != ((void *)0)) {
    ctx->provctx = provctx;
  }
  return ctx;
}

c_fn static void kdf_sshkdf_free(void * vctx) {
  KDF_SSHKDF * ctx = (KDF_SSHKDF *)vctx;
  if (ctx != ((void *)0)) {
    kdf_sshkdf_reset(ctx);
    CRYPTO_free(ctx, "providers/implementations/kdfs/sshkdf.c", 88);
  }
}

c_fn static void kdf_sshkdf_reset(void * vctx) {
  KDF_SSHKDF * ctx = (KDF_SSHKDF *)vctx;
  void * provctx = ctx->provctx;
  ossl_prov_digest_reset(&ctx->digest);
  CRYPTO_clear_free(ctx->key, ctx->key_len, "providers/implementations/kdfs/sshkdf.c", 98);
  CRYPTO_clear_free(ctx->xcghash, ctx->xcghash_len, "providers/implementations/kdfs/sshkdf.c", 99);
  CRYPTO_clear_free(ctx->session_id, ctx->session_id_len, "providers/implementations/kdfs/sshkdf.c", 100);
  memset(ctx, 0, (sizeof((*ctx))));
  ctx->provctx = provctx;
}

c_fn static void * kdf_sshkdf_dup(void * vctx) {
  const KDF_SSHKDF * src = (const KDF_SSHKDF *)vctx;
  KDF_SSHKDF * dest;
  dest = kdf_sshkdf_new(src->provctx);
  if (dest != ((void *)0)) {
    if (!ossl_prov_memdup(src->key, src->key_len, &dest->key, &dest->key_len) || !ossl_prov_memdup(src->xcghash, src->xcghash_len, &dest->xcghash, &dest->xcghash_len) || !ossl_prov_memdup(src->session_id, src->session_id_len, &dest->session_id, &dest->session_id_len) || !ossl_prov_digest_copy(&dest->digest, &src->digest))
      goto err;
    dest->type = src->type;
  }
  return dest;
  err:
  kdf_sshkdf_free(dest);
  return ((void *)0);
}

c_fn static int sshkdf_set_membuf(unsigned char * * dst, size_t * dst_len, const OSSL_PARAM * p) {
  CRYPTO_clear_free(*dst, *dst_len, "providers/implementations/kdfs/sshkdf.c", 133);
  *dst = ((void *)0);
  *dst_len = 0;
  return OSSL_PARAM_get_octet_string(p, (void * *)dst, 0, dst_len);
}

c_fn static int kdf_sshkdf_derive(void * vctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  KDF_SSHKDF * ctx = (KDF_SSHKDF *)vctx;
  const EVP_MD * md;
  if (!ossl_prov_is_running() || !kdf_sshkdf_set_ctx_params(ctx, params))
    return 0;
  md = ossl_prov_digest_md(&ctx->digest);
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/sshkdf.c", 195, __func__), ERR_set_error)((57), (129), ((void *)0));
    return 0;
  }
  if (EVP_MD_get_size(md) <= 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/sshkdf.c", 200, __func__), ERR_set_error)((57), (218), ((void *)0));
    return 0;
  }
  if (ctx->key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/sshkdf.c", 204, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  if (ctx->xcghash == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/sshkdf.c", 208, __func__), ERR_set_error)((57), (135), ((void *)0));
    return 0;
  }
  if (ctx->session_id == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/sshkdf.c", 212, __func__), ERR_set_error)((57), (133), ((void *)0));
    return 0;
  }
  if (ctx->type == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/sshkdf.c", 216, __func__), ERR_set_error)((57), (134), ((void *)0));
    return 0;
  }
  return SSHKDF(md, ctx->key, ctx->key_len, ctx->xcghash, ctx->xcghash_len, ctx->session_id, ctx->session_id_len, ctx->type, key, keylen);
}

c_fn static int kdf_sshkdf_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct sshkdf_set_ctx_params_st p;
  KDF_SSHKDF * ctx = vctx;
  OSSL_LIB_CTX * provctx;
  if (ctx == ((void *)0) || !sshkdf_set_ctx_params_decoder(params, &p))
    return 0;
  provctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  if (!1)
    return 0;
  if (!1)
    return 0;
  if (p.digest != ((void *)0)) {
    const EVP_MD * md = ((void *)0);
    if (!ossl_prov_digest_load(&ctx->digest, p.digest, p.propq, provctx))
      return 0;
    md = ossl_prov_digest_md(&ctx->digest);
    if (EVP_MD_xof(md)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/sshkdf.c", 250, __func__), ERR_set_error)((57), (183), ((void *)0));
      return 0;
    }
  }
  if (p.key != ((void *)0)) {
    if (!sshkdf_set_membuf(&ctx->key, &ctx->key_len, p.key))
      return 0;
  }
  if (p.xcg != ((void *)0) && !sshkdf_set_membuf(&ctx->xcghash, &ctx->xcghash_len, p.xcg))
    return 0;
  if (p.sid != ((void *)0) && !sshkdf_set_membuf(&ctx->session_id, &ctx->session_id_len, p.sid))
    return 0;
  if (p.type != ((void *)0)) {
    const char * kdftype;
    if (!OSSL_PARAM_get_utf8_string_ptr(p.type, &kdftype))
      return 0;
    if (kdftype == ((void *)0) || p.type->data_size != 1)
      return 0;
    if (kdftype[0] < 65 || kdftype[0] > 70) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/sshkdf.c", 287, __func__), ERR_set_error)((57), (138), ((void *)0));
      return 0;
    }
    ctx->type = kdftype[0];
  }
  return 1;
}

c_fn static const OSSL_PARAM * kdf_sshkdf_settable_ctx_params(void * ctx, void * p_ctx) {
  return sshkdf_set_ctx_params_list;
}

c_fn static int kdf_sshkdf_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  KDF_SSHKDF * ctx = (KDF_SSHKDF *)vctx;
  struct sshkdf_get_ctx_params_st p;
  if (ctx == ((void *)0) || !sshkdf_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, (18446744073709551615UL)))
    return 0;
  if (!1)
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * kdf_sshkdf_gettable_ctx_params(void * ctx, void * p_ctx) {
  return sshkdf_get_ctx_params_list;
}

c_global const OSSL_DISPATCH ossl_kdf_sshkdf_functions[10] = {
  { 1, (void (*)(void))kdf_sshkdf_new }, { 2, (void (*)(void))kdf_sshkdf_dup }, { 3, (void (*)(void))kdf_sshkdf_free }, { 4, (void (*)(void))kdf_sshkdf_reset }, { 5, (void (*)(void))kdf_sshkdf_derive }, { 8, (void (*)(void))kdf_sshkdf_settable_ctx_params }, { 11, (void (*)(void))kdf_sshkdf_set_ctx_params }, { 7, (void (*)(void))kdf_sshkdf_gettable_ctx_params },
  { 10, (void (*)(void))kdf_sshkdf_get_ctx_params }, { 0, ((void *)0) }
};

c_fn static int SSHKDF(const EVP_MD * evp_md, const unsigned char * key, size_t key_len, const unsigned char * xcghash, size_t xcghash_len, const unsigned char * session_id, size_t session_id_len, char type, unsigned char * okey, size_t okey_len) {
  EVP_MD_CTX * md = ((void *)0);
  unsigned char digest[64];
  unsigned int dsize = 0;
  size_t cursize = 0;
  int ret = 0;
  md = EVP_MD_CTX_new();
  if (md == ((void *)0))
    return 0;
  if (!EVP_DigestInit_ex(md, evp_md, ((void *)0)))
    goto out;
  if (!EVP_DigestUpdate(md, key, key_len))
    goto out;
  if (!EVP_DigestUpdate(md, xcghash, xcghash_len))
    goto out;
  if (!EVP_DigestUpdate(md, &type, 1))
    goto out;
  if (!EVP_DigestUpdate(md, session_id, session_id_len))
    goto out;
  if (!EVP_DigestFinal_ex(md, digest, &dsize))
    goto out;
  if (okey_len < dsize) {
    memcpy(okey, digest, okey_len);
    ret = 1;
    goto out;
  }
  memcpy(okey, digest, dsize);
  for (cursize = dsize; cursize < okey_len; cursize += dsize) {
    if (!EVP_DigestInit_ex(md, evp_md, ((void *)0)))
      goto out;
    if (!EVP_DigestUpdate(md, key, key_len))
      goto out;
    if (!EVP_DigestUpdate(md, xcghash, xcghash_len))
      goto out;
    if (!EVP_DigestUpdate(md, okey, cursize))
      goto out;
    if (!EVP_DigestFinal_ex(md, digest, &dsize))
      goto out;
    if (okey_len < cursize + dsize) {
      memcpy(okey + cursize, digest, okey_len - cursize);
      ret = 1;
      goto out;
    }
    memcpy(okey + cursize, digest, dsize);
  }
  ret = 1;
  out:
  EVP_MD_CTX_free(md);
  OPENSSL_cleanse(digest, 64);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKdfs.Sshkdf
