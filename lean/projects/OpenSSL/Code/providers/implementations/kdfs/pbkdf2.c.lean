import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKdfs.Pbkdf2

open C99

c_tu_begin sourceTU "providers/implementations/kdfs/pbkdf2.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct hmac_ctx_st;

c_typedef struct hmac_ctx_st HMAC_CTX;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_get_uint64(const OSSL_PARAM * p, uint64_t * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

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

c_proto extern HMAC_CTX * HMAC_CTX_new(void);

c_proto extern void HMAC_CTX_free(HMAC_CTX * ctx);

c_proto extern int HMAC_Init_ex(HMAC_CTX * ctx, const void * key, int len, const EVP_MD * md, ENGINE * impl);

c_proto extern int HMAC_Update(HMAC_CTX * ctx, const unsigned char * data, size_t len);

c_proto extern int HMAC_Final(HMAC_CTX * ctx, unsigned char * md, unsigned int * len);

c_proto extern int HMAC_CTX_copy(HMAC_CTX * dctx, HMAC_CTX * sctx);

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_iter;

c_global extern const char *const OSSL_KDF_PARAM_password;

c_global extern const char *const OSSL_KDF_PARAM_pkcs5;

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_global extern const char *const OSSL_KDF_PARAM_salt;

c_global extern const char *const OSSL_KDF_PARAM_size;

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
c_global static const OSSL_PARAM pbkdf2_set_ctx_params_list[7] = { { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("pass")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("salt")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("iter")), (2), ((((void *)0))), ((sizeof(uint64_t))), ((size_t)-1) }, { (("pkcs5")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct pbkdf2_set_ctx_params_st {
  OSSL_PARAM * digest;
  OSSL_PARAM * iter;
  OSSL_PARAM * pkcs5;
  OSSL_PARAM * propq;
  OSSL_PARAM * pw;
  OSSL_PARAM * salt;
};

c_pp "__attribute__((unused))"
c_fn static int pbkdf2_set_ctx_params_decoder(const OSSL_PARAM * p, struct pbkdf2_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_digest ? 1366 : s == OSSL_KDF_PARAM_iter ? 4022 : s == OSSL_KDF_PARAM_password ? 4027 : s == OSSL_KDF_PARAM_pkcs5 ? 3959 : s == OSSL_KDF_PARAM_properties ? 1599 : s == OSSL_KDF_PARAM_salt ? 4032 : -1) {
        default:
          break;
        case 1366:
          goto ossl_kdf_param_digest;
        case 4022:
          goto ossl_kdf_param_iter;
        case 4027:
          goto ossl_kdf_param_password;
        case 3959:
          goto ossl_kdf_param_pkcs5;
        case 1599:
          goto ossl_kdf_param_properties;
        case 4032:
          goto ossl_kdf_param_salt;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_kdf_param_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/pbkdf2.inc", 84, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("ter", s + 1) == 0), 1)) {
          ossl_kdf_param_iter:
          if (__builtin_expect(!!(r->iter != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/pbkdf2.inc", 96, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->iter = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'a':
          if (__builtin_expect(!!(strcmp("ss", s + 2) == 0), 1)) {
            ossl_kdf_param_password:
            if (__builtin_expect(!!(r->pw != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/pbkdf2.inc", 112, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pw = (OSSL_PARAM *)p;
          }
        break;
        case 'k':
          if (__builtin_expect(!!(strcmp("cs5", s + 2) == 0), 1)) {
            ossl_kdf_param_pkcs5:
            if (__builtin_expect(!!(r->pkcs5 != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/pbkdf2.inc", 124, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pkcs5 = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("operties", s + 2) == 0), 1)) {
            ossl_kdf_param_properties:
            if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/pbkdf2.inc", 136, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->propq = (OSSL_PARAM *)p;
          }
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("alt", s + 1) == 0), 1)) {
          ossl_kdf_param_salt:
          if (__builtin_expect(!!(r->salt != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/pbkdf2.inc", 149, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->salt = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM pbkdf2_get_ctx_params_list[2] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct pbkdf2_get_ctx_params_st {
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int pbkdf2_get_ctx_params_decoder(const OSSL_PARAM * p, struct pbkdf2_get_ctx_params_st * r) {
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
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/pbkdf2.inc", 228, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void * kdf_pbkdf2_new(void * arg0);

c_proto static void * kdf_pbkdf2_dup(void * arg0);

c_proto static void kdf_pbkdf2_free(void * arg0);

c_proto static void kdf_pbkdf2_reset(void * arg0);

c_proto static int kdf_pbkdf2_derive(void * arg0, unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static const OSSL_PARAM * kdf_pbkdf2_settable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_pbkdf2_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * kdf_pbkdf2_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_pbkdf2_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_typedef struct {
  void * provctx;
  unsigned char * pass;
  size_t pass_len;
  unsigned char * salt;
  size_t salt_len;
  uint64_t iter;
  PROV_DIGEST digest;
  int lower_bound_checks;
} KDF_PBKDF2;

c_proto static int pbkdf2_derive(KDF_PBKDF2 * ctx, const char * pass, size_t passlen, const unsigned char * salt, int saltlen, uint64_t iter, const EVP_MD * digest, unsigned char * key, size_t keylen, int lower_bound_checks);

c_proto static void kdf_pbkdf2_init(KDF_PBKDF2 * ctx);

c_fn static void * kdf_pbkdf2_new_no_init(void * provctx) {
  KDF_PBKDF2 * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kdfs/pbkdf2.c", 108);
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->provctx = provctx;
  ;
  return ctx;
}

c_fn static void * kdf_pbkdf2_new(void * provctx) {
  KDF_PBKDF2 * ctx = kdf_pbkdf2_new_no_init(provctx);
  if (ctx != ((void *)0))
    kdf_pbkdf2_init(ctx);
  return ctx;
}

c_fn static void kdf_pbkdf2_cleanup(KDF_PBKDF2 * ctx) {
  ossl_prov_digest_reset(&ctx->digest);
  CRYPTO_free(ctx->salt, "providers/implementations/kdfs/pbkdf2.c", 131);
  CRYPTO_clear_free(ctx->pass, ctx->pass_len, "providers/implementations/kdfs/pbkdf2.c", 133);
  memset(ctx, 0, (sizeof((*ctx))));
}

c_fn static void kdf_pbkdf2_free(void * vctx) {
  KDF_PBKDF2 * ctx = (KDF_PBKDF2 *)vctx;
  if (ctx != ((void *)0)) {
    kdf_pbkdf2_cleanup(ctx);
    CRYPTO_free(ctx, "providers/implementations/kdfs/pbkdf2.c", 143);
  }
}

c_fn static void kdf_pbkdf2_reset(void * vctx) {
  KDF_PBKDF2 * ctx = (KDF_PBKDF2 *)vctx;
  void * provctx = ctx->provctx;
  kdf_pbkdf2_cleanup(ctx);
  ctx->provctx = provctx;
  kdf_pbkdf2_init(ctx);
}

c_fn static void * kdf_pbkdf2_dup(void * vctx) {
  const KDF_PBKDF2 * src = (const KDF_PBKDF2 *)vctx;
  KDF_PBKDF2 * dest;
  dest = kdf_pbkdf2_new_no_init(src->provctx);
  if (dest != ((void *)0)) {
    if (!ossl_prov_memdup(src->salt, src->salt_len, &dest->salt, &dest->salt_len) || !ossl_prov_memdup(src->pass, src->pass_len, &dest->pass, &dest->pass_len) || !ossl_prov_digest_copy(&dest->digest, &src->digest))
      goto err;
    dest->iter = src->iter;
    dest->lower_bound_checks = src->lower_bound_checks;
  }
  return dest;
  err:
  kdf_pbkdf2_free(dest);
  return ((void *)0);
}

c_fn static void kdf_pbkdf2_init(KDF_PBKDF2 * ctx) {
  OSSL_PARAM param;
  OSSL_LIB_CTX * provctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  param = OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_digest, "SHA1", 0);
  if (!ossl_prov_digest_load(&ctx->digest, &param, ((void *)0), provctx))
    ossl_prov_digest_reset(&ctx->digest);
  ctx->iter = 2048;
  ctx->lower_bound_checks = 0;
}

c_fn static int pbkdf2_set_membuf(unsigned char * * buffer, size_t * buflen, const OSSL_PARAM * p) {
  CRYPTO_clear_free(*buffer, *buflen, "providers/implementations/kdfs/pbkdf2.c", 203);
  *buffer = ((void *)0);
  *buflen = 0;
  if (p->data_size == 0) {
    if ((*buffer = CRYPTO_malloc(1, "providers/implementations/kdfs/pbkdf2.c", 208)) == ((void *)0))
      return 0;
  } else
    if (p->data != ((void *)0)) {
      if (!OSSL_PARAM_get_octet_string(p, (void * *)buffer, 0, buflen))
        return 0;
    }
  return 1;
}

c_fn static int pbkdf2_lower_bound_check_passed(int saltlen, uint64_t iter, size_t keylen, size_t passlen, int * error, const char * * desc) {
  uint64_t min_iter = 1000;
  if (passlen < (1)) {
    *error = 254;
    if (desc != ((void *)0))
      *desc = "Weak password";
    return 0;
  }
  if ((keylen * 8) < 112) {
    *error = 171;
    if (desc != ((void *)0))
      *desc = "Key size";
    return 0;
  }
  if (saltlen < (128 / 8)) {
    *error = 112;
    if (desc != ((void *)0))
      *desc = "Salt size";
    return 0;
  }
  if (iter < min_iter) {
    *error = 123;
    if (desc != ((void *)0))
      *desc = "Iteration count";
    return 0;
  }
  return 1;
}

c_fn static int lower_bound_check_passed(KDF_PBKDF2 * ctx, int saltlen, uint64_t iter, size_t keylen, size_t passlen, int lower_bound_checks) {
  if (lower_bound_checks) {
    int error = 0;
    int passed = pbkdf2_lower_bound_check_passed(saltlen, iter, keylen, passlen, &error, ((void *)0));
    if (!passed) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/pbkdf2.c", 294, __func__), ERR_set_error)((57), (error), ((void *)0));
      return 0;
    }
  } else
    if (iter < 1) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/pbkdf2.c", 298, __func__), ERR_set_error)((57), (123), ((void *)0));
      return 0;
    }
  return 1;
}

c_fn static int kdf_pbkdf2_derive(void * vctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  KDF_PBKDF2 * ctx = (KDF_PBKDF2 *)vctx;
  const EVP_MD * md;
  if (!ossl_prov_is_running() || !kdf_pbkdf2_set_ctx_params(ctx, params))
    return 0;
  if (ctx->pass == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/pbkdf2.c", 316, __func__), ERR_set_error)((57), (130), ((void *)0));
    return 0;
  }
  if (ctx->salt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/pbkdf2.c", 321, __func__), ERR_set_error)((57), (131), ((void *)0));
    return 0;
  }
  md = ossl_prov_digest_md(&ctx->digest);
  return pbkdf2_derive(ctx, (char *)ctx->pass, ctx->pass_len, ctx->salt, (int)ctx->salt_len, ctx->iter, md, key, keylen, ctx->lower_bound_checks);
}

c_fn static int kdf_pbkdf2_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct pbkdf2_set_ctx_params_st p;
  KDF_PBKDF2 * ctx = vctx;
  OSSL_LIB_CTX * provctx;
  int pkcs5;
  uint64_t iter;
  const EVP_MD * md;
  if (ctx == ((void *)0) || !pbkdf2_set_ctx_params_decoder(params, &p))
    return 0;
  provctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  if (p.digest != ((void *)0)) {
    if (!ossl_prov_digest_load(&ctx->digest, p.digest, p.propq, provctx))
      return 0;
    md = ossl_prov_digest_md(&ctx->digest);
    if (EVP_MD_xof(md)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/pbkdf2.c", 350, __func__), ERR_set_error)((57), (183), ((void *)0));
      return 0;
    }
  }
  if (p.pkcs5 != ((void *)0)) {
    if (!OSSL_PARAM_get_int(p.pkcs5, &pkcs5))
      return 0;
    ctx->lower_bound_checks = pkcs5 == 0;
  }
  if (p.pw != ((void *)0)) {
    if (ctx->lower_bound_checks != 0 && p.pw->data_size < (1)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/pbkdf2.c", 369, __func__), ERR_set_error)(57, 254, "password length %zu should be at least %d", p.pw->data_size, (1));
      return 0;
    }
    if (!pbkdf2_set_membuf(&ctx->pass, &ctx->pass_len, p.pw))
      return 0;
  }
  if (p.salt != ((void *)0)) {
    if (!lower_bound_check_passed(ctx, (int)p.salt->data_size, (18446744073709551615UL), (18446744073709551615UL), (18446744073709551615UL), ctx->lower_bound_checks))
      return 0;
    if (!pbkdf2_set_membuf(&ctx->salt, &ctx->salt_len, p.salt))
      return 0;
  }
  if (p.iter != ((void *)0)) {
    if (!OSSL_PARAM_get_uint64(p.iter, &iter))
      return 0;
    if (!lower_bound_check_passed(ctx, 2147483647, iter, (18446744073709551615UL), (18446744073709551615UL), ctx->lower_bound_checks))
      return 0;
    ctx->iter = iter;
  }
  return 1;
}

c_fn static const OSSL_PARAM * kdf_pbkdf2_settable_ctx_params(void * ctx, void * p_ctx) {
  return pbkdf2_set_ctx_params_list;
}

c_fn static int kdf_pbkdf2_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  KDF_PBKDF2 * ctx = vctx;
  struct pbkdf2_get_ctx_params_st p;
  if (ctx == ((void *)0) || !pbkdf2_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, (18446744073709551615UL)))
    return 0;
  if (!1)
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * kdf_pbkdf2_gettable_ctx_params(void * ctx, void * p_ctx) {
  return pbkdf2_get_ctx_params_list;
}

c_global const OSSL_DISPATCH ossl_kdf_pbkdf2_functions[10] = {
  { 1, (void (*)(void))kdf_pbkdf2_new }, { 2, (void (*)(void))kdf_pbkdf2_dup }, { 3, (void (*)(void))kdf_pbkdf2_free }, { 4, (void (*)(void))kdf_pbkdf2_reset }, { 5, (void (*)(void))kdf_pbkdf2_derive }, { 8, (void (*)(void))kdf_pbkdf2_settable_ctx_params }, { 11, (void (*)(void))kdf_pbkdf2_set_ctx_params }, { 7, (void (*)(void))kdf_pbkdf2_gettable_ctx_params },
  { 10, (void (*)(void))kdf_pbkdf2_get_ctx_params }, { 0, ((void *)0) }
};

c_fn static int pbkdf2_derive(KDF_PBKDF2 * ctx, const char * pass, size_t passlen, const unsigned char * salt, int saltlen, uint64_t iter, const EVP_MD * digest, unsigned char * key, size_t keylen, int lower_bound_checks) {
  int ret = 0;
  unsigned char digtmp[64];
  unsigned char * p;
  unsigned char itmp[4];
  int cplen;
  int k;
  int tkeylen;
  int mdlen;
  uint64_t j;
  unsigned long i = 1;
  HMAC_CTX * hctx_tpl = ((void *)0);
  HMAC_CTX * hctx = ((void *)0);
  mdlen = EVP_MD_get_size(digest);
  if (mdlen <= 0)
    return 0;
  if ((keylen / mdlen) >= 4294967295U) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/pbkdf2.c", 471, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  if (!lower_bound_check_passed(ctx, saltlen, iter, keylen, passlen, lower_bound_checks))
    return 0;
  hctx_tpl = HMAC_CTX_new();
  if (hctx_tpl == ((void *)0))
    return 0;
  p = key;
  tkeylen = (int)keylen;
  if (!HMAC_Init_ex(hctx_tpl, pass, (int)passlen, digest, ((void *)0)))
    goto err;
  hctx = HMAC_CTX_new();
  if (hctx == ((void *)0))
    goto err;
  while (tkeylen) {
    if (tkeylen > mdlen)
      cplen = mdlen;
    else
      cplen = tkeylen;
    itmp[0] = (unsigned char)((i >> 24) & 255);
    itmp[1] = (unsigned char)((i >> 16) & 255);
    itmp[2] = (unsigned char)((i >> 8) & 255);
    itmp[3] = (unsigned char)(i & 255);
    if (!HMAC_CTX_copy(hctx, hctx_tpl))
      goto err;
    if (!HMAC_Update(hctx, salt, saltlen) || !HMAC_Update(hctx, itmp, 4) || !HMAC_Final(hctx, digtmp, ((void *)0)))
      goto err;
    memcpy(p, digtmp, cplen);
    for (j = 1; j < iter; j++) {
      if (!HMAC_CTX_copy(hctx, hctx_tpl))
        goto err;
      if (!HMAC_Update(hctx, digtmp, mdlen) || !HMAC_Final(hctx, digtmp, ((void *)0)))
        goto err;
      for (k = 0; k < cplen; k++)
        p[k] ^= digtmp[k];
    }
    tkeylen -= cplen;
    i++;
    p += cplen;
  }
  ret = 1;
  err:
  HMAC_CTX_free(hctx);
  HMAC_CTX_free(hctx_tpl);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKdfs.Pbkdf2
