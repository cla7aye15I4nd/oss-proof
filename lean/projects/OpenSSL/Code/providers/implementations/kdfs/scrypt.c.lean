import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKdfs.Scrypt

open C99

c_tu_begin sourceTU "providers/implementations/kdfs/scrypt.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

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

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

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

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_MD_up_ref(EVP_MD * md);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_global extern const char *const OSSL_KDF_PARAM_password;

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_global extern const char *const OSSL_KDF_PARAM_salt;

c_global extern const char *const OSSL_KDF_PARAM_scrypt_maxmem;

c_global extern const char *const OSSL_KDF_PARAM_scrypt_n;

c_global extern const char *const OSSL_KDF_PARAM_scrypt_p;

c_global extern const char *const OSSL_KDF_PARAM_scrypt_r;

c_global extern const char *const OSSL_KDF_PARAM_size;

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

c_proto int ossl_pkcs5_pbkdf2_hmac_ex(const char * pass, int passlen, const unsigned char * salt, int saltlen, int iter, const EVP_MD * digest, int keylen, unsigned char * out, OSSL_LIB_CTX * libctx, const char * propq);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto int ossl_prov_is_running(void);

c_proto int ossl_prov_memdup(const void * src, size_t src_len, unsigned char * * dest, size_t * dest_len);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM scrypt_set_ctx_params_list[8] = { { (("pass")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("salt")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("n")), (2), ((((void *)0))), ((sizeof(uint64_t))), ((size_t)-1) }, { (("r")), (2), ((((void *)0))), ((sizeof(uint32_t))), ((size_t)-1) }, { (("p")), (2), ((((void *)0))), ((sizeof(uint32_t))), ((size_t)-1) }, { (("maxmem_bytes")), (2), ((((void *)0))), ((sizeof(uint64_t))), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct scrypt_set_ctx_params_st {
  OSSL_PARAM * maxmem;
  OSSL_PARAM * n;
  OSSL_PARAM * p;
  OSSL_PARAM * propq;
  OSSL_PARAM * pw;
  OSSL_PARAM * r;
  OSSL_PARAM * salt;
};

c_pp "__attribute__((unused))"
c_fn static int scrypt_set_ctx_params_decoder(const OSSL_PARAM * p, struct scrypt_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_password ? 4027 : s == OSSL_KDF_PARAM_properties ? 1599 : s == OSSL_KDF_PARAM_salt ? 4032 : s == OSSL_KDF_PARAM_scrypt_maxmem ? 2650 : s == OSSL_KDF_PARAM_scrypt_n ? 122 : s == OSSL_KDF_PARAM_scrypt_p ? 3987 : s == OSSL_KDF_PARAM_scrypt_r ? 744 : -1) {
        default:
          break;
        case 4027:
          goto ossl_kdf_param_password;
        case 1599:
          goto ossl_kdf_param_properties;
        case 4032:
          goto ossl_kdf_param_salt;
        case 2650:
          goto ossl_kdf_param_scrypt_maxmem;
        case 122:
          goto ossl_kdf_param_scrypt_n;
        case 3987:
          goto ossl_kdf_param_scrypt_p;
        case 744:
          goto ossl_kdf_param_scrypt_r;
        }
      switch (s[0]) {
      default:
        break;
      case 'm':
        if (__builtin_expect(!!(strcmp("axmem_bytes", s + 1) == 0), 1)) {
          ossl_kdf_param_scrypt_maxmem:
          if (__builtin_expect(!!(r->maxmem != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/scrypt.inc", 89, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->maxmem = (OSSL_PARAM *)p;
        }
      break;
      case 'n':
        switch (s[1]) {
        default:
          break;
        case '\x00':
          ossl_kdf_param_scrypt_n:
          if (__builtin_expect(!!(r->n != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/scrypt.inc", 104, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->n = (OSSL_PARAM *)p;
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
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/scrypt.inc", 120, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pw = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("operties", s + 2) == 0), 1)) {
            ossl_kdf_param_properties:
            if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/scrypt.inc", 132, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->propq = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_kdf_param_scrypt_p:
          if (__builtin_expect(!!(r->p != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/scrypt.inc", 143, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->p = (OSSL_PARAM *)p;
        }
      break;
      case 'r':
        switch (s[1]) {
        default:
          break;
        case '\x00':
          ossl_kdf_param_scrypt_r:
          if (__builtin_expect(!!(r->r != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/scrypt.inc", 158, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->r = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("alt", s + 1) == 0), 1)) {
          ossl_kdf_param_salt:
          if (__builtin_expect(!!(r->salt != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/scrypt.inc", 170, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->salt = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM scrypt_get_ctx_params_list[2] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct scrypt_get_ctx_params_st {
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int scrypt_get_ctx_params_decoder(const OSSL_PARAM * p, struct scrypt_get_ctx_params_st * r) {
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
      if (__builtin_expect(!!(strcmp("size", s + 0) == 0), 1)) {
        ossl_kdf_param_size:
        if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/scrypt.inc", 218, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->size = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_proto static void * kdf_scrypt_new(void * arg0);

c_proto static void * kdf_scrypt_dup(void * arg0);

c_proto static void kdf_scrypt_free(void * arg0);

c_proto static void kdf_scrypt_reset(void * arg0);

c_proto static int kdf_scrypt_derive(void * arg0, unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static const OSSL_PARAM * kdf_scrypt_settable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_scrypt_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * kdf_scrypt_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_scrypt_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int scrypt_alg(const char * pass, size_t passlen, const unsigned char * salt, size_t saltlen, uint64_t N, uint64_t r, uint64_t p, uint64_t maxmem, unsigned char * key, size_t keylen, EVP_MD * sha256, OSSL_LIB_CTX * libctx, const char * propq);

c_typedef struct {
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned char * pass;
  size_t pass_len;
  unsigned char * salt;
  size_t salt_len;
  uint64_t N;
  uint64_t r;
  uint64_t p;
  uint64_t maxmem_bytes;
  EVP_MD * sha256;
} KDF_SCRYPT;

c_proto static void kdf_scrypt_init(KDF_SCRYPT * ctx);

c_fn static void * kdf_scrypt_new_inner(OSSL_LIB_CTX * libctx) {
  KDF_SCRYPT * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kdfs/scrypt.c", 68);
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->libctx = libctx;
  kdf_scrypt_init(ctx);
  return ctx;
}

c_fn static void * kdf_scrypt_new(void * provctx) {
  return kdf_scrypt_new_inner(ossl_prov_ctx_get0_libctx((provctx)));
}

c_fn static void kdf_scrypt_free(void * vctx) {
  KDF_SCRYPT * ctx = (KDF_SCRYPT *)vctx;
  if (ctx != ((void *)0)) {
    CRYPTO_free(ctx->propq, "providers/implementations/kdfs/scrypt.c", 86);
    EVP_MD_free(ctx->sha256);
    kdf_scrypt_reset(ctx);
    CRYPTO_free(ctx, "providers/implementations/kdfs/scrypt.c", 89);
  }
}

c_fn static void kdf_scrypt_reset(void * vctx) {
  KDF_SCRYPT * ctx = (KDF_SCRYPT *)vctx;
  CRYPTO_free(ctx->salt, "providers/implementations/kdfs/scrypt.c", 97);
  ctx->salt = ((void *)0);
  CRYPTO_clear_free(ctx->pass, ctx->pass_len, "providers/implementations/kdfs/scrypt.c", 99);
  ctx->pass = ((void *)0);
  kdf_scrypt_init(ctx);
}

c_fn static void * kdf_scrypt_dup(void * vctx) {
  const KDF_SCRYPT * src = (const KDF_SCRYPT *)vctx;
  KDF_SCRYPT * dest;
  dest = kdf_scrypt_new_inner(src->libctx);
  if (dest != ((void *)0)) {
    if (src->sha256 != ((void *)0) && !EVP_MD_up_ref(src->sha256))
      goto err;
    if (src->propq != ((void *)0)) {
      dest->propq = CRYPTO_strdup(src->propq, "providers/implementations/kdfs/scrypt.c", 114);
      if (dest->propq == ((void *)0))
        goto err;
    }
    if (!ossl_prov_memdup(src->salt, src->salt_len, &dest->salt, &dest->salt_len) || !ossl_prov_memdup(src->pass, src->pass_len, &dest->pass, &dest->pass_len))
      goto err;
    dest->N = src->N;
    dest->r = src->r;
    dest->p = src->p;
    dest->maxmem_bytes = src->maxmem_bytes;
    dest->sha256 = src->sha256;
  }
  return dest;
  err:
  kdf_scrypt_free(dest);
  return ((void *)0);
}

c_fn static void kdf_scrypt_init(KDF_SCRYPT * ctx) {
  ctx->N = 1 << 20;
  ctx->r = 8;
  ctx->p = 1;
  ctx->maxmem_bytes = 1025 * 1024 * 1024;
}

c_fn static int scrypt_set_membuf(unsigned char * * buffer, size_t * buflen, const OSSL_PARAM * p) {
  CRYPTO_clear_free(*buffer, *buflen, "providers/implementations/kdfs/scrypt.c", 151);
  *buffer = ((void *)0);
  *buflen = 0;
  if (p->data_size == 0) {
    if ((*buffer = CRYPTO_malloc(1, "providers/implementations/kdfs/scrypt.c", 156)) == ((void *)0))
      return 0;
  } else
    if (p->data != ((void *)0)) {
      if (!OSSL_PARAM_get_octet_string(p, (void * *)buffer, 0, buflen))
        return 0;
    }
  return 1;
}

c_fn static int set_digest(KDF_SCRYPT * ctx) {
  EVP_MD_free(ctx->sha256);
  ctx->sha256 = EVP_MD_fetch(ctx->libctx, "sha256", ctx->propq);
  if (ctx->sha256 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/scrypt.c", 170, __func__), ERR_set_error)((57), (147), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int set_property_query(KDF_SCRYPT * ctx, const char * propq) {
  CRYPTO_free(ctx->propq, "providers/implementations/kdfs/scrypt.c", 178);
  ctx->propq = ((void *)0);
  if (propq != ((void *)0)) {
    ctx->propq = CRYPTO_strdup(propq, "providers/implementations/kdfs/scrypt.c", 181);
    if (ctx->propq == ((void *)0))
      return 0;
  }
  return 1;
}

c_fn static int kdf_scrypt_derive(void * vctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  KDF_SCRYPT * ctx = (KDF_SCRYPT *)vctx;
  if (!ossl_prov_is_running() || !kdf_scrypt_set_ctx_params(ctx, params))
    return 0;
  if (ctx->pass == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/scrypt.c", 197, __func__), ERR_set_error)((57), (130), ((void *)0));
    return 0;
  }
  if (ctx->salt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/scrypt.c", 202, __func__), ERR_set_error)((57), (131), ((void *)0));
    return 0;
  }
  if (ctx->sha256 == ((void *)0) && !set_digest(ctx))
    return 0;
  return scrypt_alg((char *)ctx->pass, ctx->pass_len, ctx->salt, ctx->salt_len, ctx->N, ctx->r, ctx->p, ctx->maxmem_bytes, key, keylen, ctx->sha256, ctx->libctx, ctx->propq);
}

c_fn static int is_power_of_two(uint64_t value) {
  return (value != 0) && ((value & (value - 1)) == 0);
}

c_fn static int kdf_scrypt_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct scrypt_set_ctx_params_st p;
  KDF_SCRYPT * ctx = vctx;
  uint64_t u64_value;
  if (ctx == ((void *)0) || !scrypt_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.pw != ((void *)0) && !scrypt_set_membuf(&ctx->pass, &ctx->pass_len, p.pw))
    return 0;
  if (p.salt != ((void *)0) && !scrypt_set_membuf(&ctx->salt, &ctx->salt_len, p.salt))
    return 0;
  if (p.n != ((void *)0)) {
    if (!OSSL_PARAM_get_uint64(p.n, &u64_value) || u64_value <= 1 || !is_power_of_two(u64_value))
      return 0;
    ctx->N = u64_value;
  }
  if (p.r != ((void *)0)) {
    if (!OSSL_PARAM_get_uint64(p.r, &u64_value) || u64_value < 1)
      return 0;
    ctx->r = u64_value;
  }
  if (p.p != ((void *)0)) {
    if (!OSSL_PARAM_get_uint64(p.p, &u64_value) || u64_value < 1)
      return 0;
    ctx->p = u64_value;
  }
  if (p.maxmem != ((void *)0)) {
    if (!OSSL_PARAM_get_uint64(p.maxmem, &u64_value) || u64_value < 1)
      return 0;
    ctx->maxmem_bytes = u64_value;
  }
  if (p.propq != ((void *)0)) {
    if (p.propq->data_type != 4 || !set_property_query(ctx, p.propq->data) || !set_digest(ctx))
      return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * kdf_scrypt_settable_ctx_params(void * ctx, void * p_ctx) {
  return scrypt_set_ctx_params_list;
}

c_fn static int kdf_scrypt_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  struct scrypt_get_ctx_params_st p;
  KDF_SCRYPT * ctx = vctx;
  if (ctx == ((void *)0) || !scrypt_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, (18446744073709551615UL)))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * kdf_scrypt_gettable_ctx_params(void * ctx, void * p_ctx) {
  return scrypt_get_ctx_params_list;
}

c_global const OSSL_DISPATCH ossl_kdf_scrypt_functions[10] = {
  { 1, (void (*)(void))kdf_scrypt_new }, { 2, (void (*)(void))kdf_scrypt_dup }, { 3, (void (*)(void))kdf_scrypt_free }, { 4, (void (*)(void))kdf_scrypt_reset }, { 5, (void (*)(void))kdf_scrypt_derive }, { 8, (void (*)(void))kdf_scrypt_settable_ctx_params }, { 11, (void (*)(void))kdf_scrypt_set_ctx_params }, { 7, (void (*)(void))kdf_scrypt_gettable_ctx_params },
  { 10, (void (*)(void))kdf_scrypt_get_ctx_params }, { 0, ((void *)0) }
};

c_fn static void salsa208_word_specification(uint32_t * inout) {
  int i;
  uint32_t x[16];
  memcpy(x, inout, (sizeof((x))));
  for (i = 8; i > 0; i -= 2) {
    x[4] ^= (((x[0] + x[12]) << (7)) | ((x[0] + x[12]) >> (32 - (7))));
    x[8] ^= (((x[4] + x[0]) << (9)) | ((x[4] + x[0]) >> (32 - (9))));
    x[12] ^= (((x[8] + x[4]) << (13)) | ((x[8] + x[4]) >> (32 - (13))));
    x[0] ^= (((x[12] + x[8]) << (18)) | ((x[12] + x[8]) >> (32 - (18))));
    x[9] ^= (((x[5] + x[1]) << (7)) | ((x[5] + x[1]) >> (32 - (7))));
    x[13] ^= (((x[9] + x[5]) << (9)) | ((x[9] + x[5]) >> (32 - (9))));
    x[1] ^= (((x[13] + x[9]) << (13)) | ((x[13] + x[9]) >> (32 - (13))));
    x[5] ^= (((x[1] + x[13]) << (18)) | ((x[1] + x[13]) >> (32 - (18))));
    x[14] ^= (((x[10] + x[6]) << (7)) | ((x[10] + x[6]) >> (32 - (7))));
    x[2] ^= (((x[14] + x[10]) << (9)) | ((x[14] + x[10]) >> (32 - (9))));
    x[6] ^= (((x[2] + x[14]) << (13)) | ((x[2] + x[14]) >> (32 - (13))));
    x[10] ^= (((x[6] + x[2]) << (18)) | ((x[6] + x[2]) >> (32 - (18))));
    x[3] ^= (((x[15] + x[11]) << (7)) | ((x[15] + x[11]) >> (32 - (7))));
    x[7] ^= (((x[3] + x[15]) << (9)) | ((x[3] + x[15]) >> (32 - (9))));
    x[11] ^= (((x[7] + x[3]) << (13)) | ((x[7] + x[3]) >> (32 - (13))));
    x[15] ^= (((x[11] + x[7]) << (18)) | ((x[11] + x[7]) >> (32 - (18))));
    x[1] ^= (((x[0] + x[3]) << (7)) | ((x[0] + x[3]) >> (32 - (7))));
    x[2] ^= (((x[1] + x[0]) << (9)) | ((x[1] + x[0]) >> (32 - (9))));
    x[3] ^= (((x[2] + x[1]) << (13)) | ((x[2] + x[1]) >> (32 - (13))));
    x[0] ^= (((x[3] + x[2]) << (18)) | ((x[3] + x[2]) >> (32 - (18))));
    x[6] ^= (((x[5] + x[4]) << (7)) | ((x[5] + x[4]) >> (32 - (7))));
    x[7] ^= (((x[6] + x[5]) << (9)) | ((x[6] + x[5]) >> (32 - (9))));
    x[4] ^= (((x[7] + x[6]) << (13)) | ((x[7] + x[6]) >> (32 - (13))));
    x[5] ^= (((x[4] + x[7]) << (18)) | ((x[4] + x[7]) >> (32 - (18))));
    x[11] ^= (((x[10] + x[9]) << (7)) | ((x[10] + x[9]) >> (32 - (7))));
    x[8] ^= (((x[11] + x[10]) << (9)) | ((x[11] + x[10]) >> (32 - (9))));
    x[9] ^= (((x[8] + x[11]) << (13)) | ((x[8] + x[11]) >> (32 - (13))));
    x[10] ^= (((x[9] + x[8]) << (18)) | ((x[9] + x[8]) >> (32 - (18))));
    x[12] ^= (((x[15] + x[14]) << (7)) | ((x[15] + x[14]) >> (32 - (7))));
    x[13] ^= (((x[12] + x[15]) << (9)) | ((x[12] + x[15]) >> (32 - (9))));
    x[14] ^= (((x[13] + x[12]) << (13)) | ((x[13] + x[12]) >> (32 - (13))));
    x[15] ^= (((x[14] + x[13]) << (18)) | ((x[14] + x[13]) >> (32 - (18))));
  }
  for (i = 0; i < 16; ++i)
    inout[i] += x[i];
  OPENSSL_cleanse(x, (sizeof((x))));
}

c_fn static void scryptBlockMix(uint32_t * B_, uint32_t * B, uint64_t r) {
  uint64_t i;
  uint64_t j;
  uint32_t X[16];
  uint32_t * pB;
  memcpy(X, B + (r * 2 - 1) * 16, (sizeof((X))));
  pB = B;
  for (i = 0; i < r * 2; i++) {
    for (j = 0; j < 16; j++)
      X[j] ^= *pB++;
    salsa208_word_specification(X);
    memcpy(B_ + (i / 2 + (i & 1) * r) * 16, X, (sizeof((X))));
  }
  OPENSSL_cleanse(X, (sizeof((X))));
}

c_fn static void scryptROMix(unsigned char * B, uint64_t r, uint64_t N, uint32_t * X, uint32_t * T, uint32_t * V) {
  unsigned char * pB;
  uint32_t * pV;
  uint64_t i;
  uint64_t k;
  for (pV = V, i = 0, pB = B; i < 32 * r; i++, pV++) {
    *pV = *pB++;
    *pV |= *pB++ << 8;
    *pV |= *pB++ << 16;
    *pV |= (uint32_t)*pB++ << 24;
  }
  for (i = 1; i < N; i++, pV += 32 * r)
    scryptBlockMix(pV, pV - 32 * r, r);
  scryptBlockMix(X, V + (N - 1) * 32 * r, r);
  for (i = 0; i < N; i++) {
    uint32_t j;
    j = X[16 * (2 * r - 1)] % N;
    pV = V + 32 * r * j;
    for (k = 0; k < 32 * r; k++)
      T[k] = X[k] ^ *pV++;
    scryptBlockMix(X, T, r);
  }
  for (i = 0, pB = B; i < 32 * r; i++) {
    uint32_t xtmp = X[i];
    *pB++ = xtmp & 255;
    *pB++ = (xtmp >> 8) & 255;
    *pB++ = (xtmp >> 16) & 255;
    *pB++ = (xtmp >> 24) & 255;
  }
}

c_fn static int scrypt_alg(const char * pass, size_t passlen, const unsigned char * salt, size_t saltlen, uint64_t N, uint64_t r, uint64_t p, uint64_t maxmem, unsigned char * key, size_t keylen, EVP_MD * sha256, OSSL_LIB_CTX * libctx, const char * propq) {
  int rv = 0;
  unsigned char * B;
  uint32_t * X;
  uint32_t * V;
  uint32_t * T;
  uint64_t i;
  uint64_t Blen;
  uint64_t Vlen;
  if (r == 0 || p == 0 || N < 2 || (N & (N - 1)))
    return 0;
  if (p > ((1 << 30) - 1) / r) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/scrypt.c", 447, __func__), ERR_set_error)((6), (172), ((void *)0));
    return 0;
  }
  if (16 * r <= ((sizeof(uint64_t)) * 8 - 1)) {
    if (N >= (((uint64_t)1) << (16 * r))) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/scrypt.c", 458, __func__), ERR_set_error)((6), (172), ((void *)0));
      return 0;
    }
  }
  Blen = p * 128 * r;
  if (Blen > 2147483647) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/scrypt.c", 476, __func__), ERR_set_error)((6), (172), ((void *)0));
    return 0;
  }
  i = (18446744073709551615UL) / (32 * (sizeof(uint32_t)));
  if (N + 2 > i / r) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/scrypt.c", 486, __func__), ERR_set_error)((6), (172), ((void *)0));
    return 0;
  }
  Vlen = 32 * r * (N + 2) * (sizeof(uint32_t));
  if (Blen > (18446744073709551615UL) - Vlen) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/scrypt.c", 493, __func__), ERR_set_error)((6), (172), ((void *)0));
    return 0;
  }
  if (maxmem > (18446744073709551615UL))
    maxmem = (18446744073709551615UL);
  if (Blen + Vlen > maxmem) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/scrypt.c", 502, __func__), ERR_set_error)((6), (172), ((void *)0));
    return 0;
  }
  if (key == ((void *)0))
    return 1;
  B = CRYPTO_malloc((size_t)(Blen + Vlen), "providers/implementations/kdfs/scrypt.c", 510);
  if (B == ((void *)0))
    return 0;
  X = (uint32_t *)(B + Blen);
  T = X + 32 * r;
  V = T + 32 * r;
  if (ossl_pkcs5_pbkdf2_hmac_ex(pass, (int)passlen, salt, (int)saltlen, 1, sha256, (int)Blen, B, libctx, propq) == 0)
    goto err;
  for (i = 0; i < p; i++)
    scryptROMix(B + 128 * r * i, r, N, X, T, V);
  if (ossl_pkcs5_pbkdf2_hmac_ex(pass, (int)passlen, B, (int)Blen, 1, sha256, (int)keylen, key, libctx, propq) == 0)
    goto err;
  rv = 1;
  err:
  if (rv == 0)
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/scrypt.c", 531, __func__), ERR_set_error)((6), (181), ((void *)0));
  CRYPTO_clear_free(B, (size_t)(Blen + Vlen), "providers/implementations/kdfs/scrypt.c", 533);
  return rv;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKdfs.Scrypt
