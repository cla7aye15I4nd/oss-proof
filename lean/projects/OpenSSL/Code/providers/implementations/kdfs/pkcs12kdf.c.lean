import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKdfs.Pkcs12kdf

open C99

c_tu_begin sourceTU "providers/implementations/kdfs/pkcs12kdf.c"


c_typedef unsigned short __uint16_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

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

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto int EVP_MD_get_block_size(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_iter;

c_global extern const char *const OSSL_KDF_PARAM_password;

c_global extern const char *const OSSL_KDF_PARAM_pkcs12_id;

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
c_global static const OSSL_PARAM pkcs12_set_ctx_params_list[7] = { { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("pass")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("salt")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("iter")), (2), ((((void *)0))), ((sizeof(uint64_t))), ((size_t)-1) }, { (("id")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct pkcs12_set_ctx_params_st {
  OSSL_PARAM * digest;
  OSSL_PARAM * iter;
  OSSL_PARAM * p12id;
  OSSL_PARAM * propq;
  OSSL_PARAM * pw;
  OSSL_PARAM * salt;
};

c_pp "__attribute__((unused))"
c_fn static int pkcs12_set_ctx_params_decoder(const OSSL_PARAM * p, struct pkcs12_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_digest ? 1366 : s == OSSL_KDF_PARAM_iter ? 4022 : s == OSSL_KDF_PARAM_password ? 4027 : s == OSSL_KDF_PARAM_pkcs12_id ? 167 : s == OSSL_KDF_PARAM_properties ? 1599 : s == OSSL_KDF_PARAM_salt ? 4032 : -1) {
        default:
          break;
        case 1366:
          goto ossl_kdf_param_digest;
        case 4022:
          goto ossl_kdf_param_iter;
        case 4027:
          goto ossl_kdf_param_password;
        case 167:
          goto ossl_kdf_param_pkcs12_id;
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
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/pkcs12kdf.inc", 84, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        switch (s[1]) {
        default:
          break;
        case 'd':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            ossl_kdf_param_pkcs12_id:
            if (__builtin_expect(!!(r->p12id != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/pkcs12kdf.inc", 103, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
          r->p12id = (OSSL_PARAM *)p;
          }
        break;
        case 't':
          if (__builtin_expect(!!(strcmp("er", s + 2) == 0), 1)) {
            ossl_kdf_param_iter:
            if (__builtin_expect(!!(r->iter != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/pkcs12kdf.inc", 115, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->iter = (OSSL_PARAM *)p;
          }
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
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/pkcs12kdf.inc", 132, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pw = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("operties", s + 2) == 0), 1)) {
            ossl_kdf_param_properties:
            if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/pkcs12kdf.inc", 144, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/pkcs12kdf.inc", 157, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->salt = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM pkcs12_get_ctx_params_list[2] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct pkcs12_get_ctx_params_st {
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int pkcs12_get_ctx_params_decoder(const OSSL_PARAM * p, struct pkcs12_get_ctx_params_st * r) {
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
          (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/pkcs12kdf.inc", 205, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->size = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_proto static void * kdf_pkcs12_new(void * arg0);

c_proto static void * kdf_pkcs12_dup(void * arg0);

c_proto static void kdf_pkcs12_free(void * arg0);

c_proto static void kdf_pkcs12_reset(void * arg0);

c_proto static int kdf_pkcs12_derive(void * arg0, unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static const OSSL_PARAM * kdf_pkcs12_settable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_pkcs12_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * kdf_pkcs12_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_pkcs12_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_typedef struct {
  void * provctx;
  PROV_DIGEST digest;
  unsigned char * pass;
  size_t pass_len;
  unsigned char * salt;
  size_t salt_len;
  uint64_t iter;
  int id;
} KDF_PKCS12;

c_fn static int pkcs12kdf_derive(const unsigned char * pass, size_t passlen, const unsigned char * salt, size_t saltlen, int id, uint64_t iter, const EVP_MD * md_type, unsigned char * out, size_t n) {
  unsigned char * B = ((void *)0);
  unsigned char * D = ((void *)0);
  unsigned char * I = ((void *)0);
  unsigned char * p = ((void *)0);
  unsigned char * Ai = ((void *)0);
  size_t Slen;
  size_t Plen;
  size_t Ilen;
  size_t i;
  size_t j;
  size_t k;
  size_t u;
  size_t v;
  uint64_t iter_cnt;
  int ret = 0;
  int ui;
  int vi;
  EVP_MD_CTX * ctx = ((void *)0);
  ctx = EVP_MD_CTX_new();
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/pkcs12kdf.c", 65, __func__), ERR_set_error)((57), ((6 | (2 << 18L))), ((void *)0));
    goto end;
  }
  vi = EVP_MD_get_block_size(md_type);
  ui = EVP_MD_get_size(md_type);
  if (ui <= 0 || vi <= 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/pkcs12kdf.c", 71, __func__), ERR_set_error)((57), (218), ((void *)0));
    goto end;
  }
  u = (size_t)ui;
  v = (size_t)vi;
  D = CRYPTO_malloc(v, "providers/implementations/kdfs/pkcs12kdf.c", 76);
  Ai = CRYPTO_malloc(u, "providers/implementations/kdfs/pkcs12kdf.c", 77);
  B = CRYPTO_malloc(v + 1, "providers/implementations/kdfs/pkcs12kdf.c", 78);
  Slen = v * ((saltlen + v - 1) / v);
  if (passlen != 0)
    Plen = v * ((passlen + v - 1) / v);
  else
    Plen = 0;
  Ilen = Slen + Plen;
  I = CRYPTO_malloc(Ilen, "providers/implementations/kdfs/pkcs12kdf.c", 85);
  if (D == ((void *)0) || Ai == ((void *)0) || B == ((void *)0) || I == ((void *)0))
    goto end;
  for (i = 0; i < v; i++)
    D[i] = id;
  p = I;
  for (i = 0; i < Slen; i++)
    *p++ = salt[i % saltlen];
  for (i = 0; i < Plen; i++)
    *p++ = pass[i % passlen];
  for (; ; ) {
    if (!EVP_DigestInit_ex(ctx, md_type, ((void *)0)) || !EVP_DigestUpdate(ctx, D, v) || !EVP_DigestUpdate(ctx, I, Ilen) || !EVP_DigestFinal_ex(ctx, Ai, ((void *)0)))
      goto end;
    for (iter_cnt = 1; iter_cnt < iter; iter_cnt++) {
      if (!EVP_DigestInit_ex(ctx, md_type, ((void *)0)) || !EVP_DigestUpdate(ctx, Ai, u) || !EVP_DigestFinal_ex(ctx, Ai, ((void *)0)))
        goto end;
    }
    memcpy(out, Ai, n < u ? n : u);
    if (u >= n) {
      ret = 1;
      break;
    }
    n -= u;
    out += u;
    for (j = 0; j < v; j++)
      B[j] = Ai[j % u];
    for (j = 0; j < Ilen; j += v) {
      unsigned char * Ij = I + j;
      uint16_t c = 1;
      for (k = v; k > 0; ) {
        k.-;
        c += Ij[k] + B[k];
        Ij[k] = (unsigned char)c;
        c >>= 8;
      }
    }
  }
  end:
  CRYPTO_free(Ai, "providers/implementations/kdfs/pkcs12kdf.c", 131);
  CRYPTO_free(B, "providers/implementations/kdfs/pkcs12kdf.c", 132);
  CRYPTO_free(D, "providers/implementations/kdfs/pkcs12kdf.c", 133);
  CRYPTO_free(I, "providers/implementations/kdfs/pkcs12kdf.c", 134);
  EVP_MD_CTX_free(ctx);
  return ret;
}

c_fn static void * kdf_pkcs12_new(void * provctx) {
  KDF_PKCS12 * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kdfs/pkcs12kdf.c", 146);
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->provctx = provctx;
  return ctx;
}

c_fn static void kdf_pkcs12_cleanup(KDF_PKCS12 * ctx) {
  ossl_prov_digest_reset(&ctx->digest);
  CRYPTO_free(ctx->salt, "providers/implementations/kdfs/pkcs12kdf.c", 156);
  CRYPTO_clear_free(ctx->pass, ctx->pass_len, "providers/implementations/kdfs/pkcs12kdf.c", 157);
  memset(ctx, 0, (sizeof((*ctx))));
}

c_fn static void kdf_pkcs12_free(void * vctx) {
  KDF_PKCS12 * ctx = (KDF_PKCS12 *)vctx;
  if (ctx != ((void *)0)) {
    kdf_pkcs12_cleanup(ctx);
    CRYPTO_free(ctx, "providers/implementations/kdfs/pkcs12kdf.c", 167);
  }
}

c_fn static void kdf_pkcs12_reset(void * vctx) {
  KDF_PKCS12 * ctx = (KDF_PKCS12 *)vctx;
  void * provctx = ctx->provctx;
  kdf_pkcs12_cleanup(ctx);
  ctx->provctx = provctx;
}

c_fn static void * kdf_pkcs12_dup(void * vctx) {
  const KDF_PKCS12 * src = (const KDF_PKCS12 *)vctx;
  KDF_PKCS12 * dest;
  dest = kdf_pkcs12_new(src->provctx);
  if (dest != ((void *)0)) {
    if (!ossl_prov_memdup(src->salt, src->salt_len, &dest->salt, &dest->salt_len) || !ossl_prov_memdup(src->pass, src->pass_len, &dest->pass, &dest->pass_len) || !ossl_prov_digest_copy(&dest->digest, &src->digest))
      goto err;
    dest->iter = src->iter;
    dest->id = src->id;
  }
  return dest;
  err:
  kdf_pkcs12_free(dest);
  return ((void *)0);
}

c_fn static int pkcs12kdf_set_membuf(unsigned char * * buffer, size_t * buflen, const OSSL_PARAM * p) {
  CRYPTO_clear_free(*buffer, *buflen, "providers/implementations/kdfs/pkcs12kdf.c", 206);
  *buffer = ((void *)0);
  *buflen = 0;
  if (p->data_size == 0) {
    if ((*buffer = CRYPTO_malloc(1, "providers/implementations/kdfs/pkcs12kdf.c", 211)) == ((void *)0))
      return 0;
  } else
    if (p->data != ((void *)0)) {
      if (!OSSL_PARAM_get_octet_string(p, (void * *)buffer, 0, buflen))
        return 0;
    }
  return 1;
}

c_fn static int kdf_pkcs12_derive(void * vctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  KDF_PKCS12 * ctx = (KDF_PKCS12 *)vctx;
  const EVP_MD * md;
  if (!ossl_prov_is_running() || !kdf_pkcs12_set_ctx_params(ctx, params))
    return 0;
  if (ctx->pass == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/pkcs12kdf.c", 230, __func__), ERR_set_error)((57), (130), ((void *)0));
    return 0;
  }
  if (ctx->salt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/pkcs12kdf.c", 235, __func__), ERR_set_error)((57), (131), ((void *)0));
    return 0;
  }
  md = ossl_prov_digest_md(&ctx->digest);
  return pkcs12kdf_derive(ctx->pass, ctx->pass_len, ctx->salt, ctx->salt_len, ctx->id, ctx->iter, md, key, keylen);
}

c_fn static int kdf_pkcs12_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct pkcs12_set_ctx_params_st p;
  KDF_PKCS12 * ctx = vctx;
  OSSL_LIB_CTX * provctx;
  if (ctx == ((void *)0) || !pkcs12_set_ctx_params_decoder(params, &p))
    return 0;
  provctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  if (!ossl_prov_digest_load(&ctx->digest, p.digest, p.propq, provctx))
    return 0;
  if (p.pw != ((void *)0) && !pkcs12kdf_set_membuf(&ctx->pass, &ctx->pass_len, p.pw))
    return 0;
  if (p.salt != ((void *)0) && !pkcs12kdf_set_membuf(&ctx->salt, &ctx->salt_len, p.salt))
    return 0;
  if (p.p12id != ((void *)0) && !OSSL_PARAM_get_int(p.p12id, &ctx->id))
    return 0;
  if (p.iter != ((void *)0) && !OSSL_PARAM_get_uint64(p.iter, &ctx->iter))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * kdf_pkcs12_settable_ctx_params(void * ctx, void * provctx) {
  return pkcs12_set_ctx_params_list;
}

c_fn static int kdf_pkcs12_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  struct pkcs12_get_ctx_params_st p;
  KDF_PKCS12 * ctx = vctx;
  if (ctx == ((void *)0) || !pkcs12_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, (18446744073709551615UL)))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * kdf_pkcs12_gettable_ctx_params(void * ctx, void * provctx) {
  return pkcs12_get_ctx_params_list;
}

c_global const OSSL_DISPATCH ossl_kdf_pkcs12_functions[10] = {
  { 1, (void (*)(void))kdf_pkcs12_new }, { 2, (void (*)(void))kdf_pkcs12_dup }, { 3, (void (*)(void))kdf_pkcs12_free }, { 4, (void (*)(void))kdf_pkcs12_reset }, { 5, (void (*)(void))kdf_pkcs12_derive }, { 8, (void (*)(void))kdf_pkcs12_settable_ctx_params }, { 11, (void (*)(void))kdf_pkcs12_set_ctx_params }, { 7, (void (*)(void))kdf_pkcs12_gettable_ctx_params },
  { 10, (void (*)(void))kdf_pkcs12_get_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKdfs.Pkcs12kdf
