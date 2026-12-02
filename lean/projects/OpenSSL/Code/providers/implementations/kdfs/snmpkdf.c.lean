import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKdfs.Snmpkdf

open C99

c_tu_begin sourceTU "providers/implementations/kdfs/snmpkdf.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_password;

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_global extern const char *const OSSL_KDF_PARAM_size;

c_global extern const char *const OSSL_KDF_PARAM_snmpkdf_eid;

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
c_global static const OSSL_PARAM snmp_set_ctx_params_list[5] = { { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("eid")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("pass")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct snmp_set_ctx_params_st {
  OSSL_PARAM * digest;
  OSSL_PARAM * eid;
  OSSL_PARAM * propq;
  OSSL_PARAM * pw;
};

c_pp "__attribute__((unused))"
c_fn static int snmp_set_ctx_params_decoder(const OSSL_PARAM * p, struct snmp_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_digest ? 1366 : s == OSSL_KDF_PARAM_password ? 4027 : s == OSSL_KDF_PARAM_properties ? 1599 : s == OSSL_KDF_PARAM_snmpkdf_eid ? 4063 : -1) {
        default:
          break;
        case 1366:
          goto ossl_kdf_param_digest;
        case 4027:
          goto ossl_kdf_param_password;
        case 1599:
          goto ossl_kdf_param_properties;
        case 4063:
          goto ossl_kdf_param_snmpkdf_eid;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_kdf_param_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/snmpkdf.inc", 74, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("id", s + 1) == 0), 1)) {
          ossl_kdf_param_snmpkdf_eid:
          if (__builtin_expect(!!(r->eid != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/snmpkdf.inc", 86, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->eid = (OSSL_PARAM *)p;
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
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/snmpkdf.inc", 102, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pw = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("operties", s + 2) == 0), 1)) {
            ossl_kdf_param_properties:
            if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/snmpkdf.inc", 114, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->propq = (OSSL_PARAM *)p;
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM snmp_get_ctx_params_list[2] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct snmp_get_ctx_params_st {
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int snmp_get_ctx_params_decoder(const OSSL_PARAM * p, struct snmp_get_ctx_params_st * r) {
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
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/snmpkdf.inc", 187, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void * kdf_snmpkdf_new(void * arg0);

c_proto static void * kdf_snmpkdf_dup(void * arg0);

c_proto static void kdf_snmpkdf_free(void * arg0);

c_proto static void kdf_snmpkdf_reset(void * arg0);

c_proto static int kdf_snmpkdf_derive(void * arg0, unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static const OSSL_PARAM * kdf_snmpkdf_settable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_snmpkdf_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * kdf_snmpkdf_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_snmpkdf_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int SNMPKDF(const EVP_MD * evp_md, const unsigned char * eid, size_t eid_len, unsigned char * password, size_t password_len, unsigned char * key, size_t keylen);

c_typedef struct {
  void * provctx;
  PROV_DIGEST digest;
  unsigned char * eid;
  size_t eid_len;
  unsigned char * password;
  size_t password_len;
} KDF_SNMPKDF;

c_fn static void * kdf_snmpkdf_new(void * provctx) {
  KDF_SNMPKDF * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kdfs/snmpkdf.c", 66)) != ((void *)0))
    ctx->provctx = provctx;
  return ctx;
}

c_fn static void * kdf_snmpkdf_dup(void * vctx) {
  const KDF_SNMPKDF * src = (const KDF_SNMPKDF *)vctx;
  KDF_SNMPKDF * dest;
  dest = kdf_snmpkdf_new(src->provctx);
  if (dest != ((void *)0)) {
    if (!ossl_prov_memdup(src->eid, src->eid_len, &dest->eid, &dest->eid_len) || !ossl_prov_memdup(src->password, src->password_len, &dest->password, &dest->password_len) || !ossl_prov_digest_copy(&dest->digest, &src->digest))
      goto err;
  }
  return dest;
  err:
  kdf_snmpkdf_free(dest);
  return ((void *)0);
}

c_fn static void kdf_snmpkdf_free(void * vctx) {
  KDF_SNMPKDF * ctx = (KDF_SNMPKDF *)vctx;
  if (ctx != ((void *)0)) {
    kdf_snmpkdf_reset(ctx);
    CRYPTO_free(ctx, "providers/implementations/kdfs/snmpkdf.c", 98);
  }
}

c_fn static void kdf_snmpkdf_reset(void * vctx) {
  KDF_SNMPKDF * ctx = (KDF_SNMPKDF *)vctx;
  void * provctx = ctx->provctx;
  ossl_prov_digest_reset(&ctx->digest);
  CRYPTO_clear_free(ctx->eid, ctx->eid_len, "providers/implementations/kdfs/snmpkdf.c", 108);
  CRYPTO_clear_free(ctx->password, ctx->password_len, "providers/implementations/kdfs/snmpkdf.c", 109);
  memset(ctx, 0, (sizeof((*ctx))));
  ctx->provctx = provctx;
}

c_fn static int snmpkdf_set_membuf(unsigned char * * dst, size_t * dst_len, const OSSL_PARAM * p) {
  CRYPTO_clear_free(*dst, *dst_len, "providers/implementations/kdfs/snmpkdf.c", 117);
  *dst = ((void *)0);
  *dst_len = 0;
  return OSSL_PARAM_get_octet_string(p, (void * *)dst, 0, dst_len);
}

c_fn static int kdf_snmpkdf_derive(void * vctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  KDF_SNMPKDF * ctx = (KDF_SNMPKDF *)vctx;
  const EVP_MD * md;
  if (!ossl_prov_is_running() || !kdf_snmpkdf_set_ctx_params(ctx, params))
    return 0;
  md = ossl_prov_digest_md(&ctx->digest);
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/snmpkdf.c", 134, __func__), ERR_set_error)((57), (129), ((void *)0));
    return 0;
  }
  if (ctx->eid == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/snmpkdf.c", 138, __func__), ERR_set_error)((57), (255), ((void *)0));
    return 0;
  }
  if (ctx->password == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/snmpkdf.c", 142, __func__), ERR_set_error)((57), (130), ((void *)0));
    return 0;
  }
  return SNMPKDF(md, ctx->eid, ctx->eid_len, ctx->password, ctx->password_len, key, keylen);
}

c_fn static int kdf_snmpkdf_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct snmp_set_ctx_params_st p;
  KDF_SNMPKDF * ctx = vctx;
  OSSL_LIB_CTX * libctx;
  if (params == ((void *)0))
    return 1;
  if (ctx == ((void *)0) || !snmp_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.pw != ((void *)0) && (p.pw->data_size < 8 || p.pw->data_size > (1024 * 1024))) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/snmpkdf.c", 169, __func__), ERR_set_error)((57), (230), ((void *)0));
    return 0;
  }
  libctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  if (p.digest != ((void *)0)) {
    if (!ossl_prov_digest_load(&ctx->digest, p.digest, p.propq, libctx))
      return 0;
  }
  if (p.pw != ((void *)0)) {
    if (!snmpkdf_set_membuf(&ctx->password, &ctx->password_len, p.pw))
      return 0;
  }
  if (p.eid != ((void *)0) && !snmpkdf_set_membuf(&ctx->eid, &ctx->eid_len, p.eid))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * kdf_snmpkdf_settable_ctx_params(void * ctx, void * p_ctx) {
  return snmp_set_ctx_params_list;
}

c_fn static size_t kdf_snmpkdf_size(KDF_SNMPKDF * ctx) {
  int len;
  const EVP_MD * md = ((void *)0);
  md = ossl_prov_digest_md(&ctx->digest);
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/snmpkdf.c", 212, __func__), ERR_set_error)((57), (129), ((void *)0));
    return 0;
  }
  len = EVP_MD_get_size(md);
  return (len <= 0) ? 0 : (size_t)len;
}

c_fn static int kdf_snmpkdf_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  struct snmp_get_ctx_params_st p;
  KDF_SNMPKDF * ctx = vctx;
  if (ctx == ((void *)0) || !snmp_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0)) {
    size_t sz = kdf_snmpkdf_size(ctx);
    if (sz == 0)
      return 0;
    if (!OSSL_PARAM_set_size_t(p.size, sz))
      return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * kdf_snmpkdf_gettable_ctx_params(void * ctx, void * p_ctx) {
  return snmp_get_ctx_params_list;
}

c_global const OSSL_DISPATCH ossl_kdf_snmpkdf_functions[10] = {
  { 1, (void (*)(void))kdf_snmpkdf_new }, { 2, (void (*)(void))kdf_snmpkdf_dup }, { 3, (void (*)(void))kdf_snmpkdf_free }, { 4, (void (*)(void))kdf_snmpkdf_reset }, { 5, (void (*)(void))kdf_snmpkdf_derive }, { 8, (void (*)(void))kdf_snmpkdf_settable_ctx_params }, { 11, (void (*)(void))kdf_snmpkdf_set_ctx_params }, { 7, (void (*)(void))kdf_snmpkdf_gettable_ctx_params },
  { 10, (void (*)(void))kdf_snmpkdf_get_ctx_params }, { 0, ((void *)0) }
};

c_fn static int SNMPKDF(const EVP_MD * evp_md, const unsigned char * e_id, size_t e_len, unsigned char * password, size_t password_len, unsigned char * okey, size_t keylen) {
  EVP_MD_CTX * md = ((void *)0);
  unsigned char digest[64];
  size_t mdsize = 0;
  size_t len = 0;
  unsigned int md_len = 0;
  int ret = 0;
  int value = 0;
  if (okey == ((void *)0) || keylen == 0)
    return 0;
  md = EVP_MD_CTX_new();
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/snmpkdf.c", 308, __func__), ERR_set_error)((57), (129), ((void *)0));
    goto err;
  }
  value = EVP_MD_get_size(evp_md);
  if (value <= 0)
    goto err;
  if ((size_t)value != keylen) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/snmpkdf.c", 316, __func__), ERR_set_error)((57), (139), ((void *)0));
    goto err;
  }
  mdsize = (size_t)value;
  if (!EVP_DigestInit_ex(md, evp_md, ((void *)0)))
    goto err;
  for (len = 0; len < (1024 * 1024) - password_len; len += password_len) {
    if (!EVP_DigestUpdate(md, password, password_len))
      goto err;
  }
  if (!EVP_DigestUpdate(md, password, (1024 * 1024) - len) || !EVP_DigestFinal_ex(md, digest, &md_len) || !EVP_DigestInit_ex(md, evp_md, ((void *)0)) || !EVP_DigestUpdate(md, digest, mdsize) || !EVP_DigestUpdate(md, e_id, e_len) || !EVP_DigestUpdate(md, digest, mdsize) || !EVP_DigestFinal_ex(md, digest, &md_len))
    goto err;
  memcpy(okey, digest, (keylen < md_len) ? keylen : md_len);
  ret = 1;
  err:
  EVP_MD_CTX_free(md);
  OPENSSL_cleanse(digest, 64);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKdfs.Snmpkdf
