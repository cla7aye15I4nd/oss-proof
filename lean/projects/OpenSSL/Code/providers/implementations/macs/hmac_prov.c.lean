import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsMacs.HmacProv

open C99

c_tu_begin sourceTU "providers/implementations/macs/hmac_prov.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_mac_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_mac_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_mac_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_mac_init_fn(void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_mac_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_mac_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_init_skey_fn(void *, void *, const OSSL_PARAM *);

c_global extern const char *const OSSL_MAC_PARAM_block_size;

c_global extern const char *const OSSL_MAC_PARAM_digest;

c_global extern const char *const OSSL_MAC_PARAM_key;

c_global extern const char *const OSSL_MAC_PARAM_properties;

c_global extern const char *const OSSL_MAC_PARAM_size;

c_global extern const char *const OSSL_MAC_PARAM_tls_data_size;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int EVP_MD_get_block_size(const EVP_MD * md);

c_proto extern size_t HMAC_size(const HMAC_CTX * e);

c_proto extern HMAC_CTX * HMAC_CTX_new(void);

c_proto extern void HMAC_CTX_free(HMAC_CTX * ctx);

c_proto extern int HMAC_Init_ex(HMAC_CTX * ctx, const void * key, int len, const EVP_MD * md, ENGINE * impl);

c_proto extern int HMAC_Update(HMAC_CTX * ctx, const unsigned char * data, size_t len);

c_proto extern int HMAC_Final(HMAC_CTX * ctx, unsigned char * md, unsigned int * len);

c_proto extern int HMAC_CTX_copy(HMAC_CTX * dctx, HMAC_CTX * sctx);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ssl3_cbc_digest_record(const EVP_MD * md, unsigned char * md_out, size_t * md_out_size, const unsigned char * header, const unsigned char * data, size_t data_size, size_t data_plus_mac_plus_padding_size, const unsigned char * mac_secret, size_t mac_secret_length);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_typedef struct {
  const EVP_MD * md;
  EVP_MD * alloc_md;
} PROV_DIGEST;

c_proto int ossl_prov_digest_load(PROV_DIGEST * pd, const OSSL_PARAM * digest, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx);

c_proto void ossl_prov_digest_reset(PROV_DIGEST * pd);

c_proto int ossl_prov_digest_copy(PROV_DIGEST * dst, const PROV_DIGEST * src);

c_proto const EVP_MD * ossl_prov_digest_md(const PROV_DIGEST * pd);

c_proto int ossl_prov_is_running(void);

c_struct prov_skey_st {
  OSSL_LIB_CTX * libctx;
  int type;
  unsigned char * data;
  size_t length;
  char * alias;
  unsigned char * local_keyid;
  size_t local_keyid_len;
  unsigned char * algorithm_oid;
  size_t algorithm_oid_len;
  unsigned char * algorithm_params;
  size_t algorithm_params_len;
};

c_typedef struct prov_skey_st PROV_SKEY;

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM hmac_get_ctx_params_list[3] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("block-size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct hmac_get_ctx_params_st {
  OSSL_PARAM * bsize;
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int hmac_get_ctx_params_decoder(const OSSL_PARAM * p, struct hmac_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_MAC_PARAM_block_size ? 3237 : s == OSSL_MAC_PARAM_size ? 2294 : -1) {
        default:
          break;
        case 3237:
          goto ossl_mac_param_block_size;
        case 2294:
          goto ossl_mac_param_size;
        }
      switch (s[0]) {
      default:
        break;
      case 'b':
        if (__builtin_expect(!!(strcmp("lock-size", s + 1) == 0), 1)) {
          ossl_mac_param_block_size:
          if (__builtin_expect(!!(r->bsize != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/hmac_prov.inc", 77, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bsize = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_mac_param_size:
          if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/hmac_prov.inc", 103, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM hmac_set_ctx_params_list[5] = { { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tls-data-size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct hmac_set_ctx_params_st {
  OSSL_PARAM * digest;
  OSSL_PARAM * key;
  OSSL_PARAM * propq;
  OSSL_PARAM * tlssize;
};

c_pp "__attribute__((unused))"
c_fn static int hmac_set_ctx_params_decoder(const OSSL_PARAM * p, struct hmac_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_MAC_PARAM_digest ? 1366 : s == OSSL_MAC_PARAM_key ? 1142 : s == OSSL_MAC_PARAM_properties ? 1599 : s == OSSL_MAC_PARAM_tls_data_size ? 2285 : -1) {
        default:
          break;
        case 1366:
          goto ossl_mac_param_digest;
        case 1142:
          goto ossl_mac_param_key;
        case 1599:
          goto ossl_mac_param_properties;
        case 2285:
          goto ossl_mac_param_tls_data_size;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_mac_param_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/hmac_prov.inc", 183, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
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
              ossl_mac_param_key:
              if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/macs/hmac_prov.inc", 220, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->key = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_mac_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/hmac_prov.inc", 234, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      break;
      case 't':
        if (__builtin_expect(!!(strcmp("ls-data-size", s + 1) == 0), 1)) {
          ossl_mac_param_tls_data_size:
          if (__builtin_expect(!!(r->tlssize != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/hmac_prov.inc", 246, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->tlssize = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void * hmac_new(void * arg0);

c_proto static void * hmac_dup(void * arg0);

c_proto static void hmac_free(void * arg0);

c_proto static const OSSL_PARAM * hmac_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int hmac_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * hmac_settable_ctx_params(void * arg0, void * arg1);

c_proto static int hmac_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static int hmac_init(void * arg0, const unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static int hmac_init_skey(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int hmac_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int hmac_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_struct hmac_data_st {
  void * provctx;
  HMAC_CTX * ctx;
  PROV_DIGEST digest;
  unsigned char * key;
  size_t keylen;
  size_t tls_data_size;
  unsigned char tls_header[13];
  int tls_header_set;
  unsigned char tls_mac_out[64];
  size_t tls_mac_out_size;
};

c_fn static void * hmac_new(void * provctx) {
  struct hmac_data_st * macctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((macctx = CRYPTO_zalloc((sizeof((*macctx))), "providers/implementations/macs/hmac_prov.c", 88)) == ((void *)0) || (macctx->ctx = HMAC_CTX_new()) == ((void *)0)) {
    CRYPTO_free(macctx, "providers/implementations/macs/hmac_prov.c", 90);
    return ((void *)0);
  }
  macctx->provctx = provctx;
  return macctx;
}

c_fn static void hmac_free(void * vmacctx) {
  struct hmac_data_st * macctx = vmacctx;
  if (macctx != ((void *)0)) {
    HMAC_CTX_free(macctx->ctx);
    ossl_prov_digest_reset(&macctx->digest);
    CRYPTO_clear_free(macctx->key, macctx->keylen, "providers/implementations/macs/hmac_prov.c", 106);
    CRYPTO_free(macctx, "providers/implementations/macs/hmac_prov.c", 107);
  }
}

c_fn static void * hmac_dup(void * vsrc) {
  struct hmac_data_st * src = vsrc;
  struct hmac_data_st * dst;
  HMAC_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  dst = hmac_new(src->provctx);
  if (dst == ((void *)0))
    return ((void *)0);
  ctx = dst->ctx;
  *dst = *src;
  dst->ctx = ctx;
  dst->key = ((void *)0);
  memset(&dst->digest, 0, (sizeof((dst->digest))));
  if (!HMAC_CTX_copy(dst->ctx, src->ctx) || !ossl_prov_digest_copy(&dst->digest, &src->digest)) {
    hmac_free(dst);
    return ((void *)0);
  }
  if (src->key != ((void *)0)) {
    dst->key = CRYPTO_malloc(src->keylen > 0 ? src->keylen : 1, "providers/implementations/macs/hmac_prov.c", 135);
    if (dst->key == ((void *)0)) {
      hmac_free(dst);
      return 0;
    }
    if (src->keylen > 0)
      memcpy(dst->key, src->key, src->keylen);
  }
  return dst;
}

c_fn static size_t hmac_size(struct hmac_data_st * macctx) {
  return HMAC_size(macctx->ctx);
}

c_fn static int hmac_block_size(struct hmac_data_st * macctx) {
  const EVP_MD * md = ossl_prov_digest_md(&macctx->digest);
  if (md == ((void *)0))
    return 0;
  return EVP_MD_get_block_size(md);
}

c_fn static int hmac_setkey(struct hmac_data_st * macctx, const unsigned char * key, size_t keylen) {
  const EVP_MD * digest;
  if (macctx->key != ((void *)0))
    CRYPTO_clear_free(macctx->key, macctx->keylen, "providers/implementations/macs/hmac_prov.c", 186);
  macctx->key = CRYPTO_malloc(keylen > 0 ? keylen : 1, "providers/implementations/macs/hmac_prov.c", 188);
  if (macctx->key == ((void *)0))
    return 0;
  if (keylen > 0)
    memcpy(macctx->key, key, keylen);
  macctx->keylen = keylen;
  digest = ossl_prov_digest_md(&macctx->digest);
  if (key != ((void *)0) || (macctx->tls_data_size == 0 && digest != ((void *)0)))
    return HMAC_Init_ex(macctx->ctx, key, (int)keylen, digest, ((void *)0));
  return 1;
}

c_fn static int hmac_init(void * vmacctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  struct hmac_data_st * macctx = vmacctx;
  if (!ossl_prov_is_running() || !hmac_set_ctx_params(macctx, params))
    return 0;
  if (key != ((void *)0))
    return hmac_setkey(macctx, key, keylen);
  return HMAC_Init_ex(macctx->ctx, ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn static int hmac_init_skey(void * vmacctx, void * skeydata, const OSSL_PARAM * params) {
  PROV_SKEY * key = skeydata;
  if (key == ((void *)0))
    return 0;
  return hmac_init(vmacctx, key->data, key->length, params);
}

c_fn static int hmac_update(void * vmacctx, const unsigned char * data, size_t datalen) {
  struct hmac_data_st * macctx = vmacctx;
  if (macctx->tls_data_size > 0) {
    if (!macctx->tls_header_set) {
      if (datalen != (sizeof((macctx->tls_header))))
        return 0;
      memcpy(macctx->tls_header, data, datalen);
      macctx->tls_header_set = 1;
      return 1;
    }
    if (macctx->tls_data_size < datalen)
      return 0;
    return ssl3_cbc_digest_record(ossl_prov_digest_md(&macctx->digest), macctx->tls_mac_out, &macctx->tls_mac_out_size, macctx->tls_header, data, datalen, macctx->tls_data_size, macctx->key, macctx->keylen);
  }
  return HMAC_Update(macctx->ctx, data, datalen);
}

c_fn static int hmac_final(void * vmacctx, unsigned char * out, size_t * outl, size_t outsize) {
  unsigned int hlen;
  struct hmac_data_st * macctx = vmacctx;
  if (!ossl_prov_is_running())
    return 0;
  if (macctx->tls_data_size > 0) {
    if (macctx->tls_mac_out_size == 0)
      return 0;
    if (outl != ((void *)0))
      *outl = macctx->tls_mac_out_size;
    memcpy(out, macctx->tls_mac_out, macctx->tls_mac_out_size);
    return 1;
  }
  if (!HMAC_Final(macctx->ctx, out, &hlen))
    return 0;
  *outl = hlen;
  return 1;
}

c_fn static const OSSL_PARAM * hmac_gettable_ctx_params(void * ctx, void * provctx) {
  return hmac_get_ctx_params_list;
}

c_fn static int hmac_get_ctx_params(void * vmacctx, OSSL_PARAM * params) {
  struct hmac_data_st * macctx = vmacctx;
  struct hmac_get_ctx_params_st p;
  if (macctx == ((void *)0) || !hmac_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, hmac_size(macctx)))
    return 0;
  if (p.bsize != ((void *)0) && !OSSL_PARAM_set_int(p.bsize, hmac_block_size(macctx)))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * hmac_settable_ctx_params(void * ctx, void * provctx) {
  return hmac_set_ctx_params_list;
}

c_fn static int hmac_set_ctx_params(void * vmacctx, const OSSL_PARAM * params) {
  struct hmac_data_st * macctx = vmacctx;
  OSSL_LIB_CTX * ctx;
  struct hmac_set_ctx_params_st p;
  if (macctx == ((void *)0) || !hmac_set_ctx_params_decoder(params, &p))
    return 0;
  ctx = ossl_prov_ctx_get0_libctx((macctx->provctx));
  if (!1)
    return 0;
  if (p.digest != ((void *)0) && !ossl_prov_digest_load(&macctx->digest, p.digest, p.propq, ctx))
    return 0;
  if (p.key != ((void *)0)) {
    if (p.key->data_type != 5)
      return 0;
    if (!hmac_setkey(macctx, p.key->data, p.key->data_size))
      return 0;
  }
  if (p.tlssize != ((void *)0) && !OSSL_PARAM_get_size_t(p.tlssize, &macctx->tls_data_size))
    return 0;
  return 1;
}

c_global const OSSL_DISPATCH ossl_hmac_functions[12] = {
  { 1, (void (*)(void))hmac_new }, { 2, (void (*)(void))hmac_dup }, { 3, (void (*)(void))hmac_free }, { 4, (void (*)(void))hmac_init }, { 13, (void (*)(void))hmac_init_skey }, { 5, (void (*)(void))hmac_update }, { 6, (void (*)(void))hmac_final }, { 11, (void (*)(void))hmac_gettable_ctx_params },
  { 8, (void (*)(void))hmac_get_ctx_params }, { 12, (void (*)(void))hmac_settable_ctx_params }, { 9, (void (*)(void))hmac_set_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsMacs.HmacProv
