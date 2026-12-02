import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsAsymciphers.Sm2Enc

open C99

c_tu_begin sourceTU "providers/implementations/asymciphers/sm2_enc.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_asym_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_asym_cipher_encrypt_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_asym_cipher_encrypt_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_asym_cipher_decrypt_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_asym_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_asym_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_asym_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_asym_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_asym_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_asym_cipher_settable_ctx_params_fn(void *, void *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_global extern const char *const OSSL_ASYM_CIPHER_PARAM_digest;

c_global extern const char *const OSSL_ASYM_CIPHER_PARAM_properties;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern void EC_KEY_free(EC_KEY * key);

c_proto extern int EC_KEY_up_ref(EC_KEY * key);

c_proto int ossl_sm2_ciphertext_size(const EC_KEY * key, const EVP_MD * digest, size_t msg_len, size_t * ct_size);

c_proto int ossl_sm2_plaintext_size(const unsigned char * ct, size_t ct_size, size_t * pt_size);

c_proto int ossl_sm2_encrypt(const EC_KEY * key, const EVP_MD * digest, const uint8_t * msg, size_t msg_len, uint8_t * ciphertext_buf, size_t * ciphertext_len);

c_proto int ossl_sm2_decrypt(const EC_KEY * key, const EVP_MD * digest, const uint8_t * ciphertext, size_t ciphertext_len, uint8_t * ptext_buf, size_t * ptext_len);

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

c_proto const EVP_MD * ossl_prov_digest_fetch(PROV_DIGEST * pd, OSSL_LIB_CTX * libctx, const char * mdname, const char * propquery);

c_proto int ossl_prov_digest_load(PROV_DIGEST * pd, const OSSL_PARAM * digest, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx);

c_proto void ossl_prov_digest_reset(PROV_DIGEST * pd);

c_proto int ossl_prov_digest_copy(PROV_DIGEST * dst, const PROV_DIGEST * src);

c_proto const EVP_MD * ossl_prov_digest_md(const PROV_DIGEST * pd);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM sm2_get_ctx_params_list[2] = { { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct sm2_get_ctx_params_st {
  OSSL_PARAM * digest;
};

c_pp "__attribute__((unused))"
c_fn static int sm2_get_ctx_params_decoder(const OSSL_PARAM * p, struct sm2_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_ASYM_CIPHER_PARAM_digest ? 1366 : -1) {
        default:
          break;
        case 1366:
          goto ossl_asym_cipher_param_digest;
        }
      if (__builtin_expect(!!(strcmp("digest", s + 0) == 0), 1)) {
        ossl_asym_cipher_param_digest:
        if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/sm2_enc.inc", 55, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->digest = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM sm2_set_ctx_params_list[3] = { { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct sm2_set_ctx_params_st {
  OSSL_PARAM * digest;
  OSSL_PARAM * propq;
};

c_pp "__attribute__((unused))"
c_fn static int sm2_set_ctx_params_decoder(const OSSL_PARAM * p, struct sm2_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_ASYM_CIPHER_PARAM_digest ? 1366 : s == OSSL_ASYM_CIPHER_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 1366:
          goto ossl_asym_cipher_param_digest;
        case 1599:
          goto ossl_asym_cipher_param_properties;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_asym_cipher_param_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/sm2_enc.inc", 111, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_asym_cipher_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/sm2_enc.inc", 123, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void * sm2_newctx(void * arg0);

c_proto static int sm2_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int sm2_asym_encrypt(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int sm2_asym_decrypt(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static void sm2_freectx(void * arg0);

c_proto static void * sm2_dupctx(void * arg0);

c_proto static int sm2_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * sm2_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int sm2_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * sm2_settable_ctx_params(void * arg0, void * arg1);

c_typedef struct {
  OSSL_LIB_CTX * libctx;
  EC_KEY * key;
  PROV_DIGEST md;
} PROV_SM2_CTX;

c_fn static void * sm2_newctx(void * provctx) {
  PROV_SM2_CTX * psm2ctx = CRYPTO_zalloc((sizeof(PROV_SM2_CTX)), "providers/implementations/asymciphers/sm2_enc.c", 53);
  if (psm2ctx == ((void *)0))
    return ((void *)0);
  psm2ctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  return psm2ctx;
}

c_fn static int sm2_init(void * vpsm2ctx, void * vkey, const OSSL_PARAM * params) {
  PROV_SM2_CTX * psm2ctx = (PROV_SM2_CTX *)vpsm2ctx;
  if (psm2ctx == ((void *)0) || vkey == ((void *)0) || !EC_KEY_up_ref(vkey))
    return 0;
  EC_KEY_free(psm2ctx->key);
  psm2ctx->key = vkey;
  return sm2_set_ctx_params(psm2ctx, params);
}

c_fn static const EVP_MD * sm2_get_md(PROV_SM2_CTX * psm2ctx) {
  const EVP_MD * md = ossl_prov_digest_md(&psm2ctx->md);
  if (md == ((void *)0))
    md = ossl_prov_digest_fetch(&psm2ctx->md, psm2ctx->libctx, "SM3", ((void *)0));
  return md;
}

c_fn static int sm2_asym_encrypt(void * vpsm2ctx, unsigned char * out, size_t * outlen, size_t outsize, const unsigned char * in, size_t inlen) {
  PROV_SM2_CTX * psm2ctx = (PROV_SM2_CTX *)vpsm2ctx;
  const EVP_MD * md = sm2_get_md(psm2ctx);
  if (md == ((void *)0))
    return 0;
  if (out == ((void *)0)) {
    if (!ossl_sm2_ciphertext_size(psm2ctx->key, md, inlen, outlen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/asymciphers/sm2_enc.c", 96, __func__), ERR_set_error)((57), (158), ((void *)0));
      return 0;
    }
    return 1;
  }
  return ossl_sm2_encrypt(psm2ctx->key, md, in, inlen, out, outlen);
}

c_fn static int sm2_asym_decrypt(void * vpsm2ctx, unsigned char * out, size_t * outlen, size_t outsize, const unsigned char * in, size_t inlen) {
  PROV_SM2_CTX * psm2ctx = (PROV_SM2_CTX *)vpsm2ctx;
  const EVP_MD * md = sm2_get_md(psm2ctx);
  if (md == ((void *)0))
    return 0;
  if (out == ((void *)0)) {
    if (!ossl_sm2_plaintext_size(in, inlen, outlen))
      return 0;
    return 1;
  }
  return ossl_sm2_decrypt(psm2ctx->key, md, in, inlen, out, outlen);
}

c_fn static void sm2_freectx(void * vpsm2ctx) {
  PROV_SM2_CTX * psm2ctx = (PROV_SM2_CTX *)vpsm2ctx;
  EC_KEY_free(psm2ctx->key);
  ossl_prov_digest_reset(&psm2ctx->md);
  CRYPTO_free(psm2ctx, "providers/implementations/asymciphers/sm2_enc.c", 131);
}

c_fn static void * sm2_dupctx(void * vpsm2ctx) {
  PROV_SM2_CTX * srcctx = (PROV_SM2_CTX *)vpsm2ctx;
  PROV_SM2_CTX * dstctx;
  dstctx = CRYPTO_zalloc((sizeof((*srcctx))), "providers/implementations/asymciphers/sm2_enc.c", 139);
  if (dstctx == ((void *)0))
    return ((void *)0);
  *dstctx = *srcctx;
  memset(&dstctx->md, 0, (sizeof((dstctx->md))));
  if (dstctx->key != ((void *)0) && !EC_KEY_up_ref(dstctx->key)) {
    CRYPTO_free(dstctx, "providers/implementations/asymciphers/sm2_enc.c", 147);
    return ((void *)0);
  }
  if (!ossl_prov_digest_copy(&dstctx->md, &srcctx->md)) {
    sm2_freectx(dstctx);
    return ((void *)0);
  }
  return dstctx;
}

c_fn static int sm2_get_ctx_params(void * vpsm2ctx, OSSL_PARAM * params) {
  PROV_SM2_CTX * psm2ctx = (PROV_SM2_CTX *)vpsm2ctx;
  struct sm2_get_ctx_params_st p;
  if (psm2ctx == ((void *)0) || !sm2_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.digest != ((void *)0)) {
    const EVP_MD * md = ossl_prov_digest_md(&psm2ctx->md);
    if (!OSSL_PARAM_set_utf8_string(p.digest, md == ((void *)0) ? "" : EVP_MD_get0_name(md)))
      return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * sm2_gettable_ctx_params(void * vpsm2ctx, void * provctx) {
  return sm2_get_ctx_params_list;
}

c_fn static int sm2_set_ctx_params(void * vpsm2ctx, const OSSL_PARAM * params) {
  PROV_SM2_CTX * psm2ctx = (PROV_SM2_CTX *)vpsm2ctx;
  struct sm2_set_ctx_params_st p;
  if (psm2ctx == ((void *)0) || !sm2_set_ctx_params_decoder(params, &p))
    return 0;
  if (!ossl_prov_digest_load(&psm2ctx->md, p.digest, p.propq, psm2ctx->libctx))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * sm2_settable_ctx_params(void * vpsm2ctx, void * provctx) {
  return sm2_set_ctx_params_list;
}

c_global const OSSL_DISPATCH ossl_sm2_asym_cipher_functions[12] = {
  { 1, (void (*)(void))sm2_newctx }, { 2, (void (*)(void))sm2_init }, { 3, (void (*)(void))sm2_asym_encrypt }, { 4, (void (*)(void))sm2_init }, { 5, (void (*)(void))sm2_asym_decrypt }, { 6, (void (*)(void))sm2_freectx }, { 7, (void (*)(void))sm2_dupctx }, { 8, (void (*)(void))sm2_get_ctx_params },
  { 9, (void (*)(void))sm2_gettable_ctx_params }, { 10, (void (*)(void))sm2_set_ctx_params }, { 11, (void (*)(void))sm2_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsAsymciphers.Sm2Enc
