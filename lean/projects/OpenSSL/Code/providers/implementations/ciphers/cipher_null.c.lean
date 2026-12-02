import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherNull

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_null.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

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

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_set_octet_ptr(OSSL_PARAM * p, const void * val, size_t used_len);

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_global extern const char *const OSSL_CIPHER_PARAM_ivlen;

c_global extern const char *const OSSL_CIPHER_PARAM_keylen;

c_global extern const char *const OSSL_CIPHER_PARAM_tls_mac;

c_global extern const char *const OSSL_CIPHER_PARAM_tls_mac_size;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto const OSSL_PARAM * ossl_cipher_generic_gettable_params(void * arg0);

c_proto int ossl_cipher_generic_get_params(OSSL_PARAM * params, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits);

c_proto int ossl_prov_is_running(void);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM null_get_ctx_params_list[4] = { { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("tls-mac")), (7), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct null_get_ctx_params_st {
  OSSL_PARAM * ivlen;
  OSSL_PARAM * keylen;
  OSSL_PARAM * mac;
};

c_pp "__attribute__((unused))"
c_fn static int null_get_ctx_params_decoder(const OSSL_PARAM * p, struct null_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : s == OSSL_CIPHER_PARAM_tls_mac ? 3690 : -1) {
        default:
          break;
        case 3935:
          goto ossl_cipher_param_ivlen;
        case 3830:
          goto ossl_cipher_param_keylen;
        case 3690:
          goto ossl_cipher_param_tls_mac;
        }
      switch (s[0]) {
      default:
        break;
      case 'i':
        if (__builtin_expect(!!(strcmp("vlen", s + 1) == 0), 1)) {
          ossl_cipher_param_ivlen:
          if (__builtin_expect(!!(r->ivlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_null.inc", 69, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ivlen = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_null.inc", 81, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->keylen = (OSSL_PARAM *)p;
        }
      break;
      case 't':
        if (__builtin_expect(!!(strcmp("ls-mac", s + 1) == 0), 1)) {
          ossl_cipher_param_tls_mac:
          if (__builtin_expect(!!(r->mac != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_null.inc", 93, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->mac = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM null_set_ctx_params_list[2] = { { (("tls-mac-size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct null_set_ctx_params_st {
  OSSL_PARAM * macsize;
};

c_pp "__attribute__((unused))"
c_fn static int null_set_ctx_params_decoder(const OSSL_PARAM * p, struct null_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_tls_mac_size ? 2585 : -1) {
        default:
          break;
        case 2585:
          goto ossl_cipher_param_tls_mac_size;
        }
      if (__builtin_expect(!!(strcmp("tls-mac-size", s + 0) == 0), 1)) {
        ossl_cipher_param_tls_mac_size:
        if (__builtin_expect(!!(r->macsize != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_null.inc", 141, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->macsize = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_struct prov_cipher_null_ctx_st {
  int enc;
  size_t tlsmacsize;
  const unsigned char * tlsmac;
};

c_typedef struct prov_cipher_null_ctx_st PROV_CIPHER_NULL_CTX;

c_proto static void * null_newctx(void * arg0);

c_fn static void * null_newctx(void * provctx) {
  if (!ossl_prov_is_running())
    return ((void *)0);
  return CRYPTO_zalloc((sizeof(PROV_CIPHER_NULL_CTX)), "providers/implementations/ciphers/cipher_null.c", 31);
}

c_proto static void null_freectx(void * arg0);

c_fn static void null_freectx(void * vctx) {
  CRYPTO_free(vctx, "providers/implementations/ciphers/cipher_null.c", 37);
}

c_proto static int null_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_fn static int null_einit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  PROV_CIPHER_NULL_CTX * ctx = (PROV_CIPHER_NULL_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  ctx->enc = 1;
  return 1;
}

c_proto static int null_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_fn static int null_dinit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  if (!ossl_prov_is_running())
    return 0;
  return 1;
}

c_proto static int null_cipher(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_fn static int null_cipher(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_CIPHER_NULL_CTX * ctx = (PROV_CIPHER_NULL_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  if (!ctx->enc && ctx->tlsmacsize > 0) {
    if (inl < ctx->tlsmacsize)
      return 0;
    ctx->tlsmac = in + inl - ctx->tlsmacsize;
    inl -= ctx->tlsmacsize;
  }
  if (outsize < inl)
    return 0;
  if (out != ((void *)0) && in != out)
    memcpy(out, in, inl);
  *outl = inl;
  return 1;
}

c_proto static int null_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_fn static int null_final(void * vctx, unsigned char * out, size_t * outl, size_t outsize) {
  if (!ossl_prov_is_running())
    return 0;
  *outl = 0;
  return 1;
}

c_proto static int null_get_params(OSSL_PARAM * arg0);

c_fn static int null_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 0, 0, 0, 8, 0);
}

c_proto static const OSSL_PARAM * null_gettable_ctx_params(void * arg0, void * arg1);

c_fn static const OSSL_PARAM * null_gettable_ctx_params(void * cctx, void * provctx) {
  return null_get_ctx_params_list;
}

c_proto static int null_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_fn static int null_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  PROV_CIPHER_NULL_CTX * ctx = (PROV_CIPHER_NULL_CTX *)vctx;
  struct null_get_ctx_params_st p;
  if (ctx == ((void *)0) || !null_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.ivlen != ((void *)0) && !OSSL_PARAM_set_size_t(p.ivlen, 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_null.c", 126, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.keylen != ((void *)0) && !OSSL_PARAM_set_size_t(p.keylen, 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_null.c", 131, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.mac != ((void *)0) && !OSSL_PARAM_set_octet_ptr(p.mac, ctx->tlsmac, ctx->tlsmacsize)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_null.c", 137, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  return 1;
}

c_proto static const OSSL_PARAM * null_settable_ctx_params(void * arg0, void * arg1);

c_fn static const OSSL_PARAM * null_settable_ctx_params(void * cctx, void * provctx) {
  return null_set_ctx_params_list;
}

c_proto static int null_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_fn static int null_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_CIPHER_NULL_CTX * ctx = (PROV_CIPHER_NULL_CTX *)vctx;
  struct null_set_ctx_params_st p;
  if (ctx == ((void *)0) || !null_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.macsize != ((void *)0) && !OSSL_PARAM_get_size_t(p.macsize, &ctx->tlsmacsize)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_null.c", 161, __func__), ERR_set_error)((57), (103), ((void *)0));
    return 0;
  }
  return 1;
}

c_global const OSSL_DISPATCH ossl_null_functions[15] = {
  { 1, (void (*)(void))null_newctx }, { 7, (void (*)(void))null_freectx }, { 8, (void (*)(void))null_newctx }, { 2, (void (*)(void))null_einit }, { 3, (void (*)(void))null_dinit }, { 4, (void (*)(void))null_cipher }, { 5, (void (*)(void))null_final }, { 6, (void (*)(void))null_cipher },
  { 9, (void (*)(void))null_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))null_get_ctx_params }, { 13, (void (*)(void))null_gettable_ctx_params }, { 11, (void (*)(void))null_set_ctx_params }, { 14, (void (*)(void))null_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherNull
