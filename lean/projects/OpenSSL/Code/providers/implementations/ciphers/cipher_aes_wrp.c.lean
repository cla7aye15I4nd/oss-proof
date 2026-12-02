import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAesWrp

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aes_wrp.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef __uintmax_t uintmax_t;

c_typedef unsigned long size_t;

c_typedef uintmax_t ossl_uintmax_t;

c_struct aes_key_st {
  unsigned int rd_key[60];
  int rounds;
};

c_typedef struct aes_key_st AES_KEY;

c_proto extern int AES_set_encrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto extern int AES_set_decrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto extern void AES_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto extern void AES_decrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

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

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_global extern const char *const OSSL_CIPHER_PARAM_keylen;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*cbc128_f)(const unsigned char *, unsigned char *, size_t, const void *, unsigned char *, int);

c_typedef void (*ecb128_f)(const unsigned char *, unsigned char *, size_t, const void *, int);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

c_proto size_t CRYPTO_128_wrap(void * key, const unsigned char * iv, unsigned char * out, const unsigned char * in, size_t inlen, block128_f block);

c_proto size_t CRYPTO_128_unwrap(void * key, const unsigned char * iv, unsigned char * out, const unsigned char * in, size_t inlen, block128_f block);

c_proto size_t CRYPTO_128_wrap_pad(void * key, const unsigned char * icv, unsigned char * out, const unsigned char * in, size_t inlen, block128_f block);

c_proto size_t CRYPTO_128_unwrap_pad(void * key, const unsigned char * icv, unsigned char * out, const unsigned char * in, size_t inlen, block128_f block);

c_fwd struct prov_cipher_hw_st;

c_typedef struct prov_cipher_hw_st PROV_CIPHER_HW;

c_fwd struct prov_cipher_ctx_st;

c_typedef struct prov_cipher_ctx_st PROV_CIPHER_CTX;

c_typedef_fn int PROV_CIPHER_HW_FN(PROV_CIPHER_CTX *, unsigned char *, const unsigned char *, size_t);

c_struct prov_cipher_ctx_st {
  unsigned char oiv[16];
  unsigned char buf[16];
  unsigned char iv[16];
  block128_f block;
  union {
    cbc128_f cbc;
    ctr128_f ctr;
    ecb128_f ecb;
  } stream;
  unsigned int mode;
  size_t keylen;
  size_t ivlen;
  size_t blocksize;
  size_t bufsz;
  unsigned int cts_mode;
  unsigned int pad : 1;
  unsigned int enc : 1;
  unsigned int iv_set : 1;
  unsigned int key_set : 1;
  unsigned int updated : 1;
  unsigned int variable_keylength : 1;
  unsigned int inverse_cipher : 1;
  unsigned int use_bits : 1;
  unsigned int tlsversion;
  unsigned char * tlsmac;
  int alloced;
  size_t tlsmacsize;
  int removetlspad;
  size_t removetlsfixed;
  unsigned int num;
  const PROV_CIPHER_HW * hw;
  const void * ks;
  OSSL_LIB_CTX * libctx;
};

c_struct prov_cipher_hw_st {
  int (*init)(PROV_CIPHER_CTX *, const uint8_t *, size_t);
  PROV_CIPHER_HW_FN * cipher;
  void (*copyctx)(PROV_CIPHER_CTX *, const PROV_CIPHER_CTX *);
};

c_proto void ossl_cipher_generic_reset_ctx(PROV_CIPHER_CTX * ctx);

c_proto int ossl_cipher_generic_dupctx_tlsmac(PROV_CIPHER_CTX * dst, const PROV_CIPHER_CTX * src);

c_proto int ossl_cipher_generic_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto const OSSL_PARAM * ossl_cipher_generic_gettable_params(void * arg0);

c_proto const OSSL_PARAM * ossl_cipher_generic_gettable_ctx_params(void * arg0, void * arg1);

c_proto int ossl_cipher_generic_get_params(OSSL_PARAM * params, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits);

c_proto void ossl_cipher_generic_initkey(void * vctx, size_t kbits, size_t blkbits, size_t ivbits, unsigned int mode, uint64_t flags, const PROV_CIPHER_HW * hw, void * provctx);

c_proto int ossl_cipher_generic_initiv(PROV_CIPHER_CTX * ctx, const unsigned char * iv, size_t ivlen);

c_proto int ossl_prov_is_running(void);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM aes_wrap_set_ctx_params_list[2] = { { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct aes_wrap_set_ctx_params_st {
  OSSL_PARAM * keylen;
};

c_pp "__attribute__((unused))"
c_fn static int aes_wrap_set_ctx_params_decoder(const OSSL_PARAM * p, struct aes_wrap_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_keylen ? 3830 : -1) {
        default:
          break;
        case 3830:
          goto ossl_cipher_param_keylen;
        }
      if (__builtin_expect(!!(strcmp("keylen", s + 0) == 0), 1)) {
        ossl_cipher_param_keylen:
        if (__builtin_expect(!!(r->keylen != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_wrp.inc", 55, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->keylen = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_typedef size_t (*aeswrap_fn)(void *, const unsigned char *, unsigned char *, const unsigned char *, size_t, block128_f);

c_proto static int aes_wrap_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static int aes_wrap_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static int aes_wrap_cipher(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int aes_wrap_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static void aes_wrap_freectx(void * arg0);

c_proto static int aes_wrap_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_struct prov_aes_wrap_ctx_st {
  PROV_CIPHER_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    AES_KEY ks;
  } ks;
  aeswrap_fn wrapfn;
  int updated;
};

c_typedef struct prov_aes_wrap_ctx_st PROV_AES_WRAP_CTX;

c_fn static void * aes_wrap_newctx(void * provctx, size_t kbits, size_t blkbits, size_t ivbits, unsigned int mode, uint64_t flags) {
  PROV_AES_WRAP_CTX * wctx;
  PROV_CIPHER_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  wctx = CRYPTO_zalloc((sizeof((*wctx))), "providers/implementations/ciphers/cipher_aes_wrp.c", 58);
  ctx = (PROV_CIPHER_CTX *)wctx;
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, kbits, blkbits, ivbits, mode, flags, ((void *)0), ((void *)0));
    ctx->pad = (ctx->ivlen == 4);
  }
  return wctx;
}

c_fn static void * aes_wrap_dupctx(void * wctx) {
  PROV_AES_WRAP_CTX * ctx = wctx;
  PROV_AES_WRAP_CTX * dctx = wctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if (ctx == ((void *)0))
    return ((void *)0);
  dctx = CRYPTO_memdup((ctx), (sizeof((*ctx))), "providers/implementations/ciphers/cipher_aes_wrp.c", 78);
  if (dctx != ((void *)0) && !ossl_cipher_generic_dupctx_tlsmac(&dctx->base, &ctx->base)) {
    CRYPTO_clear_free(dctx, (sizeof((*dctx))), "providers/implementations/ciphers/cipher_aes_wrp.c", 81);
    return ((void *)0);
  }
  return dctx;
}

c_fn static void aes_wrap_freectx(void * vctx) {
  PROV_AES_WRAP_CTX * wctx = (PROV_AES_WRAP_CTX *)vctx;
  ossl_cipher_generic_reset_ctx((PROV_CIPHER_CTX *)vctx);
  CRYPTO_clear_free(wctx, (sizeof((*wctx))), "providers/implementations/ciphers/cipher_aes_wrp.c", 92);
}

c_fn static int aes_wrap_init(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params, int enc) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  PROV_AES_WRAP_CTX * wctx = (PROV_AES_WRAP_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  wctx->updated = 0;
  ctx->enc = enc;
  if (ctx->pad)
    wctx->wrapfn = enc ? CRYPTO_128_wrap_pad : CRYPTO_128_unwrap_pad;
  else
    wctx->wrapfn = enc ? CRYPTO_128_wrap : CRYPTO_128_unwrap;
  if (iv != ((void *)0)) {
    if (!ossl_cipher_generic_initiv(ctx, iv, ivlen))
      return 0;
  }
  if (key != ((void *)0)) {
    int use_forward_transform;
    if (keylen != ctx->keylen) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_wrp.c", 120, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
    if (ctx->inverse_cipher == 0)
      use_forward_transform = ctx->enc;
    else
      use_forward_transform = !ctx->enc;
    if (use_forward_transform) {
      AES_set_encrypt_key(key, (int)(keylen * 8), &wctx->ks.ks);
      ctx->block = (block128_f)AES_encrypt;
    } else {
      AES_set_decrypt_key(key, (int)(keylen * 8), &wctx->ks.ks);
      ctx->block = (block128_f)AES_decrypt;
    }
    ctx->key_set = 1;
  }
  return aes_wrap_set_ctx_params(ctx, params);
}

c_fn static int aes_wrap_einit(void * ctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return aes_wrap_init(ctx, key, keylen, iv, ivlen, params, 1);
}

c_fn static int aes_wrap_dinit(void * ctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return aes_wrap_init(ctx, key, keylen, iv, ivlen, params, 0);
}

c_fn static int aes_wrap_cipher_internal(void * vctx, unsigned char * out, const unsigned char * in, size_t inlen) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  PROV_AES_WRAP_CTX * wctx = (PROV_AES_WRAP_CTX *)vctx;
  size_t rv;
  int pad = ctx->pad;
  if (in == ((void *)0))
    return 0;
  if (inlen == 0 || inlen > 2147483647) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_wrp.c", 176, __func__), ERR_set_error)((57), (230), ((void *)0));
    return -1;
  }
  if (!ctx->enc && (inlen < 16 || inlen & 7)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_wrp.c", 182, __func__), ERR_set_error)((57), (230), ((void *)0));
    return -1;
  }
  if (!pad && inlen & 7) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_wrp.c", 188, __func__), ERR_set_error)((57), (230), ((void *)0));
    return -1;
  }
  if (out == ((void *)0)) {
    if (ctx->enc) {
      if (pad)
        inlen = (inlen + 7) / 8 * 8;
      return (int)(inlen + 8);
    } else {
      return (int)(inlen - 8);
    }
  }
  if (wctx->updated) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_wrp.c", 214, __func__), ERR_set_error)((57), (240), ((void *)0));
    return -1;
  }
  if (!ctx->key_set) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_wrp.c", 218, __func__), ERR_set_error)((57), (114), ((void *)0));
    return -1;
  }
  wctx->updated = 1;
  rv = wctx->wrapfn(&wctx->ks.ks, ctx->iv_set ? ctx->iv : ((void *)0), out, in, inlen, ctx->block);
  if (!rv) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_wrp.c", 226, __func__), ERR_set_error)((57), (102), ((void *)0));
    return -1;
  }
  if (rv > 2147483647) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_wrp.c", 230, __func__), ERR_set_error)((57), (217), ((void *)0));
    return -1;
  }
  return (int)rv;
}

c_fn static int aes_wrap_final(void * vctx, unsigned char * out, size_t * outl, size_t outsize) {
  if (!ossl_prov_is_running())
    return 0;
  *outl = 0;
  return 1;
}

c_fn static int aes_wrap_cipher(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_AES_WRAP_CTX * ctx = (PROV_AES_WRAP_CTX *)vctx;
  int len;
  if (!ossl_prov_is_running())
    return 0;
  if (inl == 0) {
    *outl = 0;
    return 1;
  }
  if (outsize < inl) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_wrp.c", 262, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  len = aes_wrap_cipher_internal(ctx, out, in, inl);
  if (len <= 0)
    return 0;
  *outl = (size_t)len;
  return 1;
}

c_fn static const OSSL_PARAM * aes_wrap_settable_ctx_params(void * cctx, void * provctx) {
  return aes_wrap_set_ctx_params_list;
}

c_fn static int aes_wrap_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  struct aes_wrap_set_ctx_params_st p;
  size_t keylen = 0;
  if (ctx == ((void *)0) || !aes_wrap_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.keylen != ((void *)0)) {
    if (!OSSL_PARAM_get_size_t(p.keylen, &keylen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_wrp.c", 291, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (ctx->keylen != keylen) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_wrp.c", 295, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_proto static int aes_256_wrap_get_params(OSSL_PARAM * arg0);

c_fn static int aes_256_wrap_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65538, (2), 256, 64, 8 * 8);
}

c_proto static void * aes_256wrap_newctx(void * arg0);

c_fn static void * aes_256wrap_newctx(void * provctx) {
  return aes_wrap_newctx(provctx, 256, 64, 8 * 8, 65538, (2));
}

c_global const OSSL_DISPATCH ossl_aes256wrap_functions[14] = {
  { 1, (void (*)(void))aes_256wrap_newctx }, { 2, (void (*)(void))aes_wrap_einit }, { 3, (void (*)(void))aes_wrap_dinit }, { 4, (void (*)(void))aes_wrap_cipher }, { 5, (void (*)(void))aes_wrap_final }, { 7, (void (*)(void))aes_wrap_freectx }, { 8, (void (*)(void))aes_wrap_dupctx }, { 9, (void (*)(void))aes_256_wrap_get_params },
  { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 11, (void (*)(void))aes_wrap_set_ctx_params }, { 14, (void (*)(void))aes_wrap_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int aes_192_wrap_get_params(OSSL_PARAM * arg0);

c_fn static int aes_192_wrap_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65538, (2), 192, 64, 8 * 8);
}

c_proto static void * aes_192wrap_newctx(void * arg0);

c_fn static void * aes_192wrap_newctx(void * provctx) {
  return aes_wrap_newctx(provctx, 192, 64, 8 * 8, 65538, (2));
}

c_global const OSSL_DISPATCH ossl_aes192wrap_functions[14] = {
  { 1, (void (*)(void))aes_192wrap_newctx }, { 2, (void (*)(void))aes_wrap_einit }, { 3, (void (*)(void))aes_wrap_dinit }, { 4, (void (*)(void))aes_wrap_cipher }, { 5, (void (*)(void))aes_wrap_final }, { 7, (void (*)(void))aes_wrap_freectx }, { 8, (void (*)(void))aes_wrap_dupctx }, { 9, (void (*)(void))aes_192_wrap_get_params },
  { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 11, (void (*)(void))aes_wrap_set_ctx_params }, { 14, (void (*)(void))aes_wrap_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int aes_128_wrap_get_params(OSSL_PARAM * arg0);

c_fn static int aes_128_wrap_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65538, (2), 128, 64, 8 * 8);
}

c_proto static void * aes_128wrap_newctx(void * arg0);

c_fn static void * aes_128wrap_newctx(void * provctx) {
  return aes_wrap_newctx(provctx, 128, 64, 8 * 8, 65538, (2));
}

c_global const OSSL_DISPATCH ossl_aes128wrap_functions[14] = {
  { 1, (void (*)(void))aes_128wrap_newctx }, { 2, (void (*)(void))aes_wrap_einit }, { 3, (void (*)(void))aes_wrap_dinit }, { 4, (void (*)(void))aes_wrap_cipher }, { 5, (void (*)(void))aes_wrap_final }, { 7, (void (*)(void))aes_wrap_freectx }, { 8, (void (*)(void))aes_wrap_dupctx }, { 9, (void (*)(void))aes_128_wrap_get_params },
  { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 11, (void (*)(void))aes_wrap_set_ctx_params }, { 14, (void (*)(void))aes_wrap_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int aes_256_wrappad_get_params(OSSL_PARAM * arg0);

c_fn static int aes_256_wrappad_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65538, (2), 256, 64, 4 * 8);
}

c_proto static void * aes_256wrappad_newctx(void * arg0);

c_fn static void * aes_256wrappad_newctx(void * provctx) {
  return aes_wrap_newctx(provctx, 256, 64, 4 * 8, 65538, (2));
}

c_global const OSSL_DISPATCH ossl_aes256wrappad_functions[14] = {
  { 1, (void (*)(void))aes_256wrappad_newctx }, { 2, (void (*)(void))aes_wrap_einit }, { 3, (void (*)(void))aes_wrap_dinit }, { 4, (void (*)(void))aes_wrap_cipher }, { 5, (void (*)(void))aes_wrap_final }, { 7, (void (*)(void))aes_wrap_freectx }, { 8, (void (*)(void))aes_wrap_dupctx }, { 9, (void (*)(void))aes_256_wrappad_get_params },
  { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 11, (void (*)(void))aes_wrap_set_ctx_params }, { 14, (void (*)(void))aes_wrap_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int aes_192_wrappad_get_params(OSSL_PARAM * arg0);

c_fn static int aes_192_wrappad_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65538, (2), 192, 64, 4 * 8);
}

c_proto static void * aes_192wrappad_newctx(void * arg0);

c_fn static void * aes_192wrappad_newctx(void * provctx) {
  return aes_wrap_newctx(provctx, 192, 64, 4 * 8, 65538, (2));
}

c_global const OSSL_DISPATCH ossl_aes192wrappad_functions[14] = {
  { 1, (void (*)(void))aes_192wrappad_newctx }, { 2, (void (*)(void))aes_wrap_einit }, { 3, (void (*)(void))aes_wrap_dinit }, { 4, (void (*)(void))aes_wrap_cipher }, { 5, (void (*)(void))aes_wrap_final }, { 7, (void (*)(void))aes_wrap_freectx }, { 8, (void (*)(void))aes_wrap_dupctx }, { 9, (void (*)(void))aes_192_wrappad_get_params },
  { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 11, (void (*)(void))aes_wrap_set_ctx_params }, { 14, (void (*)(void))aes_wrap_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int aes_128_wrappad_get_params(OSSL_PARAM * arg0);

c_fn static int aes_128_wrappad_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65538, (2), 128, 64, 4 * 8);
}

c_proto static void * aes_128wrappad_newctx(void * arg0);

c_fn static void * aes_128wrappad_newctx(void * provctx) {
  return aes_wrap_newctx(provctx, 128, 64, 4 * 8, 65538, (2));
}

c_global const OSSL_DISPATCH ossl_aes128wrappad_functions[14] = {
  { 1, (void (*)(void))aes_128wrappad_newctx }, { 2, (void (*)(void))aes_wrap_einit }, { 3, (void (*)(void))aes_wrap_dinit }, { 4, (void (*)(void))aes_wrap_cipher }, { 5, (void (*)(void))aes_wrap_final }, { 7, (void (*)(void))aes_wrap_freectx }, { 8, (void (*)(void))aes_wrap_dupctx }, { 9, (void (*)(void))aes_128_wrappad_get_params },
  { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 11, (void (*)(void))aes_wrap_set_ctx_params }, { 14, (void (*)(void))aes_wrap_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int aes_256_wrapinv_get_params(OSSL_PARAM * arg0);

c_fn static int aes_256_wrapinv_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65538, ((2) | 512), 256, 64, 8 * 8);
}

c_proto static void * aes_256wrapinv_newctx(void * arg0);

c_fn static void * aes_256wrapinv_newctx(void * provctx) {
  return aes_wrap_newctx(provctx, 256, 64, 8 * 8, 65538, ((2) | 512));
}

c_global const OSSL_DISPATCH ossl_aes256wrapinv_functions[14] = {
  { 1, (void (*)(void))aes_256wrapinv_newctx }, { 2, (void (*)(void))aes_wrap_einit }, { 3, (void (*)(void))aes_wrap_dinit }, { 4, (void (*)(void))aes_wrap_cipher }, { 5, (void (*)(void))aes_wrap_final }, { 7, (void (*)(void))aes_wrap_freectx }, { 8, (void (*)(void))aes_wrap_dupctx }, { 9, (void (*)(void))aes_256_wrapinv_get_params },
  { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 11, (void (*)(void))aes_wrap_set_ctx_params }, { 14, (void (*)(void))aes_wrap_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int aes_192_wrapinv_get_params(OSSL_PARAM * arg0);

c_fn static int aes_192_wrapinv_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65538, ((2) | 512), 192, 64, 8 * 8);
}

c_proto static void * aes_192wrapinv_newctx(void * arg0);

c_fn static void * aes_192wrapinv_newctx(void * provctx) {
  return aes_wrap_newctx(provctx, 192, 64, 8 * 8, 65538, ((2) | 512));
}

c_global const OSSL_DISPATCH ossl_aes192wrapinv_functions[14] = {
  { 1, (void (*)(void))aes_192wrapinv_newctx }, { 2, (void (*)(void))aes_wrap_einit }, { 3, (void (*)(void))aes_wrap_dinit }, { 4, (void (*)(void))aes_wrap_cipher }, { 5, (void (*)(void))aes_wrap_final }, { 7, (void (*)(void))aes_wrap_freectx }, { 8, (void (*)(void))aes_wrap_dupctx }, { 9, (void (*)(void))aes_192_wrapinv_get_params },
  { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 11, (void (*)(void))aes_wrap_set_ctx_params }, { 14, (void (*)(void))aes_wrap_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int aes_128_wrapinv_get_params(OSSL_PARAM * arg0);

c_fn static int aes_128_wrapinv_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65538, ((2) | 512), 128, 64, 8 * 8);
}

c_proto static void * aes_128wrapinv_newctx(void * arg0);

c_fn static void * aes_128wrapinv_newctx(void * provctx) {
  return aes_wrap_newctx(provctx, 128, 64, 8 * 8, 65538, ((2) | 512));
}

c_global const OSSL_DISPATCH ossl_aes128wrapinv_functions[14] = {
  { 1, (void (*)(void))aes_128wrapinv_newctx }, { 2, (void (*)(void))aes_wrap_einit }, { 3, (void (*)(void))aes_wrap_dinit }, { 4, (void (*)(void))aes_wrap_cipher }, { 5, (void (*)(void))aes_wrap_final }, { 7, (void (*)(void))aes_wrap_freectx }, { 8, (void (*)(void))aes_wrap_dupctx }, { 9, (void (*)(void))aes_128_wrapinv_get_params },
  { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 11, (void (*)(void))aes_wrap_set_ctx_params }, { 14, (void (*)(void))aes_wrap_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int aes_256_wrappadinv_get_params(OSSL_PARAM * arg0);

c_fn static int aes_256_wrappadinv_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65538, ((2) | 512), 256, 64, 4 * 8);
}

c_proto static void * aes_256wrappadinv_newctx(void * arg0);

c_fn static void * aes_256wrappadinv_newctx(void * provctx) {
  return aes_wrap_newctx(provctx, 256, 64, 4 * 8, 65538, ((2) | 512));
}

c_global const OSSL_DISPATCH ossl_aes256wrappadinv_functions[14] = {
  { 1, (void (*)(void))aes_256wrappadinv_newctx }, { 2, (void (*)(void))aes_wrap_einit }, { 3, (void (*)(void))aes_wrap_dinit }, { 4, (void (*)(void))aes_wrap_cipher }, { 5, (void (*)(void))aes_wrap_final }, { 7, (void (*)(void))aes_wrap_freectx }, { 8, (void (*)(void))aes_wrap_dupctx }, { 9, (void (*)(void))aes_256_wrappadinv_get_params },
  { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 11, (void (*)(void))aes_wrap_set_ctx_params }, { 14, (void (*)(void))aes_wrap_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int aes_192_wrappadinv_get_params(OSSL_PARAM * arg0);

c_fn static int aes_192_wrappadinv_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65538, ((2) | 512), 192, 64, 4 * 8);
}

c_proto static void * aes_192wrappadinv_newctx(void * arg0);

c_fn static void * aes_192wrappadinv_newctx(void * provctx) {
  return aes_wrap_newctx(provctx, 192, 64, 4 * 8, 65538, ((2) | 512));
}

c_global const OSSL_DISPATCH ossl_aes192wrappadinv_functions[14] = {
  { 1, (void (*)(void))aes_192wrappadinv_newctx }, { 2, (void (*)(void))aes_wrap_einit }, { 3, (void (*)(void))aes_wrap_dinit }, { 4, (void (*)(void))aes_wrap_cipher }, { 5, (void (*)(void))aes_wrap_final }, { 7, (void (*)(void))aes_wrap_freectx }, { 8, (void (*)(void))aes_wrap_dupctx }, { 9, (void (*)(void))aes_192_wrappadinv_get_params },
  { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 11, (void (*)(void))aes_wrap_set_ctx_params }, { 14, (void (*)(void))aes_wrap_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int aes_128_wrappadinv_get_params(OSSL_PARAM * arg0);

c_fn static int aes_128_wrappadinv_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65538, ((2) | 512), 128, 64, 4 * 8);
}

c_proto static void * aes_128wrappadinv_newctx(void * arg0);

c_fn static void * aes_128wrappadinv_newctx(void * provctx) {
  return aes_wrap_newctx(provctx, 128, 64, 4 * 8, 65538, ((2) | 512));
}

c_global const OSSL_DISPATCH ossl_aes128wrappadinv_functions[14] = {
  { 1, (void (*)(void))aes_128wrappadinv_newctx }, { 2, (void (*)(void))aes_wrap_einit }, { 3, (void (*)(void))aes_wrap_dinit }, { 4, (void (*)(void))aes_wrap_cipher }, { 5, (void (*)(void))aes_wrap_final }, { 7, (void (*)(void))aes_wrap_freectx }, { 8, (void (*)(void))aes_wrap_dupctx }, { 9, (void (*)(void))aes_128_wrappadinv_get_params },
  { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 11, (void (*)(void))aes_wrap_set_ctx_params }, { 14, (void (*)(void))aes_wrap_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAesWrp
