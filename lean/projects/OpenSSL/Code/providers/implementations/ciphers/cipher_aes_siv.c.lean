import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAesSiv

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aes_siv.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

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

c_proto int OSSL_PARAM_get_uint(const OSSL_PARAM * p, unsigned int * val);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_set_octet_string(OSSL_PARAM * p, const void * val, size_t len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tag;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_taglen;

c_global extern const char *const OSSL_CIPHER_PARAM_keylen;

c_global extern const char *const OSSL_CIPHER_PARAM_speed;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_union siv_block_u {
  uint64_t word[2];
  unsigned char byte[16];
};

c_typedef union siv_block_u SIV_BLOCK;

c_struct siv128_context {
  SIV_BLOCK d;
  SIV_BLOCK tag;
  EVP_CIPHER_CTX * cipher_ctx;
  EVP_MAC * mac;
  EVP_MAC_CTX * mac_ctx_init;
  int final_ret;
  int crypto_ok;
};

c_proto const OSSL_PARAM * ossl_cipher_generic_gettable_params(void * arg0);

c_proto int ossl_cipher_generic_get_params(OSSL_PARAM * params, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits);

c_typedef struct siv128_context SIV128_CONTEXT;

c_struct prov_cipher_hw_aes_siv_st {
  int (*initkey)(void *, const uint8_t *, size_t);
  int (*cipher)(void *, unsigned char *, const unsigned char *, size_t);
  void (*setspeed)(void *, int);
  int (*settag)(void *, const unsigned char *, size_t);
  void (*cleanup)(void *);
  int (*dupctx)(void *, void *);
};

c_typedef struct prov_cipher_hw_aes_siv_st PROV_CIPHER_HW_AES_SIV;

c_struct prov_siv_ctx_st {
  unsigned int mode;
  unsigned int enc : 1;
  size_t keylen;
  size_t taglen;
  SIV128_CONTEXT siv;
  EVP_CIPHER * ctr;
  EVP_CIPHER * cbc;
  const PROV_CIPHER_HW_AES_SIV * hw;
  OSSL_LIB_CTX * libctx;
};

c_typedef struct prov_siv_ctx_st PROV_AES_SIV_CTX;

c_proto const PROV_CIPHER_HW_AES_SIV * ossl_prov_cipher_hw_aes_siv(size_t keybits);

c_proto int ossl_prov_is_running(void);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM aes_siv_get_ctx_params_list[4] = { { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("taglen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("tag")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct aes_siv_get_ctx_params_st {
  OSSL_PARAM * keylen;
  OSSL_PARAM * tag;
  OSSL_PARAM * taglen;
};

c_pp "__attribute__((unused))"
c_fn static int aes_siv_get_ctx_params_decoder(const OSSL_PARAM * p, struct aes_siv_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_aead_tag ? 2581 : s == OSSL_CIPHER_PARAM_aead_taglen ? 3816 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : -1) {
        default:
          break;
        case 2581:
          goto ossl_cipher_param_aead_tag;
        case 3816:
          goto ossl_cipher_param_aead_taglen;
        case 3830:
          goto ossl_cipher_param_keylen;
        }
      switch (s[0]) {
      default:
        break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_siv.inc", 69, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->keylen = (OSSL_PARAM *)p;
        }
      break;
      case 't':
        switch (s[1]) {
        default:
          break;
        case 'a':
          switch (s[2]) {
          default:
            break;
          case 'g':
            switch (s[3]) {
            default:
              break;
            case 'l':
              if (__builtin_expect(!!(strcmp("en", s + 4) == 0), 1)) {
                ossl_cipher_param_aead_taglen:
                if (__builtin_expect(!!(r->taglen != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_siv.inc", 93, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->taglen = (OSSL_PARAM *)p;
              }
            break;
            case '\x00':
              ossl_cipher_param_aead_tag:
              if (__builtin_expect(!!(r->tag != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_siv.inc", 104, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->tag = (OSSL_PARAM *)p;
            }
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM aes_siv_set_ctx_params_list[4] = { { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("speed")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("tag")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct aes_siv_set_ctx_params_st {
  OSSL_PARAM * keylen;
  OSSL_PARAM * speed;
  OSSL_PARAM * tag;
};

c_pp "__attribute__((unused))"
c_fn static int aes_siv_set_ctx_params_decoder(const OSSL_PARAM * p, struct aes_siv_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_aead_tag ? 2581 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : s == OSSL_CIPHER_PARAM_speed ? 3941 : -1) {
        default:
          break;
        case 2581:
          goto ossl_cipher_param_aead_tag;
        case 3830:
          goto ossl_cipher_param_keylen;
        case 3941:
          goto ossl_cipher_param_speed;
        }
      switch (s[0]) {
      default:
        break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_siv.inc", 168, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->keylen = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("peed", s + 1) == 0), 1)) {
          ossl_cipher_param_speed:
          if (__builtin_expect(!!(r->speed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_siv.inc", 180, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->speed = (OSSL_PARAM *)p;
        }
      break;
      case 't':
        if (__builtin_expect(!!(strcmp("ag", s + 1) == 0), 1)) {
          ossl_cipher_param_aead_tag:
          if (__builtin_expect(!!(r->tag != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_siv.inc", 192, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->tag = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static int aes_siv_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_fn static void * aes_siv_newctx(void * provctx, size_t keybits, unsigned int mode, uint64_t flags) {
  PROV_AES_SIV_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aes_siv.c", 39);
  if (ctx != ((void *)0)) {
    ctx->taglen = 16;
    ctx->mode = mode;
    ctx->keylen = keybits / 8;
    ctx->hw = ossl_prov_cipher_hw_aes_siv(keybits);
    ctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  }
  return ctx;
}

c_fn static void aes_siv_freectx(void * vctx) {
  PROV_AES_SIV_CTX * ctx = (PROV_AES_SIV_CTX *)vctx;
  if (ctx != ((void *)0)) {
    ctx->hw->cleanup(ctx);
    CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/ciphers/cipher_aes_siv.c", 56);
  }
}

c_fn static void * siv_dupctx(void * vctx) {
  PROV_AES_SIV_CTX * in = (PROV_AES_SIV_CTX *)vctx;
  PROV_AES_SIV_CTX * ret;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ret = CRYPTO_malloc((sizeof((*ret))), "providers/implementations/ciphers/cipher_aes_siv.c", 68);
  if (ret == ((void *)0))
    return ((void *)0);
  if (!in->hw->dupctx(in, ret)) {
    CRYPTO_free(ret, "providers/implementations/ciphers/cipher_aes_siv.c", 72);
    ret = ((void *)0);
  }
  return ret;
}

c_fn static int siv_init(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params, int enc) {
  PROV_AES_SIV_CTX * ctx = (PROV_AES_SIV_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  ctx->enc = enc;
  if (key != ((void *)0) && keylen != ctx->keylen) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_siv.c", 90, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  if ((key != ((void *)0) || ctx->siv.mac_ctx_init != ((void *)0)) && !ctx->hw->initkey(ctx, key, ctx->keylen))
    return 0;
  return aes_siv_set_ctx_params(ctx, params);
}

c_fn static int siv_einit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return siv_init(vctx, key, keylen, iv, ivlen, params, 1);
}

c_fn static int siv_dinit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return siv_init(vctx, key, keylen, iv, ivlen, params, 0);
}

c_fn static int siv_cipher(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_AES_SIV_CTX * ctx = (PROV_AES_SIV_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  if (ctx->siv.mac_ctx_init == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_siv.c", 124, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (in == ((void *)0) && inl != 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_siv.c", 129, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (out != ((void *)0) && outsize < inl) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_siv.c", 134, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (ctx->hw->cipher(ctx, out, in, inl) <= 0)
    return 0;
  if (outl != ((void *)0))
    *outl = inl;
  return 1;
}

c_fn static int siv_stream_final(void * vctx, unsigned char * out, size_t * outl, size_t outsize) {
  PROV_AES_SIV_CTX * ctx = (PROV_AES_SIV_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  if (ctx->siv.mac_ctx_init == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_siv.c", 156, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (!ctx->hw->cipher(vctx, out, ((void *)0), 0))
    return 0;
  if (outl != ((void *)0))
    *outl = 0;
  return 1;
}

c_fn static int aes_siv_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  PROV_AES_SIV_CTX * ctx = (PROV_AES_SIV_CTX *)vctx;
  SIV128_CONTEXT * sctx;
  struct aes_siv_get_ctx_params_st p;
  if (ctx == ((void *)0) || !aes_siv_get_ctx_params_decoder(params, &p))
    return 0;
  sctx = &ctx->siv;
  if (p.tag != ((void *)0)) {
    if (!ctx->enc || p.tag->data_type != 5 || p.tag->data_size != ctx->taglen || !OSSL_PARAM_set_octet_string(p.tag, &sctx->tag.byte, ctx->taglen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_siv.c", 185, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
  }
  if (p.taglen != ((void *)0) && !OSSL_PARAM_set_size_t(p.taglen, ctx->taglen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_siv.c", 191, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.keylen != ((void *)0) && !OSSL_PARAM_set_size_t(p.keylen, ctx->keylen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_siv.c", 196, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * aes_siv_gettable_ctx_params(void * cctx, void * provctx) {
  return aes_siv_get_ctx_params_list;
}

c_fn static int aes_siv_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_AES_SIV_CTX * ctx = (PROV_AES_SIV_CTX *)vctx;
  struct aes_siv_set_ctx_params_st p;
  unsigned int speed = 0;
  SIV128_CONTEXT * sctx = &ctx->siv;
  if (ctx == ((void *)0) || !aes_siv_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.tag != ((void *)0)) {
    if (ctx->enc)
      return 1;
    if (p.tag->data_type != 5 || !ctx->hw->settag(ctx, p.tag->data, p.tag->data_size)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_siv.c", 223, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
  }
  if (p.speed != ((void *)0)) {
    if (!OSSL_PARAM_get_uint(p.speed, &speed)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_siv.c", 230, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    ctx->hw->setspeed(ctx, (int)speed);
  }
  if (p.keylen != ((void *)0)) {
    size_t keylen;
    if (!OSSL_PARAM_get_size_t(p.keylen, &keylen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_siv.c", 240, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (keylen != ctx->keylen)
      return 0;
  }
  sctx->final_ret = -1;
  return 1;
}

c_fn static const OSSL_PARAM * aes_siv_settable_ctx_params(void * cctx, void * provctx) {
  return aes_siv_set_ctx_params_list;
}

c_proto static void * aes128siv_newctx(void * arg0);

c_proto static int aes_128_siv_get_params(OSSL_PARAM * arg0);

c_fn static int aes_128_siv_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65540, (1 | 2), 2 * 128, 8, 0);
}

c_fn static void * aes128siv_newctx(void * provctx) {
  return aes_siv_newctx(provctx, 2 * 128, 65540, (1 | 2));
}

c_global const OSSL_DISPATCH ossl_aes128siv_functions[15] = {
  { 1, (void (*)(void))aes128siv_newctx }, { 7, (void (*)(void))aes_siv_freectx }, { 8, (void (*)(void))siv_dupctx }, { 2, (void (*)(void))siv_einit }, { 3, (void (*)(void))siv_dinit }, { 4, (void (*)(void))siv_cipher }, { 5, (void (*)(void))siv_stream_final }, { 6, (void (*)(void))siv_cipher },
  { 9, (void (*)(void))aes_128_siv_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))aes_siv_get_ctx_params }, { 13, (void (*)(void))aes_siv_gettable_ctx_params }, { 11, (void (*)(void))aes_siv_set_ctx_params }, { 14, (void (*)(void))aes_siv_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static void * aes192siv_newctx(void * arg0);

c_proto static int aes_192_siv_get_params(OSSL_PARAM * arg0);

c_fn static int aes_192_siv_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65540, (1 | 2), 2 * 192, 8, 0);
}

c_fn static void * aes192siv_newctx(void * provctx) {
  return aes_siv_newctx(provctx, 2 * 192, 65540, (1 | 2));
}

c_global const OSSL_DISPATCH ossl_aes192siv_functions[15] = {
  { 1, (void (*)(void))aes192siv_newctx }, { 7, (void (*)(void))aes_siv_freectx }, { 8, (void (*)(void))siv_dupctx }, { 2, (void (*)(void))siv_einit }, { 3, (void (*)(void))siv_dinit }, { 4, (void (*)(void))siv_cipher }, { 5, (void (*)(void))siv_stream_final }, { 6, (void (*)(void))siv_cipher },
  { 9, (void (*)(void))aes_192_siv_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))aes_siv_get_ctx_params }, { 13, (void (*)(void))aes_siv_gettable_ctx_params }, { 11, (void (*)(void))aes_siv_set_ctx_params }, { 14, (void (*)(void))aes_siv_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static void * aes256siv_newctx(void * arg0);

c_proto static int aes_256_siv_get_params(OSSL_PARAM * arg0);

c_fn static int aes_256_siv_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65540, (1 | 2), 2 * 256, 8, 0);
}

c_fn static void * aes256siv_newctx(void * provctx) {
  return aes_siv_newctx(provctx, 2 * 256, 65540, (1 | 2));
}

c_global const OSSL_DISPATCH ossl_aes256siv_functions[15] = {
  { 1, (void (*)(void))aes256siv_newctx }, { 7, (void (*)(void))aes_siv_freectx }, { 8, (void (*)(void))siv_dupctx }, { 2, (void (*)(void))siv_einit }, { 3, (void (*)(void))siv_dinit }, { 4, (void (*)(void))siv_cipher }, { 5, (void (*)(void))siv_stream_final }, { 6, (void (*)(void))siv_cipher },
  { 9, (void (*)(void))aes_256_siv_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))aes_siv_get_ctx_params }, { 13, (void (*)(void))aes_siv_gettable_ctx_params }, { 11, (void (*)(void))aes_siv_set_ctx_params }, { 14, (void (*)(void))aes_siv_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAesSiv
