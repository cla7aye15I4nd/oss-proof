import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAesGcmSiv

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aes_gcm_siv.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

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

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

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

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_proto int ossl_prov_is_running(void);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_global extern const char *const OSSL_CIPHER_PARAM_aead_ivlen;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tag;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_taglen;

c_global extern const char *const OSSL_CIPHER_PARAM_keylen;

c_global extern const char *const OSSL_CIPHER_PARAM_speed;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  uint64_t hi;
  uint64_t lo;
} u128;

c_proto const OSSL_PARAM * ossl_cipher_generic_gettable_params(void * arg0);

c_proto int ossl_cipher_generic_get_params(OSSL_PARAM * params, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits);

c_struct prov_cipher_hw_aes_gcm_siv_st {
  int (*initkey)(void *);
  int (*cipher)(void *, unsigned char *, const unsigned char *, size_t);
  int (*dup_ctx)(void *, void *);
  void (*clean_ctx)(void *);
};

c_typedef struct prov_cipher_hw_aes_gcm_siv_st PROV_CIPHER_HW_AES_GCM_SIV;

c_struct prov_aes_gcm_siv_ctx_st {
  EVP_CIPHER_CTX * ecb_ctx;
  const PROV_CIPHER_HW_AES_GCM_SIV * hw;
  uint8_t * aad;
  OSSL_LIB_CTX * libctx;
  OSSL_PROVIDER * provctx;
  size_t aad_len;
  size_t key_len;
  uint8_t key_gen_key[32];
  uint8_t msg_enc_key[32];
  uint8_t msg_auth_key[16];
  uint8_t tag[16];
  uint8_t user_tag[16];
  uint8_t nonce[12];
  u128 Htable[16];
  unsigned int enc : 1;
  unsigned int have_user_tag : 1;
  unsigned int generated_tag : 1;
  unsigned int used_enc : 1;
  unsigned int used_dec : 1;
  unsigned int speed : 1;
};

c_typedef struct prov_aes_gcm_siv_ctx_st PROV_AES_GCM_SIV_CTX;

c_proto const PROV_CIPHER_HW_AES_GCM_SIV * ossl_prov_cipher_hw_aes_gcm_siv(size_t keybits);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ossl_aes_gcm_siv_get_ctx_params_list[4] = { { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("taglen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("tag")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ossl_aes_gcm_siv_get_ctx_params_st {
  OSSL_PARAM * keylen;
  OSSL_PARAM * tag;
  OSSL_PARAM * taglen;
};

c_pp "__attribute__((unused))"
c_fn static int ossl_aes_gcm_siv_get_ctx_params_decoder(const OSSL_PARAM * p, struct ossl_aes_gcm_siv_get_ctx_params_st * r) {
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
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_gcm_siv.inc", 69, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_gcm_siv.inc", 93, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->taglen = (OSSL_PARAM *)p;
              }
            break;
            case '\x00':
              ossl_cipher_param_aead_tag:
              if (__builtin_expect(!!(r->tag != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_gcm_siv.inc", 104, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
c_global static const OSSL_PARAM aes_gcm_siv_set_ctx_params_list[5] = { { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("speed")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("tag")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct aes_gcm_siv_set_ctx_params_st {
  OSSL_PARAM * ivlen;
  OSSL_PARAM * keylen;
  OSSL_PARAM * speed;
  OSSL_PARAM * tag;
};

c_pp "__attribute__((unused))"
c_fn static int aes_gcm_siv_set_ctx_params_decoder(const OSSL_PARAM * p, struct aes_gcm_siv_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_aead_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_aead_tag ? 2581 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : s == OSSL_CIPHER_PARAM_speed ? 3941 : -1) {
        default:
          break;
        case 3935:
          goto ossl_cipher_param_aead_ivlen;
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
      case 'i':
        if (__builtin_expect(!!(strcmp("vlen", s + 1) == 0), 1)) {
          ossl_cipher_param_aead_ivlen:
          if (__builtin_expect(!!(r->ivlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_gcm_siv.inc", 173, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ivlen = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_gcm_siv.inc", 185, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->keylen = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("peed", s + 1) == 0), 1)) {
          ossl_cipher_param_speed:
          if (__builtin_expect(!!(r->speed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_gcm_siv.inc", 197, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->speed = (OSSL_PARAM *)p;
        }
      break;
      case 't':
        if (__builtin_expect(!!(strcmp("ag", s + 1) == 0), 1)) {
          ossl_cipher_param_aead_tag:
          if (__builtin_expect(!!(r->tag != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_gcm_siv.inc", 209, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->tag = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static int ossl_aes_gcm_siv_set_ctx_params(void * vctx, const OSSL_PARAM * params);

c_fn static void * ossl_aes_gcm_siv_newctx(void * provctx, size_t keybits) {
  PROV_AES_GCM_SIV_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aes_gcm_siv.c", 35);
  if (ctx != ((void *)0)) {
    ctx->key_len = keybits / 8;
    ctx->hw = ossl_prov_cipher_hw_aes_gcm_siv(keybits);
    ctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
    ctx->provctx = provctx;
  }
  return ctx;
}

c_fn static void ossl_aes_gcm_siv_freectx(void * vctx) {
  PROV_AES_GCM_SIV_CTX * ctx = (PROV_AES_GCM_SIV_CTX *)vctx;
  if (ctx == ((void *)0))
    return;
  CRYPTO_clear_free(ctx->aad, ctx->aad_len, "providers/implementations/ciphers/cipher_aes_gcm_siv.c", 52);
  ctx->hw->clean_ctx(ctx);
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/ciphers/cipher_aes_gcm_siv.c", 54);
}

c_fn static void * ossl_aes_gcm_siv_dupctx(void * vctx) {
  PROV_AES_GCM_SIV_CTX * in = (PROV_AES_GCM_SIV_CTX *)vctx;
  PROV_AES_GCM_SIV_CTX * ret;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if (in->hw == ((void *)0))
    return ((void *)0);
  ret = CRYPTO_memdup((in), (sizeof((*in))), "providers/implementations/ciphers/cipher_aes_gcm_siv.c", 68);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->aad = ((void *)0);
  ret->ecb_ctx = ((void *)0);
  if (in->aad != ((void *)0)) {
    if ((ret->aad = CRYPTO_memdup((in->aad), (((ret->aad_len) + 15) & ~15), "providers/implementations/ciphers/cipher_aes_gcm_siv.c", 76)) == ((void *)0))
      goto err;
  }
  if (!in->hw->dup_ctx(ret, in))
    goto err;
  return ret;
  err:
  if (ret != ((void *)0)) {
    CRYPTO_clear_free(ret->aad, ret->aad_len, "providers/implementations/ciphers/cipher_aes_gcm_siv.c", 86);
    CRYPTO_free(ret, "providers/implementations/ciphers/cipher_aes_gcm_siv.c", 87);
  }
  return ((void *)0);
}

c_fn static int ossl_aes_gcm_siv_init(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params, int enc) {
  PROV_AES_GCM_SIV_CTX * ctx = (PROV_AES_GCM_SIV_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  ctx->enc = enc;
  if (key != ((void *)0) || iv != ((void *)0) || ctx->used_enc || ctx->used_dec) {
    CRYPTO_clear_free(ctx->aad, ctx->aad_len, "providers/implementations/ciphers/cipher_aes_gcm_siv.c", 108);
    ctx->aad = ((void *)0);
    ctx->aad_len = 0;
  }
  if (key != ((void *)0)) {
    if (keylen != ctx->key_len) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv.c", 115, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
    memcpy(ctx->key_gen_key, key, ctx->key_len);
  }
  if (iv != ((void *)0)) {
    if (ivlen != (sizeof((ctx->nonce)))) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv.c", 122, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
    memcpy(ctx->nonce, iv, (sizeof((ctx->nonce))));
  }
  if ((key != ((void *)0) || ctx->ecb_ctx != ((void *)0)) && ctx->hw->initkey(ctx) == 0)
    return 0;
  return ossl_aes_gcm_siv_set_ctx_params(ctx, params);
}

c_fn static int ossl_aes_gcm_siv_einit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return ossl_aes_gcm_siv_init(vctx, key, keylen, iv, ivlen, params, 1);
}

c_fn static int ossl_aes_gcm_siv_dinit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return ossl_aes_gcm_siv_init(vctx, key, keylen, iv, ivlen, params, 0);
}

c_fn static int ossl_aes_gcm_siv_cipher(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_AES_GCM_SIV_CTX * ctx = (PROV_AES_GCM_SIV_CTX *)vctx;
  int error = 0;
  if (!ossl_prov_is_running())
    return 0;
  if (in == ((void *)0) && inl != 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv.c", 160, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (outsize < inl) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv.c", 165, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  error |= !ctx->hw->cipher(ctx, out, in, inl);
  if (outl != ((void *)0) && !error)
    *outl = inl;
  return !error;
}

c_fn static int ossl_aes_gcm_siv_stream_final(void * vctx, unsigned char * out, size_t * outl, size_t outsize) {
  PROV_AES_GCM_SIV_CTX * ctx = (PROV_AES_GCM_SIV_CTX *)vctx;
  int error = 0;
  if (!ossl_prov_is_running())
    return 0;
  error |= !ctx->hw->cipher(vctx, out, ((void *)0), 0);
  if (outl != ((void *)0) && !error)
    *outl = 0;
  return !error;
}

c_fn static int ossl_aes_gcm_siv_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  PROV_AES_GCM_SIV_CTX * ctx = (PROV_AES_GCM_SIV_CTX *)vctx;
  struct ossl_aes_gcm_siv_get_ctx_params_st p;
  if (ctx == ((void *)0) || !ossl_aes_gcm_siv_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.tag != ((void *)0) && p.tag->data_type == 5) {
    if (!ctx->enc || !ctx->generated_tag) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv.c", 202, __func__), ERR_set_error)((57), (119), ((void *)0));
      return 0;
    }
    if (p.tag->data_size != (sizeof((ctx->tag))) || !OSSL_PARAM_set_octet_string(p.tag, ctx->tag, (sizeof((ctx->tag))))) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv.c", 208, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
  }
  if (p.taglen != ((void *)0) && !OSSL_PARAM_set_size_t(p.taglen, (sizeof((ctx->tag))))) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv.c", 214, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.keylen != ((void *)0) && !OSSL_PARAM_set_size_t(p.keylen, ctx->key_len)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv.c", 219, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * ossl_aes_gcm_siv_gettable_ctx_params(void * cctx, void * provctx) {
  return ossl_aes_gcm_siv_get_ctx_params_list;
}

c_fn static int ossl_aes_gcm_siv_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_AES_GCM_SIV_CTX * ctx = (PROV_AES_GCM_SIV_CTX *)vctx;
  struct aes_gcm_siv_set_ctx_params_st p;
  unsigned int speed = 0;
  if (ctx == ((void *)0) || !aes_gcm_siv_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.tag != ((void *)0)) {
    if (p.tag->data_type != 5 || p.tag->data_size != (sizeof((ctx->user_tag)))) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv.c", 243, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (!ctx->enc) {
      memcpy(ctx->user_tag, p.tag->data, (sizeof((ctx->tag))));
      ctx->have_user_tag = 1;
    } else
      if (p.tag->data != ((void *)0)) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv.c", 250, __func__), ERR_set_error)((57), (120), ((void *)0));
        return 0;
      }
  }
  if (p.speed != ((void *)0)) {
    if (!OSSL_PARAM_get_uint(p.speed, &speed)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv.c", 257, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    ctx->speed = !!speed;
  }
  if (p.keylen != ((void *)0)) {
    size_t key_len;
    if (!OSSL_PARAM_get_size_t(p.keylen, &key_len)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv.c", 267, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (key_len != ctx->key_len) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv.c", 272, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
  }
  if (p.ivlen != ((void *)0)) {
    size_t iv_len;
    if (!OSSL_PARAM_get_size_t(p.ivlen, &iv_len)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv.c", 281, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (iv_len != (sizeof((ctx->nonce)))) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv.c", 286, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn static const OSSL_PARAM * ossl_aes_gcm_siv_settable_ctx_params(void * cctx, void * provctx) {
  return aes_gcm_siv_set_ctx_params_list;
}

c_proto static void * ossl_aes128_gcm_siv_newctx(void * arg0);

c_proto static int ossl_aes_128_gcm_siv_get_params(OSSL_PARAM * arg0);

c_fn static int ossl_aes_128_gcm_siv_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65541, (1 | 2), 128, 8, 96);
}

c_fn static void * ossl_aes128_gcm_siv_newctx(void * provctx) {
  return ossl_aes_gcm_siv_newctx(provctx, 128);
}

c_global const OSSL_DISPATCH ossl_aes128gcm_siv_functions[15] = {
  { 1, (void (*)(void))ossl_aes128_gcm_siv_newctx }, { 7, (void (*)(void))ossl_aes_gcm_siv_freectx }, { 8, (void (*)(void))ossl_aes_gcm_siv_dupctx }, { 2, (void (*)(void))ossl_aes_gcm_siv_einit }, { 3, (void (*)(void))ossl_aes_gcm_siv_dinit }, { 4, (void (*)(void))ossl_aes_gcm_siv_cipher }, { 5, (void (*)(void))ossl_aes_gcm_siv_stream_final }, { 6, (void (*)(void))ossl_aes_gcm_siv_cipher },
  { 9, (void (*)(void))ossl_aes_128_gcm_siv_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_aes_gcm_siv_get_ctx_params }, { 13, (void (*)(void))ossl_aes_gcm_siv_gettable_ctx_params }, { 11, (void (*)(void))ossl_aes_gcm_siv_set_ctx_params }, { 14, (void (*)(void))ossl_aes_gcm_siv_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static void * ossl_aes192_gcm_siv_newctx(void * arg0);

c_proto static int ossl_aes_192_gcm_siv_get_params(OSSL_PARAM * arg0);

c_fn static int ossl_aes_192_gcm_siv_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65541, (1 | 2), 192, 8, 96);
}

c_fn static void * ossl_aes192_gcm_siv_newctx(void * provctx) {
  return ossl_aes_gcm_siv_newctx(provctx, 192);
}

c_global const OSSL_DISPATCH ossl_aes192gcm_siv_functions[15] = {
  { 1, (void (*)(void))ossl_aes192_gcm_siv_newctx }, { 7, (void (*)(void))ossl_aes_gcm_siv_freectx }, { 8, (void (*)(void))ossl_aes_gcm_siv_dupctx }, { 2, (void (*)(void))ossl_aes_gcm_siv_einit }, { 3, (void (*)(void))ossl_aes_gcm_siv_dinit }, { 4, (void (*)(void))ossl_aes_gcm_siv_cipher }, { 5, (void (*)(void))ossl_aes_gcm_siv_stream_final }, { 6, (void (*)(void))ossl_aes_gcm_siv_cipher },
  { 9, (void (*)(void))ossl_aes_192_gcm_siv_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_aes_gcm_siv_get_ctx_params }, { 13, (void (*)(void))ossl_aes_gcm_siv_gettable_ctx_params }, { 11, (void (*)(void))ossl_aes_gcm_siv_set_ctx_params }, { 14, (void (*)(void))ossl_aes_gcm_siv_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static void * ossl_aes256_gcm_siv_newctx(void * arg0);

c_proto static int ossl_aes_256_gcm_siv_get_params(OSSL_PARAM * arg0);

c_fn static int ossl_aes_256_gcm_siv_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65541, (1 | 2), 256, 8, 96);
}

c_fn static void * ossl_aes256_gcm_siv_newctx(void * provctx) {
  return ossl_aes_gcm_siv_newctx(provctx, 256);
}

c_global const OSSL_DISPATCH ossl_aes256gcm_siv_functions[15] = {
  { 1, (void (*)(void))ossl_aes256_gcm_siv_newctx }, { 7, (void (*)(void))ossl_aes_gcm_siv_freectx }, { 8, (void (*)(void))ossl_aes_gcm_siv_dupctx }, { 2, (void (*)(void))ossl_aes_gcm_siv_einit }, { 3, (void (*)(void))ossl_aes_gcm_siv_dinit }, { 4, (void (*)(void))ossl_aes_gcm_siv_cipher }, { 5, (void (*)(void))ossl_aes_gcm_siv_stream_final }, { 6, (void (*)(void))ossl_aes_gcm_siv_cipher },
  { 9, (void (*)(void))ossl_aes_256_gcm_siv_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_aes_gcm_siv_get_ctx_params }, { 13, (void (*)(void))ossl_aes_gcm_siv_gettable_ctx_params }, { 11, (void (*)(void))ossl_aes_gcm_siv_set_ctx_params }, { 14, (void (*)(void))ossl_aes_gcm_siv_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAesGcmSiv
