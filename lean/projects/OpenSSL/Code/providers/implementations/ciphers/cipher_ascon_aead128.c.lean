import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAsconAead128

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_ascon_aead128.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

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

c_typedef struct {
  uint64_t state[5];
  uint64_t key[2];
  size_t offset;
  uint64_t flags;
} ascon_aead128_ctx;

c_typedef ascon_aead128_ctx ASCON_AEAD_CTX;

c_proto void ossl_ascon_aead128_init(ASCON_AEAD_CTX * ctx, const unsigned char * k, const unsigned char * n);

c_proto void ossl_ascon_aead128_assoc_data_update(ASCON_AEAD_CTX * ctx, const unsigned char * in, size_t inl);

c_proto size_t ossl_ascon_aead128_encrypt_update(ASCON_AEAD_CTX * ctx, unsigned char * out, const unsigned char * in, size_t inl);

c_proto size_t ossl_ascon_aead128_decrypt_update(ASCON_AEAD_CTX * ctx, unsigned char * out, const unsigned char * in, size_t inl);

c_proto size_t ossl_ascon_aead128_encrypt_final(ASCON_AEAD_CTX * ctx, unsigned char * out, unsigned char * tag, size_t tag_len);

c_proto size_t ossl_ascon_aead128_decrypt_final(ASCON_AEAD_CTX * ctx, unsigned char * out, int * is_tag_valid, const unsigned char * tag, size_t tag_len);

c_proto void ossl_ascon_aead_cleanup(ASCON_AEAD_CTX * ctx);

c_enum direction_et { ENCRYPTION, DECRYPTION };

c_typedef enum direction_et direction_t;

c_struct ascon_aead128_ctx_st {
  void * provctx;
  ASCON_AEAD_CTX * internal_ctx;
  uint8_t tag[16];
  uint8_t iv[16];
  uint8_t key[16];
  direction_t direction;
  int is_tag_set;
  int is_ongoing;
  int assoc_data_not_allowed;
  int iv_set;
  int key_set;
};

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_global extern const char *const OSSL_CIPHER_PARAM_aead_ivlen;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tag;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_taglen;

c_global extern const char *const OSSL_CIPHER_PARAM_ivlen;

c_global extern const char *const OSSL_CIPHER_PARAM_keylen;

c_global extern const char *const OSSL_CIPHER_PARAM_updated_iv;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_set_octet_string(OSSL_PARAM * p, const void * val, size_t len);

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_proto int ossl_prov_is_running(void);

c_proto const OSSL_PARAM * ossl_cipher_generic_gettable_params(void * arg0);

c_proto int ossl_cipher_generic_get_params(OSSL_PARAM * params, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ascon_aead128_get_ctx_params_list[6] = { { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("taglen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("tag")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("updated-iv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ascon_aead128_get_ctx_params_st {
  OSSL_PARAM * ivlen;
  OSSL_PARAM * keylen;
  OSSL_PARAM * tag;
  OSSL_PARAM * taglen;
  OSSL_PARAM * upd_iv;
};

c_pp "__attribute__((unused))"
c_fn static int ascon_aead128_get_ctx_params_decoder(const OSSL_PARAM * p, struct ascon_aead128_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_aead_tag ? 2581 : s == OSSL_CIPHER_PARAM_aead_taglen ? 3816 : s == OSSL_CIPHER_PARAM_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : s == OSSL_CIPHER_PARAM_updated_iv ? 3138 : -1) {
        default:
          break;
        case 2581:
          goto ossl_cipher_param_aead_tag;
        case 3816:
          goto ossl_cipher_param_aead_taglen;
        case 3935:
          goto ossl_cipher_param_ivlen;
        case 3830:
          goto ossl_cipher_param_keylen;
        case 3138:
          goto ossl_cipher_param_updated_iv;
        }
      switch (s[0]) {
      default:
        break;
      case 'i':
        if (__builtin_expect(!!(strcmp("vlen", s + 1) == 0), 1)) {
          ossl_cipher_param_ivlen:
          if (__builtin_expect(!!(r->ivlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_ascon_aead128.inc", 79, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ivlen = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_ascon_aead128.inc", 91, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_ascon_aead128.inc", 115, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->taglen = (OSSL_PARAM *)p;
              }
            break;
            case '\x00':
              ossl_cipher_param_aead_tag:
              if (__builtin_expect(!!(r->tag != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_ascon_aead128.inc", 126, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->tag = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("pdated-iv", s + 1) == 0), 1)) {
          ossl_cipher_param_updated_iv:
          if (__builtin_expect(!!(r->upd_iv != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_ascon_aead128.inc", 140, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->upd_iv = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ascon_aead128_set_ctx_params_list[4] = { { (("tag")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("taglen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ascon_aead128_set_ctx_params_st {
  OSSL_PARAM * ivlen;
  OSSL_PARAM * tag;
  OSSL_PARAM * taglen;
};

c_pp "__attribute__((unused))"
c_fn static int ascon_aead128_set_ctx_params_decoder(const OSSL_PARAM * p, struct ascon_aead128_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_aead_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_aead_tag ? 2581 : s == OSSL_CIPHER_PARAM_aead_taglen ? 3816 : -1) {
        default:
          break;
        case 3935:
          goto ossl_cipher_param_aead_ivlen;
        case 2581:
          goto ossl_cipher_param_aead_tag;
        case 3816:
          goto ossl_cipher_param_aead_taglen;
        }
      switch (s[0]) {
      default:
        break;
      case 'i':
        if (__builtin_expect(!!(strcmp("vlen", s + 1) == 0), 1)) {
          ossl_cipher_param_aead_ivlen:
          if (__builtin_expect(!!(r->ivlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_ascon_aead128.inc", 202, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ivlen = (OSSL_PARAM *)p;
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
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_ascon_aead128.inc", 226, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->taglen = (OSSL_PARAM *)p;
              }
            break;
            case '\x00':
              ossl_cipher_param_aead_tag:
              if (__builtin_expect(!!(r->tag != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_ascon_aead128.inc", 237, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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

c_proto static void * ascon_aead128_newctx(void * arg0);

c_proto static void ascon_aead128_freectx(void * arg0);

c_proto static void * ascon_aead128_dupctx(void * arg0);

c_proto static int ascon_aead128_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static int ascon_aead128_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static int ascon_aead128_update(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int ascon_aead128_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static int ascon_aead128_cipher(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int ascon_aead128_get_params(OSSL_PARAM * arg0);

c_proto static int ascon_aead128_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int ascon_aead128_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ascon_aead128_gettable_ctx_params(void * arg0, void * arg1);

c_proto static const OSSL_PARAM * ascon_aead128_settable_ctx_params(void * arg0, void * arg1);

c_fn static void ascon_aead128_cleanctx(void * vctx) {
  struct ascon_aead128_ctx_st * ctx = vctx;
  ctx->is_tag_set = 0;
  ctx->is_ongoing = 0;
  ctx->assoc_data_not_allowed = 0;
  ctx->iv_set = 0;
  if (ctx->internal_ctx != ((void *)0))
    ossl_ascon_aead_cleanup(ctx->internal_ctx);
  OPENSSL_cleanse(ctx->tag, (sizeof((ctx->tag))));
  OPENSSL_cleanse(ctx->iv, (sizeof((ctx->iv))));
}

c_fn static void * ascon_aead128_newctx(void * provctx) {
  struct ascon_aead128_ctx_st * ctx;
  ASCON_AEAD_CTX * intctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_ascon_aead128.c", 62);
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->provctx = provctx;
  ctx->is_tag_set = 0;
  ctx->is_ongoing = 0;
  ctx->assoc_data_not_allowed = 0;
  ctx->iv_set = 0;
  ctx->key_set = 0;
  intctx = CRYPTO_zalloc((sizeof((*intctx))), "providers/implementations/ciphers/cipher_ascon_aead128.c", 73);
  if (intctx == ((void *)0)) {
    CRYPTO_free(ctx, "providers/implementations/ciphers/cipher_ascon_aead128.c", 75);
    return ((void *)0);
  }
  ctx->internal_ctx = intctx;
  return ctx;
}

c_fn static void * ascon_aead128_dupctx(void * vctx) {
  struct ascon_aead128_ctx_st * src = vctx;
  struct ascon_aead128_ctx_st * dst = ((void *)0);
  ASCON_AEAD_CTX * saved_internal_ctx;
  if (src == ((void *)0) || !ossl_prov_is_running())
    return ((void *)0);
  if ((dst = ascon_aead128_newctx(src->provctx)) == ((void *)0))
    return ((void *)0);
  saved_internal_ctx = dst->internal_ctx;
  *dst = *src;
  dst->internal_ctx = saved_internal_ctx;
  if (src->internal_ctx != ((void *)0) && dst->internal_ctx != ((void *)0))
    memcpy(dst->internal_ctx, src->internal_ctx, (sizeof((*dst->internal_ctx))));
  return dst;
}

c_fn static void ascon_aead128_freectx(void * vctx) {
  struct ascon_aead128_ctx_st * ctx = vctx;
  if (ctx == ((void *)0))
    return;
  ctx->provctx = ((void *)0);
  ascon_aead128_cleanctx(ctx);
  OPENSSL_cleanse(ctx->key, (sizeof((ctx->key))));
  CRYPTO_free(ctx->internal_ctx, "providers/implementations/ciphers/cipher_ascon_aead128.c", 122);
  CRYPTO_free(ctx, "providers/implementations/ciphers/cipher_ascon_aead128.c", 123);
}

c_fn static int ascon_aead128_internal_init(void * vctx, direction_t direction, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  struct ascon_aead128_ctx_st * ctx = vctx;
  uint8_t saved_tag[16];
  int tag_was_set;
  unsigned char ivcopy[16];
  if (ctx == ((void *)0))
    return 0;
  if (key == ((void *)0) && iv == ((void *)0)) {
    ctx->direction = direction;
    if (params != ((void *)0) && !ascon_aead128_set_ctx_params(ctx, params))
      return 0;
    return 1;
  }
  if (key != ((void *)0)) {
    if (keylen != 16) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 150, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
    memcpy(ctx->key, key, 16);
    ctx->key_set = 1;
  }
  if (iv != ((void *)0)) {
    if (ivlen != 16) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 159, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
    memcpy(ctx->iv, iv, 16);
    ctx->iv_set = 1;
  }
  ctx->direction = direction;
  tag_was_set = ctx->is_tag_set;
  if (tag_was_set && direction == DECRYPTION)
    memcpy(saved_tag, ctx->tag, 16);
  if (ctx->key_set && ctx->iv_set) {
    memcpy(ivcopy, ctx->iv, (sizeof((ivcopy))));
    ascon_aead128_cleanctx(ctx);
    ctx->key_set = 1;
    memcpy(ctx->iv, ivcopy, (sizeof((ivcopy))));
    ctx->iv_set = 1;
    if (tag_was_set && direction == DECRYPTION) {
      memcpy(ctx->tag, saved_tag, 16);
      ctx->is_tag_set = 1;
    }
    ossl_ascon_aead128_init(ctx->internal_ctx, ctx->key, ctx->iv);
    ctx->is_ongoing = 1;
  } else {
    ctx->is_ongoing = 0;
    ctx->assoc_data_not_allowed = 0;
    ctx->is_tag_set = 0;
    if (ctx->internal_ctx != ((void *)0))
      ossl_ascon_aead_cleanup(ctx->internal_ctx);
    OPENSSL_cleanse(ctx->tag, (sizeof((ctx->tag))));
    if (!ctx->key_set)
      OPENSSL_cleanse(ctx->key, (sizeof((ctx->key))));
    if (!ctx->iv_set)
      OPENSSL_cleanse(ctx->iv, (sizeof((ctx->iv))));
  }
  if (params != ((void *)0) && !ascon_aead128_set_ctx_params(ctx, params))
    return 0;
  return 1;
}

c_fn static int ascon_aead128_einit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return ascon_aead128_internal_init(vctx, ENCRYPTION, key, keylen, iv, ivlen, params);
}

c_fn static int ascon_aead128_dinit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return ascon_aead128_internal_init(vctx, DECRYPTION, key, keylen, iv, ivlen, params);
}

c_fn static int ascon_aead128_update(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  struct ascon_aead128_ctx_st * ctx = vctx;
  if (ctx == ((void *)0)) {
    return 0;
  }
  if (!ctx->is_ongoing) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 228, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (in == ((void *)0) && inl != 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 233, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (out == ((void *)0)) {
    if (ctx->assoc_data_not_allowed) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 242, __func__), ERR_set_error)((57), (240), ((void *)0));
      return 0;
    }
    if (inl > 0 && in != ((void *)0)) {
      if (ctx->internal_ctx == ((void *)0)) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 249, __func__), ERR_set_error)((57), (114), ((void *)0));
        return 0;
      }
      ossl_ascon_aead128_assoc_data_update(ctx->internal_ctx, in, inl);
    }
    if (outl != ((void *)0))
      *outl = 0;
    return 1;
  }
  if (outsize < inl) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 260, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (inl > 0 && in == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 264, __func__), ERR_set_error)((57), (230), ((void *)0));
    return 0;
  }
  if (ctx->direction == ENCRYPTION) {
    const uint8_t * plaintext = in;
    size_t plaintext_len = inl;
    uint8_t * ciphertext = out;
    size_t ciphertext_len;
    ctx->assoc_data_not_allowed = 1;
    if (ctx->internal_ctx == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 279, __func__), ERR_set_error)((57), (114), ((void *)0));
      return 0;
    }
    ciphertext_len = ossl_ascon_aead128_encrypt_update(ctx->internal_ctx, ciphertext, plaintext, plaintext_len);
    if (outl != ((void *)0))
      *outl = ciphertext_len;
    return 1;
  } else
    if (ctx->direction == DECRYPTION) {
      uint8_t * plaintext = out;
      size_t plaintext_len;
      const uint8_t * ciphertext = in;
      size_t ciphertext_len = inl;
      ctx->assoc_data_not_allowed = 1;
      if (ctx->internal_ctx == ((void *)0)) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 301, __func__), ERR_set_error)((57), (114), ((void *)0));
        return 0;
      }
      plaintext_len = ossl_ascon_aead128_decrypt_update(ctx->internal_ctx, plaintext, ciphertext, ciphertext_len);
      if (outl != ((void *)0))
        *outl = plaintext_len;
      return 1;
    }
  return 0;
}

c_fn static int ascon_aead128_final(void * vctx, unsigned char * out, size_t * outl, size_t outsize) {
  struct ascon_aead128_ctx_st * ctx = vctx;
  if (!ossl_prov_is_running())
    return 0;
  if (ctx == ((void *)0)) {
    return 0;
  }
  if (!ctx->is_ongoing) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 331, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (ctx->direction == ENCRYPTION) {
    uint8_t * ciphertext = out;
    uint8_t * tag = ctx->tag;
    size_t tag_len = 16;
    size_t ret;
    ret = ossl_ascon_aead128_encrypt_final((ASCON_AEAD_CTX *)ctx->internal_ctx, ciphertext, tag, tag_len);
    *outl = ret;
    ctx->is_tag_set = 1;
    ctx->is_ongoing = 0;
    return 1;
  } else
    if (ctx->direction == DECRYPTION) {
      uint8_t * plaintext = out;
      int is_tag_valid = 0;
      size_t ret;
      if (ctx->is_tag_set) {
        const uint8_t * expected_tag = ctx->tag;
        size_t expected_tag_len = 16;
        ret = ossl_ascon_aead128_decrypt_final((ASCON_AEAD_CTX *)ctx->internal_ctx, plaintext, &is_tag_valid, expected_tag, expected_tag_len);
        ctx->is_ongoing = 0;
        if (is_tag_valid) {
          *outl = ret;
          return 1;
        }
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 367, __func__), ERR_set_error)((57), (100), ((void *)0));
        return 0;
      } else {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 370, __func__), ERR_set_error)((57), (119), ((void *)0));
        return 0;
      }
    }
  *outl = 0;
  return 1;
}

c_fn static int ascon_aead128_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 0, (1 | 2), 16 * 8, 1 * 8, 16 * 8);
}

c_fn static const OSSL_PARAM * ascon_aead128_gettable_ctx_params(void * cctx, void * provctx) {
  return ascon_aead128_get_ctx_params_list;
}

c_fn static int ascon_aead128_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  struct ascon_aead128_ctx_st * ctx = vctx;
  struct ascon_aead128_get_ctx_params_st p;
  if (ctx == ((void *)0) || !ascon_aead128_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.keylen != ((void *)0) && !OSSL_PARAM_set_size_t(p.keylen, 16)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 403, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.ivlen != ((void *)0) && !OSSL_PARAM_set_size_t(p.ivlen, 16)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 409, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.taglen != ((void *)0) && !OSSL_PARAM_set_size_t(p.taglen, 16)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 415, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.tag != ((void *)0)) {
    if (ctx->direction != ENCRYPTION || !ctx->is_tag_set) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 426, __func__), ERR_set_error)((57), (119), ((void *)0));
      return 0;
    }
    if (!OSSL_PARAM_set_octet_string(p.tag, ctx->tag, 16)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 430, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
  }
  if (p.upd_iv != ((void *)0)) {
    if (!ctx->iv_set) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 437, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
    if (!OSSL_PARAM_set_octet_string(p.upd_iv, ctx->iv, 16)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 441, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn static const OSSL_PARAM * ascon_aead128_settable_ctx_params(void * cctx, void * provctx) {
  return ascon_aead128_set_ctx_params_list;
}

c_fn static int ascon_aead128_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct ascon_aead128_ctx_st * ctx = vctx;
  struct ascon_aead128_set_ctx_params_st p;
  if (ctx == ((void *)0) || !ascon_aead128_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.taglen != ((void *)0)) {
    size_t tag_len = 0;
    if (!OSSL_PARAM_get_size_t(p.taglen, &tag_len)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 467, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (tag_len != 16) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 471, __func__), ERR_set_error)((57), (118), ((void *)0));
      return 0;
    }
  }
  if (p.ivlen != ((void *)0)) {
    size_t iv_len = 0;
    if (!OSSL_PARAM_get_size_t(p.ivlen, &iv_len)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 480, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (iv_len != 16) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 485, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
  }
  if (p.tag != ((void *)0)) {
    if (p.tag->data == ((void *)0)) {
      return 1;
    }
    if (ctx->direction == ENCRYPTION) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 502, __func__), ERR_set_error)((57), (120), ((void *)0));
      return 0;
    }
    if (p.tag->data_type != 5) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 507, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (p.tag->data_size != 16) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 513, __func__), ERR_set_error)((57), (118), ((void *)0));
      return 0;
    }
    memcpy(ctx->tag, p.tag->data, 16);
    ctx->is_tag_set = 1;
  }
  return 1;
}

c_fn static int ascon_aead128_cipher(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  struct ascon_aead128_ctx_st * ctx = vctx;
  size_t update_outl = 0;
  if (!ossl_prov_is_running())
    return 0;
  if (ctx == ((void *)0))
    return 0;
  if (in == ((void *)0)) {
    size_t final_outl = 0;
    if (ascon_aead128_final(ctx, out, &final_outl, outsize) == 1) {
      if (outl != ((void *)0))
        *outl = final_outl;
      return 1;
    }
    return 0;
  }
  if (out == ((void *)0)) {
    if (!ctx->is_ongoing) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 558, __func__), ERR_set_error)((57), (114), ((void *)0));
      return 0;
    }
    if (ctx->assoc_data_not_allowed) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 562, __func__), ERR_set_error)((57), (240), ((void *)0));
      return 0;
    }
    if (inl > 0)
      ossl_ascon_aead128_assoc_data_update(ctx->internal_ctx, in, inl);
    if (outl != ((void *)0))
      *outl = 0;
    return 1;
  }
  if (outsize < inl) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 574, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (!ctx->is_ongoing) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_ascon_aead128.c", 580, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (ascon_aead128_update(ctx, out, &update_outl, outsize, in, inl) == 1) {
    if (outl != ((void *)0))
      *outl = update_outl;
    return 1;
  }
  return 0;
}

c_global const OSSL_DISPATCH ossl_ascon_aead128_functions[15] = {
  { 1, (void (*)(void))ascon_aead128_newctx }, { 7, (void (*)(void))ascon_aead128_freectx }, { 8, (void (*)(void))ascon_aead128_dupctx }, { 2, (void (*)(void))ascon_aead128_einit }, { 3, (void (*)(void))ascon_aead128_dinit }, { 4, (void (*)(void))ascon_aead128_update }, { 5, (void (*)(void))ascon_aead128_final }, { 6, (void (*)(void))ascon_aead128_cipher },
  { 9, (void (*)(void))ascon_aead128_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ascon_aead128_get_ctx_params }, { 13, (void (*)(void))ascon_aead128_gettable_ctx_params }, { 11, (void (*)(void))ascon_aead128_set_ctx_params }, { 14, (void (*)(void))ascon_aead128_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAsconAead128
