import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherChacha20Poly1305

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_chacha20_poly1305.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef __uintmax_t uintmax_t;

c_typedef uintmax_t ossl_uintmax_t;

c_fwd struct poly1305_context;

c_typedef struct poly1305_context POLY1305;

c_typedef void (*poly1305_blocks_f)(void *, const unsigned char *, size_t, unsigned int);

c_typedef void (*poly1305_emit_f)(void *, unsigned char *, const unsigned int *);

c_struct poly1305_context {
  double opaque[24];
  unsigned int nonce[4];
  unsigned char data[16];
  size_t num;
  struct {
    poly1305_blocks_f blocks;
    poly1305_emit_f emit;
  } func;
};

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

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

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

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tag;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_taglen;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_aad;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_aad_pad;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_iv_fixed;

c_global extern const char *const OSSL_CIPHER_PARAM_ivlen;

c_global extern const char *const OSSL_CIPHER_PARAM_keylen;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*cbc128_f)(const unsigned char *, unsigned char *, size_t, const void *, unsigned char *, int);

c_typedef void (*ecb128_f)(const unsigned char *, unsigned char *, size_t, const void *, int);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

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

c_proto int ossl_cipher_generic_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto int ossl_cipher_generic_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto const OSSL_PARAM * ossl_cipher_generic_gettable_params(void * arg0);

c_proto int ossl_cipher_generic_get_params(OSSL_PARAM * params, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits);

c_proto void ossl_cipher_generic_initkey(void * vctx, size_t kbits, size_t blkbits, size_t ivbits, unsigned int mode, uint64_t flags, const PROV_CIPHER_HW * hw, void * provctx);

c_typedef struct {
  PROV_CIPHER_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    unsigned int d[8];
  } key;
  unsigned int counter[4];
  unsigned char buf[64];
  unsigned int partial_len;
} PROV_CHACHA20_CTX;

c_proto void ossl_chacha20_initctx(PROV_CHACHA20_CTX * ctx);

c_typedef struct {
  PROV_CIPHER_CTX base;
  PROV_CHACHA20_CTX chacha;
  POLY1305 poly1305;
  unsigned int nonce[3];
  unsigned char tag[16];
  unsigned char tls_aad[16];
  struct {
    uint64_t aad;
    uint64_t text;
  } len;
  unsigned int aad : 1;
  unsigned int mac_inited : 1;
  size_t tag_len;
  size_t tls_payload_length;
  size_t tls_aad_pad_sz;
  unsigned int iv_state;
} PROV_CHACHA20_POLY1305_CTX;

c_struct prov_cipher_hw_chacha_aead_st {
  PROV_CIPHER_HW base;
  int (*aead_cipher)(PROV_CIPHER_CTX *, unsigned char *, size_t *, const unsigned char *, size_t);
  int (*initiv)(PROV_CIPHER_CTX *);
  int (*tls_init)(PROV_CIPHER_CTX *, unsigned char *, size_t);
  int (*tls_iv_set_fixed)(PROV_CIPHER_CTX *, unsigned char *, size_t);
};

c_typedef struct prov_cipher_hw_chacha_aead_st PROV_CIPHER_HW_CHACHA20_POLY1305;

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_chacha20_poly1305(size_t keybits);

c_proto int ossl_prov_is_running(void);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM chacha20_poly1305_get_ctx_params_list[6] = { { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("taglen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("tag")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tlsaadpad")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct chacha20_poly1305_get_ctx_params_st {
  OSSL_PARAM * ivlen;
  OSSL_PARAM * keylen;
  OSSL_PARAM * pad;
  OSSL_PARAM * tag;
  OSSL_PARAM * taglen;
};

c_pp "__attribute__((unused))"
c_fn static int chacha20_poly1305_get_ctx_params_decoder(const OSSL_PARAM * p, struct chacha20_poly1305_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_aead_tag ? 2581 : s == OSSL_CIPHER_PARAM_aead_taglen ? 3816 : s == OSSL_CIPHER_PARAM_aead_tls1_aad_pad ? 3358 : s == OSSL_CIPHER_PARAM_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : -1) {
        default:
          break;
        case 2581:
          goto ossl_cipher_param_aead_tag;
        case 3816:
          goto ossl_cipher_param_aead_taglen;
        case 3358:
          goto ossl_cipher_param_aead_tls1_aad_pad;
        case 3935:
          goto ossl_cipher_param_ivlen;
        case 3830:
          goto ossl_cipher_param_keylen;
        }
      switch (s[0]) {
      default:
        break;
      case 'i':
        if (__builtin_expect(!!(strcmp("vlen", s + 1) == 0), 1)) {
          ossl_cipher_param_ivlen:
          if (__builtin_expect(!!(r->ivlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_chacha20_poly1305.inc", 79, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ivlen = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_chacha20_poly1305.inc", 91, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_chacha20_poly1305.inc", 115, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->taglen = (OSSL_PARAM *)p;
              }
            break;
            case '\x00':
              ossl_cipher_param_aead_tag:
              if (__builtin_expect(!!(r->tag != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_chacha20_poly1305.inc", 126, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->tag = (OSSL_PARAM *)p;
            }
          }
        break;
        case 'l':
          if (__builtin_expect(!!(strcmp("saadpad", s + 2) == 0), 1)) {
            ossl_cipher_param_aead_tls1_aad_pad:
            if (__builtin_expect(!!(r->pad != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_chacha20_poly1305.inc", 139, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pad = (OSSL_PARAM *)p;
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM chacha20_poly1305_set_ctx_params_list[6] = { { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("tag")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tlsaad")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tlsivfixed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct chacha20_poly1305_set_ctx_params_st {
  OSSL_PARAM * aad;
  OSSL_PARAM * fixed;
  OSSL_PARAM * ivlen;
  OSSL_PARAM * keylen;
  OSSL_PARAM * tag;
};

c_pp "__attribute__((unused))"
c_fn static int chacha20_poly1305_set_ctx_params_decoder(const OSSL_PARAM * p, struct chacha20_poly1305_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_aead_tag ? 2581 : s == OSSL_CIPHER_PARAM_aead_tls1_aad ? 3823 : s == OSSL_CIPHER_PARAM_aead_tls1_iv_fixed ? 3127 : s == OSSL_CIPHER_PARAM_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : -1) {
        default:
          break;
        case 2581:
          goto ossl_cipher_param_aead_tag;
        case 3823:
          goto ossl_cipher_param_aead_tls1_aad;
        case 3127:
          goto ossl_cipher_param_aead_tls1_iv_fixed;
        case 3935:
          goto ossl_cipher_param_ivlen;
        case 3830:
          goto ossl_cipher_param_keylen;
        }
      switch (s[0]) {
      default:
        break;
      case 'i':
        if (__builtin_expect(!!(strcmp("vlen", s + 1) == 0), 1)) {
          ossl_cipher_param_ivlen:
          if (__builtin_expect(!!(r->ivlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_chacha20_poly1305.inc", 212, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ivlen = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_chacha20_poly1305.inc", 224, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
          if (__builtin_expect(!!(strcmp("g", s + 2) == 0), 1)) {
            ossl_cipher_param_aead_tag:
            if (__builtin_expect(!!(r->tag != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_chacha20_poly1305.inc", 240, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->tag = (OSSL_PARAM *)p;
          }
        break;
        case 'l':
          switch (s[2]) {
          default:
            break;
          case 's':
            switch (s[3]) {
            default:
              break;
            case 'a':
              if (__builtin_expect(!!(strcmp("ad", s + 4) == 0), 1)) {
                ossl_cipher_param_aead_tls1_aad:
                if (__builtin_expect(!!(r->aad != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_chacha20_poly1305.inc", 260, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->aad = (OSSL_PARAM *)p;
              }
            break;
            case 'i':
              if (__builtin_expect(!!(strcmp("vfixed", s + 4) == 0), 1)) {
                ossl_cipher_param_aead_tls1_iv_fixed:
                if (__builtin_expect(!!(r->fixed != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_chacha20_poly1305.inc", 272, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->fixed = (OSSL_PARAM *)p;
              }
            }
          }
        }
      }
    }
  return 1;
}

c_proto static void * chacha20_poly1305_newctx(void * arg0);

c_proto static void chacha20_poly1305_freectx(void * arg0);

c_proto static void * chacha20_poly1305_dupctx(void * arg0);

c_proto static int chacha20_poly1305_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static int chacha20_poly1305_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static int chacha20_poly1305_get_params(OSSL_PARAM * arg0);

c_proto static int chacha20_poly1305_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int chacha20_poly1305_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static int chacha20_poly1305_cipher(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int chacha20_poly1305_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static const OSSL_PARAM * chacha20_poly1305_gettable_ctx_params(void * arg0, void * arg1);

c_proto static const OSSL_PARAM * chacha20_poly1305_settable_ctx_params(void * arg0, void * arg1);

c_fn static void * chacha20_poly1305_newctx(void * provctx) {
  PROV_CHACHA20_POLY1305_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_chacha20_poly1305.c", 47);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(&ctx->base, 32 * 8, 1 * 8, 12 * 8, 0, (1 | 2), ossl_prov_cipher_hw_chacha20_poly1305(32 * 8), ((void *)0));
    ctx->tls_payload_length = ((size_t)-1);
    ossl_chacha20_initctx(&ctx->chacha);
  }
  return ctx;
}

c_fn static void * chacha20_poly1305_dupctx(void * provctx) {
  PROV_CHACHA20_POLY1305_CTX * ctx = provctx;
  PROV_CHACHA20_POLY1305_CTX * dctx = ((void *)0);
  if (ctx == ((void *)0))
    return ((void *)0);
  dctx = CRYPTO_memdup((ctx), (sizeof((*ctx))), "providers/implementations/ciphers/cipher_chacha20_poly1305.c", 70);
  if (dctx != ((void *)0) && !ossl_cipher_generic_dupctx_tlsmac(&dctx->base, &ctx->base)) {
    CRYPTO_clear_free(dctx, (sizeof((*dctx))), "providers/implementations/ciphers/cipher_chacha20_poly1305.c", 73);
    return ((void *)0);
  }
  return dctx;
}

c_fn static void chacha20_poly1305_freectx(void * vctx) {
  PROV_CHACHA20_POLY1305_CTX * ctx = (PROV_CHACHA20_POLY1305_CTX *)vctx;
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_reset_ctx((PROV_CIPHER_CTX *)vctx);
    CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/ciphers/cipher_chacha20_poly1305.c", 85);
  }
}

c_fn static int chacha20_poly1305_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 0, (1 | 2), 32 * 8, 1 * 8, 12 * 8);
}

c_fn static int chacha20_poly1305_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  PROV_CHACHA20_POLY1305_CTX * ctx = (PROV_CHACHA20_POLY1305_CTX *)vctx;
  struct chacha20_poly1305_get_ctx_params_st p;
  if (ctx == ((void *)0) || !chacha20_poly1305_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.ivlen != ((void *)0) && !OSSL_PARAM_set_size_t(p.ivlen, 12)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 108, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.keylen != ((void *)0) && !OSSL_PARAM_set_size_t(p.keylen, 32)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 114, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.taglen != ((void *)0) && !OSSL_PARAM_set_size_t(p.taglen, ctx->tag_len == 0 ? 16 : ctx->tag_len)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 122, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.pad != ((void *)0) && !OSSL_PARAM_set_size_t(p.pad, ctx->tls_aad_pad_sz)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 128, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.tag != ((void *)0)) {
    if (p.tag->data_type != 5) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 134, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
    if (!ctx->base.enc) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 138, __func__), ERR_set_error)((57), (119), ((void *)0));
      return 0;
    }
    if (p.tag->data_size == 0 || p.tag->data_size > 16) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 142, __func__), ERR_set_error)((57), (118), ((void *)0));
      return 0;
    }
    memcpy(p.tag->data, ctx->tag, p.tag->data_size);
  }
  return 1;
}

c_fn static const OSSL_PARAM * chacha20_poly1305_gettable_ctx_params(void * cctx, void * provctx) {
  return chacha20_poly1305_get_ctx_params_list;
}

c_fn static const OSSL_PARAM * chacha20_poly1305_settable_ctx_params(void * cctx, void * provctx) {
  return chacha20_poly1305_set_ctx_params_list;
}

c_fn static int chacha20_poly1305_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  size_t len;
  PROV_CHACHA20_POLY1305_CTX * ctx = (PROV_CHACHA20_POLY1305_CTX *)vctx;
  PROV_CIPHER_HW_CHACHA20_POLY1305 * hw = (PROV_CIPHER_HW_CHACHA20_POLY1305 *)ctx->base.hw;
  struct chacha20_poly1305_set_ctx_params_st p;
  if (!chacha20_poly1305_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.keylen != ((void *)0)) {
    if (!OSSL_PARAM_get_size_t(p.keylen, &len)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 174, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (len != 32) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 178, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
  }
  if (p.ivlen != ((void *)0)) {
    if (!OSSL_PARAM_get_size_t(p.ivlen, &len)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 185, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (len != 12) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 189, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
    ctx->iv_state = 0;
  }
  if (p.tag != ((void *)0)) {
    if (p.tag->data_type != 5) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 197, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (p.tag->data_size == 0 || p.tag->data_size > 16) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 201, __func__), ERR_set_error)((57), (118), ((void *)0));
      return 0;
    }
    if (p.tag->data != ((void *)0)) {
      if (ctx->base.enc) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 206, __func__), ERR_set_error)((57), (120), ((void *)0));
        return 0;
      }
      memcpy(ctx->tag, p.tag->data, p.tag->data_size);
    }
    ctx->tag_len = p.tag->data_size;
  }
  if (p.aad != ((void *)0)) {
    if (p.aad->data_type != 5) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 216, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    len = hw->tls_init(&ctx->base, p.aad->data, p.aad->data_size);
    if (len == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 221, __func__), ERR_set_error)((57), (115), ((void *)0));
      return 0;
    }
    ctx->tls_aad_pad_sz = len;
  }
  if (p.fixed != ((void *)0)) {
    if (p.fixed->data_type != 5) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 229, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (hw->tls_iv_set_fixed(&ctx->base, p.fixed->data, p.fixed->data_size) == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 235, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn static int chacha20_poly1305_einit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  int ret;
  ret = ossl_cipher_generic_einit(vctx, key, keylen, iv, ivlen, ((void *)0));
  if (ret && iv != ((void *)0)) {
    PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
    PROV_CHACHA20_POLY1305_CTX * cctx = (PROV_CHACHA20_POLY1305_CTX *)vctx;
    PROV_CIPHER_HW_CHACHA20_POLY1305 * hw = (PROV_CIPHER_HW_CHACHA20_POLY1305 *)ctx->hw;
    hw->initiv(ctx);
    cctx->iv_state = 1;
  }
  if (ret && !chacha20_poly1305_set_ctx_params(vctx, params))
    ret = 0;
  return ret;
}

c_fn static int chacha20_poly1305_dinit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  int ret;
  ret = ossl_cipher_generic_dinit(vctx, key, keylen, iv, ivlen, ((void *)0));
  if (ret && iv != ((void *)0)) {
    PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
    PROV_CHACHA20_POLY1305_CTX * cctx = (PROV_CHACHA20_POLY1305_CTX *)vctx;
    PROV_CIPHER_HW_CHACHA20_POLY1305 * hw = (PROV_CIPHER_HW_CHACHA20_POLY1305 *)ctx->hw;
    hw->initiv(ctx);
    cctx->iv_state = 1;
  }
  if (ret && !chacha20_poly1305_set_ctx_params(vctx, params))
    ret = 0;
  return ret;
}

c_fn static int chacha20_poly1305_cipher(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  PROV_CIPHER_HW_CHACHA20_POLY1305 * hw = (PROV_CIPHER_HW_CHACHA20_POLY1305 *)ctx->hw;
  if (!ossl_prov_is_running())
    return 0;
  if (!ctx->key_set) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 295, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (outsize < inl) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 300, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (!hw->aead_cipher(ctx, out, outl, in, inl))
    return 0;
  return 1;
}

c_fn static int chacha20_poly1305_update(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_CHACHA20_POLY1305_CTX * ctx = (PROV_CHACHA20_POLY1305_CTX *)vctx;
  if (ctx->iv_state == 3)
    return 0;
  if (inl == 0) {
    *outl = 0;
    return 1;
  }
  if (in == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 329, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return chacha20_poly1305_cipher(vctx, out, outl, outsize, in, inl);
}

c_fn static int chacha20_poly1305_final(void * vctx, unsigned char * out, size_t * outl, size_t outsize) {
  PROV_CHACHA20_POLY1305_CTX * ctx = (PROV_CHACHA20_POLY1305_CTX *)vctx;
  PROV_CIPHER_HW_CHACHA20_POLY1305 * hw = (PROV_CIPHER_HW_CHACHA20_POLY1305 *)ctx->base.hw;
  if (!ossl_prov_is_running())
    return 0;
  if (!ctx->base.key_set) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 346, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (!ctx->base.enc && ctx->tag_len == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305.c", 352, __func__), ERR_set_error)((57), (119), ((void *)0));
    return 0;
  }
  if (hw->aead_cipher((PROV_CIPHER_CTX *)ctx, out, outl, ((void *)0), 0) <= 0)
    return 0;
  *outl = 0;
  ctx->iv_state = 3;
  return 1;
}

c_global const OSSL_DISPATCH ossl_chacha20_ossl_poly1305_functions[15] = {
  { 1, (void (*)(void))chacha20_poly1305_newctx }, { 7, (void (*)(void))chacha20_poly1305_freectx }, { 8, (void (*)(void))chacha20_poly1305_dupctx }, { 2, (void (*)(void))chacha20_poly1305_einit }, { 3, (void (*)(void))chacha20_poly1305_dinit }, { 4, (void (*)(void))chacha20_poly1305_update }, { 5, (void (*)(void))chacha20_poly1305_final }, { 6, (void (*)(void))chacha20_poly1305_cipher },
  { 9, (void (*)(void))chacha20_poly1305_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))chacha20_poly1305_get_ctx_params }, { 13, (void (*)(void))chacha20_poly1305_gettable_ctx_params }, { 11, (void (*)(void))chacha20_poly1305_set_ctx_params }, { 14, (void (*)(void))chacha20_poly1305_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherChacha20Poly1305
