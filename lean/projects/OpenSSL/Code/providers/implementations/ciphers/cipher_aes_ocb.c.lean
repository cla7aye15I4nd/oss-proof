import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAesOcb

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aes_ocb.c"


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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_set_octet_string_or_ptr(OSSL_PARAM * p, const void * val, size_t len);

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

c_global extern const char *const OSSL_CIPHER_PARAM_aead_ivlen;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tag;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_taglen;

c_global extern const char *const OSSL_CIPHER_PARAM_iv;

c_global extern const char *const OSSL_CIPHER_PARAM_ivlen;

c_global extern const char *const OSSL_CIPHER_PARAM_keylen;

c_global extern const char *const OSSL_CIPHER_PARAM_updated_iv;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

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

c_fwd struct ocb128_context;

c_typedef struct ocb128_context OCB128_CONTEXT;

c_typedef const unsigned char c2lean_arr_1[16];

c_typedef void (*ocb128_f)(const unsigned char *, unsigned char *, size_t, const void *, size_t, unsigned char *, c2lean_arr_1 *, unsigned char *);

c_proto int CRYPTO_ocb128_copy_ctx(OCB128_CONTEXT * dest, OCB128_CONTEXT * src, void * keyenc, void * keydec);

c_proto int CRYPTO_ocb128_setiv(OCB128_CONTEXT * ctx, const unsigned char * iv, size_t len, size_t taglen);

c_proto int CRYPTO_ocb128_aad(OCB128_CONTEXT * ctx, const unsigned char * aad, size_t len);

c_proto int CRYPTO_ocb128_encrypt(OCB128_CONTEXT * ctx, const unsigned char * in, unsigned char * out, size_t len);

c_proto int CRYPTO_ocb128_decrypt(OCB128_CONTEXT * ctx, const unsigned char * in, unsigned char * out, size_t len);

c_proto int CRYPTO_ocb128_finish(OCB128_CONTEXT * ctx, const unsigned char * tag, size_t len);

c_proto int CRYPTO_ocb128_tag(OCB128_CONTEXT * ctx, unsigned char * tag, size_t len);

c_proto void CRYPTO_ocb128_cleanup(OCB128_CONTEXT * ctx);

c_typedef union {
  uint64_t a[2];
  unsigned char c[16];
} OCB_BLOCK;

c_struct ocb128_context {
  block128_f encrypt;
  block128_f decrypt;
  void * keyenc;
  void * keydec;
  ocb128_f stream;
  size_t l_index;
  size_t max_l_index;
  OCB_BLOCK l_star;
  OCB_BLOCK l_dollar;
  OCB_BLOCK * l;
  struct {
    uint64_t blocks_hashed;
    uint64_t blocks_processed;
    OCB_BLOCK offset_aad;
    OCB_BLOCK sum;
    OCB_BLOCK offset;
    OCB_BLOCK checksum;
  } sess;
};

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

c_proto const OSSL_PARAM * ossl_cipher_generic_gettable_params(void * arg0);

c_proto int ossl_cipher_generic_get_params(OSSL_PARAM * params, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits);

c_proto void ossl_cipher_generic_initkey(void * vctx, size_t kbits, size_t blkbits, size_t ivbits, unsigned int mode, uint64_t flags, const PROV_CIPHER_HW * hw, void * provctx);

c_proto int ossl_cipher_generic_initiv(PROV_CIPHER_CTX * ctx, const unsigned char * iv, size_t ivlen);

c_proto size_t ossl_cipher_fillblock(unsigned char * buf, size_t * buflen, size_t blocksize, const unsigned char * * in, size_t * inlen);

c_proto int ossl_cipher_trailingdata(unsigned char * buf, size_t * buflen, size_t blocksize, const unsigned char * * in, size_t * inlen);

c_struct prov_aes_ocb_ctx_st {
  PROV_CIPHER_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    AES_KEY ks;
  } ksenc;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    AES_KEY ks;
  } ksdec;
  OCB128_CONTEXT ocb;
  unsigned int iv_state;
  unsigned int key_set : 1;
  size_t taglen;
  size_t data_buf_len;
  size_t aad_buf_len;
  unsigned char tag[16];
  unsigned char data_buf[16];
  unsigned char aad_buf[16];
};

c_typedef struct prov_aes_ocb_ctx_st PROV_AES_OCB_CTX;

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_aes_ocb(size_t keybits);

c_proto int ossl_prov_is_running(void);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM aes_ocb_set_ctx_params_list[4] = { { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("tag")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct aes_ocb_set_ctx_params_st {
  OSSL_PARAM * ivlen;
  OSSL_PARAM * keylen;
  OSSL_PARAM * tag;
};

c_pp "__attribute__((unused))"
c_fn static int aes_ocb_set_ctx_params_decoder(const OSSL_PARAM * p, struct aes_ocb_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_aead_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_aead_tag ? 2581 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : -1) {
        default:
          break;
        case 3935:
          goto ossl_cipher_param_aead_ivlen;
        case 2581:
          goto ossl_cipher_param_aead_tag;
        case 3830:
          goto ossl_cipher_param_keylen;
        }
      switch (s[0]) {
      default:
        break;
      case 'i':
        if (__builtin_expect(!!(strcmp("vlen", s + 1) == 0), 1)) {
          ossl_cipher_param_aead_ivlen:
          if (__builtin_expect(!!(r->ivlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_ocb.inc", 69, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ivlen = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_ocb.inc", 81, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->keylen = (OSSL_PARAM *)p;
        }
      break;
      case 't':
        if (__builtin_expect(!!(strcmp("ag", s + 1) == 0), 1)) {
          ossl_cipher_param_aead_tag:
          if (__builtin_expect(!!(r->tag != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_ocb.inc", 93, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->tag = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM aes_ocb_get_ctx_params_list[7] = { { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("taglen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("iv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("updated-iv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tag")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct aes_ocb_get_ctx_params_st {
  OSSL_PARAM * iv;
  OSSL_PARAM * ivlen;
  OSSL_PARAM * keylen;
  OSSL_PARAM * tag;
  OSSL_PARAM * taglen;
  OSSL_PARAM * upd_iv;
};

c_pp "__attribute__((unused))"
c_fn static int aes_ocb_get_ctx_params_decoder(const OSSL_PARAM * p, struct aes_ocb_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_aead_tag ? 2581 : s == OSSL_CIPHER_PARAM_aead_taglen ? 3816 : s == OSSL_CIPHER_PARAM_iv ? 3146 : s == OSSL_CIPHER_PARAM_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : s == OSSL_CIPHER_PARAM_updated_iv ? 3138 : -1) {
        default:
          break;
        case 2581:
          goto ossl_cipher_param_aead_tag;
        case 3816:
          goto ossl_cipher_param_aead_taglen;
        case 3146:
          goto ossl_cipher_param_iv;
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
        switch (s[1]) {
        default:
          break;
        case 'v':
          switch (s[2]) {
          default:
            break;
          case 'l':
            if (__builtin_expect(!!(strcmp("en", s + 3) == 0), 1)) {
              ossl_cipher_param_ivlen:
              if (__builtin_expect(!!(r->ivlen != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_ocb.inc", 178, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->ivlen = (OSSL_PARAM *)p;
            }
          break;
          case '\x00':
            ossl_cipher_param_iv:
            if (__builtin_expect(!!(r->iv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_ocb.inc", 189, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
          r->iv = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_ocb.inc", 202, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_ocb.inc", 226, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->taglen = (OSSL_PARAM *)p;
              }
            break;
            case '\x00':
              ossl_cipher_param_aead_tag:
              if (__builtin_expect(!!(r->tag != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_ocb.inc", 237, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_ocb.inc", 251, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->upd_iv = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_typedef int (*OSSL_ocb_cipher_fn)(PROV_AES_OCB_CTX *, const unsigned char *, unsigned char *, size_t);

c_proto static int aes_ocb_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static int aes_ocb_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static int aes_ocb_block_update(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int aes_ocb_block_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static int aes_ocb_cipher(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static void aes_ocb_freectx(void * arg0);

c_proto static void * aes_ocb_dupctx(void * arg0);

c_proto static int aes_ocb_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int aes_ocb_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * cipher_ocb_gettable_ctx_params(void * arg0, void * arg1);

c_proto static const OSSL_PARAM * cipher_ocb_settable_ctx_params(void * arg0, void * arg1);

c_fn static inline int aes_generic_ocb_setiv(PROV_AES_OCB_CTX * ctx, const unsigned char * iv, size_t ivlen, size_t taglen) {
  return (CRYPTO_ocb128_setiv(&ctx->ocb, iv, ivlen, taglen) == 1);
}

c_fn static inline int aes_generic_ocb_setaad(PROV_AES_OCB_CTX * ctx, const unsigned char * aad, size_t alen) {
  return CRYPTO_ocb128_aad(&ctx->ocb, aad, alen) == 1;
}

c_fn static inline int aes_generic_ocb_gettag(PROV_AES_OCB_CTX * ctx, unsigned char * tag, size_t tlen) {
  return CRYPTO_ocb128_tag(&ctx->ocb, tag, tlen) > 0;
}

c_fn static inline int aes_generic_ocb_final(PROV_AES_OCB_CTX * ctx) {
  int ret = CRYPTO_ocb128_finish(&ctx->ocb, ctx->tag, ctx->taglen);
  if (ret == -1)
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 75, __func__), ERR_set_error)((57), (118), ((void *)0));
  else
    if (ret != 0)
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 77, __func__), ERR_set_error)((57), (100), ((void *)0));
  return ret == 0;
}

c_fn static inline void aes_generic_ocb_cleanup(PROV_AES_OCB_CTX * ctx) {
  CRYPTO_ocb128_cleanup(&ctx->ocb);
}

c_fn static inline int aes_generic_ocb_cipher(PROV_AES_OCB_CTX * ctx, const unsigned char * in, unsigned char * out, size_t len) {
  if (ctx->base.enc) {
    if (!CRYPTO_ocb128_encrypt(&ctx->ocb, in, out, len))
      return 0;
  } else {
    if (!CRYPTO_ocb128_decrypt(&ctx->ocb, in, out, len))
      return 0;
  }
  return 1;
}

c_fn static inline int aes_generic_ocb_copy_ctx(PROV_AES_OCB_CTX * dst, PROV_AES_OCB_CTX * src) {
  return CRYPTO_ocb128_copy_ctx(&dst->ocb, &src->ocb, &dst->ksenc.ks, &dst->ksdec.ks);
}

c_fn static int aes_ocb_init(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params, int enc) {
  PROV_AES_OCB_CTX * ctx = (PROV_AES_OCB_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  ctx->aad_buf_len = 0;
  ctx->data_buf_len = 0;
  ctx->base.enc = enc;
  if (iv != ((void *)0)) {
    if (ivlen != ctx->base.ivlen) {
      if (ivlen < 1 || ivlen > 15) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 127, __func__), ERR_set_error)((57), (109), ((void *)0));
        return 0;
      }
      ctx->base.ivlen = ivlen;
    }
    if (!ossl_cipher_generic_initiv(&ctx->base, iv, ivlen))
      return 0;
    ctx->iv_state = 1;
  }
  if (key != ((void *)0)) {
    if (keylen != ctx->base.keylen) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 138, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
    if (!ctx->base.hw->init(&ctx->base, key, keylen))
      return 0;
  }
  return aes_ocb_set_ctx_params(ctx, params);
}

c_fn static int aes_ocb_einit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return aes_ocb_init(vctx, key, keylen, iv, ivlen, params, 1);
}

c_fn static int aes_ocb_dinit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return aes_ocb_init(vctx, key, keylen, iv, ivlen, params, 0);
}

c_fn static int aes_ocb_block_update_internal(PROV_AES_OCB_CTX * ctx, unsigned char * buf, size_t * bufsz, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl, OSSL_ocb_cipher_fn ciph) {
  size_t nextblocks;
  size_t outlint = 0;
  if (*bufsz != 0)
    nextblocks = ossl_cipher_fillblock(buf, bufsz, 16, &in, &inl);
  else
    nextblocks = inl & ~(16 - 1);
  if (*bufsz == 16) {
    if (outsize < 16) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 181, __func__), ERR_set_error)((57), (106), ((void *)0));
      return 0;
    }
    if (!ciph(ctx, buf, out, 16)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 185, __func__), ERR_set_error)((57), (102), ((void *)0));
      return 0;
    }
    *bufsz = 0;
    outlint = 16;
    if (out != ((void *)0))
      out += 16;
  }
  if (nextblocks > 0) {
    outlint += nextblocks;
    if (outsize < outlint) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 196, __func__), ERR_set_error)((57), (106), ((void *)0));
      return 0;
    }
    if (!ciph(ctx, in, out, nextblocks)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 200, __func__), ERR_set_error)((57), (102), ((void *)0));
      return 0;
    }
    in += nextblocks;
    inl -= nextblocks;
  }
  if (inl != 0 && !ossl_cipher_trailingdata(buf, bufsz, 16, &in, &inl)) {
    return 0;
  }
  *outl = outlint;
  return inl == 0;
}

c_fn static int cipher_updateaad(PROV_AES_OCB_CTX * ctx, const unsigned char * in, unsigned char * out, size_t len) {
  return aes_generic_ocb_setaad(ctx, in, len);
}

c_fn static int update_iv(PROV_AES_OCB_CTX * ctx) {
  if (ctx->iv_state == 3 || ctx->iv_state == 0)
    return 0;
  if (ctx->iv_state == 1) {
    if (!aes_generic_ocb_setiv(ctx, ctx->base.iv, ctx->base.ivlen, ctx->taglen))
      return 0;
    ctx->iv_state = 2;
  }
  return 1;
}

c_fn static int aes_ocb_block_update(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_AES_OCB_CTX * ctx = (PROV_AES_OCB_CTX *)vctx;
  unsigned char * buf;
  size_t * buflen;
  OSSL_ocb_cipher_fn fn;
  if (!ctx->key_set || !update_iv(ctx))
    return 0;
  if (inl == 0) {
    *outl = 0;
    return 1;
  }
  if (in == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 255, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (out == ((void *)0)) {
    buf = ctx->aad_buf;
    buflen = &ctx->aad_buf_len;
    fn = cipher_updateaad;
  } else {
    buf = ctx->data_buf;
    buflen = &ctx->data_buf_len;
    fn = aes_generic_ocb_cipher;
  }
  return aes_ocb_block_update_internal(ctx, buf, buflen, out, outl, outsize, in, inl, fn);
}

c_fn static int aes_ocb_block_final(void * vctx, unsigned char * out, size_t * outl, size_t outsize) {
  PROV_AES_OCB_CTX * ctx = (PROV_AES_OCB_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  if (!ctx->key_set || !update_iv(ctx))
    return 0;
  *outl = 0;
  if (ctx->data_buf_len > 0) {
    if (!aes_generic_ocb_cipher(ctx, ctx->data_buf, out, ctx->data_buf_len))
      return 0;
    *outl = ctx->data_buf_len;
    ctx->data_buf_len = 0;
  }
  if (ctx->aad_buf_len > 0) {
    if (!aes_generic_ocb_setaad(ctx, ctx->aad_buf, ctx->aad_buf_len))
      return 0;
    ctx->aad_buf_len = 0;
  }
  if (ctx->base.enc) {
    if (!aes_generic_ocb_gettag(ctx, ctx->tag, ctx->taglen))
      return 0;
  } else {
    if (ctx->taglen == 0)
      return 0;
    if (!aes_generic_ocb_final(ctx))
      return 0;
  }
  ctx->iv_state = 3;
  return 1;
}

c_fn static void * aes_ocb_newctx(void * provctx, size_t kbits, size_t blkbits, size_t ivbits, unsigned int mode, uint64_t flags) {
  PROV_AES_OCB_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aes_ocb.c", 323);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, kbits, blkbits, ivbits, mode, flags, ossl_prov_cipher_hw_aes_ocb(kbits), ((void *)0));
    ctx->taglen = 16;
  }
  return ctx;
}

c_fn static void aes_ocb_freectx(void * vctx) {
  PROV_AES_OCB_CTX * ctx = (PROV_AES_OCB_CTX *)vctx;
  if (ctx != ((void *)0)) {
    aes_generic_ocb_cleanup(ctx);
    ossl_cipher_generic_reset_ctx((PROV_CIPHER_CTX *)vctx);
    CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/ciphers/cipher_aes_ocb.c", 339);
  }
}

c_fn static void * aes_ocb_dupctx(void * vctx) {
  PROV_AES_OCB_CTX * in = (PROV_AES_OCB_CTX *)vctx;
  PROV_AES_OCB_CTX * ret;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ret = CRYPTO_malloc((sizeof((*ret))), "providers/implementations/ciphers/cipher_aes_ocb.c", 351);
  if (ret == ((void *)0))
    return ((void *)0);
  *ret = *in;
  if (!aes_generic_ocb_copy_ctx(ret, in)) {
    CRYPTO_free(ret, "providers/implementations/ciphers/cipher_aes_ocb.c", 356);
    ret = ((void *)0);
  }
  return ret;
}

c_fn static const OSSL_PARAM * cipher_ocb_settable_ctx_params(void * cctx, void * p_ctx) {
  return aes_ocb_set_ctx_params_list;
}

c_fn static int aes_ocb_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_AES_OCB_CTX * ctx = (PROV_AES_OCB_CTX *)vctx;
  struct aes_ocb_set_ctx_params_st p;
  size_t sz;
  if (ctx == ((void *)0) || !aes_ocb_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.tag != ((void *)0)) {
    if (p.tag->data_type != 5) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 379, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (p.tag->data == ((void *)0)) {
      if (p.tag->data_size > 16) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 385, __func__), ERR_set_error)((57), (118), ((void *)0));
        return 0;
      }
      ctx->taglen = p.tag->data_size;
    } else {
      if (ctx->base.enc) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 391, __func__), ERR_set_error)((57), (120), ((void *)0));
        return 0;
      }
      if (p.tag->data_size != ctx->taglen) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 395, __func__), ERR_set_error)((57), (118), ((void *)0));
        return 0;
      }
      memcpy(ctx->tag, p.tag->data, p.tag->data_size);
    }
  }
  if (p.ivlen != ((void *)0)) {
    if (!OSSL_PARAM_get_size_t(p.ivlen, &sz)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 404, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (sz < 1 || sz > 15)
      return 0;
    if (ctx->base.ivlen != sz) {
      ctx->base.ivlen = sz;
      ctx->iv_state = 0;
    }
  }
  if (p.keylen != ((void *)0)) {
    size_t keylen;
    if (!OSSL_PARAM_get_size_t(p.keylen, &keylen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 420, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (ctx->base.keylen != keylen) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 424, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn static const OSSL_PARAM * cipher_ocb_gettable_ctx_params(void * cctx, void * p_ctx) {
  return aes_ocb_get_ctx_params_list;
}

c_fn static int aes_ocb_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  PROV_AES_OCB_CTX * ctx = (PROV_AES_OCB_CTX *)vctx;
  struct aes_ocb_get_ctx_params_st p;
  if (ctx == ((void *)0) || !aes_ocb_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.ivlen != ((void *)0) && !OSSL_PARAM_set_size_t(p.ivlen, ctx->base.ivlen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 446, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.keylen != ((void *)0) && !OSSL_PARAM_set_size_t(p.keylen, ctx->base.keylen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 451, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.taglen != ((void *)0)) {
    if (!OSSL_PARAM_set_size_t(p.taglen, ctx->taglen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 457, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
  }
  if (p.iv != ((void *)0)) {
    if (ctx->base.ivlen > p.iv->data_size) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 464, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
    if (!OSSL_PARAM_set_octet_string_or_ptr(p.iv, ctx->base.oiv, ctx->base.ivlen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 469, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
  }
  if (p.upd_iv != ((void *)0)) {
    if (ctx->base.ivlen > p.upd_iv->data_size) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 476, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
    if (!OSSL_PARAM_set_octet_string_or_ptr(p.upd_iv, ctx->base.iv, ctx->base.ivlen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 481, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
  }
  if (p.tag != ((void *)0)) {
    if (p.tag->data_type != 5) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 488, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (!ctx->base.enc) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 492, __func__), ERR_set_error)((57), (119), ((void *)0));
      return 0;
    }
    if (p.tag->data_size != ctx->taglen) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 496, __func__), ERR_set_error)((57), (118), ((void *)0));
      return 0;
    }
    memcpy(p.tag->data, ctx->tag, ctx->taglen);
  }
  return 1;
}

c_fn static int aes_ocb_cipher(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_AES_OCB_CTX * ctx = (PROV_AES_OCB_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  if (in == ((void *)0))
    return aes_ocb_block_final(vctx, out, outl, outsize);
  if (out == ((void *)0))
    return aes_ocb_block_update(vctx, out, outl, outsize, in, inl);
  if (outsize < inl) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 525, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (!ctx->key_set || !update_iv(ctx)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 538, __func__), ERR_set_error)((57), (102), ((void *)0));
    return 0;
  }
  if (!aes_generic_ocb_cipher(ctx, in, out, inl)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ocb.c", 543, __func__), ERR_set_error)((57), (102), ((void *)0));
    return 0;
  }
  *outl = inl;
  return 1;
}

c_proto static int aes_256_ocb_get_params(OSSL_PARAM * arg0);

c_fn static int aes_256_ocb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65539, (1 | 2), 256, 128, 12 * 8);
}

c_proto static void * aes_256_ocb_newctx(void * arg0);

c_fn static void * aes_256_ocb_newctx(void * provctx) {
  return aes_ocb_newctx(provctx, 256, 128, 12 * 8, 65539, (1 | 2));
}

c_global const OSSL_DISPATCH ossl_aes256ocb_functions[15] = {
  { 1, (void (*)(void))aes_256_ocb_newctx }, { 2, (void (*)(void))aes_ocb_einit }, { 3, (void (*)(void))aes_ocb_dinit }, { 4, (void (*)(void))aes_ocb_block_update }, { 5, (void (*)(void))aes_ocb_block_final }, { 6, (void (*)(void))aes_ocb_cipher }, { 7, (void (*)(void))aes_ocb_freectx }, { 8, (void (*)(void))aes_ocb_dupctx },
  { 9, (void (*)(void))aes_256_ocb_get_params }, { 10, (void (*)(void))aes_ocb_get_ctx_params }, { 11, (void (*)(void))aes_ocb_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))cipher_ocb_gettable_ctx_params }, { 14, (void (*)(void))cipher_ocb_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int aes_192_ocb_get_params(OSSL_PARAM * arg0);

c_fn static int aes_192_ocb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65539, (1 | 2), 192, 128, 12 * 8);
}

c_proto static void * aes_192_ocb_newctx(void * arg0);

c_fn static void * aes_192_ocb_newctx(void * provctx) {
  return aes_ocb_newctx(provctx, 192, 128, 12 * 8, 65539, (1 | 2));
}

c_global const OSSL_DISPATCH ossl_aes192ocb_functions[15] = {
  { 1, (void (*)(void))aes_192_ocb_newctx }, { 2, (void (*)(void))aes_ocb_einit }, { 3, (void (*)(void))aes_ocb_dinit }, { 4, (void (*)(void))aes_ocb_block_update }, { 5, (void (*)(void))aes_ocb_block_final }, { 6, (void (*)(void))aes_ocb_cipher }, { 7, (void (*)(void))aes_ocb_freectx }, { 8, (void (*)(void))aes_ocb_dupctx },
  { 9, (void (*)(void))aes_192_ocb_get_params }, { 10, (void (*)(void))aes_ocb_get_ctx_params }, { 11, (void (*)(void))aes_ocb_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))cipher_ocb_gettable_ctx_params }, { 14, (void (*)(void))cipher_ocb_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int aes_128_ocb_get_params(OSSL_PARAM * arg0);

c_fn static int aes_128_ocb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65539, (1 | 2), 128, 128, 12 * 8);
}

c_proto static void * aes_128_ocb_newctx(void * arg0);

c_fn static void * aes_128_ocb_newctx(void * provctx) {
  return aes_ocb_newctx(provctx, 128, 128, 12 * 8, 65539, (1 | 2));
}

c_global const OSSL_DISPATCH ossl_aes128ocb_functions[15] = {
  { 1, (void (*)(void))aes_128_ocb_newctx }, { 2, (void (*)(void))aes_ocb_einit }, { 3, (void (*)(void))aes_ocb_dinit }, { 4, (void (*)(void))aes_ocb_block_update }, { 5, (void (*)(void))aes_ocb_block_final }, { 6, (void (*)(void))aes_ocb_cipher }, { 7, (void (*)(void))aes_ocb_freectx }, { 8, (void (*)(void))aes_ocb_dupctx },
  { 9, (void (*)(void))aes_128_ocb_get_params }, { 10, (void (*)(void))aes_ocb_get_ctx_params }, { 11, (void (*)(void))aes_ocb_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))cipher_ocb_gettable_ctx_params }, { 14, (void (*)(void))cipher_ocb_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAesOcb
