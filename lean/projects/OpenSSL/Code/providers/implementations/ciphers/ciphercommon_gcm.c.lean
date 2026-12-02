import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CiphercommonGcm

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/ciphercommon_gcm.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_uint(OSSL_PARAM * p, unsigned int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_set_octet_string(OSSL_PARAM * p, const void * val, size_t len);

c_proto int OSSL_PARAM_set_octet_string_or_ptr(OSSL_PARAM * p, const void * val, size_t len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_global extern const char *const OSSL_CIPHER_PARAM_aead_ivlen;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_iv_generated;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tag;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_taglen;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_aad;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_aad_pad;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_get_iv_gen;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_iv_fixed;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_set_iv_inv;

c_global extern const char *const OSSL_CIPHER_PARAM_iv;

c_global extern const char *const OSSL_CIPHER_PARAM_ivlen;

c_global extern const char *const OSSL_CIPHER_PARAM_keylen;

c_global extern const char *const OSSL_CIPHER_PARAM_updated_iv;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

c_fwd struct gcm128_context;

c_typedef struct gcm128_context GCM128_CONTEXT;

c_typedef struct {
  uint64_t hi;
  uint64_t lo;
} u128;

c_typedef void (*gcm_init_fn)(u128 *, const uint64_t *);

c_typedef void (*gcm_ghash_fn)(uint64_t *, const u128 *, const uint8_t *, size_t);

c_typedef void (*gcm_gmult_fn)(uint64_t *, const u128 *);

c_struct gcm_funcs_st {
  gcm_init_fn ginit;
  gcm_ghash_fn ghash;
  gcm_gmult_fn gmult;
};

c_struct gcm128_context {
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } Yi;
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } EKi;
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } EK0;
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } len;
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } Xi;
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } H;
  u128 Htable[16];
  struct gcm_funcs_st funcs;
  unsigned int mres;
  unsigned int ares;
  block128_f block;
  void * key;
  unsigned char Xn[48];
};

c_fwd struct prov_gcm_hw_st;

c_typedef struct prov_gcm_hw_st PROV_GCM_HW;

c_struct prov_gcm_ctx_st {
  unsigned int mode;
  size_t keylen;
  size_t ivlen;
  size_t taglen;
  size_t tls_aad_pad_sz;
  size_t tls_aad_len;
  uint64_t tls_enc_records;
  size_t num;
  size_t bufsz;
  uint64_t flags;
  unsigned int iv_state;
  unsigned int enc : 1;
  unsigned int pad : 1;
  unsigned int key_set : 1;
  unsigned int iv_gen_rand : 1;
  unsigned int iv_gen : 1;
  unsigned char iv[128];
  unsigned char buf[16];
  OSSL_LIB_CTX * libctx;
  const PROV_GCM_HW * hw;
  GCM128_CONTEXT gcm;
  ctr128_f ctr;
};

c_typedef struct prov_gcm_ctx_st PROV_GCM_CTX;

c_typedef int (*OSSL_GCM_setkey_fn)(PROV_GCM_CTX *, const unsigned char *, size_t);

c_typedef int (*OSSL_GCM_setiv_fn)(PROV_GCM_CTX *, const unsigned char *, size_t);

c_typedef int (*OSSL_GCM_aadupdate_fn)(PROV_GCM_CTX *, const unsigned char *, size_t);

c_typedef int (*OSSL_GCM_cipherupdate_fn)(PROV_GCM_CTX *, const unsigned char *, size_t, unsigned char *);

c_typedef int (*OSSL_GCM_cipherfinal_fn)(PROV_GCM_CTX *, unsigned char *);

c_typedef int (*OSSL_GCM_oneshot_fn)(PROV_GCM_CTX *, unsigned char *, size_t, const unsigned char *, size_t, unsigned char *, unsigned char *, size_t);

c_struct prov_gcm_hw_st {
  OSSL_GCM_setkey_fn setkey;
  OSSL_GCM_setiv_fn setiv;
  OSSL_GCM_aadupdate_fn aadupdate;
  OSSL_GCM_cipherupdate_fn cipherupdate;
  OSSL_GCM_cipherfinal_fn cipherfinal;
  OSSL_GCM_oneshot_fn oneshot;
};

c_proto int ossl_gcm_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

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
c_global static const OSSL_PARAM ossl_cipher_gcm_get_ctx_params_list[10] = {
  { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("taglen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("iv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("updated-iv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tag")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tlsaadpad")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("tlsivgen")), (5), ((((void *)0))), (0), ((size_t)-1) },
  { (("iv-generated")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_struct ossl_cipher_gcm_get_ctx_params_st {
  OSSL_PARAM * gen;
  OSSL_PARAM * iv;
  OSSL_PARAM * ivgen;
  OSSL_PARAM * ivlen;
  OSSL_PARAM * keylen;
  OSSL_PARAM * pad;
  OSSL_PARAM * tag;
  OSSL_PARAM * taglen;
  OSSL_PARAM * updiv;
};

c_pp "__attribute__((unused))"
c_fn static int ossl_cipher_gcm_get_ctx_params_decoder(const OSSL_PARAM * p, struct ossl_cipher_gcm_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_aead_iv_generated ? 2533 : s == OSSL_CIPHER_PARAM_aead_tag ? 2581 : s == OSSL_CIPHER_PARAM_aead_taglen ? 3816 : s == OSSL_CIPHER_PARAM_aead_tls1_aad_pad ? 3358 : s == OSSL_CIPHER_PARAM_aead_tls1_get_iv_gen ? 3537 : s == OSSL_CIPHER_PARAM_iv ? 3146 : s == OSSL_CIPHER_PARAM_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : s == OSSL_CIPHER_PARAM_updated_iv ? 3138 : -1) {
        default:
          break;
        case 2533:
          goto ossl_cipher_param_aead_iv_generated;
        case 2581:
          goto ossl_cipher_param_aead_tag;
        case 3816:
          goto ossl_cipher_param_aead_taglen;
        case 3358:
          goto ossl_cipher_param_aead_tls1_aad_pad;
        case 3537:
          goto ossl_cipher_param_aead_tls1_get_iv_gen;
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
      case 'f':
        break;
      case 'i':
        switch (s[1]) {
        default:
          break;
        case 'v':
          switch (s[2]) {
          default:
            break;
          case '-':
            if (__builtin_expect(!!(strcmp("generated", s + 3) == 0), 1)) {
              ossl_cipher_param_aead_iv_generated:
              if (__builtin_expect(!!(r->gen != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_gcm.inc", 134, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->gen = (OSSL_PARAM *)p;
            }
          break;
          case 'l':
            if (__builtin_expect(!!(strcmp("en", s + 3) == 0), 1)) {
              ossl_cipher_param_ivlen:
              if (__builtin_expect(!!(r->ivlen != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_gcm.inc", 146, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->ivlen = (OSSL_PARAM *)p;
            }
          break;
          case '\x00':
            ossl_cipher_param_iv:
            if (__builtin_expect(!!(r->iv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_gcm.inc", 157, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_gcm.inc", 170, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_gcm.inc", 194, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->taglen = (OSSL_PARAM *)p;
              }
            break;
            case '\x00':
              ossl_cipher_param_aead_tag:
              if (__builtin_expect(!!(r->tag != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_gcm.inc", 205, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->tag = (OSSL_PARAM *)p;
            }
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
              if (__builtin_expect(!!(strcmp("adpad", s + 4) == 0), 1)) {
                ossl_cipher_param_aead_tls1_aad_pad:
                if (__builtin_expect(!!(r->pad != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_gcm.inc", 226, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->pad = (OSSL_PARAM *)p;
              }
            break;
            case 'i':
              if (__builtin_expect(!!(strcmp("vgen", s + 4) == 0), 1)) {
                ossl_cipher_param_aead_tls1_get_iv_gen:
                if (__builtin_expect(!!(r->ivgen != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_gcm.inc", 238, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->ivgen = (OSSL_PARAM *)p;
              }
            }
          }
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("pdated-iv", s + 1) == 0), 1)) {
          ossl_cipher_param_updated_iv:
          if (__builtin_expect(!!(r->updiv != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_gcm.inc", 253, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->updiv = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ossl_cipher_gcm_set_ctx_params_list[6] = { { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("tag")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tlsaad")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tlsivfixed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tlsivinv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ossl_cipher_gcm_set_ctx_params_st {
  OSSL_PARAM * aad;
  OSSL_PARAM * fixed;
  OSSL_PARAM * inviv;
  OSSL_PARAM * ivlen;
  OSSL_PARAM * tag;
};

c_pp "__attribute__((unused))"
c_fn static int ossl_cipher_gcm_set_ctx_params_decoder(const OSSL_PARAM * p, struct ossl_cipher_gcm_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_aead_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_aead_tag ? 2581 : s == OSSL_CIPHER_PARAM_aead_tls1_aad ? 3823 : s == OSSL_CIPHER_PARAM_aead_tls1_iv_fixed ? 3127 : s == OSSL_CIPHER_PARAM_aead_tls1_set_iv_inv ? 3546 : -1) {
        default:
          break;
        case 3935:
          goto ossl_cipher_param_aead_ivlen;
        case 2581:
          goto ossl_cipher_param_aead_tag;
        case 3823:
          goto ossl_cipher_param_aead_tls1_aad;
        case 3127:
          goto ossl_cipher_param_aead_tls1_iv_fixed;
        case 3546:
          goto ossl_cipher_param_aead_tls1_set_iv_inv;
        }
      switch (s[0]) {
      default:
        break;
      case 'i':
        if (__builtin_expect(!!(strcmp("vlen", s + 1) == 0), 1)) {
          ossl_cipher_param_aead_ivlen:
          if (__builtin_expect(!!(r->ivlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_gcm.inc", 325, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
          if (__builtin_expect(!!(strcmp("g", s + 2) == 0), 1)) {
            ossl_cipher_param_aead_tag:
            if (__builtin_expect(!!(r->tag != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_gcm.inc", 341, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_gcm.inc", 361, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->aad = (OSSL_PARAM *)p;
              }
            break;
            case 'i':
              switch (s[4]) {
              default:
                break;
              case 'v':
                switch (s[5]) {
                default:
                  break;
                case 'f':
                  if (__builtin_expect(!!(strcmp("ixed", s + 6) == 0), 1)) {
                    ossl_cipher_param_aead_tls1_iv_fixed:
                    if (__builtin_expect(!!(r->fixed != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_gcm.inc", 381, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->fixed = (OSSL_PARAM *)p;
                  }
                break;
                case 'i':
                  if (__builtin_expect(!!(strcmp("nv", s + 6) == 0), 1)) {
                    ossl_cipher_param_aead_tls1_set_iv_inv:
                    if (__builtin_expect(!!(r->inviv != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_gcm.inc", 393, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->inviv = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      }
    }
  return 1;
}

c_proto static int gcm_tls_init(PROV_GCM_CTX * dat, unsigned char * aad, size_t aad_len);

c_proto static int gcm_tls_iv_set_fixed(PROV_GCM_CTX * ctx, unsigned char * iv, size_t len);

c_proto static int gcm_tls_cipher(PROV_GCM_CTX * ctx, unsigned char * out, size_t * padlen, const unsigned char * in, size_t len);

c_proto static int gcm_cipher_internal(PROV_GCM_CTX * ctx, unsigned char * out, size_t * padlen, const unsigned char * in, size_t len);

c_proto static int on_preupdate_generate_iv(PROV_GCM_CTX * ctx);

c_fn void ossl_gcm_initctx(void * provctx, PROV_GCM_CTX * ctx, size_t keybits, const PROV_GCM_HW * hw) {
  ctx->pad = 1;
  ctx->mode = 6;
  ctx->taglen = ((size_t)-1);
  ctx->tls_aad_len = ((size_t)-1);
  ctx->ivlen = (4 + 8);
  ctx->keylen = keybits / 8;
  ctx->hw = hw;
  ctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
}

c_fn static int gcm_init(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params, int enc) {
  PROV_GCM_CTX * ctx = (PROV_GCM_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  ctx->enc = enc;
  if (iv != ((void *)0)) {
    if (ivlen == 0 || ivlen > (sizeof((ctx->iv)))) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 73, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
    ctx->iv_gen_rand = 0;
    ctx->ivlen = ivlen;
    memcpy(ctx->iv, iv, ivlen);
    ctx->iv_state = 1;
  }
  if (key != ((void *)0)) {
    if (keylen != ctx->keylen) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 84, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
    if (!ctx->hw->setkey(ctx, key, ctx->keylen))
      return 0;
    ctx->tls_enc_records = 0;
  }
  return ossl_gcm_set_ctx_params(ctx, params);
}

c_fn int ossl_gcm_einit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return gcm_init(vctx, key, keylen, iv, ivlen, params, 1);
}

c_fn int ossl_gcm_dinit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return gcm_init(vctx, key, keylen, iv, ivlen, params, 0);
}

c_fn static void ctr64_inc(unsigned char * counter) {
  int n = 8;
  unsigned char c;
  do {
    .-n;
    c = counter[n];
    ++c;
    counter[n] = c;
    if (c > 0)
      return;
  } while (n > 0);
}

c_fn static int getivgen(PROV_GCM_CTX * ctx, unsigned char * out, size_t olen) {
  if (!ctx->iv_gen || !ctx->key_set || !ctx->hw->setiv(ctx, ctx->iv, ctx->ivlen))
    return 0;
  if (olen == 0 || olen > ctx->ivlen)
    olen = ctx->ivlen;
  memcpy(out, ctx->iv + ctx->ivlen - olen, olen);
  ctr64_inc(ctx->iv + ctx->ivlen - 8);
  ctx->iv_state = 2;
  return 1;
}

c_fn static int setivinv(PROV_GCM_CTX * ctx, unsigned char * in, size_t inl) {
  if (!ctx->iv_gen || !ctx->key_set || ctx->enc)
    return 0;
  if (inl == 0 || inl > ctx->ivlen)
    return 0;
  memcpy(ctx->iv + ctx->ivlen - inl, in, inl);
  if (!ctx->hw->setiv(ctx, ctx->iv, ctx->ivlen))
    return 0;
  ctx->iv_state = 2;
  return 1;
}

c_fn const OSSL_PARAM * ossl_gcm_gettable_ctx_params(void * cctx, void * provctx) {
  return ossl_cipher_gcm_get_ctx_params_list;
}

c_fn int ossl_gcm_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  PROV_GCM_CTX * ctx = (PROV_GCM_CTX *)vctx;
  size_t sz;
  struct ossl_cipher_gcm_get_ctx_params_st p;
  if (ctx == ((void *)0) || !ossl_cipher_gcm_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.ivlen != ((void *)0) && !OSSL_PARAM_set_size_t(p.ivlen, ctx->ivlen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 175, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.keylen != ((void *)0) && !OSSL_PARAM_set_size_t(p.keylen, ctx->keylen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 180, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.taglen != ((void *)0)) {
    size_t taglen = (ctx->taglen != ((size_t)-1)) ? ctx->taglen : 16;
    if (!OSSL_PARAM_set_size_t(p.taglen, taglen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 188, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
  }
  if (p.iv != ((void *)0)) {
    if (!on_preupdate_generate_iv(ctx))
      return 0;
    if (p.iv->data != ((void *)0) && ctx->ivlen > p.iv->data_size) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 201, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
    if (!OSSL_PARAM_set_octet_string_or_ptr(p.iv, ctx->iv, ctx->ivlen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 205, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
  }
  if (p.updiv != ((void *)0)) {
    if (!on_preupdate_generate_iv(ctx))
      return 0;
    if (p.updiv->data != ((void *)0) && ctx->ivlen > p.updiv->data_size) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 213, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
    if (!OSSL_PARAM_set_octet_string_or_ptr(p.updiv, ctx->iv, ctx->ivlen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 217, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
  }
  if (p.pad != ((void *)0) && !OSSL_PARAM_set_size_t(p.pad, ctx->tls_aad_pad_sz)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 223, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.tag != ((void *)0)) {
    if (!ctx->enc || ctx->taglen == ((size_t)-1)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 229, __func__), ERR_set_error)((57), (119), ((void *)0));
      return 0;
    }
    if (p.tag->data == ((void *)0)) {
      sz = ctx->taglen;
    } else {
      sz = p.tag->data_size;
      if (sz > 16 || sz == 0) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 238, __func__), ERR_set_error)((57), (110), ((void *)0));
        return 0;
      }
    }
    if (!OSSL_PARAM_set_octet_string(p.tag, ctx->buf, sz)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 244, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
  }
  if (p.ivgen != ((void *)0))
    if (p.ivgen->data == ((void *)0) || p.ivgen->data_type != 5 || !getivgen(ctx, p.ivgen->data, p.ivgen->data_size))
      return 0;
  if (p.gen != ((void *)0) && !OSSL_PARAM_set_uint(p.gen, ctx->iv_gen_rand))
    return 0;
  if (!1)
    return 0;
  return 1;
}

c_fn const OSSL_PARAM * ossl_gcm_settable_ctx_params(void * cctx, void * provctx) {
  return ossl_cipher_gcm_set_ctx_params_list;
}

c_fn int ossl_gcm_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_GCM_CTX * ctx = (PROV_GCM_CTX *)vctx;
  size_t sz;
  void * vp;
  struct ossl_cipher_gcm_set_ctx_params_st p;
  if (ctx == ((void *)0) || !ossl_cipher_gcm_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.tag != ((void *)0)) {
    vp = ctx->buf;
    if (!OSSL_PARAM_get_octet_string(p.tag, &vp, 16, &sz)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 291, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (ctx->enc) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 295, __func__), ERR_set_error)((57), (120), ((void *)0));
      return 0;
    }
    if (sz == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 299, __func__), ERR_set_error)((57), (110), ((void *)0));
      return 0;
    }
    ctx->taglen = sz;
  }
  if (p.ivlen != ((void *)0)) {
    if (!OSSL_PARAM_get_size_t(p.ivlen, &sz)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 307, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (sz == 0 || sz > (sizeof((ctx->iv)))) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 311, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
    if (ctx->ivlen != sz) {
      if (ctx->iv_state != 0)
        ctx->iv_state = 3;
      ctx->ivlen = sz;
    }
  }
  if (p.aad != ((void *)0)) {
    if (p.aad->data_type != 5) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 324, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    sz = gcm_tls_init(ctx, p.aad->data, p.aad->data_size);
    if (sz == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 329, __func__), ERR_set_error)((57), (108), ((void *)0));
      return 0;
    }
    ctx->tls_aad_pad_sz = sz;
  }
  if (p.fixed != ((void *)0)) {
    if (p.fixed->data_type != 5) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 337, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (gcm_tls_iv_set_fixed(ctx, p.fixed->data, p.fixed->data_size) == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 341, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
  }
  if (p.inviv != ((void *)0))
    if (p.inviv->data == ((void *)0) || p.inviv->data_type != 5 || !setivinv(ctx, p.inviv->data, p.inviv->data_size))
      return 0;
  return 1;
}

c_fn int ossl_gcm_stream_update(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_GCM_CTX * ctx = (PROV_GCM_CTX *)vctx;
  if (inl == 0) {
    *outl = 0;
    return 1;
  }
  if (in == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 366, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (outsize < inl) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 371, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (gcm_cipher_internal(ctx, out, outl, in, inl) <= 0)
    return 0;
  return 1;
}

c_fn int ossl_gcm_stream_final(void * vctx, unsigned char * out, size_t * outl, size_t outsize) {
  PROV_GCM_CTX * ctx = (PROV_GCM_CTX *)vctx;
  int i;
  if (!ossl_prov_is_running())
    return 0;
  i = gcm_cipher_internal(ctx, out, outl, ((void *)0), 0);
  if (i <= 0)
    return 0;
  *outl = 0;
  return 1;
}

c_fn int ossl_gcm_cipher(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_GCM_CTX * ctx = (PROV_GCM_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  if (outsize < inl) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 407, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (gcm_cipher_internal(ctx, out, outl, in, inl) <= 0)
    return 0;
  *outl = inl;
  return 1;
}

c_fn static int gcm_iv_generate(PROV_GCM_CTX * ctx, int offset) {
  int sz = (int)(ctx->ivlen - offset);
  if (sz <= 0 || ctx->ivlen < 12)
    return 0;
  if (RAND_bytes_ex(ctx->libctx, ctx->iv + offset, sz, 0) <= 0)
    return 0;
  ctx->iv_state = 1;
  ctx->iv_gen_rand = 1;
  return 1;
}

c_fn static int on_preupdate_generate_iv(PROV_GCM_CTX * ctx) {
  if (ctx->iv_state == 0) {
    if (ctx->tls_aad_len != ((size_t)-1))
      return 0;
    if (!ctx->enc || !gcm_iv_generate(ctx, 0))
      return 0;
  }
  return 1;
}

c_fn static int gcm_cipher_internal(PROV_GCM_CTX * ctx, unsigned char * out, size_t * padlen, const unsigned char * in, size_t len) {
  size_t olen = 0;
  int rv = 0;
  const PROV_GCM_HW * hw = ctx->hw;
  if (ctx->tls_aad_len != ((size_t)-1))
    return gcm_tls_cipher(ctx, out, padlen, in, len);
  if (ctx->key_set == 0 || ctx->iv_state == 3) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 470, __func__), ERR_set_error)((57), (102), ((void *)0));
    goto err;
  }
  if (ctx->iv_state == 0) {
    if (ctx->enc == 0 || gcm_iv_generate(ctx, 0) == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 482, __func__), ERR_set_error)((57), (102), ((void *)0));
      goto err;
    }
  }
  if (ctx->iv_state == 1) {
    if (hw->setiv(ctx, ctx->iv, ctx->ivlen) == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 489, __func__), ERR_set_error)((57), (102), ((void *)0));
      goto err;
    }
    ctx->iv_state = 2;
  }
  if (in != ((void *)0)) {
    if (out == ((void *)0)) {
      int rv_aad = hw->aadupdate(ctx, in, len);
      if (rv_aad == -2) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 501, __func__), ERR_set_error)((57), (240), ((void *)0));
        goto err;
      }
      if (rv_aad <= 0) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 505, __func__), ERR_set_error)((57), (102), ((void *)0));
        goto err;
      }
    } else {
      if (hw->cipherupdate(ctx, in, len, out) == 0) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 511, __func__), ERR_set_error)((57), (102), ((void *)0));
        goto err;
      }
    }
  } else {
    if (!ctx->enc && ctx->taglen == ((size_t)-1)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 518, __func__), ERR_set_error)((57), (119), ((void *)0));
      goto err;
    }
    if (hw->cipherfinal(ctx, ctx->buf) == 0) {
      if (ctx->enc == 0)
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 523, __func__), ERR_set_error)((57), (100), ((void *)0));
      else
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 525, __func__), ERR_set_error)((57), (102), ((void *)0));
      goto err;
    }
    ctx->iv_state = 3;
    goto finish;
  }
  olen = len;
  finish:
  rv = 1;
  err:
  *padlen = olen;
  return rv;
}

c_fn static int gcm_tls_init(PROV_GCM_CTX * dat, unsigned char * aad, size_t aad_len) {
  unsigned char * buf;
  size_t len;
  if (!ossl_prov_is_running() || aad_len != 13)
    return 0;
  buf = dat->buf;
  memcpy(buf, aad, aad_len);
  dat->tls_aad_len = aad_len;
  len = buf[aad_len - 2] << 8 | buf[aad_len - 1];
  if (len < 8)
    return 0;
  len -= 8;
  if (!dat->enc) {
    if (len < 16)
      return 0;
    len -= 16;
  }
  buf[aad_len - 2] = (unsigned char)(len >> 8);
  buf[aad_len - 1] = (unsigned char)(len & 255);
  return 16;
}

c_fn static int gcm_tls_iv_set_fixed(PROV_GCM_CTX * ctx, unsigned char * iv, size_t len) {
  if (len == (size_t)-1) {
    memcpy(ctx->iv, iv, ctx->ivlen);
    ctx->iv_gen_rand = 0;
    ctx->iv_gen = 1;
    ctx->iv_state = 1;
    return 1;
  }
  if (len < 4 || len > ctx->ivlen || (ctx->ivlen - len) < 8)
    return 0;
  if (len > 0)
    memcpy(ctx->iv, iv, len);
  if (ctx->enc) {
    if (RAND_bytes_ex(ctx->libctx, ctx->iv + len, ctx->ivlen - len, 0) <= 0)
      return 0;
    ctx->iv_gen_rand = 1;
  }
  ctx->iv_gen = 1;
  ctx->iv_state = 1;
  return 1;
}

c_fn static int gcm_tls_cipher(PROV_GCM_CTX * ctx, unsigned char * out, size_t * padlen, const unsigned char * in, size_t len) {
  int rv = 0;
  size_t arg = 8;
  size_t plen = 0;
  unsigned char * tag = ((void *)0);
  if (ossl_prov_is_running() == 0 || ctx->key_set == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 613, __func__), ERR_set_error)((57), (102), ((void *)0));
    goto err;
  }
  if (out != in || len < (8 + 16)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 619, __func__), ERR_set_error)((57), (102), ((void *)0));
    goto err;
  }
  if (ctx->enc && ++ctx->tls_enc_records == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 630, __func__), ERR_set_error)((57), (126), ((void *)0));
    goto err;
  }
  if (ctx->enc) {
    if (getivgen(ctx, out, arg) == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 640, __func__), ERR_set_error)((57), (102), ((void *)0));
      goto err;
    }
  } else {
    if (setivinv(ctx, out, arg) == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 645, __func__), ERR_set_error)((57), (102), ((void *)0));
      goto err;
    }
  }
  in += 8;
  out += 8;
  len -= 8 + 16;
  tag = ctx->enc ? out + len : (unsigned char *)in + len;
  if (!ctx->hw->oneshot(ctx, ctx->buf, ctx->tls_aad_len, in, len, out, tag, 16)) {
    if (!ctx->enc)
      OPENSSL_cleanse(out, len);
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_gcm.c", 660, __func__), ERR_set_error)((57), (102), ((void *)0));
    goto err;
  }
  if (ctx->enc)
    plen = len + 8 + 16;
  else
    plen = len;
  rv = 1;
  err:
  ctx->iv_state = 3;
  ctx->tls_aad_len = ((size_t)-1);
  *padlen = plen;
  return rv;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CiphercommonGcm
