import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/ciphercommon_ccm.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_set_octet_string_or_ptr(OSSL_PARAM * p, const void * val, size_t len);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_global extern const char *const OSSL_CIPHER_PARAM_aead_ivlen;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tag;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_taglen;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_aad;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_aad_pad;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_iv_fixed;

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

c_typedef void (*ccm128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *, unsigned char *);

c_fwd struct ccm128_context;

c_typedef struct ccm128_context CCM128_CONTEXT;

c_struct ccm128_context {
  union {
    uint64_t u[2];
    uint8_t c[16];
  } nonce;
  union {
    uint64_t u[2];
    uint8_t c[16];
  } cmac;
  uint64_t blocks;
  block128_f block;
  void * key;
};

c_fwd struct prov_ccm_hw_st;

c_typedef struct prov_ccm_hw_st PROV_CCM_HW;

c_struct prov_ccm_st {
  unsigned int enc : 1;
  unsigned int key_set : 1;
  unsigned int iv_set : 1;
  unsigned int tag_set : 1;
  unsigned int len_set : 1;
  size_t l;
  size_t m;
  size_t keylen;
  size_t tls_aad_len;
  size_t tls_aad_pad_sz;
  unsigned char iv[16];
  unsigned char buf[16];
  CCM128_CONTEXT ccm_ctx;
  ccm128_f str;
  const PROV_CCM_HW * hw;
};

c_typedef struct prov_ccm_st PROV_CCM_CTX;

c_typedef int (*OSSL_CCM_setkey_fn)(PROV_CCM_CTX *, const unsigned char *, size_t);

c_typedef int (*OSSL_CCM_setiv_fn)(PROV_CCM_CTX *, const unsigned char *, size_t, size_t);

c_typedef int (*OSSL_CCM_setaad_fn)(PROV_CCM_CTX *, const unsigned char *, size_t);

c_typedef int (*OSSL_CCM_auth_encrypt_fn)(PROV_CCM_CTX *, const unsigned char *, unsigned char *, size_t, unsigned char *, size_t);

c_typedef int (*OSSL_CCM_auth_decrypt_fn)(PROV_CCM_CTX *, const unsigned char *, unsigned char *, size_t, unsigned char *, size_t);

c_typedef int (*OSSL_CCM_gettag_fn)(PROV_CCM_CTX *, unsigned char *, size_t);

c_struct prov_ccm_hw_st {
  OSSL_CCM_setkey_fn setkey;
  OSSL_CCM_setiv_fn setiv;
  OSSL_CCM_setaad_fn setaad;
  OSSL_CCM_auth_encrypt_fn auth_encrypt;
  OSSL_CCM_auth_decrypt_fn auth_decrypt;
  OSSL_CCM_gettag_fn gettag;
};

c_proto int ossl_ccm_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto int ossl_ccm_stream_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto int ossl_prov_is_running(void);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ossl_cipher_ccm_set_ctx_params_list[5] = { { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("tag")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tlsaad")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tlsivfixed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ossl_cipher_ccm_set_ctx_params_st {
  OSSL_PARAM * aad;
  OSSL_PARAM * fixed;
  OSSL_PARAM * ivlen;
  OSSL_PARAM * tag;
};

c_pp "__attribute__((unused))"
c_fn static int ossl_cipher_ccm_set_ctx_params_decoder(const OSSL_PARAM * p, struct ossl_cipher_ccm_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_aead_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_aead_tag ? 2581 : s == OSSL_CIPHER_PARAM_aead_tls1_aad ? 3823 : s == OSSL_CIPHER_PARAM_aead_tls1_iv_fixed ? 3127 : -1) {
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
        }
      switch (s[0]) {
      default:
        break;
      case 'i':
        if (__builtin_expect(!!(strcmp("vlen", s + 1) == 0), 1)) {
          ossl_cipher_param_aead_ivlen:
          if (__builtin_expect(!!(r->ivlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_ccm.inc", 74, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_ccm.inc", 90, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_ccm.inc", 110, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->aad = (OSSL_PARAM *)p;
              }
            break;
            case 'i':
              if (__builtin_expect(!!(strcmp("vfixed", s + 4) == 0), 1)) {
                ossl_cipher_param_aead_tls1_iv_fixed:
                if (__builtin_expect(!!(r->fixed != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_ccm.inc", 122, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ossl_cipher_ccm_get_ctx_params_list[8] = { { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("taglen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("iv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("updated-iv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tag")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tlsaadpad")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ossl_cipher_ccm_get_ctx_params_st {
  OSSL_PARAM * iv;
  OSSL_PARAM * ivlen;
  OSSL_PARAM * keylen;
  OSSL_PARAM * pad;
  OSSL_PARAM * tag;
  OSSL_PARAM * taglen;
  OSSL_PARAM * updiv;
};

c_pp "__attribute__((unused))"
c_fn static int ossl_cipher_ccm_get_ctx_params_decoder(const OSSL_PARAM * p, struct ossl_cipher_ccm_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_aead_tag ? 2581 : s == OSSL_CIPHER_PARAM_aead_taglen ? 3816 : s == OSSL_CIPHER_PARAM_aead_tls1_aad_pad ? 3358 : s == OSSL_CIPHER_PARAM_iv ? 3146 : s == OSSL_CIPHER_PARAM_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : s == OSSL_CIPHER_PARAM_updated_iv ? 3138 : -1) {
        default:
          break;
        case 2581:
          goto ossl_cipher_param_aead_tag;
        case 3816:
          goto ossl_cipher_param_aead_taglen;
        case 3358:
          goto ossl_cipher_param_aead_tls1_aad_pad;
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
          case 'l':
            if (__builtin_expect(!!(strcmp("en", s + 3) == 0), 1)) {
              ossl_cipher_param_ivlen:
              if (__builtin_expect(!!(r->ivlen != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_ccm.inc", 235, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->ivlen = (OSSL_PARAM *)p;
            }
          break;
          case '\x00':
            ossl_cipher_param_iv:
            if (__builtin_expect(!!(r->iv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_ccm.inc", 246, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_ccm.inc", 259, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_ccm.inc", 283, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->taglen = (OSSL_PARAM *)p;
              }
            break;
            case '\x00':
              ossl_cipher_param_aead_tag:
              if (__builtin_expect(!!(r->tag != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_ccm.inc", 294, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_ccm.inc", 307, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pad = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("pdated-iv", s + 1) == 0), 1)) {
          ossl_cipher_param_updated_iv:
          if (__builtin_expect(!!(r->updiv != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon_ccm.inc", 320, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->updiv = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static int ccm_cipher_internal(PROV_CCM_CTX * ctx, unsigned char * out, size_t * padlen, const unsigned char * in, size_t len);

c_fn static int ccm_tls_init(PROV_CCM_CTX * ctx, unsigned char * aad, size_t alen) {
  size_t len;
  if (!ossl_prov_is_running() || alen != 13)
    return 0;
  memcpy(ctx->buf, aad, alen);
  ctx->tls_aad_len = alen;
  len = ctx->buf[alen - 2] << 8 | ctx->buf[alen - 1];
  if (len < 8)
    return 0;
  len -= 8;
  if (!ctx->enc) {
    if (len < ctx->m)
      return 0;
    len -= ctx->m;
  }
  ctx->buf[alen - 2] = (unsigned char)(len >> 8);
  ctx->buf[alen - 1] = (unsigned char)(len & 255);
  return (int)ctx->m;
}

c_fn static int ccm_tls_iv_set_fixed(PROV_CCM_CTX * ctx, unsigned char * fixed, size_t flen) {
  if (flen != 4)
    return 0;
  memcpy(ctx->iv, fixed, flen);
  return 1;
}

c_fn static size_t ccm_get_ivlen(PROV_CCM_CTX * ctx) {
  return 15 - ctx->l;
}

c_fn const OSSL_PARAM * ossl_ccm_settable_ctx_params(void * cctx, void * provctx) {
  return ossl_cipher_ccm_set_ctx_params_list;
}

c_fn int ossl_ccm_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_CCM_CTX * ctx = (PROV_CCM_CTX *)vctx;
  size_t sz;
  size_t ivlen;
  struct ossl_cipher_ccm_set_ctx_params_st p;
  if (ctx == ((void *)0) || !ossl_cipher_ccm_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.tag != ((void *)0)) {
    if (p.tag->data_type != 5) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 87, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if ((p.tag->data_size & 1) || (p.tag->data_size < 4) || p.tag->data_size > 16) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 91, __func__), ERR_set_error)((57), (118), ((void *)0));
      return 0;
    }
    if (p.tag->data != ((void *)0)) {
      if (ctx->enc) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 97, __func__), ERR_set_error)((57), (120), ((void *)0));
        return 0;
      }
      memcpy(ctx->buf, p.tag->data, p.tag->data_size);
      ctx->tag_set = 1;
    }
    ctx->m = p.tag->data_size;
  }
  if (p.ivlen != ((void *)0)) {
    if (!OSSL_PARAM_get_size_t(p.ivlen, &sz)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 108, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    ivlen = 15 - sz;
    if (ivlen < 2 || ivlen > 8) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 113, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
    if (ctx->l != ivlen) {
      ctx->l = ivlen;
      ctx->iv_set = 0;
    }
  }
  if (p.aad != ((void *)0)) {
    if (p.aad->data_type != 5) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 124, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    sz = ccm_tls_init(ctx, p.aad->data, p.aad->data_size);
    if (sz == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 129, __func__), ERR_set_error)((57), (115), ((void *)0));
      return 0;
    }
    ctx->tls_aad_pad_sz = sz;
  }
  if (p.fixed != ((void *)0)) {
    if (p.fixed->data_type != 5) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 137, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (ccm_tls_iv_set_fixed(ctx, p.fixed->data, p.fixed->data_size) == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 141, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn const OSSL_PARAM * ossl_ccm_gettable_ctx_params(void * cctx, void * provctx) {
  return ossl_cipher_ccm_get_ctx_params_list;
}

c_fn int ossl_ccm_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  PROV_CCM_CTX * ctx = (PROV_CCM_CTX *)vctx;
  struct ossl_cipher_ccm_get_ctx_params_st p;
  if (ctx == ((void *)0) || !ossl_cipher_ccm_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.ivlen != ((void *)0) && !OSSL_PARAM_set_size_t(p.ivlen, ccm_get_ivlen(ctx))) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 163, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.taglen != ((void *)0) && !OSSL_PARAM_set_size_t(p.taglen, ctx->m)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 168, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.iv != ((void *)0)) {
    if (ccm_get_ivlen(ctx) > p.iv->data_size) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 174, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
    if (!OSSL_PARAM_set_octet_string_or_ptr(p.iv, ctx->iv, ccm_get_ivlen(ctx))) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 178, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
  }
  if (p.updiv != ((void *)0)) {
    if (ccm_get_ivlen(ctx) > p.updiv->data_size) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 185, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
    if (!OSSL_PARAM_set_octet_string_or_ptr(p.updiv, ctx->iv, ccm_get_ivlen(ctx))) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 189, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
  }
  if (p.keylen != ((void *)0) && !OSSL_PARAM_set_size_t(p.keylen, ctx->keylen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 195, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.pad != ((void *)0) && !OSSL_PARAM_set_size_t(p.pad, ctx->tls_aad_pad_sz)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 200, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.tag != ((void *)0)) {
    if (!ctx->enc || !ctx->tag_set) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 206, __func__), ERR_set_error)((57), (119), ((void *)0));
      return 0;
    }
    if (p.tag->data_type != 5) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 210, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
    if (!ctx->hw->gettag(ctx, p.tag->data, p.tag->data_size))
      return 0;
  }
  return 1;
}

c_fn static int ccm_init(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params, int enc) {
  PROV_CCM_CTX * ctx = (PROV_CCM_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  ctx->enc = enc;
  if (iv != ((void *)0)) {
    if (ivlen != ccm_get_ivlen(ctx)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 233, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
    memcpy(ctx->iv, iv, ivlen);
    ctx->iv_set = 1;
  }
  if (key != ((void *)0)) {
    if (keylen != ctx->keylen) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 241, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
    if (!ctx->hw->setkey(ctx, key, keylen))
      return 0;
  }
  return ossl_ccm_set_ctx_params(ctx, params);
}

c_fn int ossl_ccm_einit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return ccm_init(vctx, key, keylen, iv, ivlen, params, 1);
}

c_fn int ossl_ccm_dinit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return ccm_init(vctx, key, keylen, iv, ivlen, params, 0);
}

c_fn int ossl_ccm_stream_update(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_CCM_CTX * ctx = (PROV_CCM_CTX *)vctx;
  if (in == ((void *)0) && out != ((void *)0) && inl != 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 272, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (outsize < inl) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 277, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (!ccm_cipher_internal(ctx, out, outl, in, inl)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 282, __func__), ERR_set_error)((57), (102), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int ossl_ccm_stream_final(void * vctx, unsigned char * out, size_t * outl, size_t outsize) {
  PROV_CCM_CTX * ctx = (PROV_CCM_CTX *)vctx;
  unsigned char dummy_in = 0;
  unsigned char dummy_out = 0;
  if (!ossl_prov_is_running())
    return 0;
  if (!ctx->key_set || (ctx->iv_set && (!ctx->enc || !ctx->tag_set) && ccm_cipher_internal(ctx, &dummy_out, outl, &dummy_in, 0) <= 0))
    return 0;
  *outl = 0;
  return 1;
}

c_fn int ossl_ccm_cipher(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_CCM_CTX * ctx = (PROV_CCM_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  if (in == ((void *)0))
    return ossl_ccm_stream_final(vctx, out, outl, outsize);
  if (outsize < inl) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 323, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (ccm_cipher_internal(ctx, out, outl, in, inl) <= 0)
    return 0;
  *outl = inl;
  return 1;
}

c_fn static int ccm_set_iv(PROV_CCM_CTX * ctx, size_t mlen) {
  const PROV_CCM_HW * hw = ctx->hw;
  if (!hw->setiv(ctx, ctx->iv, ccm_get_ivlen(ctx), mlen))
    return 0;
  ctx->len_set = 1;
  return 1;
}

c_fn static int ccm_tls_cipher(PROV_CCM_CTX * ctx, unsigned char * out, size_t * padlen, const unsigned char * in, size_t len) {
  int rv = 0;
  size_t olen = 0;
  if (!ossl_prov_is_running())
    goto err;
  if (in == ((void *)0) || out != in || len < 8 + ctx->m)
    goto err;
  if (ctx->enc)
    memcpy(out, ctx->buf, 8);
  memcpy(ctx->iv + 4, in, 8);
  len -= 8 + ctx->m;
  if (!ccm_set_iv(ctx, len))
    goto err;
  if (!ctx->hw->setaad(ctx, ctx->buf, ctx->tls_aad_len))
    goto err;
  in += 8;
  out += 8;
  if (ctx->enc) {
    if (!ctx->hw->auth_encrypt(ctx, in, out, len, out + len, ctx->m))
      goto err;
    olen = len + 8 + ctx->m;
  } else {
    if (!ctx->hw->auth_decrypt(ctx, in, out, len, (unsigned char *)in + len, ctx->m))
      goto err;
    olen = len;
  }
  rv = 1;
  err:
  *padlen = olen;
  return rv;
}

c_fn static int ccm_cipher_internal(PROV_CCM_CTX * ctx, unsigned char * out, size_t * padlen, const unsigned char * in, size_t len) {
  int rv = 0;
  size_t olen = 0;
  const PROV_CCM_HW * hw = ctx->hw;
  if (!ctx->key_set)
    return 0;
  if (ctx->tls_aad_len != ((size_t)-1))
    return ccm_tls_cipher(ctx, out, padlen, in, len);
  if (in == ((void *)0) && out != ((void *)0))
    goto finish;
  if (!ctx->iv_set)
    goto err;
  if (out == ((void *)0)) {
    if (in == ((void *)0)) {
      if (!ccm_set_iv(ctx, len))
        goto err;
    } else {
      if (!ctx->len_set && len)
        goto err;
      if (!hw->setaad(ctx, in, len))
        goto err;
    }
  } else {
    if (!ctx->len_set && !ccm_set_iv(ctx, len))
      goto err;
    if (ctx->enc) {
      if (!hw->auth_encrypt(ctx, in, out, len, ((void *)0), 0))
        goto err;
      ctx->tag_set = 1;
      ctx->iv_set = 0;
      ctx->len_set = 0;
    } else {
      if (!ctx->tag_set) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_ccm.c", 440, __func__), ERR_set_error)((57), (119), ((void *)0));
        goto err;
      }
      if (!hw->auth_decrypt(ctx, in, out, len, ctx->buf, ctx->m))
        goto err;
      ctx->iv_set = 0;
      ctx->tag_set = 0;
      ctx->len_set = 0;
    }
  }
  olen = len;
  finish:
  rv = 1;
  err:
  *padlen = olen;
  return rv;
}

c_fn void ossl_ccm_initctx(PROV_CCM_CTX * ctx, size_t keybits, const PROV_CCM_HW * hw) {
  ctx->keylen = keybits / 8;
  ctx->key_set = 0;
  ctx->iv_set = 0;
  ctx->tag_set = 0;
  ctx->len_set = 0;
  ctx->l = 8;
  ctx->m = 12;
  ctx->tls_aad_len = ((size_t)-1);
  ctx->hw = hw;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcm
