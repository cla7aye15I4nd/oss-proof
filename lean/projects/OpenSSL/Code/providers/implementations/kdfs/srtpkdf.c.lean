import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKdfs.Srtpkdf

open C99

c_tu_begin sourceTU "providers/implementations/kdfs/srtpkdf.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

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

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto BIGNUM * BN_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2bin(const BIGNUM * a, unsigned char * to);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_rshift(BIGNUM * r, const BIGNUM * a, int n);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_uint32(const OSSL_PARAM * p, uint32_t * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kdf_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_kdf_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_freectx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_reset_fn(void *);

c_typedef_fn int OSSL_FUNC_kdf_derive_fn(void *, unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_kdf_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int EVP_CIPHER_is_a(const EVP_CIPHER * cipher, const char * name);

c_proto int EVP_CIPHER_get_key_length(const EVP_CIPHER * cipher);

c_proto int EVP_EncryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_EncryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_EncryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int EVP_CIPHER_CTX_set_padding(EVP_CIPHER_CTX * c, int pad);

c_global extern const char *const OSSL_KDF_PARAM_cipher;

c_global extern const char *const OSSL_KDF_PARAM_key;

c_global extern const char *const OSSL_KDF_PARAM_label;

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_global extern const char *const OSSL_KDF_PARAM_salt;

c_global extern const char *const OSSL_KDF_PARAM_size;

c_global extern const char *const OSSL_KDF_PARAM_srtpkdf_index;

c_global extern const char *const OSSL_KDF_PARAM_srtpkdf_kdr;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto int ossl_prov_is_running(void);

c_typedef struct {
  const EVP_CIPHER * cipher;
  EVP_CIPHER * alloc_cipher;
} PROV_CIPHER;

c_proto int ossl_prov_cipher_load(PROV_CIPHER * pc, const OSSL_PARAM * cipher, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx);

c_proto void ossl_prov_cipher_reset(PROV_CIPHER * pc);

c_proto int ossl_prov_cipher_copy(PROV_CIPHER * dst, const PROV_CIPHER * src);

c_proto const EVP_CIPHER * ossl_prov_cipher_cipher(const PROV_CIPHER * pc);

c_proto int ossl_prov_memdup(const void * src, size_t src_len, unsigned char * * dest, size_t * dest_len);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM srtp_set_ctx_params_list[8] = { { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("cipher")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("salt")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("index")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("kdr")), (2), ((((void *)0))), ((sizeof(uint32_t))), ((size_t)-1) }, { (("label")), (2), ((((void *)0))), ((sizeof(uint32_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct srtp_set_ctx_params_st {
  OSSL_PARAM * cipher;
  OSSL_PARAM * index;
  OSSL_PARAM * kdr;
  OSSL_PARAM * key;
  OSSL_PARAM * label;
  OSSL_PARAM * propq;
  OSSL_PARAM * salt;
};

c_pp "__attribute__((unused))"
c_fn static int srtp_set_ctx_params_decoder(const OSSL_PARAM * p, struct srtp_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_cipher ? 3802 : s == OSSL_KDF_PARAM_key ? 1142 : s == OSSL_KDF_PARAM_label ? 3121 : s == OSSL_KDF_PARAM_properties ? 1599 : s == OSSL_KDF_PARAM_salt ? 4032 : s == OSSL_KDF_PARAM_srtpkdf_index ? 3894 : s == OSSL_KDF_PARAM_srtpkdf_kdr ? 4067 : -1) {
        default:
          break;
        case 3802:
          goto ossl_kdf_param_cipher;
        case 1142:
          goto ossl_kdf_param_key;
        case 3121:
          goto ossl_kdf_param_label;
        case 1599:
          goto ossl_kdf_param_properties;
        case 4032:
          goto ossl_kdf_param_salt;
        case 3894:
          goto ossl_kdf_param_srtpkdf_index;
        case 4067:
          goto ossl_kdf_param_srtpkdf_kdr;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ipher", s + 1) == 0), 1)) {
          ossl_kdf_param_cipher:
          if (__builtin_expect(!!(r->cipher != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/srtpkdf.inc", 89, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cipher = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("ndex", s + 1) == 0), 1)) {
          ossl_kdf_param_srtpkdf_index:
          if (__builtin_expect(!!(r->index != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/srtpkdf.inc", 101, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->index = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        switch (s[1]) {
        default:
          break;
        case 'd':
          if (__builtin_expect(!!(strcmp("r", s + 2) == 0), 1)) {
            ossl_kdf_param_srtpkdf_kdr:
            if (__builtin_expect(!!(r->kdr != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/srtpkdf.inc", 117, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->kdr = (OSSL_PARAM *)p;
          }
        break;
        case 'e':
          if (__builtin_expect(!!(strcmp("y", s + 2) == 0), 1)) {
            ossl_kdf_param_key:
            if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/srtpkdf.inc", 129, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->key = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'l':
        if (__builtin_expect(!!(strcmp("abel", s + 1) == 0), 1)) {
          ossl_kdf_param_label:
          if (__builtin_expect(!!(r->label != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/srtpkdf.inc", 142, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->label = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_kdf_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/srtpkdf.inc", 154, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("alt", s + 1) == 0), 1)) {
          ossl_kdf_param_salt:
          if (__builtin_expect(!!(r->salt != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/srtpkdf.inc", 166, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->salt = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM srtp_get_ctx_params_list[2] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct srtp_get_ctx_params_st {
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int srtp_get_ctx_params_decoder(const OSSL_PARAM * p, struct srtp_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_size ? 2294 : -1) {
        default:
          break;
        case 2294:
          goto ossl_kdf_param_size;
        }
      switch (s[0]) {
      default:
        break;
      case 'f':
        break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_kdf_param_size:
          if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/srtpkdf.inc", 238, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void * kdf_srtpkdf_new(void * arg0);

c_proto static void * kdf_srtpkdf_dup(void * arg0);

c_proto static void kdf_srtpkdf_free(void * arg0);

c_proto static void kdf_srtpkdf_reset(void * arg0);

c_proto static int kdf_srtpkdf_derive(void * arg0, unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static const OSSL_PARAM * kdf_srtpkdf_settable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_srtpkdf_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * kdf_srtpkdf_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_srtpkdf_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int SRTPKDF(OSSL_LIB_CTX * provctx, const EVP_CIPHER * cipher, const uint8_t * mkey, const uint8_t * msalt, const uint8_t * index, size_t index_len, const uint32_t kdr, const uint32_t kdr_n, const uint32_t label, uint8_t * obuffer, const size_t keylen);

c_typedef struct {
  void * provctx;
  PROV_CIPHER cipher;
  unsigned char * key;
  size_t key_len;
  unsigned char * salt;
  size_t salt_len;
  unsigned char * index;
  size_t index_len;
  uint32_t kdr;
  uint32_t kdr_n;
  uint32_t label;
} KDF_SRTPKDF;

c_fn static void * kdf_srtpkdf_new(void * provctx) {
  KDF_SRTPKDF * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kdfs/srtpkdf.c", 82)) != ((void *)0))
    ctx->provctx = provctx;
  return ctx;
}

c_fn static void * kdf_srtpkdf_dup(void * vsrc) {
  const KDF_SRTPKDF * src = (const KDF_SRTPKDF *)vsrc;
  KDF_SRTPKDF * dest;
  dest = kdf_srtpkdf_new(src->provctx);
  if (dest != ((void *)0)) {
    if (!ossl_prov_memdup(src->key, src->key_len, &dest->key, &dest->key_len) || !ossl_prov_memdup(src->salt, src->salt_len, &dest->salt, &dest->salt_len) || !ossl_prov_memdup(src->index, src->index_len, &dest->index, &dest->index_len) || !ossl_prov_cipher_copy(&dest->cipher, &src->cipher))
      goto err;
    dest->kdr = src->kdr;
    dest->kdr_n = src->kdr_n;
    dest->label = src->label;
  }
  return dest;
  err:
  kdf_srtpkdf_free(dest);
  return ((void *)0);
}

c_fn static void kdf_srtpkdf_free(void * vctx) {
  KDF_SRTPKDF * ctx = (KDF_SRTPKDF *)vctx;
  if (ctx != ((void *)0)) {
    kdf_srtpkdf_reset(ctx);
    CRYPTO_free(ctx, "providers/implementations/kdfs/srtpkdf.c", 119);
  }
}

c_fn static void kdf_srtpkdf_reset(void * vctx) {
  KDF_SRTPKDF * ctx = (KDF_SRTPKDF *)vctx;
  void * provctx = ctx->provctx;
  ossl_prov_cipher_reset(&ctx->cipher);
  CRYPTO_clear_free(ctx->key, ctx->key_len, "providers/implementations/kdfs/srtpkdf.c", 129);
  CRYPTO_clear_free(ctx->index, ctx->index_len, "providers/implementations/kdfs/srtpkdf.c", 130);
  CRYPTO_clear_free(ctx->salt, ctx->salt_len, "providers/implementations/kdfs/srtpkdf.c", 131);
  memset(ctx, 0, (sizeof((*ctx))));
  ctx->provctx = provctx;
}

c_fn static int srtpkdf_set_membuf(unsigned char * * dst, size_t * dst_len, const OSSL_PARAM * p) {
  CRYPTO_clear_free(*dst, *dst_len, "providers/implementations/kdfs/srtpkdf.c", 139);
  *dst = ((void *)0);
  *dst_len = 0;
  return OSSL_PARAM_get_octet_string(p, (void * *)dst, 0, dst_len);
}

c_fn static int is_power_of_two(uint32_t x, uint32_t * n) {
  if (x == 0 || (x & (x - 1)) != 0) {
    *n = 0;
    return 0;
  }
  *n = __builtin_ctz(x);
  return 1;
}

c_fn static int kdf_srtpkdf_check_key(KDF_SRTPKDF * ctx) {
  const EVP_CIPHER * cipher = ossl_prov_cipher_cipher(&ctx->cipher);
  if (cipher != ((void *)0)) {
    if (ctx->key == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/srtpkdf.c", 174, __func__), ERR_set_error)((57), (128), ((void *)0));
      return 0;
    }
    if (ctx->key_len != (size_t)EVP_CIPHER_get_key_length(cipher)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/srtpkdf.c", 178, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn static int kdf_srtpkdf_derive(void * vctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  KDF_SRTPKDF * ctx = (KDF_SRTPKDF *)vctx;
  const EVP_CIPHER * cipher;
  OSSL_LIB_CTX * libctx;
  if (!ossl_prov_is_running() || !kdf_srtpkdf_set_ctx_params(ctx, params))
    return 0;
  libctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  cipher = ossl_prov_cipher_cipher(&ctx->cipher);
  if (cipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/srtpkdf.c", 199, __func__), ERR_set_error)((57), (155), ((void *)0));
    return 0;
  }
  if (!kdf_srtpkdf_check_key(ctx))
    return 0;
  if (ctx->salt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/srtpkdf.c", 205, __func__), ERR_set_error)((57), (131), ((void *)0));
    return 0;
  }
  return SRTPKDF(libctx, cipher, ctx->key, ctx->salt, ctx->index, ctx->index_len, ctx->kdr, ctx->kdr_n, ctx->label, key, keylen);
}

c_fn static int kdf_srtpkdf_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct srtp_set_ctx_params_st p;
  KDF_SRTPKDF * ctx = vctx;
  OSSL_LIB_CTX * libctx;
  if (params == ((void *)0))
    return 1;
  if (ctx == ((void *)0) || !srtp_set_ctx_params_decoder(params, &p))
    return 0;
  libctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  if (p.cipher != ((void *)0)) {
    const EVP_CIPHER * cipher = ((void *)0);
    if (!ossl_prov_cipher_load(&ctx->cipher, p.cipher, p.propq, libctx))
      return 0;
    cipher = ossl_prov_cipher_cipher(&ctx->cipher);
    if (cipher == ((void *)0))
      return 0;
    if (!EVP_CIPHER_is_a(cipher, "AES-128-CTR") && !EVP_CIPHER_is_a(cipher, "AES-192-CTR") && !EVP_CIPHER_is_a(cipher, "AES-256-CTR")) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/srtpkdf.c", 238, __func__), ERR_set_error)((57), (260), ((void *)0));
      return 0;
    }
  }
  if (p.key != ((void *)0)) {
    if (!srtpkdf_set_membuf(&ctx->key, &ctx->key_len, p.key))
      return 0;
    if (!kdf_srtpkdf_check_key(ctx))
      return 0;
  }
  if (p.salt != ((void *)0)) {
    if (!srtpkdf_set_membuf(&ctx->salt, &ctx->salt_len, p.salt))
      return 0;
    if (ctx->salt_len < 14) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/srtpkdf.c", 252, __func__), ERR_set_error)((57), (112), ((void *)0));
      return 0;
    }
  }
  if (p.kdr != ((void *)0)) {
    if (!OSSL_PARAM_get_uint32(p.kdr, &ctx->kdr))
      return 0;
    if (ctx->kdr > 0) {
      uint32_t n = 0;
      if (!is_power_of_two(ctx->kdr, &n) || n > 24) {
        (ERR_new(), ERR_set_debug("providers/implementations/kdfs/srtpkdf.c", 264, __func__), ERR_set_error)((57), (256), ((void *)0));
        return 0;
      }
      ctx->kdr_n = n;
    }
  }
  if (p.label != ((void *)0)) {
    if (!OSSL_PARAM_get_uint32(p.label, &ctx->label))
      return 0;
    if (ctx->label > 7) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/srtpkdf.c", 275, __func__), ERR_set_error)((57), (257), ((void *)0));
      return 0;
    }
  }
  if (p.index != ((void *)0)) {
    if (!srtpkdf_set_membuf(&ctx->index, &ctx->index_len, p.index))
      return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * kdf_srtpkdf_settable_ctx_params(void * ctx, void * p_ctx) {
  return srtp_set_ctx_params_list;
}

c_fn static int kdf_srtpkdf_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  struct srtp_get_ctx_params_st p;
  KDF_SRTPKDF * ctx = vctx;
  if (ctx == ((void *)0) || !srtp_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0)) {
    const EVP_CIPHER * cipher = ossl_prov_cipher_cipher(&ctx->cipher);
    size_t sz;
    if (cipher == ((void *)0))
      return 0;
    sz = EVP_CIPHER_get_key_length(cipher);
    if (!OSSL_PARAM_set_size_t(p.size, sz))
      return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * kdf_srtpkdf_gettable_ctx_params(void * ctx, void * p_ctx) {
  return srtp_get_ctx_params_list;
}

c_global const OSSL_DISPATCH ossl_kdf_srtpkdf_functions[10] = {
  { 1, (void (*)(void))kdf_srtpkdf_new }, { 2, (void (*)(void))kdf_srtpkdf_dup }, { 3, (void (*)(void))kdf_srtpkdf_free }, { 4, (void (*)(void))kdf_srtpkdf_reset }, { 5, (void (*)(void))kdf_srtpkdf_derive }, { 8, (void (*)(void))kdf_srtpkdf_settable_ctx_params }, { 11, (void (*)(void))kdf_srtpkdf_set_ctx_params }, { 7, (void (*)(void))kdf_srtpkdf_gettable_ctx_params },
  { 10, (void (*)(void))kdf_srtpkdf_get_ctx_params }, { 0, ((void *)0) }
};

c_fn static _Bool is_srtp(uint32_t label) {
  static const _Bool strp_table[8] = { 1, 1, 1, 0, 0, 0, 1, 1 };
  return strp_table[label];
}

c_fn static int SRTPKDF(OSSL_LIB_CTX * provctx, const EVP_CIPHER * cipher, const uint8_t * mkey, const uint8_t * msalt, const uint8_t * index, size_t idxlen, const uint32_t kdr, const uint32_t kdr_n, const uint32_t label, uint8_t * obuffer, const size_t keylen) {
  EVP_CIPHER_CTX * ctx = ((void *)0);
  int outl;
  int i;
  int index_len = 0;
  int o_len = 0;
  int salt_len = 0;
  uint8_t buf[64];
  uint8_t iv[16];
  uint8_t local_salt[16];
  uint8_t master_salt[16];
  BIGNUM * bn_index = ((void *)0);
  BIGNUM * bn_salt = ((void *)0);
  int ret;
  int iv_len = 16;
  int rv = 0;
  if (obuffer == ((void *)0) || keylen > 2147483647)
    return rv;
  switch (label) {
  case 0:
  case 3:
  case 6:
    o_len = EVP_CIPHER_get_key_length(cipher);
  break;
  case 1:
    o_len = 20;
  break;
  case 4:
    o_len = 20;
  break;
  case 2:
  case 7:
    o_len = 14;
  break;
  case 5:
    o_len = 14;
  break;
  default:
    return rv;
  }
  if (o_len > (int)keylen)
    return rv;
  salt_len = 14;
  memset(iv, 0, 16);
  memset(master_salt, 0, (sizeof((master_salt))));
  memcpy(master_salt, msalt, salt_len);
  bn_index = BN_new();
  bn_salt = BN_new();
  if ((bn_index == ((void *)0)) || (bn_salt == ((void *)0))) {
    BN_free(bn_index);
    BN_free(bn_salt);
    return rv;
  }
  index_len = is_srtp(label) ? 6 : 4;
  if (index != ((void *)0) && idxlen > 0 && kdr > 0) {
    if ((int)idxlen < index_len) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/srtpkdf.c", 457, __func__), ERR_set_error)((57), (259), ((void *)0));
      goto err;
    }
    if (!BN_bin2bn(index, index_len, bn_index))
      goto err;
    ret = BN_rshift(bn_salt, bn_index, kdr_n);
    if (!ret)
      goto err;
    iv_len = BN_bn2bin(bn_salt, iv);
    for (i = 1; i <= iv_len; i++)
      master_salt[salt_len - i] ^= iv[iv_len - i];
  }
  memset(local_salt, 0, (14 + 2));
  memcpy(local_salt, master_salt, salt_len);
  local_salt[((14 - 1) - index_len)] ^= label;
  memset(buf, 0, o_len);
  if (!(ctx = EVP_CIPHER_CTX_new()) || (EVP_EncryptInit_ex(ctx, cipher, ((void *)0), mkey, local_salt) <= 0) || (EVP_CIPHER_CTX_set_padding(ctx, 0) <= 0) || (EVP_EncryptUpdate(ctx, (unsigned char *)obuffer, &outl, buf, o_len) <= 0) || (EVP_EncryptFinal_ex(ctx, (unsigned char *)obuffer, &outl) <= 0))
    goto err;
  rv = 1;
  err:
  EVP_CIPHER_CTX_free(ctx);
  OPENSSL_cleanse(iv, 16);
  OPENSSL_cleanse(local_salt, (14 + 2));
  OPENSSL_cleanse(master_salt, 16);
  BN_clear_free(bn_index);
  BN_clear_free(bn_salt);
  return rv;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKdfs.Srtpkdf
