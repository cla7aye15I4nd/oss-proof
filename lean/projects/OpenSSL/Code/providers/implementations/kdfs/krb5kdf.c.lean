import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKdfs.Krb5kdf

open C99

c_tu_begin sourceTU "providers/implementations/kdfs/krb5kdf.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_global extern const char *const OSSL_KDF_PARAM_cipher;

c_global extern const char *const OSSL_KDF_PARAM_constant;

c_global extern const char *const OSSL_KDF_PARAM_key;

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_global extern const char *const OSSL_KDF_PARAM_size;

c_typedef unsigned char DES_cblock[8];

c_proto extern void DES_set_odd_parity(DES_cblock * key);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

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

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_encrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_decrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_update_fn(void *, size_t, unsigned char * *, size_t *, const size_t *, const unsigned char * *, const size_t *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_final_fn(void *, size_t, unsigned char * *, size_t *, const size_t *);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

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

c_proto int EVP_CIPHER_get_nid(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_key_length(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_CTX_get_block_size(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_key_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_EncryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_EncryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_EncryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto int EVP_CIPHER_CTX_reset(EVP_CIPHER_CTX * c);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int EVP_CIPHER_CTX_set_key_length(EVP_CIPHER_CTX * x, int keylen);

c_proto int EVP_CIPHER_CTX_set_padding(EVP_CIPHER_CTX * c, int pad);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct evp_cipher_st {
  int nid;
  int block_size;
  int key_len;
  int iv_len;
  unsigned long flags;
  int origin;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_cipher_newctx_fn * newctx;
  OSSL_FUNC_cipher_encrypt_init_fn * einit;
  OSSL_FUNC_cipher_decrypt_init_fn * dinit;
  OSSL_FUNC_cipher_update_fn * cupdate;
  OSSL_FUNC_cipher_final_fn * cfinal;
  OSSL_FUNC_cipher_cipher_fn * ccipher;
  OSSL_FUNC_cipher_pipeline_encrypt_init_fn * p_einit;
  OSSL_FUNC_cipher_pipeline_decrypt_init_fn * p_dinit;
  OSSL_FUNC_cipher_pipeline_update_fn * p_cupdate;
  OSSL_FUNC_cipher_pipeline_final_fn * p_cfinal;
  OSSL_FUNC_cipher_freectx_fn * freectx;
  OSSL_FUNC_cipher_dupctx_fn * dupctx;
  OSSL_FUNC_cipher_get_params_fn * get_params;
  OSSL_FUNC_cipher_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_cipher_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_cipher_gettable_params_fn * gettable_params;
  OSSL_FUNC_cipher_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_cipher_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_cipher_encrypt_skey_init_fn * einit_skey;
  OSSL_FUNC_cipher_decrypt_skey_init_fn * dinit_skey;
};

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_typedef struct {
  const EVP_CIPHER * cipher;
  EVP_CIPHER * alloc_cipher;
} PROV_CIPHER;

c_proto int ossl_prov_cipher_load(PROV_CIPHER * pc, const OSSL_PARAM * cipher, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx);

c_proto void ossl_prov_cipher_reset(PROV_CIPHER * pc);

c_proto int ossl_prov_cipher_copy(PROV_CIPHER * dst, const PROV_CIPHER * src);

c_proto const EVP_CIPHER * ossl_prov_cipher_cipher(const PROV_CIPHER * pc);

c_proto int ossl_prov_memdup(const void * src, size_t src_len, unsigned char * * dest, size_t * dest_len);

c_proto int ossl_prov_is_running(void);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM krb5kdf_set_ctx_params_list[5] = { { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("cipher")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("constant")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct krb5kdf_set_ctx_params_st {
  OSSL_PARAM * cipher;
  OSSL_PARAM * cnst;
  OSSL_PARAM * key;
  OSSL_PARAM * propq;
};

c_pp "__attribute__((unused))"
c_fn static int krb5kdf_set_ctx_params_decoder(const OSSL_PARAM * p, struct krb5kdf_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_cipher ? 3802 : s == OSSL_KDF_PARAM_constant ? 3591 : s == OSSL_KDF_PARAM_key ? 1142 : s == OSSL_KDF_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 3802:
          goto ossl_kdf_param_cipher;
        case 3591:
          goto ossl_kdf_param_constant;
        case 1142:
          goto ossl_kdf_param_key;
        case 1599:
          goto ossl_kdf_param_properties;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        switch (s[1]) {
        default:
          break;
        case 'i':
          if (__builtin_expect(!!(strcmp("pher", s + 2) == 0), 1)) {
            ossl_kdf_param_cipher:
            if (__builtin_expect(!!(r->cipher != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/krb5kdf.inc", 78, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->cipher = (OSSL_PARAM *)p;
          }
        break;
        case 'o':
          if (__builtin_expect(!!(strcmp("nstant", s + 2) == 0), 1)) {
            ossl_kdf_param_constant:
            if (__builtin_expect(!!(r->cnst != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/krb5kdf.inc", 90, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->cnst = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("ey", s + 1) == 0), 1)) {
          ossl_kdf_param_key:
          if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/krb5kdf.inc", 103, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->key = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_kdf_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/krb5kdf.inc", 115, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM krb5kdf_get_ctx_params_list[2] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct krb5kdf_get_ctx_params_st {
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int krb5kdf_get_ctx_params_decoder(const OSSL_PARAM * p, struct krb5kdf_get_ctx_params_st * r) {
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
      if (__builtin_expect(!!(strcmp("size", s + 0) == 0), 1)) {
        ossl_kdf_param_size:
        if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/krb5kdf.inc", 163, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->size = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_proto static void * krb5kdf_new(void * arg0);

c_proto static void * krb5kdf_dup(void * arg0);

c_proto static void krb5kdf_free(void * arg0);

c_proto static void krb5kdf_reset(void * arg0);

c_proto static int krb5kdf_derive(void * arg0, unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static const OSSL_PARAM * krb5kdf_settable_ctx_params(void * arg0, void * arg1);

c_proto static int krb5kdf_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * krb5kdf_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int krb5kdf_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int KRB5KDF(const EVP_CIPHER * cipher, const unsigned char * key, size_t key_len, const unsigned char * constant, size_t constant_len, unsigned char * okey, size_t okey_len);

c_typedef struct {
  void * provctx;
  PROV_CIPHER cipher;
  unsigned char * key;
  size_t key_len;
  unsigned char * constant;
  size_t constant_len;
} KRB5KDF_CTX;

c_fn static void * krb5kdf_new(void * provctx) {
  KRB5KDF_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kdfs/krb5kdf.c", 68)) == ((void *)0))
    return ((void *)0);
  ctx->provctx = provctx;
  return ctx;
}

c_fn static void krb5kdf_free(void * vctx) {
  KRB5KDF_CTX * ctx = (KRB5KDF_CTX *)vctx;
  if (ctx != ((void *)0)) {
    krb5kdf_reset(ctx);
    CRYPTO_free(ctx, "providers/implementations/kdfs/krb5kdf.c", 80);
  }
}

c_fn static void krb5kdf_reset(void * vctx) {
  KRB5KDF_CTX * ctx = (KRB5KDF_CTX *)vctx;
  void * provctx = ctx->provctx;
  ossl_prov_cipher_reset(&ctx->cipher);
  CRYPTO_clear_free(ctx->key, ctx->key_len, "providers/implementations/kdfs/krb5kdf.c", 90);
  CRYPTO_clear_free(ctx->constant, ctx->constant_len, "providers/implementations/kdfs/krb5kdf.c", 91);
  memset(ctx, 0, (sizeof((*ctx))));
  ctx->provctx = provctx;
}

c_fn static int krb5kdf_set_membuf(unsigned char * * dst, size_t * dst_len, const OSSL_PARAM * p) {
  CRYPTO_clear_free(*dst, *dst_len, "providers/implementations/kdfs/krb5kdf.c", 99);
  *dst = ((void *)0);
  *dst_len = 0;
  return OSSL_PARAM_get_octet_string(p, (void * *)dst, 0, dst_len);
}

c_fn static void * krb5kdf_dup(void * vctx) {
  const KRB5KDF_CTX * src = (const KRB5KDF_CTX *)vctx;
  KRB5KDF_CTX * dest;
  dest = krb5kdf_new(src->provctx);
  if (dest != ((void *)0)) {
    if (!ossl_prov_memdup(src->key, src->key_len, &dest->key, &dest->key_len) || !ossl_prov_memdup(src->constant, src->constant_len, &dest->constant, &dest->constant_len) || !ossl_prov_cipher_copy(&dest->cipher, &src->cipher))
      goto err;
  }
  return dest;
  err:
  krb5kdf_free(dest);
  return ((void *)0);
}

c_fn static int krb5kdf_derive(void * vctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  KRB5KDF_CTX * ctx = (KRB5KDF_CTX *)vctx;
  const EVP_CIPHER * cipher;
  if (!ossl_prov_is_running() || !krb5kdf_set_ctx_params(ctx, params))
    return 0;
  cipher = ossl_prov_cipher_cipher(&ctx->cipher);
  if (cipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/krb5kdf.c", 137, __func__), ERR_set_error)((57), (155), ((void *)0));
    return 0;
  }
  if (ctx->key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/krb5kdf.c", 141, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  if (ctx->constant == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/krb5kdf.c", 145, __func__), ERR_set_error)((57), (156), ((void *)0));
    return 0;
  }
  return KRB5KDF(cipher, ctx->key, ctx->key_len, ctx->constant, ctx->constant_len, key, keylen);
}

c_fn static int krb5kdf_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct krb5kdf_set_ctx_params_st p;
  KRB5KDF_CTX * ctx = vctx;
  OSSL_LIB_CTX * provctx;
  if (ctx == ((void *)0) || !krb5kdf_set_ctx_params_decoder(params, &p))
    return 0;
  provctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  if (!ossl_prov_cipher_load(&ctx->cipher, p.cipher, p.propq, provctx))
    return 0;
  if (p.key != ((void *)0) && !krb5kdf_set_membuf(&ctx->key, &ctx->key_len, p.key))
    return 0;
  if (p.cnst != ((void *)0) && !krb5kdf_set_membuf(&ctx->constant, &ctx->constant_len, p.cnst))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * krb5kdf_settable_ctx_params(void * ctx, void * provctx) {
  return krb5kdf_set_ctx_params_list;
}

c_fn static int krb5kdf_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  struct krb5kdf_get_ctx_params_st p;
  KRB5KDF_CTX * ctx = (KRB5KDF_CTX *)vctx;
  if (ctx == ((void *)0) || !krb5kdf_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0)) {
    const EVP_CIPHER * cipher = ossl_prov_cipher_cipher(&ctx->cipher);
    size_t len;
    if (cipher != ((void *)0))
      len = EVP_CIPHER_get_key_length(cipher);
    else
      len = 64;
    if (!OSSL_PARAM_set_size_t(p.size, len))
      return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * krb5kdf_gettable_ctx_params(void * ctx, void * provctx) {
  return krb5kdf_get_ctx_params_list;
}

c_global const OSSL_DISPATCH ossl_kdf_krb5kdf_functions[10] = {
  { 1, (void (*)(void))krb5kdf_new }, { 2, (void (*)(void))krb5kdf_dup }, { 3, (void (*)(void))krb5kdf_free }, { 4, (void (*)(void))krb5kdf_reset }, { 5, (void (*)(void))krb5kdf_derive }, { 8, (void (*)(void))krb5kdf_settable_ctx_params }, { 11, (void (*)(void))krb5kdf_set_ctx_params }, { 7, (void (*)(void))krb5kdf_gettable_ctx_params },
  { 10, (void (*)(void))krb5kdf_get_ctx_params }, { 0, ((void *)0) }
};

c_fn static int fixup_des3_key(unsigned char * key) {
  unsigned char * cblock;
  int i;
  int j;
  for (i = 2; i >= 0; i.-) {
    cblock = &key[i * 8];
    memmove(cblock, &key[i * 7], 7);
    cblock[7] = 0;
    for (j = 0; j < 7; j++)
      cblock[7] |= (cblock[j] & 1) << (j + 1);
    DES_set_odd_parity((DES_cblock *)cblock);
  }
  if (CRYPTO_memcmp(&key[0], &key[8], 8) == 0 || CRYPTO_memcmp(&key[8], &key[16], 8) == 0) {
    return 0;
  }
  return 1;
}

c_fn static void n_fold(unsigned char * block, unsigned int blocksize, const unsigned char * constant, unsigned int constant_len) {
  unsigned int tmp;
  unsigned int gcd;
  unsigned int remainder;
  unsigned int lcm;
  unsigned int carry;
  int b;
  int l;
  if (constant_len == blocksize) {
    memcpy(block, constant, constant_len);
    return;
  }
  gcd = blocksize;
  remainder = constant_len;
  while (remainder != 0) {
    tmp = gcd % remainder;
    gcd = remainder;
    remainder = tmp;
  }
  lcm = blocksize * constant_len / gcd;
  memset(block, 0, blocksize);
  carry = 0;
  for (l = lcm - 1; l >= 0; l.-) {
    unsigned int rotbits;
    unsigned int rshift;
    unsigned int rbyte;
    b = l % blocksize;
    rotbits = 13 * (l / constant_len);
    rbyte = l - (rotbits / 8);
    rshift = rotbits & 7;
    tmp = (constant[(rbyte - 1) % constant_len] << (8 - rshift) | constant[rbyte % constant_len] >> rshift) & 255;
    tmp += carry + block[b];
    block[b] = tmp & 255;
    carry = tmp >> 8;
  }
  for (b = blocksize - 1; b >= 0 && carry != 0; b.-) {
    carry += block[b];
    block[b] = carry & 255;
    carry >>= 8;
  }
}

c_fn static int cipher_init(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, size_t key_len) {
  int klen;
  int ret;
  ret = EVP_EncryptInit_ex(ctx, cipher, ((void *)0), ((void *)0), ((void *)0));
  if (!ret)
    goto out;
  klen = EVP_CIPHER_CTX_get_key_length(ctx);
  if (key_len != (size_t)klen) {
    ret = EVP_CIPHER_CTX_set_key_length(ctx, (int)key_len);
    if (ret <= 0) {
      ret = 0;
      goto out;
    }
  }
  ret = EVP_EncryptInit_ex(ctx, ((void *)0), ((void *)0), key, ((void *)0));
  if (!ret)
    goto out;
  ret = EVP_CIPHER_CTX_set_padding(ctx, 0);
  if (!ret)
    goto out;
  out:
  return ret;
}

c_fn static int KRB5KDF(const EVP_CIPHER * cipher, const unsigned char * key, size_t key_len, const unsigned char * constant, size_t constant_len, unsigned char * okey, size_t okey_len) {
  EVP_CIPHER_CTX * ctx = ((void *)0);
  unsigned char block[64];
  unsigned char * plainblock;
  unsigned char * cipherblock;
  size_t blocksize;
  size_t cipherlen;
  size_t osize;
  int des3_no_fixup = 0;
  int ret;
  if (key_len != okey_len) {
    if (EVP_CIPHER_get_nid(cipher) == 44 && key_len == 24 && okey_len == 21) {
      des3_no_fixup = 1;
    } else {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/krb5kdf.c", 395, __func__), ERR_set_error)((57), (139), ((void *)0));
      return 0;
    }
  }
  ctx = EVP_CIPHER_CTX_new();
  if (ctx == ((void *)0))
    return 0;
  ret = cipher_init(ctx, cipher, key, key_len);
  if (!ret)
    goto out;
  blocksize = EVP_CIPHER_CTX_get_block_size(ctx);
  if (blocksize == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/krb5kdf.c", 414, __func__), ERR_set_error)((57), (155), ((void *)0));
    ret = 0;
    goto out;
  }
  if (constant_len == 0 || constant_len > blocksize) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/krb5kdf.c", 420, __func__), ERR_set_error)((57), (157), ((void *)0));
    ret = 0;
    goto out;
  }
  n_fold(block, (unsigned int)blocksize, constant, (unsigned int)constant_len);
  plainblock = block;
  cipherblock = block + 32;
  for (osize = 0; osize < okey_len; osize += cipherlen) {
    int olen;
    ret = EVP_EncryptUpdate(ctx, cipherblock, &olen, plainblock, (int)blocksize);
    if (!ret)
      goto out;
    cipherlen = olen;
    ret = EVP_EncryptFinal_ex(ctx, cipherblock, &olen);
    if (!ret)
      goto out;
    if (olen != 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/krb5kdf.c", 441, __func__), ERR_set_error)((57), (107), ((void *)0));
      ret = 0;
      goto out;
    }
    if (cipherlen > okey_len - osize)
      cipherlen = okey_len - osize;
    memcpy(okey + osize, cipherblock, cipherlen);
    if (okey_len > osize + cipherlen) {
      ret = EVP_CIPHER_CTX_reset(ctx);
      if (!ret)
        goto out;
      ret = cipher_init(ctx, cipher, key, key_len);
      if (!ret)
        goto out;
      plainblock = cipherblock;
      if (cipherblock == block) {
        cipherblock += 32;
      } else {
        cipherblock = block;
      }
    }
  }
  if (EVP_CIPHER_get_nid(cipher) == 44 && !des3_no_fixup) {
    ret = fixup_des3_key(okey);
    if (!ret) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/krb5kdf.c", 475, __func__), ERR_set_error)((57), (121), ((void *)0));
      goto out;
    }
  }
  ret = 1;
  out:
  EVP_CIPHER_CTX_free(ctx);
  OPENSSL_cleanse(block, 32 * 2);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKdfs.Krb5kdf
