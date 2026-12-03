import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsEncodeDecode.EncodeKey2ms

open C99

c_tu_begin sourceTU "providers/implementations/encode_decode/encode_key2ms.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct dsa_st;

c_fwd struct rsa_st;

c_fwd struct ui_method_st;

c_typedef struct ui_method_st UI_METHOD;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_fwd struct ossl_core_bio_st;

c_typedef struct ossl_core_bio_st OSSL_CORE_BIO;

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

c_typedef_fn int OSSL_PASSPHRASE_CALLBACK(char *, size_t, size_t *, const OSSL_PARAM *, void *);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_encoder_newctx_fn(void *);

c_typedef_fn void OSSL_FUNC_encoder_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_encoder_does_selection_fn(void *, int);

c_typedef_fn int OSSL_FUNC_encoder_encode_fn(void *, OSSL_CORE_BIO *, const void *, const OSSL_PARAM *, int, OSSL_PASSPHRASE_CALLBACK *, void *);

c_typedef_fn void * OSSL_FUNC_encoder_import_object_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn void OSSL_FUNC_encoder_free_object_fn(void *);

c_global extern const char *const OSSL_ENCODER_PARAM_encrypt_level;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int BIO_free(BIO * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern int EVP_PKEY_set1_RSA(EVP_PKEY * pkey, struct rsa_st * key);

c_proto extern int EVP_PKEY_set1_DSA(EVP_PKEY * pkey, struct dsa_st * key);

c_proto EVP_PKEY * EVP_PKEY_new(void);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int i2b_PrivateKey_bio(BIO * out, const EVP_PKEY * pk);

c_proto int i2b_PublicKey_bio(BIO * out, const EVP_PKEY * pk);

c_proto int i2b_PVK_bio_ex(BIO * out, const EVP_PKEY * pk, int enclevel, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq);

c_enum { is_expl_passphrase = 1, is_pem_password, is_ossl_passphrase, is_ui_method };

c_struct ossl_passphrase_data_st {
  unsigned int type;
  union {
    struct {
      char * passphrase_copy;
      size_t passphrase_len;
    } expl_passphrase;
    struct {
      pem_password_cb * password_cb;
      void * password_cbarg;
    } pem_password;
    struct {
      OSSL_PASSPHRASE_CALLBACK * passphrase_cb;
      void * passphrase_cbarg;
    } ossl_passphrase;
    struct {
      const UI_METHOD * ui_method;
      void * ui_method_data;
    } ui_method;
  } _;
  unsigned int flag_cache_passphrase : 1;
  char * cached_passphrase;
  size_t cached_passphrase_len;
};

c_proto void ossl_pw_clear_passphrase_data(struct ossl_passphrase_data_st * data);

c_proto int ossl_pw_set_ossl_passphrase_cb(struct ossl_passphrase_data_st * data, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg);

c_proto int ossl_pw_pvk_password(char * arg0, int arg1, int arg2, void * arg3);

c_global extern const OSSL_DISPATCH ossl_dsa_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_keymgmt_functions[];

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto BIO * ossl_bio_new_from_core_bio(PROV_CTX * provctx, OSSL_CORE_BIO * corebio);

c_proto void * ossl_prov_import_key(const OSSL_DISPATCH * fns, void * provctx, int selection, const OSSL_PARAM * params);

c_proto void ossl_prov_free_key(const OSSL_DISPATCH * fns, void * key);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM key2pvk_set_ctx_params_list[2] = { { (("encrypt-level")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct key2pvk_set_ctx_params_st {
  OSSL_PARAM * enclvl;
};

c_pp "__attribute__((unused))"
c_fn static int key2pvk_set_ctx_params_decoder(const OSSL_PARAM * p, struct key2pvk_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_ENCODER_PARAM_encrypt_level ? 2215 : -1) {
        default:
          break;
        case 2215:
          goto ossl_encoder_param_encrypt_level;
        }
      if (__builtin_expect(!!(strcmp("encrypt-level", s + 0) == 0), 1)) {
        ossl_encoder_param_encrypt_level:
        if (__builtin_expect(!!(r->enclvl != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/encode_decode/encode_key2ms.inc", 55, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->enclvl = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_struct key2ms_ctx_st {
  PROV_CTX * provctx;
  int pvk_encr_level;
  struct ossl_passphrase_data_st pwdata;
};

c_fn static int write_msblob(struct key2ms_ctx_st * ctx, OSSL_CORE_BIO * cout, EVP_PKEY * pkey, int ispub) {
  BIO * out = ossl_bio_new_from_core_bio(ctx->provctx, cout);
  int ret;
  if (out == ((void *)0))
    return 0;
  ret = ispub ? i2b_PublicKey_bio(out, pkey) : i2b_PrivateKey_bio(out, pkey);
  BIO_free(out);
  return ret;
}

c_fn static int write_pvk(struct key2ms_ctx_st * ctx, OSSL_CORE_BIO * cout, EVP_PKEY * pkey) {
  BIO * out = ((void *)0);
  int ret;
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  out = ossl_bio_new_from_core_bio(ctx->provctx, cout);
  if (out == ((void *)0))
    return 0;
  ret = i2b_PVK_bio_ex(out, pkey, ctx->pvk_encr_level, ossl_pw_pvk_password, &ctx->pwdata, libctx, ((void *)0));
  BIO_free(out);
  return ret;
}

c_proto static void * key2ms_newctx(void * arg0);

c_proto static void key2ms_freectx(void * arg0);

c_proto static int key2ms_does_selection(void * arg0, int arg1);

c_fn static void * key2ms_newctx(void * provctx) {
  struct key2ms_ctx_st * ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/encode_decode/encode_key2ms.c", 77);
  if (ctx != ((void *)0)) {
    ctx->provctx = provctx;
    ctx->pvk_encr_level = 2;
  }
  return ctx;
}

c_fn static void key2ms_freectx(void * vctx) {
  struct key2ms_ctx_st * ctx = vctx;
  ossl_pw_clear_passphrase_data(&ctx->pwdata);
  CRYPTO_free(ctx, "providers/implementations/encode_decode/encode_key2ms.c", 92);
}

c_fn static const OSSL_PARAM * key2pvk_settable_ctx_params(void * provctx) {
  return key2pvk_set_ctx_params_list;
}

c_fn static int key2pvk_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct key2ms_ctx_st * ctx = vctx;
  struct key2pvk_set_ctx_params_st p;
  if (ctx == ((void *)0) || !key2pvk_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.enclvl != ((void *)0) && !OSSL_PARAM_get_int(p.enclvl, &ctx->pvk_encr_level))
    return 0;
  return 1;
}

c_fn static int key2ms_does_selection(void * vctx, int selection) {
  return (selection & (1 | 2)) != 0;
}

c_typedef_fn int evp_pkey_set1_fn(EVP_PKEY *, const void *);

c_fn static int key2msblob_encode(void * vctx, const void * key, int selection, OSSL_CORE_BIO * cout, evp_pkey_set1_fn * set1_key, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg) {
  struct key2ms_ctx_st * ctx = vctx;
  int ispub = -1;
  EVP_PKEY * pkey = ((void *)0);
  int ok = 0;
  if ((selection & 1) != 0)
    ispub = 0;
  else
    if ((selection & 2) != 0)
      ispub = 1;
    else
      return 0;
  if ((pkey = EVP_PKEY_new()) != ((void *)0) && set1_key(pkey, key))
    ok = write_msblob(ctx, cout, pkey, ispub);
  EVP_PKEY_free(pkey);
  return ok;
}

c_fn static int key2pvk_encode(void * vctx, const void * key, int selection, OSSL_CORE_BIO * cout, evp_pkey_set1_fn * set1_key, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg) {
  struct key2ms_ctx_st * ctx = vctx;
  EVP_PKEY * pkey = ((void *)0);
  int ok = 0;
  if ((selection & 1) == 0)
    return 0;
  if ((pkey = EVP_PKEY_new()) != ((void *)0) && set1_key(pkey, key) && (pw_cb == ((void *)0) || ossl_pw_set_ossl_passphrase_cb(&ctx->pwdata, pw_cb, pw_cbarg)))
    ok = write_pvk(ctx, cout, pkey);
  EVP_PKEY_free(pkey);
  return ok;
}

c_fn static int dsa_set1(EVP_PKEY * pkey, const void * key) {
  return EVP_PKEY_set1_DSA(pkey, (struct dsa_st *)key);
}

c_fn static int rsa_set1(EVP_PKEY * pkey, const void * key) {
  return EVP_PKEY_set1_RSA(pkey, (struct rsa_st *)key);
}

c_proto static void * dsa2pvk_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dsa2pvk_free_object(void * arg0);

c_proto static int dsa2pvk_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dsa2pvk_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_dsa_keymgmt_functions, ctx, selection, params);
}

c_fn static void dsa2pvk_free_object(void * key) {
  ossl_prov_free_key(ossl_dsa_keymgmt_functions, key);
}

c_fn static int dsa2pvk_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2ms.c", 238, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2pvk_encode(vctx, key, selection, cout, dsa_set1, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_dsa_to_pvk_encoder_functions[9] = {
  { 1, (void (*)(void))key2ms_newctx }, { 2, (void (*)(void))key2ms_freectx }, { 6, (void (*)(void))key2pvk_settable_ctx_params }, { 5, (void (*)(void))key2pvk_set_ctx_params }, { 10, (void (*)(void))key2ms_does_selection }, { 20, (void (*)(void))dsa2pvk_import_object }, { 21, (void (*)(void))dsa2pvk_free_object }, { 11, (void (*)(void))dsa2pvk_encode },
  { 0, ((void *)0) }
};

c_proto static void * dsa2msblob_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dsa2msblob_free_object(void * arg0);

c_proto static int dsa2msblob_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dsa2msblob_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_dsa_keymgmt_functions, ctx, selection, params);
}

c_fn static void dsa2msblob_free_object(void * key) {
  ossl_prov_free_key(ossl_dsa_keymgmt_functions, key);
}

c_fn static int dsa2msblob_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2ms.c", 239, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2msblob_encode(vctx, key, selection, cout, dsa_set1, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_dsa_to_msblob_encoder_functions[7] = { { 1, (void (*)(void))key2ms_newctx }, { 2, (void (*)(void))key2ms_freectx }, { 10, (void (*)(void))key2ms_does_selection }, { 20, (void (*)(void))dsa2msblob_import_object }, { 21, (void (*)(void))dsa2msblob_free_object }, { 11, (void (*)(void))dsa2msblob_encode }, { 0, ((void *)0) } };

c_proto static void * rsa2pvk_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsa2pvk_free_object(void * arg0);

c_proto static int rsa2pvk_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsa2pvk_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_rsa_keymgmt_functions, ctx, selection, params);
}

c_fn static void rsa2pvk_free_object(void * key) {
  ossl_prov_free_key(ossl_rsa_keymgmt_functions, key);
}

c_fn static int rsa2pvk_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2ms.c", 242, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2pvk_encode(vctx, key, selection, cout, rsa_set1, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_rsa_to_pvk_encoder_functions[9] = {
  { 1, (void (*)(void))key2ms_newctx }, { 2, (void (*)(void))key2ms_freectx }, { 6, (void (*)(void))key2pvk_settable_ctx_params }, { 5, (void (*)(void))key2pvk_set_ctx_params }, { 10, (void (*)(void))key2ms_does_selection }, { 20, (void (*)(void))rsa2pvk_import_object }, { 21, (void (*)(void))rsa2pvk_free_object }, { 11, (void (*)(void))rsa2pvk_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsa2msblob_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsa2msblob_free_object(void * arg0);

c_proto static int rsa2msblob_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsa2msblob_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_rsa_keymgmt_functions, ctx, selection, params);
}

c_fn static void rsa2msblob_free_object(void * key) {
  ossl_prov_free_key(ossl_rsa_keymgmt_functions, key);
}

c_fn static int rsa2msblob_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2ms.c", 243, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2msblob_encode(vctx, key, selection, cout, rsa_set1, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_rsa_to_msblob_encoder_functions[7] = { { 1, (void (*)(void))key2ms_newctx }, { 2, (void (*)(void))key2ms_freectx }, { 10, (void (*)(void))key2ms_does_selection }, { 20, (void (*)(void))rsa2msblob_import_object }, { 21, (void (*)(void))rsa2msblob_free_object }, { 11, (void (*)(void))rsa2msblob_encode }, { 0, ((void *)0) } };

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsEncodeDecode.EncodeKey2ms
