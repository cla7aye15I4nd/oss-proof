import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsEncodeDecode.DecodePvk2key

open C99

c_tu_begin sourceTU "providers/implementations/encode_decode/decode_pvk2key.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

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

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef_fn int OSSL_PASSPHRASE_CALLBACK(char *, size_t, size_t *, const OSSL_PARAM *, void *);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_utf8_string(const OSSL_PARAM * p, char * * val, size_t max_len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn void * OSSL_FUNC_decoder_newctx_fn(void *);

c_typedef_fn void OSSL_FUNC_decoder_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_decoder_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_decoder_settable_ctx_params_fn(void *);

c_typedef_fn int OSSL_FUNC_decoder_decode_fn(void *, OSSL_CORE_BIO *, int, OSSL_CALLBACK *, void *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_typedef_fn int OSSL_FUNC_decoder_export_object_fn(void *, const void *, size_t, OSSL_CALLBACK *, void *);

c_global extern const char *const OSSL_DECODER_PARAM_properties;

c_global extern const char *const OSSL_OBJECT_PARAM_data_type;

c_global extern const char *const OSSL_OBJECT_PARAM_reference;

c_global extern const char *const OSSL_OBJECT_PARAM_type;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int BIO_free(BIO * a);

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_LIB(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return 2;
  return (errcode >> 23L) & 255;
}

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_REASON(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return errcode & ((unsigned int)2147483647);
  return errcode & 8388607;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_peek_last_error(void);

c_proto int ERR_clear_last_mark(void);

c_proto extern void RSA_free(RSA * r);

c_proto extern void DSA_free(DSA * r);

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

c_proto int ossl_pw_set_ossl_passphrase_cb(struct ossl_passphrase_data_st * data, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg);

c_proto int ossl_pw_pvk_password(char * arg0, int arg1, int arg2, void * arg3);

c_proto DSA * b2i_DSA_PVK_bio_ex(BIO * in, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq);

c_proto RSA * b2i_RSA_PVK_bio_ex(BIO * in, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void ossl_rsa_set0_libctx(RSA * r, OSSL_LIB_CTX * libctx);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto BIO * ossl_bio_new_from_core_bio(PROV_CTX * provctx, OSSL_CORE_BIO * corebio);

c_global extern const OSSL_DISPATCH ossl_dsa_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_keymgmt_functions[];

c_proto OSSL_FUNC_keymgmt_export_fn * ossl_prov_get_keymgmt_export(const OSSL_DISPATCH * fns);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM pvk2key_set_ctx_params_list[2] = { { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct pvk2key_set_ctx_params_st {
  OSSL_PARAM * propq;
};

c_pp "__attribute__((unused))"
c_fn static int pvk2key_set_ctx_params_decoder(const OSSL_PARAM * p, struct pvk2key_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DECODER_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 1599:
          goto ossl_decoder_param_properties;
        }
      if (__builtin_expect(!!(strcmp("properties", s + 0) == 0), 1)) {
        ossl_decoder_param_properties:
        if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/encode_decode/decode_pvk2key.inc", 55, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->propq = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_fwd struct pvk2key_ctx_st;

c_typedef_fn int check_key_fn(void *, struct pvk2key_ctx_st *);

c_typedef_fn void adjust_key_fn(void *, struct pvk2key_ctx_st *);

c_typedef_fn void * b2i_PVK_of_bio_pw_fn(BIO *, pem_password_cb *, void *, OSSL_LIB_CTX *, const char *);

c_typedef_fn void free_key_fn(void *);

c_struct keytype_desc_st {
  int type;
  const char * name;
  const OSSL_DISPATCH * fns;
  b2i_PVK_of_bio_pw_fn * read_private_key;
  adjust_key_fn * adjust_key;
  free_key_fn * free_key;
};

c_proto static void pvk2key_freectx(void * arg0);

c_proto static int pvk2key_decode(void * arg0, OSSL_CORE_BIO * arg1, int arg2, OSSL_CALLBACK * arg3, void * arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_proto static int pvk2key_export_object(void * arg0, const void * arg1, size_t arg2, OSSL_CALLBACK * arg3, void * arg4);

c_proto static const OSSL_PARAM * pvk2key_settable_ctx_params(void * arg0);

c_proto static int pvk2key_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_struct pvk2key_ctx_st {
  PROV_CTX * provctx;
  char propq[256];
  const struct keytype_desc_st * desc;
  int selection;
};

c_fn static struct pvk2key_ctx_st * pvk2key_newctx(void * provctx, const struct keytype_desc_st * desc) {
  struct pvk2key_ctx_st * ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/encode_decode/decode_pvk2key.c", 73);
  if (ctx != ((void *)0)) {
    ctx->provctx = provctx;
    ctx->desc = desc;
  }
  return ctx;
}

c_fn static void pvk2key_freectx(void * vctx) {
  struct pvk2key_ctx_st * ctx = vctx;
  CRYPTO_free(ctx, "providers/implementations/encode_decode/decode_pvk2key.c", 86);
}

c_fn static const OSSL_PARAM * pvk2key_settable_ctx_params(void * provctx) {
  return pvk2key_set_ctx_params_list;
}

c_fn static int pvk2key_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct pvk2key_ctx_st * ctx = vctx;
  struct pvk2key_set_ctx_params_st p;
  char * str;
  if (ctx == ((void *)0) || !pvk2key_set_ctx_params_decoder(params, &p))
    return 0;
  str = ctx->propq;
  if (p.propq != ((void *)0) && !OSSL_PARAM_get_utf8_string(p.propq, &str, (sizeof((ctx->propq)))))
    return 0;
  return 1;
}

c_fn static int pvk2key_does_selection(void * provctx, int selection) {
  if (selection == 0)
    return 1;
  if ((selection & 1) != 0)
    return 1;
  return 0;
}

c_fn static int pvk2key_decode(void * vctx, OSSL_CORE_BIO * cin, int selection, OSSL_CALLBACK * data_cb, void * data_cbarg, OSSL_PASSPHRASE_CALLBACK * pw_cb, void * pw_cbarg) {
  struct pvk2key_ctx_st * ctx = vctx;
  BIO * in = ossl_bio_new_from_core_bio(ctx->provctx, cin);
  void * key = ((void *)0);
  int ok = 0;
  if (in == ((void *)0))
    return 0;
  ctx->selection = selection;
  if ((selection == 0 || (selection & 1) != 0) && ctx->desc->read_private_key != ((void *)0)) {
    struct ossl_passphrase_data_st pwdata;
    int err;
    int lib;
    int reason;
    memset(&pwdata, 0, (sizeof((pwdata))));
    if (!ossl_pw_set_ossl_passphrase_cb(&pwdata, pw_cb, pw_cbarg))
      goto end;
    key = ctx->desc->read_private_key(in, ossl_pw_pvk_password, &pwdata, ossl_prov_ctx_get0_libctx((ctx->provctx)), ctx->propq);
    err = ERR_peek_last_error();
    lib = ERR_GET_LIB(err);
    reason = ERR_GET_REASON(err);
    if (lib == 9 && (reason == 104 || reason == 101)) {
      ERR_clear_last_mark();
      goto end;
    }
    if (selection != 0 && key == ((void *)0))
      goto next;
  }
  if (key != ((void *)0) && ctx->desc->adjust_key != ((void *)0))
    ctx->desc->adjust_key(key, ctx);
  next:
  ok = 1;
  BIO_free(in);
  in = ((void *)0);
  if (key != ((void *)0)) {
    OSSL_PARAM params[4];
    int object_type = 2;
    params[0] = OSSL_PARAM_construct_int(OSSL_OBJECT_PARAM_type, &object_type);
    params[1] = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_data_type, (char *)ctx->desc->name, 0);
    params[2] = OSSL_PARAM_construct_octet_string(OSSL_OBJECT_PARAM_reference, &key, (sizeof((key))));
    params[3] = OSSL_PARAM_construct_end();
    ok = data_cb(params, data_cbarg);
  }
  end:
  BIO_free(in);
  ctx->desc->free_key(key);
  return ok;
}

c_fn static int pvk2key_export_object(void * vctx, const void * reference, size_t reference_sz, OSSL_CALLBACK * export_cb, void * export_cbarg) {
  struct pvk2key_ctx_st * ctx = vctx;
  OSSL_FUNC_keymgmt_export_fn * export = ossl_prov_get_keymgmt_export(ctx->desc->fns);
  void * keydata;
  if (reference_sz == (sizeof((keydata))) && export != ((void *)0)) {
    int selection = ctx->selection;
    if (selection == 0)
      selection = ((1 | 2) | (4 | 128));
    keydata = *(void * *)reference;
    return export(keydata, selection, export_cb, export_cbarg);
  }
  return 0;
}

c_fn static void * dsa_private_key_bio(BIO * in, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq) {
  return b2i_DSA_PVK_bio_ex(in, cb, u, libctx, propq);
}

c_fn static void dsa_free(void * key) {
  DSA_free(key);
}

c_fn static void * rsa_private_key_bio(BIO * in, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq) {
  return b2i_RSA_PVK_bio_ex(in, cb, u, libctx, propq);
}

c_fn static void rsa_adjust(void * key, struct pvk2key_ctx_st * ctx) {
  ossl_rsa_set0_libctx(key, ossl_prov_ctx_get0_libctx((ctx->provctx)));
}

c_fn static void rsa_free(void * key) {
  RSA_free(key);
}

c_global static const struct keytype_desc_st pvk2dsa_desc = { 116, "DSA", ossl_dsa_keymgmt_functions, dsa_private_key_bio, ((void *)0), dsa_free };

c_proto static void * pvk2dsa_newctx(void * arg0);

c_fn static void * pvk2dsa_newctx(void * provctx) {
  return pvk2key_newctx(provctx, &pvk2dsa_desc);
}

c_global const OSSL_DISPATCH ossl_pvk_to_dsa_decoder_functions[8] = { { 1, (void (*)(void))pvk2dsa_newctx }, { 2, (void (*)(void))pvk2key_freectx }, { 10, (void (*)(void))pvk2key_does_selection }, { 11, (void (*)(void))pvk2key_decode }, { 20, (void (*)(void))pvk2key_export_object }, { 6, (void (*)(void))pvk2key_settable_ctx_params }, { 5, (void (*)(void))pvk2key_set_ctx_params }, { 0, ((void *)0) } };

c_global static const struct keytype_desc_st pvk2rsa_desc = { 6, "RSA", ossl_rsa_keymgmt_functions, rsa_private_key_bio, rsa_adjust, rsa_free };

c_proto static void * pvk2rsa_newctx(void * arg0);

c_fn static void * pvk2rsa_newctx(void * provctx) {
  return pvk2key_newctx(provctx, &pvk2rsa_desc);
}

c_global const OSSL_DISPATCH ossl_pvk_to_rsa_decoder_functions[8] = { { 1, (void (*)(void))pvk2rsa_newctx }, { 2, (void (*)(void))pvk2key_freectx }, { 10, (void (*)(void))pvk2key_does_selection }, { 11, (void (*)(void))pvk2key_decode }, { 20, (void (*)(void))pvk2key_export_object }, { 6, (void (*)(void))pvk2key_settable_ctx_params }, { 5, (void (*)(void))pvk2key_set_ctx_params }, { 0, ((void *)0) } };

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsEncodeDecode.DecodePvk2key
