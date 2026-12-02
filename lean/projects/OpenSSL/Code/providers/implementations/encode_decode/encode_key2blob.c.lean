import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsEncodeDecode.EncodeKey2blob

open C99

c_tu_begin sourceTU "providers/implementations/encode_decode/encode_key2blob.c"


c_typedef unsigned long size_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_encoder_newctx_fn(void *);

c_typedef_fn void OSSL_FUNC_encoder_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_encoder_does_selection_fn(void *, int);

c_typedef_fn int OSSL_FUNC_encoder_encode_fn(void *, OSSL_CORE_BIO *, const void *, const OSSL_PARAM *, int, OSSL_PASSPHRASE_CALLBACK *, void *);

c_typedef_fn void * OSSL_FUNC_encoder_import_object_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn void OSSL_FUNC_encoder_free_object_fn(void *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int BIO_free(BIO * a);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern int i2o_ECPublicKey(const EC_KEY * key, unsigned char * * out);

c_global extern const OSSL_DISPATCH ossl_ec_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_sm2_keymgmt_functions[];

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto BIO * ossl_bio_new_from_core_bio(PROV_CTX * provctx, OSSL_CORE_BIO * corebio);

c_proto void * ossl_prov_import_key(const OSSL_DISPATCH * fns, void * provctx, int selection, const OSSL_PARAM * params);

c_proto void ossl_prov_free_key(const OSSL_DISPATCH * fns, void * key);

c_fn static int write_blob(void * provctx, OSSL_CORE_BIO * cout, void * data, int len) {
  BIO * out = ossl_bio_new_from_core_bio(provctx, cout);
  int ret;
  if (out == ((void *)0))
    return 0;
  ret = BIO_write(out, data, len);
  BIO_free(out);
  return ret;
}

c_proto static void * key2blob_newctx(void * arg0);

c_proto static void key2blob_freectx(void * arg0);

c_fn static void * key2blob_newctx(void * provctx) {
  return provctx;
}

c_fn static void key2blob_freectx(void * vctx) {
}

c_fn static int key2blob_check_selection(int selection, int selection_mask) {
  int checks[3] = { 1, 2, (4 | 128) };
  size_t i;
  if (selection == 0)
    return 1;
  for (i = 0; i < ((sizeof((checks))) / (sizeof(((checks)[0])))); i++) {
    int check1 = (selection & checks[i]) != 0;
    int check2 = (selection_mask & checks[i]) != 0;
    if (check1)
      return check2;
  }
  return 0;
}

c_fn static int key2blob_encode(void * vctx, const void * key, int selection, OSSL_CORE_BIO * cout) {
  int pubkey_len = 0;
  int ok = 0;
  unsigned char * pubkey = ((void *)0);
  pubkey_len = i2o_ECPublicKey(key, &pubkey);
  if (pubkey_len > 0 && pubkey != ((void *)0))
    ok = write_blob(vctx, cout, pubkey, pubkey_len);
  CRYPTO_free(pubkey, "providers/implementations/encode_decode/encode_key2blob.c", 97);
  return ok;
}

c_proto static void * ec2blob_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ec2blob_free_object(void * arg0);

c_proto static int ec2blob_does_selection(void * arg0, int arg1);

c_proto static int ec2blob_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ec2blob_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_ec_keymgmt_functions, ctx, selection, params);
}

c_fn static void ec2blob_free_object(void * key) {
  ossl_prov_free_key(ossl_ec_keymgmt_functions, key);
}

c_fn static int ec2blob_does_selection(void * ctx, int selection) {
  return key2blob_check_selection(selection, (((4 | 128)) | 2));
}

c_fn static int ec2blob_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2blob.c", 175, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2blob_encode(vctx, key, selection, cout);
}

c_global const OSSL_DISPATCH ossl_ec_to_blob_encoder_functions[7] = { { 1, (void (*)(void))key2blob_newctx }, { 2, (void (*)(void))key2blob_freectx }, { 10, (void (*)(void))ec2blob_does_selection }, { 20, (void (*)(void))ec2blob_import_object }, { 21, (void (*)(void))ec2blob_free_object }, { 11, (void (*)(void))ec2blob_encode }, { 0, ((void *)0) } };

c_proto static void * sm22blob_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void sm22blob_free_object(void * arg0);

c_proto static int sm22blob_does_selection(void * arg0, int arg1);

c_proto static int sm22blob_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * sm22blob_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_sm2_keymgmt_functions, ctx, selection, params);
}

c_fn static void sm22blob_free_object(void * key) {
  ossl_prov_free_key(ossl_sm2_keymgmt_functions, key);
}

c_fn static int sm22blob_does_selection(void * ctx, int selection) {
  return key2blob_check_selection(selection, (((4 | 128)) | 2));
}

c_fn static int sm22blob_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2blob.c", 177, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2blob_encode(vctx, key, selection, cout);
}

c_global const OSSL_DISPATCH ossl_sm2_to_blob_encoder_functions[7] = { { 1, (void (*)(void))key2blob_newctx }, { 2, (void (*)(void))key2blob_freectx }, { 10, (void (*)(void))sm22blob_does_selection }, { 20, (void (*)(void))sm22blob_import_object }, { 21, (void (*)(void))sm22blob_free_object }, { 11, (void (*)(void))sm22blob_encode }, { 0, ((void *)0) } };

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsEncodeDecode.EncodeKey2blob
