import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsSkeymgmt.AesSkmgmt

open C99

c_tu_begin sourceTU "providers/implementations/skeymgmt/aes_skmgmt.c"


c_typedef unsigned long size_t;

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

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef_fn void OSSL_FUNC_skeymgmt_free_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_skeymgmt_imp_settable_params_fn(void *);

c_typedef_fn void * OSSL_FUNC_skeymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_skeymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn const char * OSSL_FUNC_skeymgmt_get_key_id_fn(void *);

c_typedef_fn int OSSL_FUNC_skeymgmt_get_local_keyid_fn(void *, const unsigned char * *, size_t *);

c_typedef_fn int OSSL_FUNC_skeymgmt_get_algorithm_id_fn(void *, const unsigned char * *, size_t *, const unsigned char * *, size_t *);

c_fwd struct prov_skey_st;

c_typedef struct prov_skey_st PROV_SKEY;

c_proto void * generic_import(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto int generic_export(void * arg0, int arg1, OSSL_CALLBACK * arg2, void * arg3);

c_proto void generic_free(void * arg0);

c_proto const OSSL_PARAM * generic_imp_settable_params(void * arg0);

c_proto const char * generic_get_key_id(void * arg0);

c_proto int generic_get_local_keyid(void * arg0, const unsigned char * * arg1, size_t * arg2);

c_proto int generic_get_algorithm_id(void * arg0, const unsigned char * * arg1, size_t * arg2, const unsigned char * * arg3, size_t * arg4);

c_struct prov_skey_st {
  OSSL_LIB_CTX * libctx;
  int type;
  unsigned char * data;
  size_t length;
  char * alias;
  unsigned char * local_keyid;
  size_t local_keyid_len;
  unsigned char * algorithm_oid;
  size_t algorithm_oid_len;
  unsigned char * algorithm_params;
  size_t algorithm_params_len;
};

c_proto static void * aes_import(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static int aes_export(void * arg0, int arg1, OSSL_CALLBACK * arg2, void * arg3);

c_fn static void * aes_import(void * provctx, int selection, const OSSL_PARAM * params) {
  PROV_SKEY * aes = generic_import(provctx, selection, params);
  if (aes == ((void *)0))
    return ((void *)0);
  if (aes->length != 16 && aes->length != 24 && aes->length != 32) {
    generic_free(aes);
    return ((void *)0);
  }
  aes->type = 2;
  return aes;
}

c_fn static int aes_export(void * keydata, int selection, OSSL_CALLBACK * param_callback, void * cbarg) {
  PROV_SKEY * aes = keydata;
  if (aes->type != 2)
    return 0;
  return generic_export(keydata, selection, param_callback, cbarg);
}

c_global const OSSL_DISPATCH ossl_aes_skeymgmt_functions[8] = { { 1, (void (*)(void))generic_free }, { 2, (void (*)(void))aes_import }, { 3, (void (*)(void))aes_export }, { 6, (void (*)(void))generic_imp_settable_params }, { 5, (void (*)(void))generic_get_key_id }, { 8, (void (*)(void))generic_get_local_keyid }, { 9, (void (*)(void))generic_get_algorithm_id }, { 0, ((void *)0) } };

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsSkeymgmt.AesSkmgmt
