import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsEncodeDecode.EndecoderCommon

open C99

c_tu_begin sourceTU "providers/implementations/encode_decode/endecoder_common.c"


c_typedef unsigned long size_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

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

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int BIO_free(BIO * a);

c_proto int asn1_d2i_read_bio(BIO * in, BUF_MEM * * pb);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_new_fn * OSSL_FUNC_keymgmt_new(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_new_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_keymgmt_free_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_free_fn * OSSL_FUNC_keymgmt_free(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_free_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_import_fn * OSSL_FUNC_keymgmt_import(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_import_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_keymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_export_fn * OSSL_FUNC_keymgmt_export(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_export_fn *)opf->function;
}

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto BIO * ossl_bio_new_from_core_bio(PROV_CTX * provctx, OSSL_CORE_BIO * corebio);

c_proto OSSL_FUNC_keymgmt_new_fn * ossl_prov_get_keymgmt_new(const OSSL_DISPATCH * fns);

c_proto OSSL_FUNC_keymgmt_free_fn * ossl_prov_get_keymgmt_free(const OSSL_DISPATCH * fns);

c_proto OSSL_FUNC_keymgmt_import_fn * ossl_prov_get_keymgmt_import(const OSSL_DISPATCH * fns);

c_fn OSSL_FUNC_keymgmt_new_fn * ossl_prov_get_keymgmt_new(const OSSL_DISPATCH * fns) {
  for (; fns->function_id != 0; fns++)
    if (fns->function_id == 1)
      return OSSL_FUNC_keymgmt_new(fns);
  return ((void *)0);
}

c_fn OSSL_FUNC_keymgmt_free_fn * ossl_prov_get_keymgmt_free(const OSSL_DISPATCH * fns) {
  for (; fns->function_id != 0; fns++)
    if (fns->function_id == 10)
      return OSSL_FUNC_keymgmt_free(fns);
  return ((void *)0);
}

c_fn OSSL_FUNC_keymgmt_import_fn * ossl_prov_get_keymgmt_import(const OSSL_DISPATCH * fns) {
  for (; fns->function_id != 0; fns++)
    if (fns->function_id == 40)
      return OSSL_FUNC_keymgmt_import(fns);
  return ((void *)0);
}

c_fn OSSL_FUNC_keymgmt_export_fn * ossl_prov_get_keymgmt_export(const OSSL_DISPATCH * fns) {
  for (; fns->function_id != 0; fns++)
    if (fns->function_id == 42)
      return OSSL_FUNC_keymgmt_export(fns);
  return ((void *)0);
}

c_fn void * ossl_prov_import_key(const OSSL_DISPATCH * fns, void * provctx, int selection, const OSSL_PARAM * params) {
  OSSL_FUNC_keymgmt_new_fn * kmgmt_new = ossl_prov_get_keymgmt_new(fns);
  OSSL_FUNC_keymgmt_free_fn * kmgmt_free = ossl_prov_get_keymgmt_free(fns);
  OSSL_FUNC_keymgmt_import_fn * kmgmt_import = ossl_prov_get_keymgmt_import(fns);
  void * key = ((void *)0);
  if (kmgmt_new != ((void *)0) && kmgmt_import != ((void *)0) && kmgmt_free != ((void *)0)) {
    if ((key = kmgmt_new(provctx)) == ((void *)0) || !kmgmt_import(key, selection, params)) {
      kmgmt_free(key);
      key = ((void *)0);
    }
  }
  return key;
}

c_fn void ossl_prov_free_key(const OSSL_DISPATCH * fns, void * key) {
  OSSL_FUNC_keymgmt_free_fn * kmgmt_free = ossl_prov_get_keymgmt_free(fns);
  if (kmgmt_free != ((void *)0))
    kmgmt_free(key);
}

c_fn int ossl_read_der(PROV_CTX * provctx, OSSL_CORE_BIO * cin, unsigned char * * data, long * len) {
  BUF_MEM * mem = ((void *)0);
  BIO * in = ossl_bio_new_from_core_bio(provctx, cin);
  int ok;
  if (in == ((void *)0))
    return 0;
  ok = (asn1_d2i_read_bio(in, &mem) >= 0);
  if (ok) {
    *data = (unsigned char *)mem->data;
    *len = (long)mem->length;
    CRYPTO_free(mem, "providers/implementations/encode_decode/endecoder_common.c", 99);
  }
  BIO_free(in);
  return ok;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsEncodeDecode.EndecoderCommon
