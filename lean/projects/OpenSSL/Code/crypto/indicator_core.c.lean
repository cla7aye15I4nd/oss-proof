import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.IndicatorCore

open C99

c_tu_begin sourceTU "crypto/indicator_core.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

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

c_typedef_fn int OSSL_INDICATOR_CALLBACK(const char *, const char *, const OSSL_PARAM *);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_struct indicator_cb_st {
  OSSL_INDICATOR_CALLBACK * cb;
};

c_typedef struct indicator_cb_st INDICATOR_CB;

c_fn void * ossl_indicator_set_callback_new(OSSL_LIB_CTX * ctx) {
  INDICATOR_CB * cb;
  cb = CRYPTO_zalloc((sizeof((*cb))), "crypto/indicator_core.c", 24);
  return cb;
}

c_fn void ossl_indicator_set_callback_free(void * cb) {
  CRYPTO_free(cb, "crypto/indicator_core.c", 30);
}

c_fn static INDICATOR_CB * get_indicator_callback(OSSL_LIB_CTX * libctx) {
  return ossl_lib_ctx_get_data(libctx, 22);
}

c_fn void OSSL_INDICATOR_set_callback(OSSL_LIB_CTX * libctx, OSSL_INDICATOR_CALLBACK * cb) {
  INDICATOR_CB * icb = get_indicator_callback(libctx);
  if (icb != ((void *)0))
    icb->cb = cb;
}

c_fn void OSSL_INDICATOR_get_callback(OSSL_LIB_CTX * libctx, OSSL_INDICATOR_CALLBACK * * cb) {
  INDICATOR_CB * icb = get_indicator_callback(libctx);
  if (cb != ((void *)0))
    *cb = (icb != ((void *)0) ? icb->cb : ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.Crypto.IndicatorCore
