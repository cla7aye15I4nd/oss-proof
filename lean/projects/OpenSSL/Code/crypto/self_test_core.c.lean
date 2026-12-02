import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.SelfTestCore

open C99

c_tu_begin sourceTU "crypto/self_test_core.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_self_test_st;

c_typedef struct ossl_self_test_st OSSL_SELF_TEST;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_global extern const char *const OSSL_PROV_PARAM_self_test_desc;

c_global extern const char *const OSSL_PROV_PARAM_self_test_phase;

c_global extern const char *const OSSL_PROV_PARAM_self_test_type;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_struct self_test_cb_st {
  OSSL_CALLBACK * cb;
  void * cbarg;
};

c_typedef struct self_test_cb_st SELF_TEST_CB;

c_struct ossl_self_test_st {
  const char * phase;
  const char * type;
  const char * desc;
  OSSL_CALLBACK * cb;
  OSSL_PARAM params[4];
  void * cb_arg;
};

c_fn void * ossl_self_test_set_callback_new(OSSL_LIB_CTX * ctx) {
  SELF_TEST_CB * stcb;
  stcb = CRYPTO_zalloc((sizeof((*stcb))), "crypto/self_test_core.c", 38);
  return stcb;
}

c_fn void ossl_self_test_set_callback_free(void * stcb) {
  CRYPTO_free(stcb, "crypto/self_test_core.c", 44);
}

c_fn static SELF_TEST_CB * get_self_test_callback(OSSL_LIB_CTX * libctx) {
  return ossl_lib_ctx_get_data(libctx, 12);
}

c_fn void OSSL_SELF_TEST_set_callback(OSSL_LIB_CTX * libctx, OSSL_CALLBACK * cb, void * cbarg) {
  SELF_TEST_CB * stcb = get_self_test_callback(libctx);
  if (stcb != ((void *)0)) {
    stcb->cb = cb;
    stcb->cbarg = cbarg;
  }
}

c_fn void OSSL_SELF_TEST_get_callback(OSSL_LIB_CTX * libctx, OSSL_CALLBACK * * cb, void * * cbarg) {
  SELF_TEST_CB * stcb = get_self_test_callback(libctx);
  if (cb != ((void *)0))
    *cb = (stcb != ((void *)0) ? stcb->cb : ((void *)0));
  if (cbarg != ((void *)0))
    *cbarg = (stcb != ((void *)0) ? stcb->cbarg : ((void *)0));
}

c_fn static void self_test_setparams(OSSL_SELF_TEST * st) {
  size_t n = 0;
  if (st->cb != ((void *)0)) {
    st->params[n++] = OSSL_PARAM_construct_utf8_string(OSSL_PROV_PARAM_self_test_phase, (char *)st->phase, 0);
    st->params[n++] = OSSL_PARAM_construct_utf8_string(OSSL_PROV_PARAM_self_test_type, (char *)st->type, 0);
    st->params[n++] = OSSL_PARAM_construct_utf8_string(OSSL_PROV_PARAM_self_test_desc, (char *)st->desc, 0);
  }
  st->params[n++] = OSSL_PARAM_construct_end();
}

c_fn OSSL_SELF_TEST * OSSL_SELF_TEST_new(OSSL_CALLBACK * cb, void * cbarg) {
  OSSL_SELF_TEST * ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/self_test_core.c", 92);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->cb = cb;
  ret->cb_arg = cbarg;
  ret->phase = "";
  ret->type = "";
  ret->desc = "";
  self_test_setparams(ret);
  return ret;
}

c_fn void OSSL_SELF_TEST_free(OSSL_SELF_TEST * st) {
  CRYPTO_free(st, "crypto/self_test_core.c", 108);
}

c_fn void OSSL_SELF_TEST_onbegin(OSSL_SELF_TEST * st, const char * type, const char * desc) {
  if (st != ((void *)0) && st->cb != ((void *)0)) {
    st->phase = "Start";
    st->type = type;
    st->desc = desc;
    self_test_setparams(st);
    (void)st->cb(st->params, st->cb_arg);
  }
}

c_fn void OSSL_SELF_TEST_onend(OSSL_SELF_TEST * st, int ret) {
  if (st != ((void *)0) && st->cb != ((void *)0)) {
    st->phase = (ret == 1 ? "Pass" : "Fail");
    self_test_setparams(st);
    (void)st->cb(st->params, st->cb_arg);
    st->phase = "None";
    st->type = "None";
    st->desc = "None";
  }
}

c_fn int OSSL_SELF_TEST_oncorrupt_byte(OSSL_SELF_TEST * st, unsigned char * bytes) {
  if (st != ((void *)0) && st->cb != ((void *)0)) {
    st->phase = "Corrupt";
    self_test_setparams(st);
    if (!st->cb(st->params, st->cb_arg)) {
      bytes[0] ^= 1;
      return 1;
    }
  }
  return 0;
}

c_tu_end sourceTU

end OpenSSL.Crypto.SelfTestCore
