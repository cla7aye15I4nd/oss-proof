import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsExchange.EcxExch

open C99

c_tu_begin sourceTU "providers/implementations/exchange/ecx_exch.c"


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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef_fn void * OSSL_FUNC_keyexch_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_keyexch_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keyexch_derive_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_keyexch_set_peer_fn(void *, void *);

c_typedef_fn void OSSL_FUNC_keyexch_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_keyexch_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_keyexch_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keyexch_gettable_ctx_params_fn(void *, void *);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_typedef enum { ECX_KEY_TYPE_X25519, ECX_KEY_TYPE_X448, ECX_KEY_TYPE_ED25519, ECX_KEY_TYPE_ED448 } ECX_KEY_TYPE;

c_struct ecx_key_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned int haspubkey : 1;
  unsigned char pubkey[57];
  unsigned char * privkey;
  size_t keylen;
  ECX_KEY_TYPE type;
  CRYPTO_REF_COUNT references;
};

c_proto void ossl_ecx_key_free(ECX_KEY * key);

c_proto int ossl_ecx_key_up_ref(ECX_KEY * key);

c_proto int ossl_ecx_compute_key(ECX_KEY * peer, ECX_KEY * priv, size_t keylen, unsigned char * secret, size_t * secretlen, size_t outlen);

c_proto int ossl_prov_is_running(void);

c_proto static void * x25519_newctx(void * arg0);

c_proto static void * x448_newctx(void * arg0);

c_proto static int x25519_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int x448_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecx_set_peer(void * arg0, void * arg1);

c_proto static int ecx_derive(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static void ecx_freectx(void * arg0);

c_proto static void * ecx_dupctx(void * arg0);

c_proto static const OSSL_PARAM * ecx_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int ecx_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_typedef struct {
  size_t keylen;
  ECX_KEY * key;
  ECX_KEY * peerkey;
} PROV_ECX_CTX;

c_fn static void * ecx_newctx(void * provctx, size_t keylen) {
  PROV_ECX_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof(PROV_ECX_CTX)), "providers/implementations/exchange/ecx_exch.c", 57);
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->keylen = keylen;
  return ctx;
}

c_fn static void * x25519_newctx(void * provctx) {
  return ecx_newctx(provctx, 32);
}

c_fn static void * x448_newctx(void * provctx) {
  return ecx_newctx(provctx, 56);
}

c_fn static int ecx_init(void * vecxctx, void * vkey, const char * algname) {
  PROV_ECX_CTX * ecxctx = (PROV_ECX_CTX *)vecxctx;
  ECX_KEY * key = vkey;
  if (!ossl_prov_is_running())
    return 0;
  if (ecxctx == ((void *)0) || key == ((void *)0) || key->keylen != ecxctx->keylen || !ossl_ecx_key_up_ref(key)) {
    (ERR_new(), ERR_set_debug("providers/implementations/exchange/ecx_exch.c", 88, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ossl_ecx_key_free(ecxctx->key);
  ecxctx->key = key;
  ;
  return 1;
}

c_fn static int x25519_init(void * vecxctx, void * vkey, const OSSL_PARAM * params) {
  return ecx_init(vecxctx, vkey, "X25519");
}

c_fn static int x448_init(void * vecxctx, void * vkey, const OSSL_PARAM * params) {
  return ecx_init(vecxctx, vkey, "X448");
}

c_fn static int ecx_set_peer(void * vecxctx, void * vkey) {
  PROV_ECX_CTX * ecxctx = (PROV_ECX_CTX *)vecxctx;
  ECX_KEY * key = vkey;
  if (!ossl_prov_is_running())
    return 0;
  if (ecxctx == ((void *)0) || key == ((void *)0) || key->keylen != ecxctx->keylen || !ossl_ecx_key_up_ref(key)) {
    (ERR_new(), ERR_set_debug("providers/implementations/exchange/ecx_exch.c", 128, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ossl_ecx_key_free(ecxctx->peerkey);
  ecxctx->peerkey = key;
  return 1;
}

c_fn static int ecx_derive(void * vecxctx, unsigned char * secret, size_t * secretlen, size_t outlen) {
  PROV_ECX_CTX * ecxctx = (PROV_ECX_CTX *)vecxctx;
  if (!ossl_prov_is_running())
    return 0;
  return ossl_ecx_compute_key(ecxctx->peerkey, ecxctx->key, ecxctx->keylen, secret, secretlen, outlen);
}

c_fn static void ecx_freectx(void * vecxctx) {
  PROV_ECX_CTX * ecxctx = (PROV_ECX_CTX *)vecxctx;
  ossl_ecx_key_free(ecxctx->key);
  ossl_ecx_key_free(ecxctx->peerkey);
  CRYPTO_free(ecxctx, "providers/implementations/exchange/ecx_exch.c", 155);
}

c_fn static void * ecx_dupctx(void * vecxctx) {
  PROV_ECX_CTX * srcctx = (PROV_ECX_CTX *)vecxctx;
  PROV_ECX_CTX * dstctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  dstctx = CRYPTO_zalloc((sizeof((*srcctx))), "providers/implementations/exchange/ecx_exch.c", 166);
  if (dstctx == ((void *)0))
    return ((void *)0);
  *dstctx = *srcctx;
  if (dstctx->key != ((void *)0) && !ossl_ecx_key_up_ref(dstctx->key)) {
    (ERR_new(), ERR_set_debug("providers/implementations/exchange/ecx_exch.c", 172, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    CRYPTO_free(dstctx, "providers/implementations/exchange/ecx_exch.c", 173);
    return ((void *)0);
  }
  if (dstctx->peerkey != ((void *)0) && !ossl_ecx_key_up_ref(dstctx->peerkey)) {
    (ERR_new(), ERR_set_debug("providers/implementations/exchange/ecx_exch.c", 178, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    ossl_ecx_key_free(dstctx->key);
    CRYPTO_free(dstctx, "providers/implementations/exchange/ecx_exch.c", 180);
    return ((void *)0);
  }
  return dstctx;
}

c_fn static const OSSL_PARAM * ecx_gettable_ctx_params(void * vctx, void * provctx) {
  static OSSL_PARAM params[1] = { { ((void *)0), 0, ((void *)0), 0, 0 } };
  return params;
}

c_fn static int ecx_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  return 1;
}

c_global const OSSL_DISPATCH ossl_x25519_keyexch_functions[9] = {
  { 1, (void (*)(void))x25519_newctx }, { 2, (void (*)(void))x25519_init }, { 3, (void (*)(void))ecx_derive }, { 4, (void (*)(void))ecx_set_peer }, { 5, (void (*)(void))ecx_freectx }, { 6, (void (*)(void))ecx_dupctx }, { 9, (void (*)(void))ecx_get_ctx_params }, { 10, (void (*)(void))ecx_gettable_ctx_params },
  { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_x448_keyexch_functions[9] = {
  { 1, (void (*)(void))x448_newctx }, { 2, (void (*)(void))x448_init }, { 3, (void (*)(void))ecx_derive }, { 4, (void (*)(void))ecx_set_peer }, { 5, (void (*)(void))ecx_freectx }, { 6, (void (*)(void))ecx_dupctx }, { 9, (void (*)(void))ecx_get_ctx_params }, { 10, (void (*)(void))ecx_gettable_ctx_params },
  { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsExchange.EcxExch
