import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.SLib

open C99

c_tu_begin sourceTU "crypto/evp/s_lib.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_skey_st;

c_typedef struct evp_skey_st EVP_SKEY;

c_fwd struct evp_skeymgmt_st;

c_typedef struct evp_skeymgmt_st EVP_SKEYMGMT;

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

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_get_octet_string_ptr(const OSSL_PARAM * p, const void * * val, size_t * used_len);

c_typedef_fn void OSSL_FUNC_skeymgmt_free_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_skeymgmt_imp_settable_params_fn(void *);

c_typedef_fn void * OSSL_FUNC_skeymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_skeymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_skeymgmt_gen_settable_params_fn(void *);

c_typedef_fn void * OSSL_FUNC_skeymgmt_generate_fn(void *, const OSSL_PARAM *);

c_typedef_fn const char * OSSL_FUNC_skeymgmt_get_key_id_fn(void *);

c_typedef_fn int OSSL_FUNC_skeymgmt_get_local_keyid_fn(void *, const unsigned char * *, size_t *);

c_typedef_fn int OSSL_FUNC_skeymgmt_get_algorithm_id_fn(void *, const unsigned char * *, size_t *, const unsigned char * *, size_t *);

c_proto EVP_SKEYMGMT * EVP_SKEYMGMT_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_SKEYMGMT_up_ref(EVP_SKEYMGMT * keymgmt);

c_proto void EVP_SKEYMGMT_free(EVP_SKEYMGMT * keymgmt);

c_proto int EVP_SKEYMGMT_is_a(const EVP_SKEYMGMT * keymgmt, const char * name);

c_proto EVP_SKEY * EVP_SKEY_import(OSSL_LIB_CTX * libctx, const char * skeymgmtname, const char * propquery, int selection, const OSSL_PARAM * params);

c_proto int EVP_SKEY_export(const EVP_SKEY * skey, int selection, OSSL_CALLBACK * export_cb, void * export_cbarg);

c_proto int EVP_SKEY_up_ref(EVP_SKEY * skey);

c_proto void EVP_SKEY_free(EVP_SKEY * skey);

c_global extern const char *const OSSL_SKEY_PARAM_raw_bytes;

c_proto const char * ossl_provider_name(const OSSL_PROVIDER * prov);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fn static inline _Bool CRYPTO_UP_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_add(&refcnt->val, 1, memory_order_relaxed) + 1;
  return 1;
}

c_fn static inline int CRYPTO_DOWN_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_sub(&refcnt->val, 1, memory_order_release) - 1;
  if (*ret == 0)
    __c11_atomic_thread_fence(memory_order_acquire);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int CRYPTO_NEW_REF(CRYPTO_REF_COUNT * refcnt, int n) {
  refcnt->val = n;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void CRYPTO_FREE_REF(CRYPTO_REF_COUNT * refcnt) {
}

c_struct evp_skey_st {
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  void * keydata;
  EVP_SKEYMGMT * skeymgmt;
};

c_proto EVP_SKEY * evp_skey_alloc(EVP_SKEYMGMT * skeymgmt);

c_proto void evp_skeymgmt_freedata(const EVP_SKEYMGMT * keymgmt, void * keyddata);

c_proto void * evp_skeymgmt_import(const EVP_SKEYMGMT * skeymgmt, int selection, const OSSL_PARAM * params);

c_proto int evp_skeymgmt_export(const EVP_SKEYMGMT * skeymgmt, void * keydata, int selection, OSSL_CALLBACK * param_cb, void * cbarg);

c_proto void * evp_skeymgmt_generate(const EVP_SKEYMGMT * skeymgmt, const OSSL_PARAM * params);

c_proto EVP_SKEYMGMT * evp_skeymgmt_fetch_from_prov(OSSL_PROVIDER * prov, const char * name, const char * properties);

c_struct evp_skeymgmt_st {
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_skeymgmt_imp_settable_params_fn * imp_params;
  OSSL_FUNC_skeymgmt_import_fn * import;
  OSSL_FUNC_skeymgmt_export_fn * export;
  OSSL_FUNC_skeymgmt_gen_settable_params_fn * gen_params;
  OSSL_FUNC_skeymgmt_generate_fn * generate;
  OSSL_FUNC_skeymgmt_get_key_id_fn * get_key_id;
  OSSL_FUNC_skeymgmt_get_local_keyid_fn * get_local_keyid;
  OSSL_FUNC_skeymgmt_get_algorithm_id_fn * get_algorithm_id;
  OSSL_FUNC_skeymgmt_free_fn * free;
};

c_fn int EVP_SKEY_export(const EVP_SKEY * skey, int selection, OSSL_CALLBACK * export_cb, void * export_cbarg) {
  if (skey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/s_lib.c", 25, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return evp_skeymgmt_export(skey->skeymgmt, skey->keydata, selection, export_cb, export_cbarg);
}

c_fn EVP_SKEY * evp_skey_alloc(EVP_SKEYMGMT * skeymgmt) {
  EVP_SKEY * skey;
  if (!__builtin_expect(!!((skeymgmt != ((void *)0)) != 0), 1))
    return ((void *)0);
  if ((skey = CRYPTO_zalloc((sizeof((*skey))), "crypto/evp/s_lib.c", 39)) == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_NEW_REF(&skey->references, 1))
    goto err;
  skey->lock = CRYPTO_THREAD_lock_new();
  if (skey->lock == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/s_lib.c", 47, __func__), ERR_set_error)((6), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_SKEYMGMT_up_ref(skeymgmt)) {
    skey->skeymgmt = skeymgmt;
    return skey;
  } else {
    goto err;
  }
  err:
  CRYPTO_FREE_REF(&skey->references);
  CRYPTO_THREAD_lock_free(skey->lock);
  CRYPTO_free(skey, "crypto/evp/s_lib.c", 60);
  return ((void *)0);
}

c_fn static EVP_SKEY * evp_skey_alloc_fetch(OSSL_LIB_CTX * libctx, const char * skeymgmtname, const char * propquery) {
  EVP_SKEYMGMT * skeymgmt;
  EVP_SKEY * skey;
  skeymgmt = EVP_SKEYMGMT_fetch(libctx, skeymgmtname, propquery);
  if (skeymgmt == ((void *)0)) {
    skeymgmt = EVP_SKEYMGMT_fetch(libctx, "GENERIC-SECRET", propquery);
    if (skeymgmt == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/s_lib.c", 79, __func__), ERR_set_error)((6), ((269 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
  }
  skey = evp_skey_alloc(skeymgmt);
  EVP_SKEYMGMT_free(skeymgmt);
  return skey;
}

c_fn EVP_SKEY * EVP_SKEY_import(OSSL_LIB_CTX * libctx, const char * skeymgmtname, const char * propquery, int selection, const OSSL_PARAM * params) {
  EVP_SKEY * skey = evp_skey_alloc_fetch(libctx, skeymgmtname, propquery);
  if (skey == ((void *)0))
    return ((void *)0);
  skey->keydata = evp_skeymgmt_import(skey->skeymgmt, selection, params);
  if (skey->keydata == ((void *)0))
    goto err;
  return skey;
  err:
  EVP_SKEY_free(skey);
  return ((void *)0);
}

c_fn EVP_SKEY * EVP_SKEY_import_SKEYMGMT(OSSL_LIB_CTX * libctx, EVP_SKEYMGMT * skeymgmt, int selection, const OSSL_PARAM * params) {
  EVP_SKEY * skey = evp_skey_alloc(skeymgmt);
  if (skey == ((void *)0))
    return ((void *)0);
  skey->keydata = evp_skeymgmt_import(skey->skeymgmt, selection, params);
  if (skey->keydata == ((void *)0))
    goto err;
  return skey;
  err:
  EVP_SKEY_free(skey);
  return ((void *)0);
}

c_fn EVP_SKEY * EVP_SKEY_generate(OSSL_LIB_CTX * libctx, const char * skeymgmtname, const char * propquery, const OSSL_PARAM * params) {
  EVP_SKEY * skey = evp_skey_alloc_fetch(libctx, skeymgmtname, propquery);
  if (skey == ((void *)0))
    return ((void *)0);
  skey->keydata = evp_skeymgmt_generate(skey->skeymgmt, params);
  if (skey->keydata == ((void *)0))
    goto err;
  return skey;
  err:
  EVP_SKEY_free(skey);
  return ((void *)0);
}

c_struct raw_key_details_st {
  const void * * key;
  size_t * len;
};

c_fn static int get_secret_key(const OSSL_PARAM * params, void * arg) {
  const OSSL_PARAM * p = ((void *)0);
  struct raw_key_details_st * raw_key = arg;
  if ((p = OSSL_PARAM_locate_const(params, "raw-bytes")) != ((void *)0))
    return OSSL_PARAM_get_octet_string_ptr(p, raw_key->key, raw_key->len);
  return 0;
}

c_fn static int get_key_length(const OSSL_PARAM * params, void * arg) {
  const OSSL_PARAM * p = ((void *)0);
  size_t * len = arg;
  if ((p = OSSL_PARAM_locate_const(params, "key-length")) != ((void *)0))
    return OSSL_PARAM_get_size_t(p, len);
  return 0;
}

c_fn int EVP_SKEY_get0_raw_key(const EVP_SKEY * skey, const unsigned char * * key, size_t * len) {
  struct raw_key_details_st raw_key;
  if (skey == ((void *)0) || len == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/s_lib.c", 180, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (key == ((void *)0))
    return evp_skeymgmt_export(skey->skeymgmt, skey->keydata, 1, get_key_length, len);
  raw_key.key = (const void * *)key;
  raw_key.len = len;
  return evp_skeymgmt_export(skey->skeymgmt, skey->keydata, 2, get_secret_key, &raw_key);
}

c_fn EVP_SKEY * EVP_SKEY_import_raw_key(OSSL_LIB_CTX * libctx, const char * skeymgmtname, unsigned char * key, size_t keylen, const char * propquery) {
  OSSL_PARAM params[2];
  params[0] = OSSL_PARAM_construct_octet_string(OSSL_SKEY_PARAM_raw_bytes, (void *)key, keylen);
  params[1] = OSSL_PARAM_construct_end();
  return EVP_SKEY_import(libctx, skeymgmtname, propquery, 2, params);
}

c_fn int EVP_SKEY_up_ref(EVP_SKEY * skey) {
  int i;
  if (!CRYPTO_UP_REF(&skey->references, &i))
    return 0;
  ((void)0);
  ;
  ;
  return i > 1 ? 1 : 0;
}

c_fn void EVP_SKEY_free(EVP_SKEY * skey) {
  int i;
  if (skey == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&skey->references, &i);
  ((void)0);
  ;
  if (i > 0)
    return;
  ;
  evp_skeymgmt_freedata(skey->skeymgmt, skey->keydata);
  EVP_SKEYMGMT_free(skey->skeymgmt);
  CRYPTO_THREAD_lock_free(skey->lock);
  CRYPTO_FREE_REF(&skey->references);
  CRYPTO_free(skey, "crypto/evp/s_lib.c", 246);
}

c_fn const char * EVP_SKEY_get0_key_id(const EVP_SKEY * skey) {
  if (skey == ((void *)0))
    return ((void *)0);
  if (skey->skeymgmt->get_key_id)
    return skey->skeymgmt->get_key_id(skey->keydata);
  return ((void *)0);
}

c_fn const char * EVP_SKEY_get0_skeymgmt_name(const EVP_SKEY * skey) {
  if (skey == ((void *)0))
    return ((void *)0);
  return skey->skeymgmt->type_name;
}

c_fn const char * EVP_SKEY_get0_provider_name(const EVP_SKEY * skey) {
  if (skey == ((void *)0))
    return ((void *)0);
  return ossl_provider_name(skey->skeymgmt->prov);
}

c_fn int EVP_SKEY_is_a(const EVP_SKEY * skey, const char * name) {
  if (skey == ((void *)0))
    return 0;
  return EVP_SKEYMGMT_is_a(skey->skeymgmt, name);
}

c_struct transfer_cb_ctx {
  int selection;
  EVP_SKEYMGMT * skeymgmt;
  void * keydata;
};

c_fn static int transfer_cb(const OSSL_PARAM * params, void * arg) {
  struct transfer_cb_ctx * ctx = arg;
  ctx->keydata = evp_skeymgmt_import(ctx->skeymgmt, ctx->selection, params);
  return 1;
}

c_fn EVP_SKEY * EVP_SKEY_to_provider(EVP_SKEY * skey, OSSL_LIB_CTX * libctx, OSSL_PROVIDER * prov, const char * propquery) {
  struct transfer_cb_ctx ctx = { 0 };
  EVP_SKEYMGMT * skeymgmt = ((void *)0);
  EVP_SKEY * ret = ((void *)0);
  if (skey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/s_lib.c", 306, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (prov != ((void *)0)) {
    if (skey->skeymgmt->prov == prov) {
      skeymgmt = skey->skeymgmt;
      if (!EVP_SKEYMGMT_up_ref(skeymgmt))
        goto err;
    } else {
      skeymgmt = evp_skeymgmt_fetch_from_prov(prov, skey->skeymgmt->type_name, propquery);
    }
  } else {
    skeymgmt = EVP_SKEYMGMT_fetch(libctx, skey->skeymgmt->type_name, propquery);
  }
  if (skeymgmt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/s_lib.c", 326, __func__), ERR_set_error)((6), ((269 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (skey->skeymgmt->name_id == skeymgmt->name_id && skey->skeymgmt->prov == skeymgmt->prov) {
    if (!EVP_SKEY_up_ref(skey))
      goto err;
    EVP_SKEYMGMT_free(skeymgmt);
    return skey;
  }
  ctx.selection = (1 | 2);
  ctx.skeymgmt = skeymgmt;
  if (!EVP_SKEY_export(skey, ctx.selection, transfer_cb, &ctx))
    goto err;
  if (ctx.keydata == ((void *)0))
    goto err;
  ret = evp_skey_alloc(skeymgmt);
  if (ret == ((void *)0))
    goto err;
  ret->keydata = ctx.keydata;
  EVP_SKEYMGMT_free(skeymgmt);
  return ret;
  err:
  EVP_SKEYMGMT_free(skeymgmt);
  EVP_SKEY_free(ret);
  return ((void *)0);
}

c_fn int EVP_SKEY_get0_local_keyid(const EVP_SKEY * skey, const unsigned char * * id, size_t * len) {
  if (skey == ((void *)0) || id == ((void *)0) || len == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/s_lib.c", 369, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (skey->skeymgmt->get_local_keyid == ((void *)0))
    return 0;
  return skey->skeymgmt->get_local_keyid(skey->keydata, id, len);
}

c_fn int EVP_SKEY_get0_algorithm_id(const EVP_SKEY * skey, const unsigned char * * oid, size_t * oid_len, const unsigned char * * params, size_t * params_len) {
  int ret_oid = 0;
  int ret_params = 0;
  if (skey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/s_lib.c", 386, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (skey->skeymgmt->get_algorithm_id == ((void *)0))
    return 0;
  if (oid != ((void *)0) && oid_len != ((void *)0))
    ret_oid = 1;
  if (params != ((void *)0) && params_len != ((void *)0))
    ret_params = 1;
  if (ret_oid == 0 && ret_params == 0)
    return 0;
  if (ret_oid == 0 && (oid != ((void *)0) || oid_len != ((void *)0)))
    return 0;
  if (ret_params == 0 && (params != ((void *)0) || params_len != ((void *)0)))
    return 0;
  return skey->skeymgmt->get_algorithm_id(skey->keydata, oid, oid_len, params, params_len);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.SLib
