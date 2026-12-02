import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.MacLib

open C99

c_tu_begin sourceTU "crypto/evp/mac_lib.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_mac_st;

c_typedef struct evp_mac_st EVP_MAC;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_typedef_fn void * OSSL_FUNC_mac_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_mac_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_mac_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_mac_init_fn(void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_mac_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_mac_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_init_skey_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn void OSSL_FUNC_skeymgmt_free_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_skeymgmt_imp_settable_params_fn(void *);

c_typedef_fn void * OSSL_FUNC_skeymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_skeymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_skeymgmt_gen_settable_params_fn(void *);

c_typedef_fn void * OSSL_FUNC_skeymgmt_generate_fn(void *, const OSSL_PARAM *);

c_typedef_fn const char * OSSL_FUNC_skeymgmt_get_key_id_fn(void *);

c_typedef_fn int OSSL_FUNC_skeymgmt_get_local_keyid_fn(void *, const unsigned char * *, size_t *);

c_typedef_fn int OSSL_FUNC_skeymgmt_get_algorithm_id_fn(void *, const unsigned char * *, size_t *, const unsigned char * *, size_t *);

c_proto EVP_MAC * EVP_MAC_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto int EVP_MAC_up_ref(EVP_MAC * mac);

c_proto void EVP_MAC_free(EVP_MAC * mac);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_new(EVP_MAC * mac);

c_proto void EVP_MAC_CTX_free(EVP_MAC_CTX * ctx);

c_proto int EVP_MAC_CTX_set_params(EVP_MAC_CTX * ctx, const OSSL_PARAM * params);

c_proto size_t EVP_MAC_CTX_get_mac_size(EVP_MAC_CTX * ctx);

c_proto int EVP_MAC_init(EVP_MAC_CTX * ctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto int EVP_MAC_update(EVP_MAC_CTX * ctx, const unsigned char * data, size_t datalen);

c_proto int EVP_MAC_final(EVP_MAC_CTX * ctx, unsigned char * out, size_t * outl, size_t outsize);

c_proto const OSSL_PARAM * EVP_MAC_settable_ctx_params(const EVP_MAC * mac);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_global extern const char *const OSSL_ALG_PARAM_properties;

c_global extern const char *const OSSL_MAC_PARAM_block_size;

c_global extern const char *const OSSL_MAC_PARAM_cipher;

c_global extern const char *const OSSL_MAC_PARAM_digest;

c_global extern const char *const OSSL_MAC_PARAM_size;

c_global extern const char *const OSSL_MAC_PARAM_xof;

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct evp_mac_st {
  OSSL_PROVIDER * prov;
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_mac_newctx_fn * newctx;
  OSSL_FUNC_mac_dupctx_fn * dupctx;
  OSSL_FUNC_mac_freectx_fn * freectx;
  OSSL_FUNC_mac_init_fn * init;
  OSSL_FUNC_mac_update_fn * update;
  OSSL_FUNC_mac_final_fn * final;
  OSSL_FUNC_mac_gettable_params_fn * gettable_params;
  OSSL_FUNC_mac_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_mac_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_mac_get_params_fn * get_params;
  OSSL_FUNC_mac_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_mac_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_mac_init_skey_fn * init_skey;
};

c_struct evp_skey_st {
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  void * keydata;
  EVP_SKEYMGMT * skeymgmt;
};

c_proto void * ossl_provider_ctx(const OSSL_PROVIDER * prov);

c_enum { EVP_MAC_STATE_NEW = 0, EVP_MAC_STATE_INITIALISED, EVP_MAC_STATE_UPDATED, EVP_MAC_STATE_FINALISED };

c_struct evp_mac_ctx_st {
  EVP_MAC * meth;
  void * algctx;
  unsigned int state;
};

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

c_proto int evp_is_a(OSSL_PROVIDER * prov, int number, const char * legacy_name, const char * name);

c_proto int evp_names_do_all(OSSL_PROVIDER * prov, int number, void (*fn)(const char *, void *), void * data);

c_fn EVP_MAC_CTX * EVP_MAC_CTX_new(EVP_MAC * mac) {
  EVP_MAC_CTX * ctx = CRYPTO_zalloc((sizeof(EVP_MAC_CTX)), "crypto/evp/mac_lib.c", 24);
  if (ctx != ((void *)0)) {
    ctx->meth = mac;
    if ((ctx->algctx = mac->newctx(ossl_provider_ctx(mac->prov))) == ((void *)0) || !EVP_MAC_up_ref(mac)) {
      mac->freectx(ctx->algctx);
      (ERR_new(), ERR_set_debug("crypto/evp/mac_lib.c", 31, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
      CRYPTO_free(ctx, "crypto/evp/mac_lib.c", 32);
      ctx = ((void *)0);
    }
  }
  return ctx;
}

c_fn void EVP_MAC_CTX_free(EVP_MAC_CTX * ctx) {
  if (ctx == ((void *)0))
    return;
  ctx->meth->freectx(ctx->algctx);
  ctx->algctx = ((void *)0);
  EVP_MAC_free(ctx->meth);
  CRYPTO_free(ctx, "crypto/evp/mac_lib.c", 47);
}

c_fn EVP_MAC_CTX * EVP_MAC_CTX_dup(const EVP_MAC_CTX * src) {
  EVP_MAC_CTX * dst;
  if (src->algctx == ((void *)0))
    return ((void *)0);
  dst = CRYPTO_malloc((sizeof((*dst))), "crypto/evp/mac_lib.c", 57);
  if (dst == ((void *)0))
    return ((void *)0);
  *dst = *src;
  if (!EVP_MAC_up_ref(dst->meth)) {
    (ERR_new(), ERR_set_debug("crypto/evp/mac_lib.c", 63, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
    CRYPTO_free(dst, "crypto/evp/mac_lib.c", 64);
    return ((void *)0);
  }
  dst->algctx = src->meth->dupctx(src->algctx);
  if (dst->algctx == ((void *)0)) {
    EVP_MAC_CTX_free(dst);
    return ((void *)0);
  }
  return dst;
}

c_fn EVP_MAC * EVP_MAC_CTX_get0_mac(EVP_MAC_CTX * ctx) {
  return ctx->meth;
}

c_fn static size_t get_size_t_ctx_param(EVP_MAC_CTX * ctx, const char * name) {
  size_t sz = 0;
  if (ctx->algctx != ((void *)0)) {
    OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
    params[0] = OSSL_PARAM_construct_size_t(name, &sz);
    if (ctx->meth->get_ctx_params != ((void *)0)) {
      if (ctx->meth->get_ctx_params(ctx->algctx, params))
        return sz;
    } else
      if (ctx->meth->get_params != ((void *)0)) {
        if (ctx->meth->get_params(params))
          return sz;
      }
  }
  return 0;
}

c_fn size_t EVP_MAC_CTX_get_mac_size(EVP_MAC_CTX * ctx) {
  return get_size_t_ctx_param(ctx, OSSL_MAC_PARAM_size);
}

c_fn size_t EVP_MAC_CTX_get_block_size(EVP_MAC_CTX * ctx) {
  return get_size_t_ctx_param(ctx, OSSL_MAC_PARAM_block_size);
}

c_fn int EVP_MAC_init(EVP_MAC_CTX * ctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  if (ctx->meth->init == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/mac_lib.c", 119, __func__), ERR_set_error)(((6 | (2 << 18L))), ((268 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!ctx->meth->init(ctx->algctx, key, keylen, params)) {
    ctx->state = EVP_MAC_STATE_NEW;
    return 0;
  }
  ctx->state = EVP_MAC_STATE_INITIALISED;
  return 1;
}

c_fn int EVP_MAC_init_SKEY(EVP_MAC_CTX * ctx, EVP_SKEY * skey, const OSSL_PARAM * params) {
  if (ctx->meth->init_skey == ((void *)0) || skey->skeymgmt->prov != ctx->meth->prov || ctx->meth->init_skey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/mac_lib.c", 136, __func__), ERR_set_error)(((6 | (2 << 18L))), ((268 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!ctx->meth->init_skey(ctx->algctx, skey->keydata, params)) {
    ctx->state = EVP_MAC_STATE_NEW;
    return 0;
  }
  ctx->state = EVP_MAC_STATE_INITIALISED;
  return 1;
}

c_fn int EVP_MAC_update(EVP_MAC_CTX * ctx, const unsigned char * data, size_t datalen) {
  switch (ctx->state) {
  case EVP_MAC_STATE_NEW:
    (ERR_new(), ERR_set_debug("crypto/evp/mac_lib.c", 151, __func__), ERR_set_error)((6), (151), ((void *)0));
  return 0;
  case EVP_MAC_STATE_FINALISED:
    (ERR_new(), ERR_set_debug("crypto/evp/mac_lib.c", 154, __func__), ERR_set_error)((6), (189), ((void *)0));
  return 0;
  default:
    break;
  }
  if (!ctx->meth->update(ctx->algctx, data, datalen))
    return 0;
  ctx->state = EVP_MAC_STATE_UPDATED;
  return 1;
}

c_fn static int evp_mac_final(EVP_MAC_CTX * ctx, int xof, unsigned char * out, size_t * outl, size_t outsize) {
  size_t l;
  int res;
  OSSL_PARAM params[2];
  size_t macsize;
  if (ctx == ((void *)0) || ctx->meth == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/mac_lib.c", 174, __func__), ERR_set_error)((6), (218), ((void *)0));
    return 0;
  }
  if (ctx->meth->final == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/mac_lib.c", 178, __func__), ERR_set_error)((6), (188), ((void *)0));
    return 0;
  }
  macsize = EVP_MAC_CTX_get_mac_size(ctx);
  if (out == ((void *)0)) {
    if (outl == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/mac_lib.c", 185, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    *outl = macsize;
    return 1;
  }
  switch (ctx->state) {
  case EVP_MAC_STATE_NEW:
    (ERR_new(), ERR_set_debug("crypto/evp/mac_lib.c", 193, __func__), ERR_set_error)((6), (151), ((void *)0));
  return 0;
  case EVP_MAC_STATE_FINALISED:
    (ERR_new(), ERR_set_debug("crypto/evp/mac_lib.c", 196, __func__), ERR_set_error)((6), (188), ((void *)0));
  return 0;
  default:
    break;
  }
  if (outsize < macsize) {
    (ERR_new(), ERR_set_debug("crypto/evp/mac_lib.c", 202, __func__), ERR_set_error)((6), (155), ((void *)0));
    return 0;
  }
  if (xof) {
    params[0] = OSSL_PARAM_construct_int(OSSL_MAC_PARAM_xof, &xof);
    params[1] = OSSL_PARAM_construct_end();
    if (EVP_MAC_CTX_set_params(ctx, params) <= 0) {
      (ERR_new(), ERR_set_debug("crypto/evp/mac_lib.c", 210, __func__), ERR_set_error)((6), (227), ((void *)0));
      return 0;
    }
  }
  res = ctx->meth->final(ctx->algctx, out, &l, outsize);
  ctx->state = EVP_MAC_STATE_FINALISED;
  if (outl != ((void *)0))
    *outl = l;
  return res;
}

c_fn int EVP_MAC_final(EVP_MAC_CTX * ctx, unsigned char * out, size_t * outl, size_t outsize) {
  return evp_mac_final(ctx, 0, out, outl, outsize);
}

c_fn int EVP_MAC_finalXOF(EVP_MAC_CTX * ctx, unsigned char * out, size_t outsize) {
  return evp_mac_final(ctx, 1, out, ((void *)0), outsize);
}

c_fn int EVP_MAC_get_params(EVP_MAC * mac, OSSL_PARAM * params) {
  if (mac->get_params != ((void *)0))
    return mac->get_params(params);
  return 1;
}

c_fn int EVP_MAC_CTX_get_params(EVP_MAC_CTX * ctx, OSSL_PARAM * params) {
  if (ctx->meth->get_ctx_params != ((void *)0))
    return ctx->meth->get_ctx_params(ctx->algctx, params);
  return 1;
}

c_fn int EVP_MAC_CTX_set_params(EVP_MAC_CTX * ctx, const OSSL_PARAM * params) {
  if (ctx->meth->init != ((void *)0) && OSSL_PARAM_locate_const(params, "key") != ((void *)0))
    return EVP_MAC_init(ctx, ((void *)0), 0, params);
  if (ctx->meth->set_ctx_params != ((void *)0))
    return ctx->meth->set_ctx_params(ctx->algctx, params);
  return 1;
}

c_fn int evp_mac_get_number(const EVP_MAC * mac) {
  return mac->name_id;
}

c_fn const char * EVP_MAC_get0_name(const EVP_MAC * mac) {
  return mac->type_name;
}

c_fn const char * EVP_MAC_get0_description(const EVP_MAC * mac) {
  return mac->description;
}

c_fn int EVP_MAC_is_a(const EVP_MAC * mac, const char * name) {
  return mac != ((void *)0) && evp_is_a(mac->prov, mac->name_id, ((void *)0), name);
}

c_fn int EVP_MAC_names_do_all(const EVP_MAC * mac, void (*fn)(const char *, void *), void * data) {
  if (mac->prov != ((void *)0))
    return evp_names_do_all(mac->prov, mac->name_id, fn, data);
  return 1;
}

c_fn unsigned char * EVP_Q_mac(OSSL_LIB_CTX * libctx, const char * name, const char * propq, const char * subalg, const OSSL_PARAM * params, const void * key, size_t keylen, const unsigned char * data, size_t datalen, unsigned char * out, size_t outsize, size_t * outlen) {
  EVP_MAC * mac = EVP_MAC_fetch(libctx, name, propq);
  OSSL_PARAM subalg_param[3];
  OSSL_PARAM * p = subalg_param;
  EVP_MAC_CTX * ctx = ((void *)0);
  size_t len = 0;
  unsigned char * res = ((void *)0);
  if (outlen != ((void *)0))
    *outlen = 0;
  if (mac == ((void *)0))
    return ((void *)0);
  if (subalg != ((void *)0)) {
    const OSSL_PARAM * defined_params = EVP_MAC_settable_ctx_params(mac);
    const char * param_name = OSSL_MAC_PARAM_digest;
    if (OSSL_PARAM_locate_const(defined_params, param_name) == ((void *)0)) {
      param_name = OSSL_MAC_PARAM_cipher;
      if (OSSL_PARAM_locate_const(defined_params, param_name) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/evp/mac_lib.c", 330, __func__), ERR_set_error)((6), ((262 | (2 << 18L))), ((void *)0));
        goto err;
      }
    }
    *p++ = OSSL_PARAM_construct_utf8_string(param_name, (char *)subalg, 0);
  }
  if (propq != ((void *)0))
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_ALG_PARAM_properties, (char *)propq, 0);
  *p = OSSL_PARAM_construct_end();
  if (key == ((void *)0) && keylen == 0)
    key = data;
  if ((ctx = EVP_MAC_CTX_new(mac)) != ((void *)0) && EVP_MAC_CTX_set_params(ctx, subalg_param) && EVP_MAC_CTX_set_params(ctx, params) && EVP_MAC_init(ctx, key, keylen, params) && EVP_MAC_update(ctx, data, datalen) && EVP_MAC_final(ctx, out, &len, outsize)) {
    if (out == ((void *)0)) {
      out = CRYPTO_malloc(len, "crypto/evp/mac_lib.c", 364);
      if (out != ((void *)0) && !EVP_MAC_final(ctx, out, ((void *)0), len)) {
        CRYPTO_free(out, "crypto/evp/mac_lib.c", 366);
        out = ((void *)0);
      }
    }
    res = out;
    if (res != ((void *)0) && outlen != ((void *)0))
      *outlen = len;
  }
  err:
  EVP_MAC_CTX_free(ctx);
  EVP_MAC_free(mac);
  return res;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.MacLib
