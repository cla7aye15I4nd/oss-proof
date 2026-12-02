import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommon.ProviderUtil

open C99

c_tu_begin sourceTU "providers/common/provider_util.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_mac_st;

c_typedef struct evp_mac_st EVP_MAC;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_algorithm_st;

c_typedef struct ossl_algorithm_st OSSL_ALGORITHM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_algorithm_st {
  const char * algorithm_names;
  const char * property_definition;
  const OSSL_DISPATCH * implementation;
  const char * algorithm_description;
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto int OPENSSL_strncasecmp(const char * s1, const char * s2, size_t n);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_utf8_string_ptr(const OSSL_PARAM * p, const char * * val);

c_proto OSSL_PARAM * OSSL_PARAM_merge(const OSSL_PARAM * p1, const OSSL_PARAM * p2);

c_proto void OSSL_PARAM_free(OSSL_PARAM * p);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_squeeze_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_digest_fn(void *, const unsigned char *, size_t, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_digest_copyctx_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_serialize_fn(void *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_digest_deserialize_fn(void *, const unsigned char *, size_t);

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_encrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_decrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_update_fn(void *, size_t, unsigned char * *, size_t *, const size_t *, const unsigned char * *, const size_t *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_final_fn(void *, size_t, unsigned char * *, size_t *, const size_t *);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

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

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_CIPHER_up_ref(EVP_CIPHER * cipher);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_MD_up_ref(EVP_MD * md);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto EVP_MAC * EVP_MAC_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto void EVP_MAC_free(EVP_MAC * mac);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_new(EVP_MAC * mac);

c_proto void EVP_MAC_CTX_free(EVP_MAC_CTX * ctx);

c_proto int EVP_MAC_CTX_set_params(EVP_MAC_CTX * ctx, const OSSL_PARAM * params);

c_global extern const char *const OSSL_MAC_PARAM_cipher;

c_global extern const char *const OSSL_MAC_PARAM_digest;

c_global extern const char *const OSSL_MAC_PARAM_properties;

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

c_struct evp_md_st {
  int type;
  int pkey_type;
  int md_size;
  unsigned long flags;
  int origin;
  int block_size;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_digest_newctx_fn * newctx;
  OSSL_FUNC_digest_init_fn * dinit;
  OSSL_FUNC_digest_update_fn * dupdate;
  OSSL_FUNC_digest_final_fn * dfinal;
  OSSL_FUNC_digest_squeeze_fn * dsqueeze;
  OSSL_FUNC_digest_digest_fn * digest;
  OSSL_FUNC_digest_freectx_fn * freectx;
  OSSL_FUNC_digest_copyctx_fn * copyctx;
  OSSL_FUNC_digest_dupctx_fn * dupctx;
  OSSL_FUNC_digest_get_params_fn * get_params;
  OSSL_FUNC_digest_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_digest_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_digest_gettable_params_fn * gettable_params;
  OSSL_FUNC_digest_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_digest_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_digest_serialize_fn * serialize;
  OSSL_FUNC_digest_deserialize_fn * deserialize;
};

c_struct evp_cipher_st {
  int nid;
  int block_size;
  int key_len;
  int iv_len;
  unsigned long flags;
  int origin;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_cipher_newctx_fn * newctx;
  OSSL_FUNC_cipher_encrypt_init_fn * einit;
  OSSL_FUNC_cipher_decrypt_init_fn * dinit;
  OSSL_FUNC_cipher_update_fn * cupdate;
  OSSL_FUNC_cipher_final_fn * cfinal;
  OSSL_FUNC_cipher_cipher_fn * ccipher;
  OSSL_FUNC_cipher_pipeline_encrypt_init_fn * p_einit;
  OSSL_FUNC_cipher_pipeline_decrypt_init_fn * p_dinit;
  OSSL_FUNC_cipher_pipeline_update_fn * p_cupdate;
  OSSL_FUNC_cipher_pipeline_final_fn * p_cfinal;
  OSSL_FUNC_cipher_freectx_fn * freectx;
  OSSL_FUNC_cipher_dupctx_fn * dupctx;
  OSSL_FUNC_cipher_get_params_fn * get_params;
  OSSL_FUNC_cipher_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_cipher_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_cipher_gettable_params_fn * gettable_params;
  OSSL_FUNC_cipher_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_cipher_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_cipher_encrypt_skey_init_fn * einit_skey;
  OSSL_FUNC_cipher_decrypt_skey_init_fn * dinit_skey;
};

c_typedef struct {
  const EVP_CIPHER * cipher;
  EVP_CIPHER * alloc_cipher;
} PROV_CIPHER;

c_typedef struct {
  const EVP_MD * md;
  EVP_MD * alloc_md;
} PROV_DIGEST;

c_proto const EVP_MD * ossl_prov_digest_fetch(PROV_DIGEST * pd, OSSL_LIB_CTX * libctx, const char * mdname, const char * propquery);

c_proto void ossl_prov_digest_reset(PROV_DIGEST * pd);

c_proto int ossl_prov_set_macctx(EVP_MAC_CTX * macctx, const char * ciphername, const char * mdname, const char * properties, const OSSL_PARAM * param);

c_struct ag_capable_st {
  OSSL_ALGORITHM alg;
  int (*capable)(void);
};

c_typedef struct ag_capable_st OSSL_ALGORITHM_CAPABLE;

c_fn void ossl_prov_cipher_reset(PROV_CIPHER * pc) {
  EVP_CIPHER_free(pc->alloc_cipher);
  pc->alloc_cipher = ((void *)0);
  pc->cipher = ((void *)0);
}

c_fn int ossl_prov_cipher_copy(PROV_CIPHER * dst, const PROV_CIPHER * src) {
  if (src->alloc_cipher != ((void *)0) && !EVP_CIPHER_up_ref(src->alloc_cipher))
    return 0;
  dst->cipher = src->cipher;
  dst->alloc_cipher = src->alloc_cipher;
  return 1;
}

c_fn static int set_propq(const OSSL_PARAM * propq, const char * * propquery) {
  *propquery = ((void *)0);
  if (propq != ((void *)0)) {
    if (propq->data_type != 4)
      return 0;
    *propquery = propq->data;
  }
  return 1;
}

c_fn int ossl_prov_cipher_load(PROV_CIPHER * pc, const OSSL_PARAM * cipher, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx) {
  const char * propquery;
  if (!set_propq(propq, &propquery))
    return 0;
  if (cipher == ((void *)0))
    return 1;
  if (cipher->data_type != 4)
    return 0;
  EVP_CIPHER_free(pc->alloc_cipher);
  pc->cipher = pc->alloc_cipher = EVP_CIPHER_fetch(ctx, cipher->data, propquery);
  return pc->cipher != ((void *)0);
}

c_fn const EVP_CIPHER * ossl_prov_cipher_cipher(const PROV_CIPHER * pc) {
  return pc->cipher;
}

c_fn const char * ossl_prov_cipher_skey_type(const char * cipher_name) {
  if (cipher_name != ((void *)0) && OPENSSL_strncasecmp(cipher_name, "AES-", 4) == 0)
    return "AES";
  return "GENERIC-SECRET";
}

c_fn void ossl_prov_digest_reset(PROV_DIGEST * pd) {
  EVP_MD_free(pd->alloc_md);
  pd->alloc_md = ((void *)0);
  pd->md = ((void *)0);
}

c_fn int ossl_prov_digest_copy(PROV_DIGEST * dst, const PROV_DIGEST * src) {
  if (src->alloc_md != ((void *)0) && !EVP_MD_up_ref(src->alloc_md))
    return 0;
  dst->md = src->md;
  dst->alloc_md = src->alloc_md;
  return 1;
}

c_fn const EVP_MD * ossl_prov_digest_fetch(PROV_DIGEST * pd, OSSL_LIB_CTX * libctx, const char * mdname, const char * propquery) {
  EVP_MD_free(pd->alloc_md);
  pd->md = pd->alloc_md = EVP_MD_fetch(libctx, mdname, propquery);
  return pd->md;
}

c_fn int ossl_prov_digest_load(PROV_DIGEST * pd, const OSSL_PARAM * digest, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx) {
  const char * propquery;
  if (!set_propq(propq, &propquery))
    return 0;
  if (digest == ((void *)0))
    return 1;
  if (digest->data_type != 4)
    return 0;
  ossl_prov_digest_fetch(pd, ctx, digest->data, propquery);
  return pd->md != ((void *)0);
}

c_fn void ossl_prov_digest_set_md(PROV_DIGEST * pd, EVP_MD * md) {
  ossl_prov_digest_reset(pd);
  pd->md = pd->alloc_md = md;
}

c_fn const EVP_MD * ossl_prov_digest_md(const PROV_DIGEST * pd) {
  return pd->md;
}

c_fn int ossl_prov_set_macctx(EVP_MAC_CTX * macctx, const char * ciphername, const char * mdname, const char * properties, const OSSL_PARAM * param) {
  OSSL_PARAM mac_params[5];
  OSSL_PARAM * mp = mac_params;
  OSSL_PARAM * mergep;
  int free_merge = 0;
  int ret;
  if (mdname != ((void *)0))
    *mp++ = OSSL_PARAM_construct_utf8_string(OSSL_MAC_PARAM_digest, (char *)mdname, 0);
  if (ciphername != ((void *)0))
    *mp++ = OSSL_PARAM_construct_utf8_string(OSSL_MAC_PARAM_cipher, (char *)ciphername, 0);
  if (properties != ((void *)0))
    *mp++ = OSSL_PARAM_construct_utf8_string(OSSL_MAC_PARAM_properties, (char *)properties, 0);
  *mp = OSSL_PARAM_construct_end();
  if (param == ((void *)0)) {
    mergep = mac_params;
  } else {
    free_merge = 1;
    mergep = OSSL_PARAM_merge(mac_params, param);
    if (mergep == ((void *)0))
      return 0;
  }
  ret = EVP_MAC_CTX_set_params(macctx, mergep);
  if (free_merge == 1)
    OSSL_PARAM_free(mergep);
  return ret;
}

c_fn int ossl_prov_macctx_load(EVP_MAC_CTX * * macctx, const OSSL_PARAM * pmac, const OSSL_PARAM * pcipher, const OSSL_PARAM * pdigest, const OSSL_PARAM * propq, const char * macname, const char * ciphername, const char * mdname, OSSL_LIB_CTX * libctx) {
  const char * properties = ((void *)0);
  if (macname == ((void *)0) && pmac != ((void *)0))
    if (!OSSL_PARAM_get_utf8_string_ptr(pmac, &macname))
      return 0;
  if (propq != ((void *)0) && !OSSL_PARAM_get_utf8_string_ptr(propq, &properties))
    return 0;
  if (macname != ((void *)0)) {
    EVP_MAC * mac = EVP_MAC_fetch(libctx, macname, properties);
    EVP_MAC_CTX_free(*macctx);
    *macctx = mac == ((void *)0) ? ((void *)0) : EVP_MAC_CTX_new(mac);
    EVP_MAC_free(mac);
    if (*macctx == ((void *)0))
      return 0;
  }
  if (*macctx == ((void *)0))
    return 1;
  if (ciphername == ((void *)0) && pcipher != ((void *)0))
    if (!OSSL_PARAM_get_utf8_string_ptr(pcipher, &ciphername))
      return 0;
  if (mdname == ((void *)0) && pdigest != ((void *)0))
    if (!OSSL_PARAM_get_utf8_string_ptr(pdigest, &mdname))
      return 0;
  if (ossl_prov_set_macctx(*macctx, ciphername, mdname, properties, ((void *)0)))
    return 1;
  EVP_MAC_CTX_free(*macctx);
  *macctx = ((void *)0);
  return 0;
}

c_fn void ossl_prov_cache_exported_algorithms(const OSSL_ALGORITHM_CAPABLE * in, OSSL_ALGORITHM * out) {
  int i;
  int j;
  if (out[0].algorithm_names == ((void *)0)) {
    for (i = j = 0; in[i].alg.algorithm_names != ((void *)0); ++i) {
      if (in[i].capable == ((void *)0) || in[i].capable())
        out[j++] = in[i].alg;
    }
    out[j++] = in[i].alg;
  }
}

c_fn int ossl_prov_memdup(const void * src, size_t src_len, unsigned char * * dest, size_t * dest_len) {
  if (src != ((void *)0)) {
    if ((*dest = CRYPTO_memdup((src), src_len, "providers/common/provider_util.c", 252)) == ((void *)0))
      return 0;
    *dest_len = src_len;
  } else {
    *dest = ((void *)0);
    *dest_len = 0;
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.ProvidersCommon.ProviderUtil
