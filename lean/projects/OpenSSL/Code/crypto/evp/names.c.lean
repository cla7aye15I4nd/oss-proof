import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.Names

open C99

c_tu_begin sourceTU "crypto/evp/names.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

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

c_proto int OPENSSL_init_crypto(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings);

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

c_struct obj_name_st {
  int type;
  int alias;
  const char * name;
  const char * data;
};

c_typedef struct obj_name_st OBJ_NAME;

c_proto const char * OBJ_NAME_get(const char * name, int type);

c_proto int OBJ_NAME_add(const char * name, int type, const char * data);

c_proto void OBJ_NAME_cleanup(int type);

c_proto void OBJ_NAME_do_all(int type, void (*fn)(const OBJ_NAME *, void *), void * arg);

c_proto void OBJ_NAME_do_all_sorted(int type, void (*fn)(const OBJ_NAME *, void *), void * arg);

c_proto const char * OBJ_nid2ln(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto void OBJ_sigid_free(void);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto void EVP_PBE_cleanup(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_fwd struct ossl_namemap_st;

c_typedef struct ossl_namemap_st OSSL_NAMEMAP;

c_proto OSSL_NAMEMAP * ossl_namemap_stored(OSSL_LIB_CTX * libctx);

c_proto int ossl_namemap_name2num(const OSSL_NAMEMAP * namemap, const char * name);

c_proto int ossl_namemap_doall_names(const OSSL_NAMEMAP * namemap, int number, void (*fn)(const char *, void *), void * data);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_proto const EVP_CIPHER * evp_get_cipherbyname_ex(OSSL_LIB_CTX * libctx, const char * name);

c_proto const EVP_MD * evp_get_digestbyname_ex(OSSL_LIB_CTX * libctx, const char * name);

c_fn int EVP_add_cipher(const EVP_CIPHER * c) {
  int r;
  if (c == ((void *)0))
    return 0;
  r = OBJ_NAME_add(OBJ_nid2sn(c->nid), 2, (const char *)c);
  if (r == 0)
    return 0;
  r = OBJ_NAME_add(OBJ_nid2ln(c->nid), 2, (const char *)c);
  return r;
}

c_fn int EVP_add_digest(const EVP_MD * md) {
  int r;
  const char * name;
  name = OBJ_nid2sn(md->type);
  r = OBJ_NAME_add(name, 1, (const char *)md);
  if (r == 0)
    return 0;
  r = OBJ_NAME_add(OBJ_nid2ln(md->type), 1, (const char *)md);
  if (r == 0)
    return 0;
  if (md->pkey_type && md->type != md->pkey_type) {
    r = OBJ_NAME_add(OBJ_nid2sn(md->pkey_type), 1 | 32768, name);
    if (r == 0)
      return 0;
    r = OBJ_NAME_add(OBJ_nid2ln(md->pkey_type), 1 | 32768, name);
  }
  return r;
}

c_fn static void cipher_from_name(const char * name, void * data) {
  const EVP_CIPHER * * cipher = data;
  if (*cipher != ((void *)0))
    return;
  *cipher = (const EVP_CIPHER *)OBJ_NAME_get(name, 2);
}

c_fn const EVP_CIPHER * EVP_get_cipherbyname(const char * name) {
  return evp_get_cipherbyname_ex(((void *)0), name);
}

c_fn const EVP_CIPHER * evp_get_cipherbyname_ex(OSSL_LIB_CTX * libctx, const char * name) {
  const EVP_CIPHER * cp;
  OSSL_NAMEMAP * namemap;
  int id;
  int do_retry = 1;
  if (!OPENSSL_init_crypto(4L, ((void *)0)))
    return ((void *)0);
  cp = (const EVP_CIPHER *)OBJ_NAME_get(name, 2);
  if (cp != ((void *)0))
    return cp;
  namemap = ossl_namemap_stored(libctx);
  retry:
  id = ossl_namemap_name2num(namemap, name);
  if (id == 0) {
    EVP_CIPHER * fetched_cipher;
    if (!do_retry)
      return ((void *)0);
    do_retry = 0;
    ERR_set_mark();
    fetched_cipher = EVP_CIPHER_fetch(libctx, name, ((void *)0));
    EVP_CIPHER_free(fetched_cipher);
    ERR_pop_to_mark();
    goto retry;
  }
  if (!ossl_namemap_doall_names(namemap, id, cipher_from_name, &cp))
    return ((void *)0);
  return cp;
}

c_fn static void digest_from_name(const char * name, void * data) {
  const EVP_MD * * md = data;
  if (*md != ((void *)0))
    return;
  *md = (const EVP_MD *)OBJ_NAME_get(name, 1);
}

c_fn const EVP_MD * EVP_get_digestbyname(const char * name) {
  return evp_get_digestbyname_ex(((void *)0), name);
}

c_fn const EVP_MD * evp_get_digestbyname_ex(OSSL_LIB_CTX * libctx, const char * name) {
  const EVP_MD * dp;
  OSSL_NAMEMAP * namemap;
  int id;
  int do_retry = 1;
  if (!OPENSSL_init_crypto(8L, ((void *)0)))
    return ((void *)0);
  dp = (const EVP_MD *)OBJ_NAME_get(name, 1);
  if (dp != ((void *)0))
    return dp;
  namemap = ossl_namemap_stored(libctx);
  retry:
  id = ossl_namemap_name2num(namemap, name);
  if (id == 0) {
    EVP_MD * fetched_md;
    if (!do_retry)
      return ((void *)0);
    do_retry = 0;
    ERR_set_mark();
    fetched_md = EVP_MD_fetch(libctx, name, ((void *)0));
    EVP_MD_free(fetched_md);
    ERR_pop_to_mark();
    goto retry;
  }
  if (!ossl_namemap_doall_names(namemap, id, digest_from_name, &dp))
    return ((void *)0);
  return dp;
}

c_fn void evp_cleanup_int(void) {
  OBJ_NAME_cleanup(6);
  OBJ_NAME_cleanup(2);
  OBJ_NAME_cleanup(1);
  OBJ_NAME_cleanup(-1);
  EVP_PBE_cleanup();
  OBJ_sigid_free();
}

c_struct doall_cipher {
  void * arg;
  void (*fn)(const EVP_CIPHER *, const char *, const char *, void *);
};

c_fn static void do_all_cipher_fn(const OBJ_NAME * nm, void * arg) {
  struct doall_cipher * dc = arg;
  if (nm->alias)
    dc->fn(((void *)0), nm->name, nm->data, dc->arg);
  else
    dc->fn((const EVP_CIPHER *)nm->data, nm->name, ((void *)0), dc->arg);
}

c_fn void EVP_CIPHER_do_all(void (*fn)(const EVP_CIPHER *, const char *, const char *, void *), void * arg) {
  struct doall_cipher dc;
  OPENSSL_init_crypto(4L, ((void *)0));
  dc.fn = fn;
  dc.arg = arg;
  OBJ_NAME_do_all(2, do_all_cipher_fn, &dc);
}

c_fn void EVP_CIPHER_do_all_sorted(void (*fn)(const EVP_CIPHER *, const char *, const char *, void *), void * arg) {
  struct doall_cipher dc;
  OPENSSL_init_crypto(4L, ((void *)0));
  dc.fn = fn;
  dc.arg = arg;
  OBJ_NAME_do_all_sorted(2, do_all_cipher_fn, &dc);
}

c_struct doall_md {
  void * arg;
  void (*fn)(const EVP_MD *, const char *, const char *, void *);
};

c_fn static void do_all_md_fn(const OBJ_NAME * nm, void * arg) {
  struct doall_md * dc = arg;
  if (nm->alias)
    dc->fn(((void *)0), nm->name, nm->data, dc->arg);
  else
    dc->fn((const EVP_MD *)nm->data, nm->name, ((void *)0), dc->arg);
}

c_fn void EVP_MD_do_all(void (*fn)(const EVP_MD *, const char *, const char *, void *), void * arg) {
  struct doall_md dc;
  OPENSSL_init_crypto(8L, ((void *)0));
  dc.fn = fn;
  dc.arg = arg;
  OBJ_NAME_do_all(1, do_all_md_fn, &dc);
}

c_fn void EVP_MD_do_all_sorted(void (*fn)(const EVP_MD *, const char *, const char *, void *), void * arg) {
  struct doall_md dc;
  OPENSSL_init_crypto(8L, ((void *)0));
  dc.fn = fn;
  dc.arg = arg;
  OBJ_NAME_do_all_sorted(1, do_all_md_fn, &dc);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.Names
