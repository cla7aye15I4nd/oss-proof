import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.EvpEnc

open C99

c_tu_begin sourceTU "crypto/evp/evp_enc.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef __uint8_t uint8_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_skey_st;

c_typedef struct evp_skey_st EVP_SKEY;

c_fwd struct evp_skeymgmt_st;

c_typedef struct evp_skeymgmt_st EVP_SKEYMGMT;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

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

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto OSSL_PARAM OSSL_PARAM_construct_uint(const char * key, unsigned int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_newctx_fn * OSSL_FUNC_cipher_newctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_newctx_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_encrypt_init_fn * OSSL_FUNC_cipher_encrypt_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_encrypt_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_decrypt_init_fn * OSSL_FUNC_cipher_decrypt_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_decrypt_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_update_fn * OSSL_FUNC_cipher_update(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_update_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_final_fn * OSSL_FUNC_cipher_final(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_final_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_cipher_fn * OSSL_FUNC_cipher_cipher(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_cipher_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_cipher_pipeline_encrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_pipeline_encrypt_init_fn * OSSL_FUNC_cipher_pipeline_encrypt_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_pipeline_encrypt_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_cipher_pipeline_decrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_pipeline_decrypt_init_fn * OSSL_FUNC_cipher_pipeline_decrypt_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_pipeline_decrypt_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_cipher_pipeline_update_fn(void *, size_t, unsigned char * *, size_t *, const size_t *, const unsigned char * *, const size_t *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_pipeline_update_fn * OSSL_FUNC_cipher_pipeline_update(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_pipeline_update_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_cipher_pipeline_final_fn(void *, size_t, unsigned char * *, size_t *, const size_t *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_pipeline_final_fn * OSSL_FUNC_cipher_pipeline_final(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_pipeline_final_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_freectx_fn * OSSL_FUNC_cipher_freectx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_freectx_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_cipher_dupctx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_dupctx_fn * OSSL_FUNC_cipher_dupctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_dupctx_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_get_params_fn * OSSL_FUNC_cipher_get_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_get_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_get_ctx_params_fn * OSSL_FUNC_cipher_get_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_get_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_set_ctx_params_fn * OSSL_FUNC_cipher_set_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_set_ctx_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_gettable_params_fn * OSSL_FUNC_cipher_gettable_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_gettable_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_settable_ctx_params_fn * OSSL_FUNC_cipher_settable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_settable_ctx_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_gettable_ctx_params_fn * OSSL_FUNC_cipher_gettable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_gettable_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_cipher_encrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_encrypt_skey_init_fn * OSSL_FUNC_cipher_encrypt_skey_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_encrypt_skey_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_cipher_decrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cipher_decrypt_skey_init_fn * OSSL_FUNC_cipher_decrypt_skey_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cipher_decrypt_skey_init_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_skeymgmt_free_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_skeymgmt_imp_settable_params_fn(void *);

c_typedef_fn void * OSSL_FUNC_skeymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_skeymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_skeymgmt_gen_settable_params_fn(void *);

c_typedef_fn void * OSSL_FUNC_skeymgmt_generate_fn(void *, const OSSL_PARAM *);

c_typedef_fn const char * OSSL_FUNC_skeymgmt_get_key_id_fn(void *);

c_typedef_fn int OSSL_FUNC_skeymgmt_get_local_keyid_fn(void *, const unsigned char * *, size_t *);

c_typedef_fn int OSSL_FUNC_skeymgmt_get_algorithm_id_fn(void *, const unsigned char * *, size_t *, const unsigned char * *, size_t *);

c_proto const char * OBJ_NAME_get(const char * name, int type);

c_proto const char * OBJ_nid2sn(int n);

c_typedef struct {
  unsigned char * out;
  const unsigned char * inp;
  size_t len;
  unsigned int interleave;
} EVP_CTRL_TLS1_1_MULTIBLOCK_PARAM;

c_proto int EVP_CIPHER_get_nid(const EVP_CIPHER * cipher);

c_proto const OSSL_PROVIDER * EVP_CIPHER_get0_provider(const EVP_CIPHER * cipher);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_CIPHER_can_pipeline(const EVP_CIPHER * cipher, int enc);

c_proto int EVP_CIPHER_up_ref(EVP_CIPHER * cipher);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_CTX_get_block_size(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_key_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_iv_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_copy(EVP_CIPHER_CTX * out, const EVP_CIPHER_CTX * in);

c_proto int EVP_EncryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_EncryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl);

c_proto int EVP_EncryptFinal(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl);

c_proto int EVP_DecryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_DecryptFinal(EVP_CIPHER_CTX * ctx, unsigned char * outm, int * outl);

c_proto int EVP_DecryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * outm, int * outl);

c_proto int EVP_CipherInit(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, const unsigned char * iv, int enc);

c_proto int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc);

c_proto int EVP_CipherInit_ex2(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, const unsigned char * iv, int enc, const OSSL_PARAM * params);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto int EVP_CIPHER_CTX_reset(EVP_CIPHER_CTX * c);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int EVP_CIPHER_CTX_set_padding(EVP_CIPHER_CTX * c, int pad);

c_proto int EVP_CIPHER_CTX_ctrl(EVP_CIPHER_CTX * ctx, int type, int arg, void * ptr);

c_proto int EVP_CIPHER_CTX_set_params(EVP_CIPHER_CTX * ctx, const OSSL_PARAM * params);

c_proto const OSSL_PARAM * EVP_CIPHER_settable_ctx_params(const EVP_CIPHER * cipher);

c_proto int EVP_SKEY_get0_raw_key(const EVP_SKEY * skey, const unsigned char * * key, size_t * len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_global extern const char *const OSSL_CIPHER_PARAM_aead_mac_key;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tag;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_aad;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_aad_pad;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_get_iv_gen;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_iv_fixed;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_set_iv_inv;

c_global extern const char *const OSSL_CIPHER_PARAM_ivlen;

c_global extern const char *const OSSL_CIPHER_PARAM_keylen;

c_global extern const char *const OSSL_CIPHER_PARAM_padding;

c_global extern const char *const OSSL_CIPHER_PARAM_random_key;

c_global extern const char *const OSSL_CIPHER_PARAM_rc2_keybits;

c_global extern const char *const OSSL_CIPHER_PARAM_rounds;

c_global extern const char *const OSSL_CIPHER_PARAM_speed;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock_aad;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock_aad_packlen;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock_enc;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock_enc_in;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock_enc_len;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock_interleave;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock_max_bufsize;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock_max_send_fragment;

c_proto int ossl_provider_up_ref(OSSL_PROVIDER * prov);

c_proto void ossl_provider_free(OSSL_PROVIDER * prov);

c_proto void * ossl_provider_ctx(const OSSL_PROVIDER * prov);

c_proto OSSL_LIB_CTX * ossl_provider_libctx(const OSSL_PROVIDER * prov);

c_proto char * ossl_algorithm_get1_first_name(const OSSL_ALGORITHM * algo);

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

c_struct evp_skey_st {
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  void * keydata;
  EVP_SKEYMGMT * skeymgmt;
};

c_struct evp_cipher_ctx_st {
  const EVP_CIPHER * cipher;
  int encrypt;
  int buf_len;
  unsigned char oiv[16];
  unsigned char iv[16];
  unsigned char buf[32];
  int num;
  void * app_data;
  int key_len;
  int iv_len;
  unsigned long flags;
  void * cipher_data;
  int final_used;
  int block_mask;
  unsigned char final[32];
  size_t numpipes;
  void * algctx;
  EVP_CIPHER * fetched_cipher;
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

c_proto void * evp_generic_fetch(OSSL_LIB_CTX * ctx, int operation_id, const char * name, const char * properties, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto void * evp_generic_fetch_from_prov(OSSL_PROVIDER * prov, int operation_id, const char * name, const char * properties, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto void evp_generic_do_all(OSSL_LIB_CTX * libctx, int operation_id, void (*user_fn)(void *, void *), void * user_arg, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto EVP_CIPHER * evp_cipher_new(void);

c_proto int evp_do_ciph_ctx_getparams(const EVP_CIPHER * ciph, void * provctx, OSSL_PARAM * params);

c_proto int evp_do_ciph_ctx_setparams(const EVP_CIPHER * ciph, void * provctx, OSSL_PARAM * params);

c_proto void evp_cipher_free_int(EVP_CIPHER * md);

c_proto int evp_names_do_all(OSSL_PROVIDER * prov, int number, void (*fn)(const char *, void *), void * data);

c_proto int evp_cipher_cache_constants(EVP_CIPHER * cipher);

c_struct EVP_CIPHER_do_all_provided_thunk {
  void (*fn)(EVP_CIPHER *, void *);
  void * arg;
};

c_pp "__attribute__((unused))"
c_fn static inline void EVP_CIPHER_do_all_provided_thunk(void * method, void * arg) {
  struct EVP_CIPHER_do_all_provided_thunk * t = arg;
  (*t->fn)((EVP_CIPHER *)method, t->arg);
}

c_struct evp_cipher_len_params_st {
  OSSL_PARAM * ivlen;
  OSSL_PARAM * keylen;
};

c_pp "__attribute__((unused))"
c_fn static int evp_cipher_len_params_decoder(const OSSL_PARAM * p, struct evp_cipher_len_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : -1) {
        default:
          break;
        case 3935:
          goto ossl_cipher_param_ivlen;
        case 3830:
          goto ossl_cipher_param_keylen;
        }
      switch (s[0]) {
      default:
        break;
      case 'i':
        if (__builtin_expect(!!(strcmp("vlen", s + 1) == 0), 1)) {
          ossl_cipher_param_ivlen:
          if (__builtin_expect(!!(r->ivlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./crypto/evp/evp_enc.inc", 65, __func__), ERR_set_error)(6, (262 | (2 << 18L)), "param %s is repeated", s);
            return 0;
          }
          r->ivlen = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./crypto/evp/evp_enc.inc", 77, __func__), ERR_set_error)(6, (262 | (2 << 18L)), "param %s is repeated", s);
            return 0;
          }
          r->keylen = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_add_int(int a, int b, int * err) {
  int r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a < 0 ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_sub_int(int a, int b, int * err) {
  int r;
  if (!__builtin_sub_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a < 0 ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_mul_int(int a, int b, int * err) {
  int r;
  if (!__builtin_mul_overflow(a, b, &r))
    return r;
  *err |= 1;
  return (a < 0) ^ (b < 0) ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_div_int(int a, int b, int * err) {
  if (b == 0) {
    *err |= 1;
    return a < 0 ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  if (b == -1 && a == (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1)) {
    *err |= 1;
    return ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  return a / b;
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_mod_int(int a, int b, int * err) {
  if (b == 0) {
    *err |= 1;
    return 0;
  }
  if (b == -1 && a == (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1)) {
    *err |= 1;
    return ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  return a % b;
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_div_round_up_int(int a, int b, int * errp) {
  int x;
  int * err;
  int err_local = 0;
  err = errp != ((void *)0) ? errp : &err_local;
  if (b > 0 && a > 0) {
    if (a < ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - b)
      return (a + b - 1) / b;
    return a / b + (a % b != 0);
  }
  if (b == 0) {
    *err |= 1;
    return a == 0 ? 0 : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  if (a == 0)
    return 0;
  x = safe_mod_int(a, b, err);
  return safe_add_int(safe_div_int(a, b, err), x != 0, err);
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_neg_int(int a, int * err) {
  if (a != (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1))
    return -a;
  *err |= 1;
  return (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1);
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_muldiv_int(int a, int b, int c, int * err) {
  int e2 = 0;
  int negative;
  int q;
  int r;
  int x;
  int y;
  if (c == 0) {
    *err |= 1;
    return a == 0 || b == 0 ? 0 : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  x = safe_mul_int(a, b, &e2);
  if (!e2)
    return safe_div_int(x, c, err);
  negative = (a < 0) ^ (b < 0) ^ (c < 0);
  if (a > 0)
    a = -a;
  if (b > 0)
    b = -b;
  if (c > 0)
    c = -c;
  x = c == -1 ? a : -(a / c);
  y = c == -1 ? 0 : a % c;
  q = r = 0;
  e2 = 0;
  while (b != 0) {
    if (b % 2 != 0) {
      q = safe_add_int(q, x, &e2);
      if (r <= c - y) {
        r -= c - y;
        q = safe_add_int(q, -1, &e2);
      } else {
        r += y;
      }
      if (e2)
        goto overflow;
    }
    b /= 2;
    if (b == 0)
      break;
    x = safe_add_int(x, x, &e2);
    if (y <= c - y) {
      y -= c - y;
      x = safe_add_int(x, -1, &e2);
    } else {
      y += y;
    }
    if (e2)
      goto overflow;
  }
  return negative ? q : safe_neg_int(q, err);
  overflow:
  *err |= 1;
  return negative ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_abs_int(int a, int * err) {
  if (a != (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1))
    return a < 0 ? -a : a;
  *err |= 1;
  return (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1);
}

c_fn int EVP_CIPHER_CTX_reset(EVP_CIPHER_CTX * ctx) {
  if (ctx == ((void *)0))
    return 1;
  if (ctx->cipher == ((void *)0) || ctx->cipher->prov == ((void *)0))
    return 1;
  if (ctx->algctx != ((void *)0)) {
    if (ctx->cipher->freectx != ((void *)0))
      ctx->cipher->freectx(ctx->algctx);
    ctx->algctx = ((void *)0);
  }
  if (ctx->fetched_cipher != ((void *)0))
    EVP_CIPHER_free(ctx->fetched_cipher);
  memset(ctx, 0, (sizeof((*ctx))));
  ctx->iv_len = -1;
  return 1;
}

c_fn EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void) {
  EVP_CIPHER_CTX * ctx;
  ctx = CRYPTO_zalloc((sizeof(EVP_CIPHER_CTX)), "crypto/evp/evp_enc.c", 55);
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->iv_len = -1;
  return ctx;
}

c_fn void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * ctx) {
  if (ctx == ((void *)0))
    return;
  EVP_CIPHER_CTX_reset(ctx);
  CRYPTO_free(ctx, "crypto/evp/evp_enc.c", 68);
}

c_fn static int evp_cipher_init_internal(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, const unsigned char * iv, int enc, uint8_t is_pipeline, const OSSL_PARAM * params) {
  if (enc == -1) {
    enc = ctx->encrypt;
  } else {
    if (enc)
      enc = 1;
    ctx->encrypt = enc;
  }
  if (cipher == ((void *)0) && ctx->cipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 92, __func__), ERR_set_error)((6), (131), ((void *)0));
    return 0;
  }
  if (cipher != ((void *)0) && ctx->cipher != ((void *)0)) {
    unsigned long flags = ctx->flags;
    EVP_CIPHER_CTX_reset(ctx);
    ctx->encrypt = enc;
    ctx->flags = flags;
  }
  if (cipher == ((void *)0))
    cipher = ctx->cipher;
  if (cipher->prov == ((void *)0)) {
    EVP_CIPHER * provciph = EVP_CIPHER_fetch(((void *)0), cipher->nid == 0 ? "NULL" : OBJ_nid2sn(cipher->nid), "");
    if (provciph == ((void *)0))
      return 0;
    cipher = provciph;
    EVP_CIPHER_free(ctx->fetched_cipher);
    ctx->fetched_cipher = provciph;
  }
  if (!__builtin_expect(!!((cipher->prov != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 129, __func__), ERR_set_error)((6), (134), ((void *)0));
    return 0;
  }
  if (cipher != ctx->fetched_cipher) {
    if (!EVP_CIPHER_up_ref((EVP_CIPHER *)cipher)) {
      (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 135, __func__), ERR_set_error)((6), (134), ((void *)0));
      return 0;
    }
    EVP_CIPHER_free(ctx->fetched_cipher);
    ctx->fetched_cipher = (EVP_CIPHER *)cipher;
  }
  ctx->cipher = cipher;
  if (is_pipeline && !EVP_CIPHER_can_pipeline(cipher, enc)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 146, __func__), ERR_set_error)((6), (230), ((void *)0));
    return 0;
  }
  if (ctx->algctx == ((void *)0)) {
    ctx->algctx = ctx->cipher->newctx(ossl_provider_ctx(cipher->prov));
    if (ctx->algctx == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 153, __func__), ERR_set_error)((6), (134), ((void *)0));
      return 0;
    }
  }
  if ((ctx->flags & 256) != 0) {
    if (!EVP_CIPHER_CTX_set_padding(ctx, 0))
      return 0;
  }
  if (params != ((void *)0)) {
    OSSL_PARAM param_lens[3] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
    OSSL_PARAM * q = param_lens;
    struct evp_cipher_len_params_st p;
    if (!evp_cipher_len_params_decoder(params, &p))
      return 0;
    if (p.keylen != ((void *)0))
      *q++ = *p.keylen;
    if (p.ivlen != ((void *)0))
      *q++ = *p.ivlen;
    if (q != param_lens) {
      if (!EVP_CIPHER_CTX_set_params(ctx, param_lens)) {
        (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 195, __func__), ERR_set_error)((6), (221), ((void *)0));
        return 0;
      }
    }
  }
  if (is_pipeline)
    return 1;
  if (enc) {
    if (ctx->cipher->einit == ((void *)0)) {
      if (key == ((void *)0) && ctx->cipher->einit_skey != ((void *)0)) {
        return ctx->cipher->einit_skey(ctx->algctx, ((void *)0), iv, iv == ((void *)0) ? 0 : EVP_CIPHER_CTX_get_iv_length(ctx), params);
      }
      (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 218, __func__), ERR_set_error)((6), (134), ((void *)0));
      return 0;
    }
    return ctx->cipher->einit(ctx->algctx, key, key == ((void *)0) ? 0 : EVP_CIPHER_CTX_get_key_length(ctx), iv, iv == ((void *)0) ? 0 : EVP_CIPHER_CTX_get_iv_length(ctx), params);
  }
  if (ctx->cipher->dinit == ((void *)0)) {
    if (key == ((void *)0) && ctx->cipher->dinit_skey != ((void *)0)) {
      return ctx->cipher->dinit_skey(ctx->algctx, ((void *)0), iv, iv == ((void *)0) ? 0 : EVP_CIPHER_CTX_get_iv_length(ctx), params);
    }
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 244, __func__), ERR_set_error)((6), (134), ((void *)0));
    return 0;
  }
  return ctx->cipher->dinit(ctx->algctx, key, key == ((void *)0) ? 0 : EVP_CIPHER_CTX_get_key_length(ctx), iv, iv == ((void *)0) ? 0 : EVP_CIPHER_CTX_get_iv_length(ctx), params);
}

c_fn static int evp_cipher_init_skey_internal(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const EVP_SKEY * skey, const unsigned char * iv, size_t iv_len, int enc, const OSSL_PARAM * params) {
  int ret;
  if (enc == -1)
    enc = ctx->encrypt;
  else
    ctx->encrypt = enc != 0;
  if (cipher == ((void *)0) && ctx->cipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 282, __func__), ERR_set_error)((6), (131), ((void *)0));
    return 0;
  }
  if (cipher != ((void *)0) && ctx->cipher != ((void *)0)) {
    unsigned long flags = ctx->flags;
    EVP_CIPHER_CTX_reset(ctx);
    ctx->encrypt = enc;
    ctx->flags = flags;
  }
  if (cipher == ((void *)0))
    cipher = ctx->cipher;
  if (cipher->prov == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 300, __func__), ERR_set_error)((6), (134), ((void *)0));
    return 0;
  }
  if (cipher != ctx->fetched_cipher) {
    if (!EVP_CIPHER_up_ref((EVP_CIPHER *)cipher)) {
      (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 306, __func__), ERR_set_error)((6), (134), ((void *)0));
      return 0;
    }
    EVP_CIPHER_free(ctx->fetched_cipher);
    ctx->fetched_cipher = (EVP_CIPHER *)cipher;
  }
  ctx->cipher = cipher;
  if (ctx->algctx == ((void *)0)) {
    ctx->algctx = ctx->cipher->newctx(ossl_provider_ctx(cipher->prov));
    if (ctx->algctx == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 318, __func__), ERR_set_error)((6), (134), ((void *)0));
      return 0;
    }
  }
  if (skey != ((void *)0) && ctx->cipher->prov != skey->skeymgmt->prov) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 324, __func__), ERR_set_error)((6), (134), ((void *)0));
    return 0;
  }
  if ((ctx->flags & 256) != 0) {
    if (!EVP_CIPHER_CTX_set_padding(ctx, 0))
      return 0;
  }
  if (iv == ((void *)0))
    iv_len = 0;
  if (enc) {
    if (ctx->cipher->einit_skey == ((void *)0)) {
      const unsigned char * keydata = ((void *)0);
      size_t keylen = 0;
      if (skey != ((void *)0) && !EVP_SKEY_get0_raw_key(skey, &keydata, &keylen)) {
        (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 351, __func__), ERR_set_error)((6), (134), ((void *)0));
        return 0;
      }
      ret = ctx->cipher->einit(ctx->algctx, keydata, keylen, iv, iv_len, params);
    } else {
      ret = ctx->cipher->einit_skey(ctx->algctx, skey == ((void *)0) ? ((void *)0) : skey->keydata, iv, iv_len, params);
    }
  } else {
    if (ctx->cipher->dinit_skey == ((void *)0)) {
      const unsigned char * keydata = ((void *)0);
      size_t keylen = 0;
      if (skey != ((void *)0) && !EVP_SKEY_get0_raw_key(skey, &keydata, &keylen)) {
        (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 372, __func__), ERR_set_error)((6), (134), ((void *)0));
        return 0;
      }
      ret = ctx->cipher->dinit(ctx->algctx, keydata, keylen, iv, iv_len, params);
    } else {
      ret = ctx->cipher->dinit_skey(ctx->algctx, skey == ((void *)0) ? ((void *)0) : skey->keydata, iv, iv_len, params);
    }
  }
  return ret;
}

c_fn int EVP_CipherInit_SKEY(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, EVP_SKEY * skey, const unsigned char * iv, size_t iv_len, int enc, const OSSL_PARAM * params) {
  return evp_cipher_init_skey_internal(ctx, cipher, skey, iv, iv_len, enc, params);
}

c_fn int EVP_CipherInit_ex2(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, const unsigned char * iv, int enc, const OSSL_PARAM * params) {
  return evp_cipher_init_internal(ctx, cipher, key, iv, enc, 0, params);
}

c_fn int EVP_CipherInit(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, const unsigned char * iv, int enc) {
  if (cipher != ((void *)0))
    EVP_CIPHER_CTX_reset(ctx);
  return evp_cipher_init_internal(ctx, cipher, key, iv, enc, 0, ((void *)0));
}

c_fn int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc) {
  if (!__builtin_expect(!!((impl == ((void *)0)) != 0), 1))
    return 0;
  return evp_cipher_init_internal(ctx, cipher, key, iv, enc, 0, ((void *)0));
}

c_fn int EVP_CipherPipelineEncryptInit(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, size_t keylen, size_t numpipes, const unsigned char * * iv, size_t ivlen) {
  if (numpipes > 32) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 426, __func__), ERR_set_error)((6), (231), ((void *)0));
    return 0;
  }
  ctx->numpipes = numpipes;
  if (!evp_cipher_init_internal(ctx, cipher, ((void *)0), ((void *)0), 1, 1, ((void *)0)))
    return 0;
  if (ctx->cipher->p_einit == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 437, __func__), ERR_set_error)((6), (134), ((void *)0));
    return 0;
  }
  return ctx->cipher->p_einit(ctx->algctx, key, keylen, numpipes, iv, ivlen, ((void *)0));
}

c_fn int EVP_CipherPipelineDecryptInit(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, size_t keylen, size_t numpipes, const unsigned char * * iv, size_t ivlen) {
  if (numpipes > 32) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 456, __func__), ERR_set_error)((6), (231), ((void *)0));
    return 0;
  }
  ctx->numpipes = numpipes;
  if (!evp_cipher_init_internal(ctx, cipher, ((void *)0), ((void *)0), 0, 1, ((void *)0)))
    return 0;
  if (ctx->cipher->p_dinit == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 467, __func__), ERR_set_error)((6), (134), ((void *)0));
    return 0;
  }
  return ctx->cipher->p_dinit(ctx->algctx, key, keylen, numpipes, iv, ivlen, ((void *)0));
}

c_fn int EVP_CipherUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl) {
  if (ctx->encrypt)
    return EVP_EncryptUpdate(ctx, out, outl, in, inl);
  else
    return EVP_DecryptUpdate(ctx, out, outl, in, inl);
}

c_fn int EVP_CipherPipelineUpdate(EVP_CIPHER_CTX * ctx, unsigned char * * out, size_t * outl, const size_t * outsize, const unsigned char * * in, const size_t * inl) {
  size_t i;
  if (__builtin_expect(!!(outl == ((void *)0) || inl == ((void *)0)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 497, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(ctx->cipher == ((void *)0)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 502, __func__), ERR_set_error)((6), (131), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(ctx->cipher->prov == ((void *)0)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 507, __func__), ERR_set_error)((6), (148), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(ctx->cipher->p_cupdate == ((void *)0)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 512, __func__), ERR_set_error)((6), (189), ((void *)0));
    return 0;
  }
  for (i = 0; i < ctx->numpipes; i++)
    outl[i] = 0;
  return ctx->cipher->p_cupdate(ctx->algctx, ctx->numpipes, out, outl, outsize, in, inl);
}

c_fn int EVP_CipherFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl) {
  if (ctx->encrypt)
    return EVP_EncryptFinal_ex(ctx, out, outl);
  else
    return EVP_DecryptFinal_ex(ctx, out, outl);
}

c_fn int EVP_CipherFinal(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl) {
  if (ctx->encrypt)
    return EVP_EncryptFinal(ctx, out, outl);
  else
    return EVP_DecryptFinal(ctx, out, outl);
}

c_fn int EVP_CipherPipelineFinal(EVP_CIPHER_CTX * ctx, unsigned char * * out, size_t * outl, const size_t * outsize) {
  size_t i;
  if (__builtin_expect(!!(outl == ((void *)0)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 547, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(ctx->cipher == ((void *)0)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 552, __func__), ERR_set_error)((6), (131), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(ctx->cipher->prov == ((void *)0)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 557, __func__), ERR_set_error)((6), (148), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(ctx->cipher->p_cfinal == ((void *)0)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 562, __func__), ERR_set_error)((6), (188), ((void *)0));
    return 0;
  }
  for (i = 0; i < ctx->numpipes; i++)
    outl[i] = 0;
  return ctx->cipher->p_cfinal(ctx->algctx, ctx->numpipes, out, outl, outsize);
}

c_fn int EVP_EncryptInit(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, const unsigned char * iv) {
  return EVP_CipherInit(ctx, cipher, key, iv, 1);
}

c_fn int EVP_EncryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv) {
  if (!__builtin_expect(!!((impl == ((void *)0)) != 0), 1))
    return 0;
  return EVP_CipherInit_ex(ctx, cipher, ((void *)0), key, iv, 1);
}

c_fn int EVP_EncryptInit_ex2(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, const unsigned char * iv, const OSSL_PARAM * params) {
  return EVP_CipherInit_ex2(ctx, cipher, key, iv, 1, params);
}

c_fn int EVP_DecryptInit(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, const unsigned char * iv) {
  return EVP_CipherInit(ctx, cipher, key, iv, 0);
}

c_fn int EVP_DecryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv) {
  if (!__builtin_expect(!!((impl == ((void *)0)) != 0), 1))
    return 0;
  return EVP_CipherInit_ex(ctx, cipher, ((void *)0), key, iv, 0);
}

c_fn int EVP_DecryptInit_ex2(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, const unsigned char * iv, const OSSL_PARAM * params) {
  return EVP_CipherInit_ex2(ctx, cipher, key, iv, 0, params);
}

c_fn int ossl_is_partially_overlapping(const void * ptr1, const void * ptr2, int len) {
  size_t diff = (size_t)ptr1 - (size_t)ptr2;
  int overlapped = (len > 0) & (diff != 0) & ((diff < (size_t)len) | (diff > (0 - (size_t)len)));
  return overlapped;
}

c_fn int EVP_EncryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl) {
  int ret;
  size_t soutl;
  size_t inl_ = (size_t)inl;
  int blocksize;
  if (inl < 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 661, __func__), ERR_set_error)((6), (221), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(outl != ((void *)0)), 1)) {
    *outl = 0;
  } else {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 668, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(!ctx->encrypt), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 674, __func__), ERR_set_error)((6), (148), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(ctx->cipher == ((void *)0)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 679, __func__), ERR_set_error)((6), (131), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(ctx->cipher->prov == ((void *)0)), 0))
    return 0;
  blocksize = ctx->cipher->block_size;
  if (__builtin_expect(!!(ctx->cipher->cupdate == ((void *)0) || blocksize < 1), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 689, __func__), ERR_set_error)((6), (189), ((void *)0));
    return 0;
  }
  ret = ctx->cipher->cupdate(ctx->algctx, out, &soutl, inl_ + (size_t)(blocksize == 1 ? 0 : blocksize), in, inl_);
  if (__builtin_expect(!!(ret), 1)) {
    if (__builtin_expect(!!(soutl > 2147483647), 0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 699, __func__), ERR_set_error)((6), (189), ((void *)0));
      return 0;
    }
    *outl = (int)soutl;
  }
  return ret;
}

c_fn int EVP_EncryptFinal(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl) {
  int ret;
  ret = EVP_EncryptFinal_ex(ctx, out, outl);
  return ret;
}

c_fn int EVP_EncryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl) {
  int ret;
  size_t soutl;
  int blocksize;
  if (outl != ((void *)0)) {
    *outl = 0;
  } else {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 724, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!ctx->encrypt) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 730, __func__), ERR_set_error)((6), (148), ((void *)0));
    return 0;
  }
  if (ctx->cipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 735, __func__), ERR_set_error)((6), (131), ((void *)0));
    return 0;
  }
  if (ctx->cipher->prov == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 739, __func__), ERR_set_error)((6), (131), ((void *)0));
    return 0;
  }
  blocksize = EVP_CIPHER_CTX_get_block_size(ctx);
  if (blocksize < 1 || ctx->cipher->cfinal == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 746, __func__), ERR_set_error)((6), (188), ((void *)0));
    return 0;
  }
  ret = ctx->cipher->cfinal(ctx->algctx, out, &soutl, blocksize == 1 ? 0 : blocksize);
  if (ret) {
    if (soutl > 2147483647) {
      (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 755, __func__), ERR_set_error)((6), (188), ((void *)0));
      return 0;
    }
    *outl = (int)soutl;
  }
  return ret;
}

c_fn int EVP_DecryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl) {
  int ret;
  size_t soutl;
  size_t inl_ = (size_t)inl;
  int blocksize;
  if (inl < 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 772, __func__), ERR_set_error)((6), (221), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(outl != ((void *)0)), 1)) {
    *outl = 0;
  } else {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 779, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(ctx->encrypt), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 785, __func__), ERR_set_error)((6), (148), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(ctx->cipher == ((void *)0)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 790, __func__), ERR_set_error)((6), (131), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(ctx->cipher->prov == ((void *)0)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 794, __func__), ERR_set_error)((6), (131), ((void *)0));
    return 0;
  }
  blocksize = EVP_CIPHER_CTX_get_block_size(ctx);
  if (__builtin_expect(!!(ctx->cipher->cupdate == ((void *)0) || blocksize < 1), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 801, __func__), ERR_set_error)((6), (189), ((void *)0));
    return 0;
  }
  ret = ctx->cipher->cupdate(ctx->algctx, out, &soutl, inl_ + (size_t)(blocksize == 1 ? 0 : blocksize), in, inl_);
  if (__builtin_expect(!!(ret), 1)) {
    if (__builtin_expect(!!(soutl > 2147483647), 0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 810, __func__), ERR_set_error)((6), (189), ((void *)0));
      return 0;
    }
    *outl = (int)soutl;
  }
  return ret;
}

c_fn int EVP_DecryptFinal(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl) {
  int ret;
  ret = EVP_DecryptFinal_ex(ctx, out, outl);
  return ret;
}

c_fn int EVP_DecryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl) {
  size_t soutl;
  int ret;
  int blocksize;
  if (outl != ((void *)0)) {
    *outl = 0;
  } else {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 835, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->encrypt) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 841, __func__), ERR_set_error)((6), (148), ((void *)0));
    return 0;
  }
  if (ctx->cipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 846, __func__), ERR_set_error)((6), (131), ((void *)0));
    return 0;
  }
  if (ctx->cipher->prov == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 851, __func__), ERR_set_error)((6), (131), ((void *)0));
    return 0;
  }
  blocksize = EVP_CIPHER_CTX_get_block_size(ctx);
  if (blocksize < 1 || ctx->cipher->cfinal == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 858, __func__), ERR_set_error)((6), (188), ((void *)0));
    return 0;
  }
  ret = ctx->cipher->cfinal(ctx->algctx, out, &soutl, blocksize == 1 ? 0 : blocksize);
  if (ret) {
    if (soutl > 2147483647) {
      (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 867, __func__), ERR_set_error)((6), (188), ((void *)0));
      return 0;
    }
    *outl = (int)soutl;
  }
  return ret;
}

c_fn int EVP_CIPHER_CTX_set_key_length(EVP_CIPHER_CTX * c, int keylen) {
  int ok;
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  size_t len;
  if (c->cipher->prov == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 883, __func__), ERR_set_error)((6), (122), ((void *)0));
    return 0;
  }
  if (EVP_CIPHER_CTX_get_key_length(c) == keylen)
    return 1;
  if (OSSL_PARAM_locate_const(EVP_CIPHER_settable_ctx_params(c->cipher), "keylen") == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 894, __func__), ERR_set_error)((6), (130), ((void *)0));
    return 0;
  }
  params[0] = OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_keylen, &len);
  if (!OSSL_PARAM_set_int(params, keylen))
    return 0;
  ok = evp_do_ciph_ctx_setparams(c->cipher, c->algctx, params);
  if (ok <= 0)
    return 0;
  c->key_len = keylen;
  return 1;
}

c_fn int EVP_CIPHER_CTX_set_padding(EVP_CIPHER_CTX * ctx, int pad) {
  int ok;
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  unsigned int pd = pad;
  if (pad)
    ctx->flags &= ~256;
  else
    ctx->flags |= 256;
  if (ctx->cipher != ((void *)0) && ctx->cipher->prov == ((void *)0))
    return 1;
  params[0] = OSSL_PARAM_construct_uint(OSSL_CIPHER_PARAM_padding, &pd);
  ok = evp_do_ciph_ctx_setparams(ctx->cipher, ctx->algctx, params);
  return ok != 0;
}

c_fn int EVP_CIPHER_CTX_ctrl(EVP_CIPHER_CTX * ctx, int type, int arg, void * ptr) {
  int ret = -1;
  int set_params = 1;
  size_t sz = arg;
  unsigned int i;
  OSSL_PARAM params[4] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  if (ctx == ((void *)0) || ctx->cipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 938, __func__), ERR_set_error)((6), (131), ((void *)0));
    return 0;
  }
  if (ctx->cipher->prov == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 943, __func__), ERR_set_error)((6), (132), ((void *)0));
    return 0;
  }
  switch (type) {
  case 1:
    if (arg < 0)
      return 0;
  if (ctx->key_len == arg)
    return 1;
  params[0] = OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_keylen, &sz);
  ctx->key_len = -1;
  break;
  case 6:
    set_params = 0;
  params[0] = OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_random_key, ptr, sz);
  break;
  case 0:
    return 1;
  case 34:
  default:
    goto end;
  case 9:
    if (arg < 0)
      return 0;
  if (ctx->iv_len == arg)
    return 1;
  params[0] = OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_ivlen, &sz);
  ctx->iv_len = -1;
  break;
  case 20:
    if (arg < 2 || arg > 8)
      return 0;
  sz = 15 - arg;
  params[0] = OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_ivlen, &sz);
  ctx->iv_len = -1;
  break;
  case 18:
    if (arg < -1)
      return 0;
  params[0] = OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_aead_tls1_iv_fixed, ptr, sz);
  break;
  case 19:
    set_params = 0;
  if (arg < 0)
    sz = 0;
  params[0] = OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_aead_tls1_get_iv_gen, ptr, sz);
  break;
  case 24:
    if (arg < 0)
      return 0;
  params[0] = OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_aead_tls1_set_iv_inv, ptr, sz);
  break;
  case 4:
    set_params = 0;
  case 5:
    if (arg < 0)
      return 0;
  i = (unsigned int)arg;
  params[0] = OSSL_PARAM_construct_uint(OSSL_CIPHER_PARAM_rounds, &i);
  break;
  case 39:
    if (arg < 0)
      return 0;
  i = (unsigned int)arg;
  params[0] = OSSL_PARAM_construct_uint(OSSL_CIPHER_PARAM_speed, &i);
  break;
  case 16:
    set_params = 0;
  case 17:
    params[0] = OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_aead_tag, ptr, sz);
  break;
  case 22:
    params[0] = OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_aead_tls1_aad, ptr, sz);
  ret = evp_do_ciph_ctx_setparams(ctx->cipher, ctx->algctx, params);
  if (ret <= 0)
    goto end;
  params[0] = OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_aead_tls1_aad_pad, &sz);
  ret = evp_do_ciph_ctx_getparams(ctx->cipher, ctx->algctx, params);
  if (ret <= 0)
    goto end;
  if (sz > 2147483647)
    return 0;
  return (int)sz;
  case 2:
    set_params = 0;
  case 3:
    params[0] = OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_rc2_keybits, &sz);
  break;
  case 28:
    params[0] = OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_tls1_multiblock_max_send_fragment, &sz);
  ret = evp_do_ciph_ctx_setparams(ctx->cipher, ctx->algctx, params);
  if (ret <= 0)
    return 0;
  params[0] = OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_tls1_multiblock_max_bufsize, &sz);
  params[1] = OSSL_PARAM_construct_end();
  ret = evp_do_ciph_ctx_getparams(ctx->cipher, ctx->algctx, params);
  if (ret <= 0 || sz > 2147483647)
    return 0;
  return (int)sz;
  case 25:
    {
      EVP_CTRL_TLS1_1_MULTIBLOCK_PARAM * p = (EVP_CTRL_TLS1_1_MULTIBLOCK_PARAM *)ptr;
      if (arg < (int)(sizeof(EVP_CTRL_TLS1_1_MULTIBLOCK_PARAM)))
        return 0;
      params[0] = OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_tls1_multiblock_aad, (void *)p->inp, p->len);
      params[1] = OSSL_PARAM_construct_uint(OSSL_CIPHER_PARAM_tls1_multiblock_interleave, &p->interleave);
      ret = evp_do_ciph_ctx_setparams(ctx->cipher, ctx->algctx, params);
      if (ret <= 0)
        return ret;
      params[0] = OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_tls1_multiblock_aad_packlen, &sz);
      params[1] = OSSL_PARAM_construct_uint(OSSL_CIPHER_PARAM_tls1_multiblock_interleave, &p->interleave);
      params[2] = OSSL_PARAM_construct_end();
      ret = evp_do_ciph_ctx_getparams(ctx->cipher, ctx->algctx, params);
      if (ret <= 0 || sz > 2147483647)
        return 0;
      return (int)sz;
    }
  case 26:
    {
      EVP_CTRL_TLS1_1_MULTIBLOCK_PARAM * p = (EVP_CTRL_TLS1_1_MULTIBLOCK_PARAM *)ptr;
      params[0] = OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_tls1_multiblock_enc, p->out, p->len);
      params[1] = OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_tls1_multiblock_enc_in, (void *)p->inp, p->len);
      params[2] = OSSL_PARAM_construct_uint(OSSL_CIPHER_PARAM_tls1_multiblock_interleave, &p->interleave);
      ret = evp_do_ciph_ctx_setparams(ctx->cipher, ctx->algctx, params);
      if (ret <= 0)
        return ret;
      params[0] = OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_tls1_multiblock_enc_len, &sz);
      params[1] = OSSL_PARAM_construct_end();
      ret = evp_do_ciph_ctx_getparams(ctx->cipher, ctx->algctx, params);
      if (ret <= 0 || sz > 2147483647)
        return 0;
      return (int)sz;
    }
  case 23:
    if (arg < 0)
      return -1;
  params[0] = OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_aead_mac_key, ptr, sz);
  break;
  }
  if (set_params)
    ret = evp_do_ciph_ctx_setparams(ctx->cipher, ctx->algctx, params);
  else
    ret = evp_do_ciph_ctx_getparams(ctx->cipher, ctx->algctx, params);
  end:
  if (ret == -1) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 1132, __func__), ERR_set_error)((6), (133), ((void *)0));
    return 0;
  }
  return ret;
}

c_fn int EVP_CIPHER_get_params(EVP_CIPHER * cipher, OSSL_PARAM * params) {
  if (cipher != ((void *)0) && cipher->get_params != ((void *)0))
    return cipher->get_params(params);
  return 0;
}

c_fn int EVP_CIPHER_CTX_set_params(EVP_CIPHER_CTX * ctx, const OSSL_PARAM * params) {
  int r = 0;
  struct evp_cipher_len_params_st p;
  if (ctx->cipher != ((void *)0) && ctx->cipher->set_ctx_params != ((void *)0)) {
    r = ctx->cipher->set_ctx_params(ctx->algctx, params);
    if (r > 0 && !evp_cipher_len_params_decoder(params, &p))
      r = 0;
    if (r > 0 && p.keylen != ((void *)0) && !OSSL_PARAM_get_int(p.keylen, &ctx->key_len)) {
      r = 0;
      ctx->key_len = -1;
    }
    if (r > 0 && p.ivlen != ((void *)0) && !OSSL_PARAM_get_int(p.ivlen, &ctx->iv_len)) {
      r = 0;
      ctx->iv_len = -1;
    }
  }
  return r;
}

c_fn int EVP_CIPHER_CTX_get_params(EVP_CIPHER_CTX * ctx, OSSL_PARAM * params) {
  if (ctx->cipher != ((void *)0) && ctx->cipher->get_ctx_params != ((void *)0))
    return ctx->cipher->get_ctx_params(ctx->algctx, params);
  return 0;
}

c_fn const OSSL_PARAM * EVP_CIPHER_gettable_params(const EVP_CIPHER * cipher) {
  if (cipher != ((void *)0) && cipher->gettable_params != ((void *)0))
    return cipher->gettable_params(ossl_provider_ctx(EVP_CIPHER_get0_provider(cipher)));
  return ((void *)0);
}

c_fn const OSSL_PARAM * EVP_CIPHER_settable_ctx_params(const EVP_CIPHER * cipher) {
  void * provctx;
  if (cipher != ((void *)0) && cipher->settable_ctx_params != ((void *)0)) {
    provctx = ossl_provider_ctx(EVP_CIPHER_get0_provider(cipher));
    return cipher->settable_ctx_params(((void *)0), provctx);
  }
  return ((void *)0);
}

c_fn const OSSL_PARAM * EVP_CIPHER_gettable_ctx_params(const EVP_CIPHER * cipher) {
  void * provctx;
  if (cipher != ((void *)0) && cipher->gettable_ctx_params != ((void *)0)) {
    provctx = ossl_provider_ctx(EVP_CIPHER_get0_provider(cipher));
    return cipher->gettable_ctx_params(((void *)0), provctx);
  }
  return ((void *)0);
}

c_fn const OSSL_PARAM * EVP_CIPHER_CTX_settable_params(EVP_CIPHER_CTX * cctx) {
  void * alg;
  if (cctx != ((void *)0) && cctx->cipher->settable_ctx_params != ((void *)0)) {
    alg = ossl_provider_ctx(EVP_CIPHER_get0_provider(cctx->cipher));
    return cctx->cipher->settable_ctx_params(cctx->algctx, alg);
  }
  return ((void *)0);
}

c_fn const OSSL_PARAM * EVP_CIPHER_CTX_gettable_params(EVP_CIPHER_CTX * cctx) {
  void * provctx;
  if (cctx != ((void *)0) && cctx->cipher->gettable_ctx_params != ((void *)0)) {
    provctx = ossl_provider_ctx(EVP_CIPHER_get0_provider(cctx->cipher));
    return cctx->cipher->gettable_ctx_params(cctx->algctx, provctx);
  }
  return ((void *)0);
}

c_fn static OSSL_LIB_CTX * EVP_CIPHER_CTX_get_libctx(EVP_CIPHER_CTX * ctx) {
  const EVP_CIPHER * cipher = ctx->cipher;
  const OSSL_PROVIDER * prov;
  if (cipher == ((void *)0))
    return ((void *)0);
  prov = EVP_CIPHER_get0_provider(cipher);
  return ossl_provider_libctx(prov);
}

c_fn int EVP_CIPHER_CTX_rand_key(EVP_CIPHER_CTX * ctx, unsigned char * key) {
  if (ctx->cipher->flags & 512)
    return EVP_CIPHER_CTX_ctrl(ctx, 6, 0, key);
  {
    int kl;
    OSSL_LIB_CTX * libctx = EVP_CIPHER_CTX_get_libctx(ctx);
    kl = EVP_CIPHER_CTX_get_key_length(ctx);
    if (kl <= 0 || RAND_priv_bytes_ex(libctx, key, kl, 0) <= 0)
      return 0;
    return 1;
  }
}

c_fn EVP_CIPHER_CTX * EVP_CIPHER_CTX_dup(const EVP_CIPHER_CTX * in) {
  EVP_CIPHER_CTX * out = EVP_CIPHER_CTX_new();
  if (out != ((void *)0) && !EVP_CIPHER_CTX_copy(out, in)) {
    EVP_CIPHER_CTX_free(out);
    out = ((void *)0);
  }
  return out;
}

c_fn int EVP_CIPHER_CTX_copy(EVP_CIPHER_CTX * out, const EVP_CIPHER_CTX * in) {
  if ((in == ((void *)0)) || (in->cipher == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 1275, __func__), ERR_set_error)((6), (111), ((void *)0));
    return 0;
  }
  if (in->cipher->prov == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 1280, __func__), ERR_set_error)((6), (111), ((void *)0));
    return 0;
  }
  if (in->cipher->dupctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 1285, __func__), ERR_set_error)((6), (190), ((void *)0));
    return 0;
  }
  EVP_CIPHER_CTX_reset(out);
  *out = *in;
  out->algctx = ((void *)0);
  if (in->fetched_cipher != ((void *)0) && !EVP_CIPHER_up_ref(in->fetched_cipher)) {
    out->fetched_cipher = ((void *)0);
    return 0;
  }
  out->algctx = in->cipher->dupctx(in->algctx);
  if (out->algctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 1301, __func__), ERR_set_error)((6), (190), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn EVP_CIPHER * evp_cipher_new(void) {
  EVP_CIPHER * cipher = CRYPTO_zalloc((sizeof(EVP_CIPHER)), "crypto/evp/evp_enc.c", 1310);
  if (cipher != ((void *)0) && !CRYPTO_NEW_REF(&cipher->refcnt, 1)) {
    CRYPTO_free(cipher, "crypto/evp/evp_enc.c", 1313);
    return ((void *)0);
  }
  return cipher;
}

c_fn static void set_legacy_nid(const char * name, void * vlegacy_nid) {
  int nid;
  int * legacy_nid = vlegacy_nid;
  const void * legacy_method = OBJ_NAME_get(name, 2);
  if (*legacy_nid == -1)
    return;
  if (legacy_method == ((void *)0))
    return;
  nid = EVP_CIPHER_get_nid(legacy_method);
  if (*legacy_nid != 0 && *legacy_nid != nid) {
    *legacy_nid = -1;
    return;
  }
  *legacy_nid = nid;
}

c_fn static int evp_cipher_up_ref(void * c) {
  EVP_CIPHER * cipher = (EVP_CIPHER *)c;
  int ref = 0;
  if (cipher->origin == 0)
    return CRYPTO_UP_REF(&cipher->refcnt, &ref);
  return 1;
}

c_fn static void evp_cipher_free(void * c) {
  EVP_CIPHER * cipher = (EVP_CIPHER *)c;
  int i;
  if (cipher == ((void *)0) || cipher->origin != 0)
    return;
  CRYPTO_DOWN_REF(&cipher->refcnt, &i);
  if (i > 0)
    return;
  evp_cipher_free_int(cipher);
}

c_fn static void * evp_cipher_from_algorithm(const int name_id, const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, int no_store) {
  const OSSL_DISPATCH * fns = algodef->implementation;
  EVP_CIPHER * cipher = ((void *)0);
  int fnciphcnt = 0;
  int encinit = 0;
  int decinit = 0;
  int fnpipecnt = 0;
  int fnctxcnt = 0;
  if ((cipher = evp_cipher_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 1383, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (no_store != 0)
    cipher->flags |= 536870912;
  cipher->nid = 0;
  if (!evp_names_do_all(prov, name_id, set_legacy_nid, &cipher->nid) || cipher->nid == -1) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 1394, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  cipher->name_id = name_id;
  if ((cipher->type_name = ossl_algorithm_get1_first_name(algodef)) == ((void *)0))
    goto err;
  cipher->description = algodef->algorithm_description;
  for (; fns->function_id != 0; fns++) {
    switch (fns->function_id) {
    case 1:
      if (cipher->newctx != ((void *)0))
        break;
    cipher->newctx = OSSL_FUNC_cipher_newctx(fns);
    fnctxcnt++;
    break;
    case 2:
      if (cipher->einit != ((void *)0))
        break;
    cipher->einit = OSSL_FUNC_cipher_encrypt_init(fns);
    encinit = 1;
    break;
    case 3:
      if (cipher->dinit != ((void *)0))
        break;
    cipher->dinit = OSSL_FUNC_cipher_decrypt_init(fns);
    decinit = 1;
    break;
    case 19:
      if (cipher->einit_skey != ((void *)0))
        break;
    cipher->einit_skey = OSSL_FUNC_cipher_encrypt_skey_init(fns);
    encinit = 1;
    break;
    case 20:
      if (cipher->dinit_skey != ((void *)0))
        break;
    cipher->dinit_skey = OSSL_FUNC_cipher_decrypt_skey_init(fns);
    decinit = 1;
    break;
    case 4:
      if (cipher->cupdate != ((void *)0))
        break;
    cipher->cupdate = OSSL_FUNC_cipher_update(fns);
    fnciphcnt++;
    break;
    case 5:
      if (cipher->cfinal != ((void *)0))
        break;
    cipher->cfinal = OSSL_FUNC_cipher_final(fns);
    fnciphcnt++;
    break;
    case 6:
      if (cipher->ccipher != ((void *)0))
        break;
    cipher->ccipher = OSSL_FUNC_cipher_cipher(fns);
    break;
    case 15:
      if (cipher->p_einit != ((void *)0))
        break;
    cipher->p_einit = OSSL_FUNC_cipher_pipeline_encrypt_init(fns);
    fnpipecnt++;
    break;
    case 16:
      if (cipher->p_dinit != ((void *)0))
        break;
    cipher->p_dinit = OSSL_FUNC_cipher_pipeline_decrypt_init(fns);
    fnpipecnt++;
    break;
    case 17:
      if (cipher->p_cupdate != ((void *)0))
        break;
    cipher->p_cupdate = OSSL_FUNC_cipher_pipeline_update(fns);
    fnpipecnt++;
    break;
    case 18:
      if (cipher->p_cfinal != ((void *)0))
        break;
    cipher->p_cfinal = OSSL_FUNC_cipher_pipeline_final(fns);
    fnpipecnt++;
    break;
    case 7:
      if (cipher->freectx != ((void *)0))
        break;
    cipher->freectx = OSSL_FUNC_cipher_freectx(fns);
    fnctxcnt++;
    break;
    case 8:
      if (cipher->dupctx != ((void *)0))
        break;
    cipher->dupctx = OSSL_FUNC_cipher_dupctx(fns);
    break;
    case 9:
      if (cipher->get_params != ((void *)0))
        break;
    cipher->get_params = OSSL_FUNC_cipher_get_params(fns);
    break;
    case 10:
      if (cipher->get_ctx_params != ((void *)0))
        break;
    cipher->get_ctx_params = OSSL_FUNC_cipher_get_ctx_params(fns);
    break;
    case 11:
      if (cipher->set_ctx_params != ((void *)0))
        break;
    cipher->set_ctx_params = OSSL_FUNC_cipher_set_ctx_params(fns);
    break;
    case 12:
      if (cipher->gettable_params != ((void *)0))
        break;
    cipher->gettable_params = OSSL_FUNC_cipher_gettable_params(fns);
    break;
    case 13:
      if (cipher->gettable_ctx_params != ((void *)0))
        break;
    cipher->gettable_ctx_params = OSSL_FUNC_cipher_gettable_ctx_params(fns);
    break;
    case 14:
      if (cipher->settable_ctx_params != ((void *)0))
        break;
    cipher->settable_ctx_params = OSSL_FUNC_cipher_settable_ctx_params(fns);
    break;
    }
  }
  fnciphcnt += encinit + decinit;
  if ((fnciphcnt != 0 && fnciphcnt != 3 && fnciphcnt != 4) || (fnciphcnt == 0 && cipher->ccipher == ((void *)0) && fnpipecnt == 0) || (fnpipecnt != 0 && (fnpipecnt < 3 || cipher->p_cupdate == ((void *)0) || cipher->p_cfinal == ((void *)0))) || fnctxcnt != 2 || cipher->get_params == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 1532, __func__), ERR_set_error)((6), (193), ((void *)0));
    goto err;
  }
  if (prov != ((void *)0) && !ossl_provider_up_ref(prov))
    goto err;
  cipher->prov = prov;
  if (!evp_cipher_cache_constants(cipher)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_enc.c", 1541, __func__), ERR_set_error)((6), (225), ((void *)0));
    goto err;
  }
  return cipher;
  err:
  evp_cipher_free(cipher);
  return ((void *)0);
}

c_fn EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties) {
  EVP_CIPHER * cipher = evp_generic_fetch(ctx, 2, algorithm, properties, evp_cipher_from_algorithm, evp_cipher_up_ref, evp_cipher_free);
  return cipher;
}

c_fn EVP_CIPHER * evp_cipher_fetch_from_prov(OSSL_PROVIDER * prov, const char * algorithm, const char * properties) {
  return evp_generic_fetch_from_prov(prov, 2, algorithm, properties, evp_cipher_from_algorithm, evp_cipher_up_ref, evp_cipher_free);
}

c_fn int EVP_CIPHER_can_pipeline(const EVP_CIPHER * cipher, int enc) {
  if (((enc && cipher->p_einit != ((void *)0)) || (!enc && cipher->p_dinit != ((void *)0))) && cipher->p_cupdate != ((void *)0) && cipher->p_cfinal != ((void *)0))
    return 1;
  return 0;
}

c_fn int EVP_CIPHER_up_ref(EVP_CIPHER * cipher) {
  if (cipher->flags & 536870912)
    return evp_cipher_up_ref(cipher);
  return 1;
}

c_fn void evp_cipher_free_int(EVP_CIPHER * cipher) {
  CRYPTO_free(cipher->type_name, "crypto/evp/evp_enc.c", 1595);
  ossl_provider_free(cipher->prov);
  CRYPTO_FREE_REF(&cipher->refcnt);
  CRYPTO_free(cipher, "crypto/evp/evp_enc.c", 1598);
}

c_fn void EVP_CIPHER_free(EVP_CIPHER * cipher) {
  if (cipher != ((void *)0) && (cipher->flags & 536870912))
    evp_cipher_free(cipher);
}

c_fn void EVP_CIPHER_do_all_provided(OSSL_LIB_CTX * libctx, void (*fn)(EVP_CIPHER *, void *), void * arg) {
  struct EVP_CIPHER_do_all_provided_thunk t;
  t.fn = fn;
  t.arg = arg;
  evp_generic_do_all(libctx, 2, EVP_CIPHER_do_all_provided_thunk, &t, evp_cipher_from_algorithm, evp_cipher_up_ref, evp_cipher_free);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.EvpEnc
