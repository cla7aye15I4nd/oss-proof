import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.EDes3

open C99

c_tu_begin sourceTU "crypto/evp/e_des3.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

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

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_global static const EVP_CIPHER des_ede_cbc = { 43, 8, 16, 8, 512 | 0 | 2, 1 };

c_fn const EVP_CIPHER * EVP_des_ede_cbc(void) {
  return &des_ede_cbc;
}

c_global static const EVP_CIPHER des_ede_cfb64 = { 60, 1, 16, 8, 512 | 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_des_ede_cfb64(void) {
  return &des_ede_cfb64;
}

c_global static const EVP_CIPHER des_ede_ofb = { 62, 1, 16, 8, 512 | 0 | 4, 1 };

c_fn const EVP_CIPHER * EVP_des_ede_ofb(void) {
  return &des_ede_ofb;
}

c_global static const EVP_CIPHER des_ede_ecb = { 32, 8, 16, 0, 512 | 0 | 1, 1 };

c_fn const EVP_CIPHER * EVP_des_ede_ecb(void) {
  return &des_ede_ecb;
}

c_global static const EVP_CIPHER des_ede3_cbc = { 44, 8, 24, 8, 512 | 0 | 2, 1 };

c_fn const EVP_CIPHER * EVP_des_ede3_cbc(void) {
  return &des_ede3_cbc;
}

c_global static const EVP_CIPHER des_ede3_cfb64 = { 61, 1, 24, 8, 512 | 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_des_ede3_cfb64(void) {
  return &des_ede3_cfb64;
}

c_global static const EVP_CIPHER des_ede3_ofb = { 63, 1, 24, 8, 512 | 0 | 4, 1 };

c_fn const EVP_CIPHER * EVP_des_ede3_ofb(void) {
  return &des_ede3_ofb;
}

c_global static const EVP_CIPHER des_ede3_ecb = { 33, 8, 24, 0, 512 | 0 | 1, 1 };

c_fn const EVP_CIPHER * EVP_des_ede3_ecb(void) {
  return &des_ede3_ecb;
}

c_global static const EVP_CIPHER des_ede3_cfb1 = { 658, 1, 24, 8, 512 | 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_des_ede3_cfb1(void) {
  return &des_ede3_cfb1;
}

c_global static const EVP_CIPHER des_ede3_cfb8 = { 659, 1, 24, 8, 512 | 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_des_ede3_cfb8(void) {
  return &des_ede3_cfb8;
}

c_fn const EVP_CIPHER * EVP_des_ede(void) {
  return &des_ede_ecb;
}

c_fn const EVP_CIPHER * EVP_des_ede3(void) {
  return &des_ede3_ecb;
}

c_global static const EVP_CIPHER des3_wrap = { 246, 8, 24, 0, 65538 | 16 | 1048576 | 0, 1 };

c_fn const EVP_CIPHER * EVP_des_ede3_wrap(void) {
  return &des3_wrap;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.EDes3
