import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.EAria

open C99

c_tu_begin sourceTU "crypto/evp/e_aria.c"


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

c_global static const EVP_CIPHER aria_128_cbc = { 1066, 16, 16, 16, 0 | 2, 1 };

c_fn const EVP_CIPHER * EVP_aria_128_cbc(void) {
  return &aria_128_cbc;
}

c_global static const EVP_CIPHER aria_128_cfb128 = { 1067, 1, 16, 16, 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aria_128_cfb128(void) {
  return &aria_128_cfb128;
}

c_global static const EVP_CIPHER aria_128_ofb = { 1068, 1, 16, 16, 0 | 4, 1 };

c_fn const EVP_CIPHER * EVP_aria_128_ofb(void) {
  return &aria_128_ofb;
}

c_global static const EVP_CIPHER aria_128_ecb = { 1065, 16, 16, 0, 0 | 1, 1 };

c_fn const EVP_CIPHER * EVP_aria_128_ecb(void) {
  return &aria_128_ecb;
}

c_global static const EVP_CIPHER aria_192_cbc = { 1071, 16, 24, 16, 0 | 2, 1 };

c_fn const EVP_CIPHER * EVP_aria_192_cbc(void) {
  return &aria_192_cbc;
}

c_global static const EVP_CIPHER aria_192_cfb128 = { 1072, 1, 24, 16, 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aria_192_cfb128(void) {
  return &aria_192_cfb128;
}

c_global static const EVP_CIPHER aria_192_ofb = { 1073, 1, 24, 16, 0 | 4, 1 };

c_fn const EVP_CIPHER * EVP_aria_192_ofb(void) {
  return &aria_192_ofb;
}

c_global static const EVP_CIPHER aria_192_ecb = { 1070, 16, 24, 0, 0 | 1, 1 };

c_fn const EVP_CIPHER * EVP_aria_192_ecb(void) {
  return &aria_192_ecb;
}

c_global static const EVP_CIPHER aria_256_cbc = { 1076, 16, 32, 16, 0 | 2, 1 };

c_fn const EVP_CIPHER * EVP_aria_256_cbc(void) {
  return &aria_256_cbc;
}

c_global static const EVP_CIPHER aria_256_cfb128 = { 1077, 1, 32, 16, 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aria_256_cfb128(void) {
  return &aria_256_cfb128;
}

c_global static const EVP_CIPHER aria_256_ofb = { 1078, 1, 32, 16, 0 | 4, 1 };

c_fn const EVP_CIPHER * EVP_aria_256_ofb(void) {
  return &aria_256_ofb;
}

c_global static const EVP_CIPHER aria_256_ecb = { 1075, 16, 32, 0, 0 | 1, 1 };

c_fn const EVP_CIPHER * EVP_aria_256_ecb(void) {
  return &aria_256_ecb;
}

c_global static const EVP_CIPHER aria_128_cfb1 = { 1080, 1, 128 / 8, 16, (0) | 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aria_128_cfb1(void) {
  return &aria_128_cfb1;
}

c_global static const EVP_CIPHER aria_192_cfb1 = { 1081, 1, 192 / 8, 16, (0) | 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aria_192_cfb1(void) {
  return &aria_192_cfb1;
}

c_global static const EVP_CIPHER aria_256_cfb1 = { 1082, 1, 256 / 8, 16, (0) | 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aria_256_cfb1(void) {
  return &aria_256_cfb1;
}

c_global static const EVP_CIPHER aria_128_cfb8 = { 1083, 1, 128 / 8, 16, (0) | 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aria_128_cfb8(void) {
  return &aria_128_cfb8;
}

c_global static const EVP_CIPHER aria_192_cfb8 = { 1084, 1, 192 / 8, 16, (0) | 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aria_192_cfb8(void) {
  return &aria_192_cfb8;
}

c_global static const EVP_CIPHER aria_256_cfb8 = { 1085, 1, 256 / 8, 16, (0) | 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aria_256_cfb8(void) {
  return &aria_256_cfb8;
}

c_global static const EVP_CIPHER aria_128_ctr = { 1069, 1, 128 / 8, 16, 0 | 5, 1 };

c_fn const EVP_CIPHER * EVP_aria_128_ctr(void) {
  return &aria_128_ctr;
}

c_global static const EVP_CIPHER aria_192_ctr = { 1074, 1, 192 / 8, 16, 0 | 5, 1 };

c_fn const EVP_CIPHER * EVP_aria_192_ctr(void) {
  return &aria_192_ctr;
}

c_global static const EVP_CIPHER aria_256_ctr = { 1079, 1, 256 / 8, 16, 0 | 5, 1 };

c_fn const EVP_CIPHER * EVP_aria_256_ctr(void) {
  return &aria_256_ctr;
}

c_global static const EVP_CIPHER aria_128_gcm = { 1123, 1, 128 / 8, 12, (0 | 16 | 1048576 | 32 | 64 | 1024 | 2097152 | 2048) | 6, 1 };

c_fn const EVP_CIPHER * EVP_aria_128_gcm(void) {
  return (EVP_CIPHER *)&aria_128_gcm;
}

c_global static const EVP_CIPHER aria_192_gcm = { 1124, 1, 192 / 8, 12, (0 | 16 | 1048576 | 32 | 64 | 1024 | 2097152 | 2048) | 6, 1 };

c_fn const EVP_CIPHER * EVP_aria_192_gcm(void) {
  return (EVP_CIPHER *)&aria_192_gcm;
}

c_global static const EVP_CIPHER aria_256_gcm = { 1125, 1, 256 / 8, 12, (0 | 16 | 1048576 | 32 | 64 | 1024 | 2097152 | 2048) | 6, 1 };

c_fn const EVP_CIPHER * EVP_aria_256_gcm(void) {
  return (EVP_CIPHER *)&aria_256_gcm;
}

c_global static const EVP_CIPHER aria_128_ccm = { 1120, 1, 128 / 8, 12, (0 | 16 | 1048576 | 32 | 64 | 1024 | 2097152 | 2048) | 7, 1 };

c_fn const EVP_CIPHER * EVP_aria_128_ccm(void) {
  return (EVP_CIPHER *)&aria_128_ccm;
}

c_global static const EVP_CIPHER aria_192_ccm = { 1121, 1, 192 / 8, 12, (0 | 16 | 1048576 | 32 | 64 | 1024 | 2097152 | 2048) | 7, 1 };

c_fn const EVP_CIPHER * EVP_aria_192_ccm(void) {
  return (EVP_CIPHER *)&aria_192_ccm;
}

c_global static const EVP_CIPHER aria_256_ccm = { 1122, 1, 256 / 8, 12, (0 | 16 | 1048576 | 32 | 64 | 1024 | 2097152 | 2048) | 7, 1 };

c_fn const EVP_CIPHER * EVP_aria_256_ccm(void) {
  return (EVP_CIPHER *)&aria_256_ccm;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.EAria
