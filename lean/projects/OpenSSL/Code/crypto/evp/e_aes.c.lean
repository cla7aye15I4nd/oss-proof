import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.EAes

open C99

c_tu_begin sourceTU "crypto/evp/e_aes.c"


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

c_global static const EVP_CIPHER aes_128_cbc = { 419, 16, 128 / 8, 16, 0 | 0 | 2, 1 };

c_fn const EVP_CIPHER * EVP_aes_128_cbc(void) {
  return &aes_128_cbc;
}

c_global static const EVP_CIPHER aes_128_ecb = { 418, 16, 128 / 8, 0, 0 | 0 | 1, 1 };

c_fn const EVP_CIPHER * EVP_aes_128_ecb(void) {
  return &aes_128_ecb;
}

c_global static const EVP_CIPHER aes_128_ofb = { 420, 1, 128 / 8, 16, 0 | 0 | 4, 1 };

c_fn const EVP_CIPHER * EVP_aes_128_ofb(void) {
  return &aes_128_ofb;
}

c_global static const EVP_CIPHER aes_128_cfb = { 421, 1, 128 / 8, 16, 0 | 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aes_128_cfb128(void) {
  return &aes_128_cfb;
}

c_global static const EVP_CIPHER aes_128_cfb1 = { 650, 1, 128 / 8, 16, 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aes_128_cfb1(void) {
  return &aes_128_cfb1;
}

c_global static const EVP_CIPHER aes_128_cfb8 = { 653, 1, 128 / 8, 16, 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aes_128_cfb8(void) {
  return &aes_128_cfb8;
}

c_global static const EVP_CIPHER aes_128_ctr = { 904, 1, 128 / 8, 16, 0 | 5, 1 };

c_fn const EVP_CIPHER * EVP_aes_128_ctr(void) {
  return &aes_128_ctr;
}

c_global static const EVP_CIPHER aes_192_cbc = { 423, 16, 192 / 8, 16, 0 | 0 | 2, 1 };

c_fn const EVP_CIPHER * EVP_aes_192_cbc(void) {
  return &aes_192_cbc;
}

c_global static const EVP_CIPHER aes_192_ecb = { 422, 16, 192 / 8, 0, 0 | 0 | 1, 1 };

c_fn const EVP_CIPHER * EVP_aes_192_ecb(void) {
  return &aes_192_ecb;
}

c_global static const EVP_CIPHER aes_192_ofb = { 424, 1, 192 / 8, 16, 0 | 0 | 4, 1 };

c_fn const EVP_CIPHER * EVP_aes_192_ofb(void) {
  return &aes_192_ofb;
}

c_global static const EVP_CIPHER aes_192_cfb = { 425, 1, 192 / 8, 16, 0 | 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aes_192_cfb128(void) {
  return &aes_192_cfb;
}

c_global static const EVP_CIPHER aes_192_cfb1 = { 651, 1, 192 / 8, 16, 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aes_192_cfb1(void) {
  return &aes_192_cfb1;
}

c_global static const EVP_CIPHER aes_192_cfb8 = { 654, 1, 192 / 8, 16, 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aes_192_cfb8(void) {
  return &aes_192_cfb8;
}

c_global static const EVP_CIPHER aes_192_ctr = { 905, 1, 192 / 8, 16, 0 | 5, 1 };

c_fn const EVP_CIPHER * EVP_aes_192_ctr(void) {
  return &aes_192_ctr;
}

c_global static const EVP_CIPHER aes_256_cbc = { 427, 16, 256 / 8, 16, 0 | 0 | 2, 1 };

c_fn const EVP_CIPHER * EVP_aes_256_cbc(void) {
  return &aes_256_cbc;
}

c_global static const EVP_CIPHER aes_256_ecb = { 426, 16, 256 / 8, 0, 0 | 0 | 1, 1 };

c_fn const EVP_CIPHER * EVP_aes_256_ecb(void) {
  return &aes_256_ecb;
}

c_global static const EVP_CIPHER aes_256_ofb = { 428, 1, 256 / 8, 16, 0 | 0 | 4, 1 };

c_fn const EVP_CIPHER * EVP_aes_256_ofb(void) {
  return &aes_256_ofb;
}

c_global static const EVP_CIPHER aes_256_cfb = { 429, 1, 256 / 8, 16, 0 | 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aes_256_cfb128(void) {
  return &aes_256_cfb;
}

c_global static const EVP_CIPHER aes_256_cfb1 = { 652, 1, 256 / 8, 16, 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aes_256_cfb1(void) {
  return &aes_256_cfb1;
}

c_global static const EVP_CIPHER aes_256_cfb8 = { 655, 1, 256 / 8, 16, 0 | 3, 1 };

c_fn const EVP_CIPHER * EVP_aes_256_cfb8(void) {
  return &aes_256_cfb8;
}

c_global static const EVP_CIPHER aes_256_ctr = { 906, 1, 256 / 8, 16, 0 | 5, 1 };

c_fn const EVP_CIPHER * EVP_aes_256_ctr(void) {
  return &aes_256_ctr;
}

c_global static const EVP_CIPHER aes_128_gcm = { 895, 1, (6 == 65537 || 6 == 65540 ? 2 : 1) * 128 / 8, 12, 2097152 | (0 | 16 | 1048576 | 32 | 64 | 1024 | 2048) | 6, 1 };

c_fn const EVP_CIPHER * EVP_aes_128_gcm(void) {
  return &aes_128_gcm;
}

c_global static const EVP_CIPHER aes_192_gcm = { 898, 1, (6 == 65537 || 6 == 65540 ? 2 : 1) * 192 / 8, 12, 2097152 | (0 | 16 | 1048576 | 32 | 64 | 1024 | 2048) | 6, 1 };

c_fn const EVP_CIPHER * EVP_aes_192_gcm(void) {
  return &aes_192_gcm;
}

c_global static const EVP_CIPHER aes_256_gcm = { 901, 1, (6 == 65537 || 6 == 65540 ? 2 : 1) * 256 / 8, 12, 2097152 | (0 | 16 | 1048576 | 32 | 64 | 1024 | 2048) | 6, 1 };

c_fn const EVP_CIPHER * EVP_aes_256_gcm(void) {
  return &aes_256_gcm;
}

c_global static const EVP_CIPHER aes_128_xts = { 913, 1, (65537 == 65537 || 65537 == 65540 ? 2 : 1) * 128 / 8, 16, (0 | 16 | 32 | 64 | 1024) | 65537, 1 };

c_fn const EVP_CIPHER * EVP_aes_128_xts(void) {
  return &aes_128_xts;
}

c_global static const EVP_CIPHER aes_256_xts = { 914, 1, (65537 == 65537 || 65537 == 65540 ? 2 : 1) * 256 / 8, 16, (0 | 16 | 32 | 64 | 1024) | 65537, 1 };

c_fn const EVP_CIPHER * EVP_aes_256_xts(void) {
  return &aes_256_xts;
}

c_global static const EVP_CIPHER aes_128_ccm = { 896, 1, (7 == 65537 || 7 == 65540 ? 2 : 1) * 128 / 8, 12, 2097152 | (0 | 16 | 1048576 | 32 | 64 | 1024 | 2048) | 7, 1 };

c_fn const EVP_CIPHER * EVP_aes_128_ccm(void) {
  return &aes_128_ccm;
}

c_global static const EVP_CIPHER aes_192_ccm = { 899, 1, (7 == 65537 || 7 == 65540 ? 2 : 1) * 192 / 8, 12, 2097152 | (0 | 16 | 1048576 | 32 | 64 | 1024 | 2048) | 7, 1 };

c_fn const EVP_CIPHER * EVP_aes_192_ccm(void) {
  return &aes_192_ccm;
}

c_global static const EVP_CIPHER aes_256_ccm = { 902, 1, (7 == 65537 || 7 == 65540 ? 2 : 1) * 256 / 8, 12, 2097152 | (0 | 16 | 1048576 | 32 | 64 | 1024 | 2048) | 7, 1 };

c_fn const EVP_CIPHER * EVP_aes_256_ccm(void) {
  return &aes_256_ccm;
}

c_global static const EVP_CIPHER aes_128_wrap = { 788, 8, 16, 8, (65538 | 16 | 1048576 | 32 | 0), 1 };

c_fn const EVP_CIPHER * EVP_aes_128_wrap(void) {
  return &aes_128_wrap;
}

c_global static const EVP_CIPHER aes_192_wrap = { 789, 8, 24, 8, (65538 | 16 | 1048576 | 32 | 0), 1 };

c_fn const EVP_CIPHER * EVP_aes_192_wrap(void) {
  return &aes_192_wrap;
}

c_global static const EVP_CIPHER aes_256_wrap = { 790, 8, 32, 8, (65538 | 16 | 1048576 | 32 | 0), 1 };

c_fn const EVP_CIPHER * EVP_aes_256_wrap(void) {
  return &aes_256_wrap;
}

c_global static const EVP_CIPHER aes_128_wrap_pad = { 897, 8, 16, 4, (65538 | 16 | 1048576 | 32 | 0), 1 };

c_fn const EVP_CIPHER * EVP_aes_128_wrap_pad(void) {
  return &aes_128_wrap_pad;
}

c_global static const EVP_CIPHER aes_192_wrap_pad = { 900, 8, 24, 4, (65538 | 16 | 1048576 | 32 | 0), 1 };

c_fn const EVP_CIPHER * EVP_aes_192_wrap_pad(void) {
  return &aes_192_wrap_pad;
}

c_global static const EVP_CIPHER aes_256_wrap_pad = { 903, 8, 32, 4, (65538 | 16 | 1048576 | 32 | 0), 1 };

c_fn const EVP_CIPHER * EVP_aes_256_wrap_pad(void) {
  return &aes_256_wrap_pad;
}

c_global static const EVP_CIPHER aes_128_ocb = { 958, 16, (65539 == 65537 || 65539 == 65540 ? 2 : 1) * 128 / 8, 12, 2097152 | (0 | 16 | 1048576 | 32 | 64 | 1024 | 2048) | 65539, 1 };

c_fn const EVP_CIPHER * EVP_aes_128_ocb(void) {
  return &aes_128_ocb;
}

c_global static const EVP_CIPHER aes_192_ocb = { 959, 16, (65539 == 65537 || 65539 == 65540 ? 2 : 1) * 192 / 8, 12, 2097152 | (0 | 16 | 1048576 | 32 | 64 | 1024 | 2048) | 65539, 1 };

c_fn const EVP_CIPHER * EVP_aes_192_ocb(void) {
  return &aes_192_ocb;
}

c_global static const EVP_CIPHER aes_256_ocb = { 960, 16, (65539 == 65537 || 65539 == 65540 ? 2 : 1) * 256 / 8, 12, 2097152 | (0 | 16 | 1048576 | 32 | 64 | 1024 | 2048) | 65539, 1 };

c_fn const EVP_CIPHER * EVP_aes_256_ocb(void) {
  return &aes_256_ocb;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.EAes
