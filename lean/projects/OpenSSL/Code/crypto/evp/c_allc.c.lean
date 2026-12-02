import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.CAllc

open C99

c_tu_begin sourceTU "crypto/evp/c_allc.c"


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

c_proto int OBJ_NAME_add(const char * name, int type, const char * data);

c_proto const EVP_CIPHER * EVP_des_ecb(void);

c_proto const EVP_CIPHER * EVP_des_ede(void);

c_proto const EVP_CIPHER * EVP_des_ede3(void);

c_proto const EVP_CIPHER * EVP_des_cfb64(void);

c_proto const EVP_CIPHER * EVP_des_cfb1(void);

c_proto const EVP_CIPHER * EVP_des_cfb8(void);

c_proto const EVP_CIPHER * EVP_des_ede_cfb64(void);

c_proto const EVP_CIPHER * EVP_des_ede3_cfb64(void);

c_proto const EVP_CIPHER * EVP_des_ede3_cfb1(void);

c_proto const EVP_CIPHER * EVP_des_ede3_cfb8(void);

c_proto const EVP_CIPHER * EVP_des_ofb(void);

c_proto const EVP_CIPHER * EVP_des_ede_ofb(void);

c_proto const EVP_CIPHER * EVP_des_ede3_ofb(void);

c_proto const EVP_CIPHER * EVP_des_cbc(void);

c_proto const EVP_CIPHER * EVP_des_ede_cbc(void);

c_proto const EVP_CIPHER * EVP_des_ede3_cbc(void);

c_proto const EVP_CIPHER * EVP_desx_cbc(void);

c_proto const EVP_CIPHER * EVP_des_ede3_wrap(void);

c_proto const EVP_CIPHER * EVP_rc4(void);

c_proto const EVP_CIPHER * EVP_rc4_40(void);

c_proto const EVP_CIPHER * EVP_rc4_hmac_md5(void);

c_proto const EVP_CIPHER * EVP_idea_ecb(void);

c_proto const EVP_CIPHER * EVP_idea_cfb64(void);

c_proto const EVP_CIPHER * EVP_idea_ofb(void);

c_proto const EVP_CIPHER * EVP_idea_cbc(void);

c_proto const EVP_CIPHER * EVP_rc2_ecb(void);

c_proto const EVP_CIPHER * EVP_rc2_cbc(void);

c_proto const EVP_CIPHER * EVP_rc2_40_cbc(void);

c_proto const EVP_CIPHER * EVP_rc2_64_cbc(void);

c_proto const EVP_CIPHER * EVP_rc2_cfb64(void);

c_proto const EVP_CIPHER * EVP_rc2_ofb(void);

c_proto const EVP_CIPHER * EVP_bf_ecb(void);

c_proto const EVP_CIPHER * EVP_bf_cbc(void);

c_proto const EVP_CIPHER * EVP_bf_cfb64(void);

c_proto const EVP_CIPHER * EVP_bf_ofb(void);

c_proto const EVP_CIPHER * EVP_cast5_ecb(void);

c_proto const EVP_CIPHER * EVP_cast5_cbc(void);

c_proto const EVP_CIPHER * EVP_cast5_cfb64(void);

c_proto const EVP_CIPHER * EVP_cast5_ofb(void);

c_proto const EVP_CIPHER * EVP_aes_128_ecb(void);

c_proto const EVP_CIPHER * EVP_aes_128_cbc(void);

c_proto const EVP_CIPHER * EVP_aes_128_cfb1(void);

c_proto const EVP_CIPHER * EVP_aes_128_cfb8(void);

c_proto const EVP_CIPHER * EVP_aes_128_cfb128(void);

c_proto const EVP_CIPHER * EVP_aes_128_ofb(void);

c_proto const EVP_CIPHER * EVP_aes_128_ctr(void);

c_proto const EVP_CIPHER * EVP_aes_128_ccm(void);

c_proto const EVP_CIPHER * EVP_aes_128_gcm(void);

c_proto const EVP_CIPHER * EVP_aes_128_xts(void);

c_proto const EVP_CIPHER * EVP_aes_128_wrap(void);

c_proto const EVP_CIPHER * EVP_aes_128_wrap_pad(void);

c_proto const EVP_CIPHER * EVP_aes_128_ocb(void);

c_proto const EVP_CIPHER * EVP_aes_192_ecb(void);

c_proto const EVP_CIPHER * EVP_aes_192_cbc(void);

c_proto const EVP_CIPHER * EVP_aes_192_cfb1(void);

c_proto const EVP_CIPHER * EVP_aes_192_cfb8(void);

c_proto const EVP_CIPHER * EVP_aes_192_cfb128(void);

c_proto const EVP_CIPHER * EVP_aes_192_ofb(void);

c_proto const EVP_CIPHER * EVP_aes_192_ctr(void);

c_proto const EVP_CIPHER * EVP_aes_192_ccm(void);

c_proto const EVP_CIPHER * EVP_aes_192_gcm(void);

c_proto const EVP_CIPHER * EVP_aes_192_wrap(void);

c_proto const EVP_CIPHER * EVP_aes_192_wrap_pad(void);

c_proto const EVP_CIPHER * EVP_aes_192_ocb(void);

c_proto const EVP_CIPHER * EVP_aes_256_ecb(void);

c_proto const EVP_CIPHER * EVP_aes_256_cbc(void);

c_proto const EVP_CIPHER * EVP_aes_256_cfb1(void);

c_proto const EVP_CIPHER * EVP_aes_256_cfb8(void);

c_proto const EVP_CIPHER * EVP_aes_256_cfb128(void);

c_proto const EVP_CIPHER * EVP_aes_256_ofb(void);

c_proto const EVP_CIPHER * EVP_aes_256_ctr(void);

c_proto const EVP_CIPHER * EVP_aes_256_ccm(void);

c_proto const EVP_CIPHER * EVP_aes_256_gcm(void);

c_proto const EVP_CIPHER * EVP_aes_256_xts(void);

c_proto const EVP_CIPHER * EVP_aes_256_wrap(void);

c_proto const EVP_CIPHER * EVP_aes_256_wrap_pad(void);

c_proto const EVP_CIPHER * EVP_aes_256_ocb(void);

c_proto const EVP_CIPHER * EVP_aes_128_cbc_hmac_sha1(void);

c_proto const EVP_CIPHER * EVP_aes_256_cbc_hmac_sha1(void);

c_proto const EVP_CIPHER * EVP_aes_128_cbc_hmac_sha256(void);

c_proto const EVP_CIPHER * EVP_aes_256_cbc_hmac_sha256(void);

c_proto const EVP_CIPHER * EVP_aria_128_ecb(void);

c_proto const EVP_CIPHER * EVP_aria_128_cbc(void);

c_proto const EVP_CIPHER * EVP_aria_128_cfb1(void);

c_proto const EVP_CIPHER * EVP_aria_128_cfb8(void);

c_proto const EVP_CIPHER * EVP_aria_128_cfb128(void);

c_proto const EVP_CIPHER * EVP_aria_128_ctr(void);

c_proto const EVP_CIPHER * EVP_aria_128_ofb(void);

c_proto const EVP_CIPHER * EVP_aria_128_gcm(void);

c_proto const EVP_CIPHER * EVP_aria_128_ccm(void);

c_proto const EVP_CIPHER * EVP_aria_192_ecb(void);

c_proto const EVP_CIPHER * EVP_aria_192_cbc(void);

c_proto const EVP_CIPHER * EVP_aria_192_cfb1(void);

c_proto const EVP_CIPHER * EVP_aria_192_cfb8(void);

c_proto const EVP_CIPHER * EVP_aria_192_cfb128(void);

c_proto const EVP_CIPHER * EVP_aria_192_ctr(void);

c_proto const EVP_CIPHER * EVP_aria_192_ofb(void);

c_proto const EVP_CIPHER * EVP_aria_192_gcm(void);

c_proto const EVP_CIPHER * EVP_aria_192_ccm(void);

c_proto const EVP_CIPHER * EVP_aria_256_ecb(void);

c_proto const EVP_CIPHER * EVP_aria_256_cbc(void);

c_proto const EVP_CIPHER * EVP_aria_256_cfb1(void);

c_proto const EVP_CIPHER * EVP_aria_256_cfb8(void);

c_proto const EVP_CIPHER * EVP_aria_256_cfb128(void);

c_proto const EVP_CIPHER * EVP_aria_256_ctr(void);

c_proto const EVP_CIPHER * EVP_aria_256_ofb(void);

c_proto const EVP_CIPHER * EVP_aria_256_gcm(void);

c_proto const EVP_CIPHER * EVP_aria_256_ccm(void);

c_proto const EVP_CIPHER * EVP_camellia_128_ecb(void);

c_proto const EVP_CIPHER * EVP_camellia_128_cbc(void);

c_proto const EVP_CIPHER * EVP_camellia_128_cfb1(void);

c_proto const EVP_CIPHER * EVP_camellia_128_cfb8(void);

c_proto const EVP_CIPHER * EVP_camellia_128_cfb128(void);

c_proto const EVP_CIPHER * EVP_camellia_128_ofb(void);

c_proto const EVP_CIPHER * EVP_camellia_128_ctr(void);

c_proto const EVP_CIPHER * EVP_camellia_192_ecb(void);

c_proto const EVP_CIPHER * EVP_camellia_192_cbc(void);

c_proto const EVP_CIPHER * EVP_camellia_192_cfb1(void);

c_proto const EVP_CIPHER * EVP_camellia_192_cfb8(void);

c_proto const EVP_CIPHER * EVP_camellia_192_cfb128(void);

c_proto const EVP_CIPHER * EVP_camellia_192_ofb(void);

c_proto const EVP_CIPHER * EVP_camellia_192_ctr(void);

c_proto const EVP_CIPHER * EVP_camellia_256_ecb(void);

c_proto const EVP_CIPHER * EVP_camellia_256_cbc(void);

c_proto const EVP_CIPHER * EVP_camellia_256_cfb1(void);

c_proto const EVP_CIPHER * EVP_camellia_256_cfb8(void);

c_proto const EVP_CIPHER * EVP_camellia_256_cfb128(void);

c_proto const EVP_CIPHER * EVP_camellia_256_ofb(void);

c_proto const EVP_CIPHER * EVP_camellia_256_ctr(void);

c_proto const EVP_CIPHER * EVP_chacha20(void);

c_proto const EVP_CIPHER * EVP_chacha20_poly1305(void);

c_proto const EVP_CIPHER * EVP_seed_ecb(void);

c_proto const EVP_CIPHER * EVP_seed_cbc(void);

c_proto const EVP_CIPHER * EVP_seed_cfb128(void);

c_proto const EVP_CIPHER * EVP_seed_ofb(void);

c_proto const EVP_CIPHER * EVP_sm4_ecb(void);

c_proto const EVP_CIPHER * EVP_sm4_cbc(void);

c_proto const EVP_CIPHER * EVP_sm4_cfb128(void);

c_proto const EVP_CIPHER * EVP_sm4_ofb(void);

c_proto const EVP_CIPHER * EVP_sm4_ctr(void);

c_proto int EVP_add_cipher(const EVP_CIPHER * cipher);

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

c_fn void openssl_add_all_ciphers_int(void) {
  EVP_add_cipher(EVP_des_cfb64());
  EVP_add_cipher(EVP_des_cfb1());
  EVP_add_cipher(EVP_des_cfb8());
  EVP_add_cipher(EVP_des_ede_cfb64());
  EVP_add_cipher(EVP_des_ede3_cfb64());
  EVP_add_cipher(EVP_des_ede3_cfb1());
  EVP_add_cipher(EVP_des_ede3_cfb8());
  EVP_add_cipher(EVP_des_ofb());
  EVP_add_cipher(EVP_des_ede_ofb());
  EVP_add_cipher(EVP_des_ede3_ofb());
  EVP_add_cipher(EVP_desx_cbc());
  OBJ_NAME_add(("DESX"), 2 | 32768, ("DESX-CBC"));
  OBJ_NAME_add(("desx"), 2 | 32768, ("DESX-CBC"));
  EVP_add_cipher(EVP_des_cbc());
  OBJ_NAME_add(("DES"), 2 | 32768, ("DES-CBC"));
  OBJ_NAME_add(("des"), 2 | 32768, ("DES-CBC"));
  EVP_add_cipher(EVP_des_ede_cbc());
  EVP_add_cipher(EVP_des_ede3_cbc());
  OBJ_NAME_add(("DES3"), 2 | 32768, ("DES-EDE3-CBC"));
  OBJ_NAME_add(("des3"), 2 | 32768, ("DES-EDE3-CBC"));
  EVP_add_cipher(EVP_des_ecb());
  EVP_add_cipher(EVP_des_ede());
  OBJ_NAME_add(("DES-EDE-ECB"), 2 | 32768, ("DES-EDE"));
  OBJ_NAME_add(("des-ede-ecb"), 2 | 32768, ("DES-EDE"));
  EVP_add_cipher(EVP_des_ede3());
  OBJ_NAME_add(("DES-EDE3-ECB"), 2 | 32768, ("DES-EDE3"));
  OBJ_NAME_add(("des-ede3-ecb"), 2 | 32768, ("DES-EDE3"));
  EVP_add_cipher(EVP_des_ede3_wrap());
  OBJ_NAME_add(("des3-wrap"), 2 | 32768, ("id-smime-alg-CMS3DESwrap"));
  EVP_add_cipher(EVP_rc4());
  EVP_add_cipher(EVP_rc4_40());
  EVP_add_cipher(EVP_rc4_hmac_md5());
  EVP_add_cipher(EVP_idea_ecb());
  EVP_add_cipher(EVP_idea_cfb64());
  EVP_add_cipher(EVP_idea_ofb());
  EVP_add_cipher(EVP_idea_cbc());
  OBJ_NAME_add(("IDEA"), 2 | 32768, ("IDEA-CBC"));
  OBJ_NAME_add(("idea"), 2 | 32768, ("IDEA-CBC"));
  EVP_add_cipher(EVP_seed_ecb());
  EVP_add_cipher(EVP_seed_cfb128());
  EVP_add_cipher(EVP_seed_ofb());
  EVP_add_cipher(EVP_seed_cbc());
  OBJ_NAME_add(("SEED"), 2 | 32768, ("SEED-CBC"));
  OBJ_NAME_add(("seed"), 2 | 32768, ("SEED-CBC"));
  EVP_add_cipher(EVP_sm4_ecb());
  EVP_add_cipher(EVP_sm4_cbc());
  EVP_add_cipher(EVP_sm4_cfb128());
  EVP_add_cipher(EVP_sm4_ofb());
  EVP_add_cipher(EVP_sm4_ctr());
  OBJ_NAME_add(("SM4"), 2 | 32768, ("SM4-CBC"));
  OBJ_NAME_add(("sm4"), 2 | 32768, ("SM4-CBC"));
  EVP_add_cipher(EVP_rc2_ecb());
  EVP_add_cipher(EVP_rc2_cfb64());
  EVP_add_cipher(EVP_rc2_ofb());
  EVP_add_cipher(EVP_rc2_cbc());
  EVP_add_cipher(EVP_rc2_40_cbc());
  EVP_add_cipher(EVP_rc2_64_cbc());
  OBJ_NAME_add(("RC2"), 2 | 32768, ("RC2-CBC"));
  OBJ_NAME_add(("rc2"), 2 | 32768, ("RC2-CBC"));
  OBJ_NAME_add(("rc2-128"), 2 | 32768, ("RC2-CBC"));
  OBJ_NAME_add(("rc2-64"), 2 | 32768, ("RC2-64-CBC"));
  OBJ_NAME_add(("rc2-40"), 2 | 32768, ("RC2-40-CBC"));
  EVP_add_cipher(EVP_bf_ecb());
  EVP_add_cipher(EVP_bf_cfb64());
  EVP_add_cipher(EVP_bf_ofb());
  EVP_add_cipher(EVP_bf_cbc());
  OBJ_NAME_add(("BF"), 2 | 32768, ("BF-CBC"));
  OBJ_NAME_add(("bf"), 2 | 32768, ("BF-CBC"));
  OBJ_NAME_add(("blowfish"), 2 | 32768, ("BF-CBC"));
  EVP_add_cipher(EVP_cast5_ecb());
  EVP_add_cipher(EVP_cast5_cfb64());
  EVP_add_cipher(EVP_cast5_ofb());
  EVP_add_cipher(EVP_cast5_cbc());
  OBJ_NAME_add(("CAST"), 2 | 32768, ("CAST5-CBC"));
  OBJ_NAME_add(("cast"), 2 | 32768, ("CAST5-CBC"));
  OBJ_NAME_add(("CAST-cbc"), 2 | 32768, ("CAST5-CBC"));
  OBJ_NAME_add(("cast-cbc"), 2 | 32768, ("CAST5-CBC"));
  EVP_add_cipher(EVP_aes_128_ecb());
  EVP_add_cipher(EVP_aes_128_cbc());
  EVP_add_cipher(EVP_aes_128_cfb128());
  EVP_add_cipher(EVP_aes_128_cfb1());
  EVP_add_cipher(EVP_aes_128_cfb8());
  EVP_add_cipher(EVP_aes_128_ofb());
  EVP_add_cipher(EVP_aes_128_ctr());
  EVP_add_cipher(EVP_aes_128_gcm());
  EVP_add_cipher(EVP_aes_128_ocb());
  EVP_add_cipher(EVP_aes_128_xts());
  EVP_add_cipher(EVP_aes_128_ccm());
  EVP_add_cipher(EVP_aes_128_wrap());
  OBJ_NAME_add(("aes128-wrap"), 2 | 32768, ("id-aes128-wrap"));
  EVP_add_cipher(EVP_aes_128_wrap_pad());
  OBJ_NAME_add(("aes128-wrap-pad"), 2 | 32768, ("id-aes128-wrap-pad"));
  OBJ_NAME_add(("AES128"), 2 | 32768, ("AES-128-CBC"));
  OBJ_NAME_add(("aes128"), 2 | 32768, ("AES-128-CBC"));
  EVP_add_cipher(EVP_aes_192_ecb());
  EVP_add_cipher(EVP_aes_192_cbc());
  EVP_add_cipher(EVP_aes_192_cfb128());
  EVP_add_cipher(EVP_aes_192_cfb1());
  EVP_add_cipher(EVP_aes_192_cfb8());
  EVP_add_cipher(EVP_aes_192_ofb());
  EVP_add_cipher(EVP_aes_192_ctr());
  EVP_add_cipher(EVP_aes_192_gcm());
  EVP_add_cipher(EVP_aes_192_ocb());
  EVP_add_cipher(EVP_aes_192_ccm());
  EVP_add_cipher(EVP_aes_192_wrap());
  OBJ_NAME_add(("aes192-wrap"), 2 | 32768, ("id-aes192-wrap"));
  EVP_add_cipher(EVP_aes_192_wrap_pad());
  OBJ_NAME_add(("aes192-wrap-pad"), 2 | 32768, ("id-aes192-wrap-pad"));
  OBJ_NAME_add(("AES192"), 2 | 32768, ("AES-192-CBC"));
  OBJ_NAME_add(("aes192"), 2 | 32768, ("AES-192-CBC"));
  EVP_add_cipher(EVP_aes_256_ecb());
  EVP_add_cipher(EVP_aes_256_cbc());
  EVP_add_cipher(EVP_aes_256_cfb128());
  EVP_add_cipher(EVP_aes_256_cfb1());
  EVP_add_cipher(EVP_aes_256_cfb8());
  EVP_add_cipher(EVP_aes_256_ofb());
  EVP_add_cipher(EVP_aes_256_ctr());
  EVP_add_cipher(EVP_aes_256_gcm());
  EVP_add_cipher(EVP_aes_256_ocb());
  EVP_add_cipher(EVP_aes_256_xts());
  EVP_add_cipher(EVP_aes_256_ccm());
  EVP_add_cipher(EVP_aes_256_wrap());
  OBJ_NAME_add(("aes256-wrap"), 2 | 32768, ("id-aes256-wrap"));
  EVP_add_cipher(EVP_aes_256_wrap_pad());
  OBJ_NAME_add(("aes256-wrap-pad"), 2 | 32768, ("id-aes256-wrap-pad"));
  OBJ_NAME_add(("AES256"), 2 | 32768, ("AES-256-CBC"));
  OBJ_NAME_add(("aes256"), 2 | 32768, ("AES-256-CBC"));
  EVP_add_cipher(EVP_aes_128_cbc_hmac_sha1());
  EVP_add_cipher(EVP_aes_256_cbc_hmac_sha1());
  EVP_add_cipher(EVP_aes_128_cbc_hmac_sha256());
  EVP_add_cipher(EVP_aes_256_cbc_hmac_sha256());
  EVP_add_cipher(EVP_aria_128_ecb());
  EVP_add_cipher(EVP_aria_128_cbc());
  EVP_add_cipher(EVP_aria_128_cfb128());
  EVP_add_cipher(EVP_aria_128_cfb1());
  EVP_add_cipher(EVP_aria_128_cfb8());
  EVP_add_cipher(EVP_aria_128_ctr());
  EVP_add_cipher(EVP_aria_128_ofb());
  EVP_add_cipher(EVP_aria_128_gcm());
  EVP_add_cipher(EVP_aria_128_ccm());
  OBJ_NAME_add(("ARIA128"), 2 | 32768, ("ARIA-128-CBC"));
  OBJ_NAME_add(("aria128"), 2 | 32768, ("ARIA-128-CBC"));
  EVP_add_cipher(EVP_aria_192_ecb());
  EVP_add_cipher(EVP_aria_192_cbc());
  EVP_add_cipher(EVP_aria_192_cfb128());
  EVP_add_cipher(EVP_aria_192_cfb1());
  EVP_add_cipher(EVP_aria_192_cfb8());
  EVP_add_cipher(EVP_aria_192_ctr());
  EVP_add_cipher(EVP_aria_192_ofb());
  EVP_add_cipher(EVP_aria_192_gcm());
  EVP_add_cipher(EVP_aria_192_ccm());
  OBJ_NAME_add(("ARIA192"), 2 | 32768, ("ARIA-192-CBC"));
  OBJ_NAME_add(("aria192"), 2 | 32768, ("ARIA-192-CBC"));
  EVP_add_cipher(EVP_aria_256_ecb());
  EVP_add_cipher(EVP_aria_256_cbc());
  EVP_add_cipher(EVP_aria_256_cfb128());
  EVP_add_cipher(EVP_aria_256_cfb1());
  EVP_add_cipher(EVP_aria_256_cfb8());
  EVP_add_cipher(EVP_aria_256_ctr());
  EVP_add_cipher(EVP_aria_256_ofb());
  EVP_add_cipher(EVP_aria_256_gcm());
  EVP_add_cipher(EVP_aria_256_ccm());
  OBJ_NAME_add(("ARIA256"), 2 | 32768, ("ARIA-256-CBC"));
  OBJ_NAME_add(("aria256"), 2 | 32768, ("ARIA-256-CBC"));
  EVP_add_cipher(EVP_camellia_128_ecb());
  EVP_add_cipher(EVP_camellia_128_cbc());
  EVP_add_cipher(EVP_camellia_128_cfb128());
  EVP_add_cipher(EVP_camellia_128_cfb1());
  EVP_add_cipher(EVP_camellia_128_cfb8());
  EVP_add_cipher(EVP_camellia_128_ofb());
  OBJ_NAME_add(("CAMELLIA128"), 2 | 32768, ("CAMELLIA-128-CBC"));
  OBJ_NAME_add(("camellia128"), 2 | 32768, ("CAMELLIA-128-CBC"));
  EVP_add_cipher(EVP_camellia_192_ecb());
  EVP_add_cipher(EVP_camellia_192_cbc());
  EVP_add_cipher(EVP_camellia_192_cfb128());
  EVP_add_cipher(EVP_camellia_192_cfb1());
  EVP_add_cipher(EVP_camellia_192_cfb8());
  EVP_add_cipher(EVP_camellia_192_ofb());
  OBJ_NAME_add(("CAMELLIA192"), 2 | 32768, ("CAMELLIA-192-CBC"));
  OBJ_NAME_add(("camellia192"), 2 | 32768, ("CAMELLIA-192-CBC"));
  EVP_add_cipher(EVP_camellia_256_ecb());
  EVP_add_cipher(EVP_camellia_256_cbc());
  EVP_add_cipher(EVP_camellia_256_cfb128());
  EVP_add_cipher(EVP_camellia_256_cfb1());
  EVP_add_cipher(EVP_camellia_256_cfb8());
  EVP_add_cipher(EVP_camellia_256_ofb());
  OBJ_NAME_add(("CAMELLIA256"), 2 | 32768, ("CAMELLIA-256-CBC"));
  OBJ_NAME_add(("camellia256"), 2 | 32768, ("CAMELLIA-256-CBC"));
  EVP_add_cipher(EVP_camellia_128_ctr());
  EVP_add_cipher(EVP_camellia_192_ctr());
  EVP_add_cipher(EVP_camellia_256_ctr());
  EVP_add_cipher(EVP_chacha20());
  EVP_add_cipher(EVP_chacha20_poly1305());
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.CAllc
