import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Providers.Defltprov

open C99

c_tu_begin sourceTU "providers/defltprov.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_algorithm_st;

c_typedef struct ossl_algorithm_st OSSL_ALGORITHM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_fwd struct openssl_core_ctx_st;

c_typedef struct openssl_core_ctx_st OPENSSL_CORE_CTX;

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

c_typedef_fn int OSSL_provider_init_fn(const OSSL_CORE_HANDLE *, const OSSL_DISPATCH *, const OSSL_DISPATCH * *, void * *);

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_proto OSSL_PARAM * OSSL_PARAM_locate(OSSL_PARAM * p, const char * key);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_utf8_ptr(OSSL_PARAM * p, const char * val);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_core_get_params_fn * OSSL_FUNC_core_get_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_core_get_params_fn *)opf->function;
}

c_typedef_fn OPENSSL_CORE_CTX * OSSL_FUNC_core_get_libctx_fn(const OSSL_CORE_HANDLE *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_core_get_libctx_fn * OSSL_FUNC_core_get_libctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_core_get_libctx_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_provider_gettable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_provider_get_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_ALGORITHM * OSSL_FUNC_provider_query_operation_fn(void *, int, int *);

c_typedef_fn int OSSL_FUNC_provider_get_capabilities_fn(void *, const char *, OSSL_CALLBACK *, void *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void BIO_meth_free(BIO_METHOD * biom);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto PROV_CTX * ossl_prov_ctx_new(void);

c_proto void ossl_prov_ctx_free(PROV_CTX * ctx);

c_proto void ossl_prov_ctx_set0_libctx(PROV_CTX * ctx, OSSL_LIB_CTX * libctx);

c_proto void ossl_prov_ctx_set0_handle(PROV_CTX * ctx, const OSSL_CORE_HANDLE * handle);

c_proto void ossl_prov_ctx_set0_core_bio_method(PROV_CTX * ctx, BIO_METHOD * corebiometh);

c_proto void ossl_prov_ctx_set0_core_get_params(PROV_CTX * ctx, OSSL_FUNC_core_get_params_fn * c_get_params);

c_proto BIO_METHOD * ossl_prov_ctx_get0_core_bio_method(PROV_CTX * ctx);

c_proto int ossl_prov_bio_from_dispatch(const OSSL_DISPATCH * fns);

c_proto BIO_METHOD * ossl_bio_prov_init_bio_method(void);

c_proto int ossl_cipher_capable_aes_cbc_hmac_sha1(void);

c_proto int ossl_cipher_capable_aes_cbc_hmac_sha256(void);

c_proto int ossl_cipher_capable_aes_cbc_hmac_sha1_etm(void);

c_proto int ossl_cipher_capable_aes_cbc_hmac_sha256_etm(void);

c_proto int ossl_cipher_capable_aes_cbc_hmac_sha512_etm(void);

c_proto int ossl_prov_get_capabilities(void * arg0, const char * arg1, OSSL_CALLBACK * arg2, void * arg3);

c_proto int ossl_prov_is_running(void);

c_global extern const OSSL_DISPATCH ossl_sha1_functions[];

c_global extern const OSSL_DISPATCH ossl_sha224_functions[];

c_global extern const OSSL_DISPATCH ossl_sha256_functions[];

c_global extern const OSSL_DISPATCH ossl_sha256_192_internal_functions[];

c_global extern const OSSL_DISPATCH ossl_sha384_functions[];

c_global extern const OSSL_DISPATCH ossl_sha512_functions[];

c_global extern const OSSL_DISPATCH ossl_sha512_224_functions[];

c_global extern const OSSL_DISPATCH ossl_sha512_256_functions[];

c_global extern const OSSL_DISPATCH ossl_sha3_224_functions[];

c_global extern const OSSL_DISPATCH ossl_sha3_256_functions[];

c_global extern const OSSL_DISPATCH ossl_sha3_384_functions[];

c_global extern const OSSL_DISPATCH ossl_sha3_512_functions[];

c_global extern const OSSL_DISPATCH ossl_keccak_224_functions[];

c_global extern const OSSL_DISPATCH ossl_keccak_256_functions[];

c_global extern const OSSL_DISPATCH ossl_keccak_384_functions[];

c_global extern const OSSL_DISPATCH ossl_keccak_512_functions[];

c_global extern const OSSL_DISPATCH ossl_shake_128_functions[];

c_global extern const OSSL_DISPATCH ossl_shake_256_functions[];

c_global extern const OSSL_DISPATCH ossl_cshake_keccak_128_functions[];

c_global extern const OSSL_DISPATCH ossl_cshake_keccak_256_functions[];

c_global extern const OSSL_DISPATCH ossl_cshake_128_functions[];

c_global extern const OSSL_DISPATCH ossl_cshake_256_functions[];

c_global extern const OSSL_DISPATCH ossl_turboshake_128_functions[];

c_global extern const OSSL_DISPATCH ossl_turboshake_256_functions[];

c_global extern const OSSL_DISPATCH ossl_kt_128_functions[];

c_global extern const OSSL_DISPATCH ossl_kt_256_functions[];

c_global extern const OSSL_DISPATCH ossl_blake2s256_functions[];

c_global extern const OSSL_DISPATCH ossl_blake2b512_functions[];

c_global extern const OSSL_DISPATCH ossl_md5_functions[];

c_global extern const OSSL_DISPATCH ossl_md5_sha1_functions[];

c_global extern const OSSL_DISPATCH ossl_sm3_functions[];

c_global extern const OSSL_DISPATCH ossl_ripemd160_functions[];

c_global extern const OSSL_DISPATCH ossl_nullmd_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_mu_functions[];

c_global extern const OSSL_DISPATCH ossl_null_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256ecb_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192ecb_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128ecb_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256cbc_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192cbc_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128cbc_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256cbc_cts_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192cbc_cts_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128cbc_cts_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256ofb_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192ofb_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128ofb_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256cfb_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192cfb_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128cfb_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256cfb1_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192cfb1_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128cfb1_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256cfb8_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192cfb8_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128cfb8_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256ctr_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192ctr_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128ctr_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256xts_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128xts_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256ocb_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192ocb_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128ocb_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256gcm_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192gcm_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128gcm_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256ccm_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192ccm_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128ccm_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256wrap_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192wrap_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128wrap_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256wrappad_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192wrappad_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128wrappad_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256wrapinv_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192wrapinv_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128wrapinv_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256wrappadinv_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192wrappadinv_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128wrappadinv_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256cbc_hmac_sha1_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128cbc_hmac_sha1_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256cbc_hmac_sha256_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128cbc_hmac_sha256_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128cbc_hmac_sha1_etm_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192cbc_hmac_sha1_etm_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256cbc_hmac_sha1_etm_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128cbc_hmac_sha256_etm_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192cbc_hmac_sha256_etm_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256cbc_hmac_sha256_etm_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128cbc_hmac_sha512_etm_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192cbc_hmac_sha512_etm_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256cbc_hmac_sha512_etm_functions[];

c_global extern const OSSL_DISPATCH ossl_aria256gcm_functions[];

c_global extern const OSSL_DISPATCH ossl_aria192gcm_functions[];

c_global extern const OSSL_DISPATCH ossl_aria128gcm_functions[];

c_global extern const OSSL_DISPATCH ossl_aria256ccm_functions[];

c_global extern const OSSL_DISPATCH ossl_aria192ccm_functions[];

c_global extern const OSSL_DISPATCH ossl_aria128ccm_functions[];

c_global extern const OSSL_DISPATCH ossl_aria256ecb_functions[];

c_global extern const OSSL_DISPATCH ossl_aria192ecb_functions[];

c_global extern const OSSL_DISPATCH ossl_aria128ecb_functions[];

c_global extern const OSSL_DISPATCH ossl_aria256cbc_functions[];

c_global extern const OSSL_DISPATCH ossl_aria192cbc_functions[];

c_global extern const OSSL_DISPATCH ossl_aria128cbc_functions[];

c_global extern const OSSL_DISPATCH ossl_aria256ofb_functions[];

c_global extern const OSSL_DISPATCH ossl_aria192ofb_functions[];

c_global extern const OSSL_DISPATCH ossl_aria128ofb_functions[];

c_global extern const OSSL_DISPATCH ossl_aria256cfb_functions[];

c_global extern const OSSL_DISPATCH ossl_aria192cfb_functions[];

c_global extern const OSSL_DISPATCH ossl_aria128cfb_functions[];

c_global extern const OSSL_DISPATCH ossl_aria256cfb1_functions[];

c_global extern const OSSL_DISPATCH ossl_aria192cfb1_functions[];

c_global extern const OSSL_DISPATCH ossl_aria128cfb1_functions[];

c_global extern const OSSL_DISPATCH ossl_aria256cfb8_functions[];

c_global extern const OSSL_DISPATCH ossl_aria192cfb8_functions[];

c_global extern const OSSL_DISPATCH ossl_aria128cfb8_functions[];

c_global extern const OSSL_DISPATCH ossl_aria256ctr_functions[];

c_global extern const OSSL_DISPATCH ossl_aria192ctr_functions[];

c_global extern const OSSL_DISPATCH ossl_aria128ctr_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia256ecb_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia192ecb_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia128ecb_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia256cbc_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia192cbc_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia128cbc_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia256cbc_cts_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia192cbc_cts_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia128cbc_cts_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia256ofb_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia192ofb_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia128ofb_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia256cfb_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia192cfb_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia128cfb_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia256cfb1_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia192cfb1_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia128cfb1_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia256cfb8_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia192cfb8_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia128cfb8_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia256ctr_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia192ctr_functions[];

c_global extern const OSSL_DISPATCH ossl_camellia128ctr_functions[];

c_global extern const OSSL_DISPATCH ossl_sm4128gcm_functions[];

c_global extern const OSSL_DISPATCH ossl_sm4128ccm_functions[];

c_global extern const OSSL_DISPATCH ossl_sm4128ecb_functions[];

c_global extern const OSSL_DISPATCH ossl_sm4128cbc_functions[];

c_global extern const OSSL_DISPATCH ossl_sm4128ctr_functions[];

c_global extern const OSSL_DISPATCH ossl_sm4128ofb128_functions[];

c_global extern const OSSL_DISPATCH ossl_sm4128cfb128_functions[];

c_global extern const OSSL_DISPATCH ossl_sm4128xts_functions[];

c_global extern const OSSL_DISPATCH ossl_tdes_ede3_ecb_functions[];

c_global extern const OSSL_DISPATCH ossl_tdes_ede3_cbc_functions[];

c_global extern const OSSL_DISPATCH ossl_tdes_ede3_ofb_functions[];

c_global extern const OSSL_DISPATCH ossl_tdes_ede3_cfb_functions[];

c_global extern const OSSL_DISPATCH ossl_tdes_ede3_cfb8_functions[];

c_global extern const OSSL_DISPATCH ossl_tdes_ede3_cfb1_functions[];

c_global extern const OSSL_DISPATCH ossl_tdes_ede2_ecb_functions[];

c_global extern const OSSL_DISPATCH ossl_tdes_ede2_cbc_functions[];

c_global extern const OSSL_DISPATCH ossl_tdes_ede2_ofb_functions[];

c_global extern const OSSL_DISPATCH ossl_tdes_ede2_cfb_functions[];

c_global extern const OSSL_DISPATCH ossl_tdes_wrap_cbc_functions[];

c_global extern const OSSL_DISPATCH ossl_chacha20_functions[];

c_global extern const OSSL_DISPATCH ossl_chacha20_ossl_poly1305_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128siv_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192siv_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256siv_functions[];

c_global extern const OSSL_DISPATCH ossl_aes128gcm_siv_functions[];

c_global extern const OSSL_DISPATCH ossl_aes192gcm_siv_functions[];

c_global extern const OSSL_DISPATCH ossl_aes256gcm_siv_functions[];

c_global extern const OSSL_DISPATCH ossl_ascon_aead128_functions[];

c_global extern const OSSL_DISPATCH ossl_blake2bmac_functions[];

c_global extern const OSSL_DISPATCH ossl_blake2smac_functions[];

c_global extern const OSSL_DISPATCH ossl_cmac_functions[];

c_global extern const OSSL_DISPATCH ossl_gmac_functions[];

c_global extern const OSSL_DISPATCH ossl_hmac_functions[];

c_global extern const OSSL_DISPATCH ossl_kmac128_functions[];

c_global extern const OSSL_DISPATCH ossl_kmac256_functions[];

c_global extern const OSSL_DISPATCH ossl_siphash_functions[];

c_global extern const OSSL_DISPATCH ossl_poly1305_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_pbkdf2_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_pkcs12_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_scrypt_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_tls1_prf_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_hkdf_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_hkdf_sha256_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_hkdf_sha384_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_hkdf_sha512_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_ikev2kdf_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_tls1_3_kdf_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_snmpkdf_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_srtpkdf_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_sshkdf_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_sskdf_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_x963_kdf_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_kbkdf_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_x942_kdf_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_krb5kdf_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_hmac_drbg_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_argon2i_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_argon2d_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_argon2id_functions[];

c_global extern const OSSL_DISPATCH ossl_test_rng_functions[];

c_global extern const OSSL_DISPATCH ossl_seed_src_functions[];

c_global extern const OSSL_DISPATCH ossl_drbg_hash_functions[];

c_global extern const OSSL_DISPATCH ossl_drbg_ossl_hmac_functions[];

c_global extern const OSSL_DISPATCH ossl_drbg_ctr_functions[];

c_global extern const OSSL_DISPATCH ossl_dh_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_dhx_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_rsapss_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_mac_legacy_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_cmac_legacy_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_x25519_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_x448_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ed25519_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ed448_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_sm2_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_curve_sm2_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_44_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_65_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_87_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_512_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_768_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_1024_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_mlx_x25519_512_kem_kmgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_mlx_x25519_kem_kmgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_mlx_x448_kem_kmgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_mlx_p256_512_kem_kmgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_mlx_p256_kem_kmgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_mlx_p384_kem_kmgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_mlx_curve_sm2_kem_kmgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128f_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192f_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256f_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_dh_keyexch_functions[];

c_global extern const OSSL_DISPATCH ossl_ecdh_keyexch_functions[];

c_global extern const OSSL_DISPATCH ossl_x25519_keyexch_functions[];

c_global extern const OSSL_DISPATCH ossl_x448_keyexch_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_tls1_prf_keyexch_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_hkdf_keyexch_functions[];

c_global extern const OSSL_DISPATCH ossl_kdf_scrypt_keyexch_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_sha1_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_sha224_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_sha256_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_sha384_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_sha512_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_sha3_224_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_sha3_256_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_sha3_384_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_sha3_512_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_ripemd160_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_sha1_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_sha224_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_sha256_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_sha384_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_sha512_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_sha512_224_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_sha512_256_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_sha3_224_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_sha3_256_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_sha3_384_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_sha3_512_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_sm3_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ed25519_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ed25519ph_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ed25519ctx_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ed448_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ed448ph_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ecdsa_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ecdsa_sha1_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ecdsa_sha224_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ecdsa_sha256_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ecdsa_sha384_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ecdsa_sha512_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ecdsa_sha3_224_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ecdsa_sha3_256_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ecdsa_sha3_384_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ecdsa_sha3_512_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_mac_legacy_hmac_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_mac_legacy_siphash_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_mac_legacy_poly1305_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_mac_legacy_cmac_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_sm2_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_44_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_65_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_87_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128s_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128f_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192s_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192f_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256s_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256f_signature_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_asym_cipher_functions[];

c_global extern const OSSL_DISPATCH ossl_sm2_asym_cipher_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_asym_kem_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_asym_kem_functions[];

c_global extern const OSSL_DISPATCH ossl_ecx_asym_kem_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_asym_kem_functions[];

c_global extern const OSSL_DISPATCH ossl_mlx_kem_asym_kem_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_to_PKCS1_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_to_PKCS1_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_to_RSA_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_to_RSA_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_to_msblob_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_to_pvk_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_to_type_specific_keypair_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_to_type_specific_keypair_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsapss_to_PKCS1_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsapss_to_PKCS1_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsapss_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsapss_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsapss_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsapss_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsapss_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsapss_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_rsapss_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dh_to_DH_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dh_to_DH_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dh_to_PKCS3_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dh_to_PKCS3_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dh_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dh_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dh_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dh_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dh_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dh_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dh_to_type_specific_params_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dh_to_type_specific_params_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dh_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dhx_to_DHX_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dhx_to_DHX_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dhx_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dhx_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dhx_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dhx_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dhx_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dhx_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dhx_to_X9_42_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dhx_to_X9_42_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dhx_to_type_specific_params_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dhx_to_type_specific_params_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dhx_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_to_DSA_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_to_DSA_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_to_type_specific_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_to_type_specific_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_to_msblob_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_to_pvk_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_to_EC_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_to_EC_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_to_blob_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_to_X9_62_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_to_X9_62_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_to_type_specific_no_pub_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_to_type_specific_no_pub_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_sm2_to_blob_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_sm2_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_sm2_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_sm2_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_sm2_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_sm2_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_sm2_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_sm2_to_type_specific_no_pub_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_sm2_to_type_specific_no_pub_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_sm2_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ed25519_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ed25519_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ed25519_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ed25519_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ed25519_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ed25519_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ed25519_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ed448_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ed448_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ed448_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ed448_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ed448_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ed448_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ed448_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_x25519_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_x25519_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_x25519_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_x25519_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_x25519_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_x25519_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_x25519_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_x448_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_x448_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_x448_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_x448_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_x448_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_x448_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_x448_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_44_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_44_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_44_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_44_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_44_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_44_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_44_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_65_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_65_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_65_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_65_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_65_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_65_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_65_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_87_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_87_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_87_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_87_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_87_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_87_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_87_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128s_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128f_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192s_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192f_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256s_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256f_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128s_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128f_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192s_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192f_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256s_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256f_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128s_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128f_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192s_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192f_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256s_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256f_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128s_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128f_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192s_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192f_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256s_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256f_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128s_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128f_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192s_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192f_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256s_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256f_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_dh_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_dh_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_type_specific_params_der_to_dh_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_DH_der_to_dh_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_dhx_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_dhx_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_type_specific_params_der_to_dhx_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_DHX_der_to_dhx_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_dsa_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_dsa_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_type_specific_der_to_dsa_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_DSA_der_to_dsa_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_msblob_to_dsa_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_pvk_to_dsa_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ec_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ec_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_type_specific_no_pub_der_to_ec_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_EC_der_to_ec_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_x25519_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_x25519_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_x448_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_x448_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ed25519_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ed25519_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ed448_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ed448_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ml_kem_512_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ml_kem_512_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_512_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_512_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_512_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_512_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_512_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_512_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_512_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ml_kem_768_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ml_kem_768_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_768_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_768_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_768_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_768_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_768_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_768_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_768_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ml_kem_1024_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ml_kem_1024_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_1024_to_EncryptedPrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_1024_to_EncryptedPrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_1024_to_PrivateKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_1024_to_PrivateKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_1024_to_SubjectPublicKeyInfo_der_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_1024_to_SubjectPublicKeyInfo_pem_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_1024_to_text_encoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_sm2_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_sm2_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_type_specific_no_pub_der_to_sm2_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_128s_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_128f_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_192s_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_192f_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_256s_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_256f_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_shake_128s_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_shake_128f_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_shake_192s_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_shake_192f_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_shake_256s_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_slh_dsa_shake_256f_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_128s_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_128f_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_192s_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_192f_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_256s_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_256f_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_128s_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_128f_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_192s_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_192f_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_256s_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_256f_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_rsa_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_rsa_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_type_specific_keypair_der_to_rsa_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_RSA_der_to_rsa_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_msblob_to_rsa_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_pvk_to_rsa_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_rsapss_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_rsapss_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_EncryptedPrivateKeyInfo_der_to_der_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_der_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_pem_to_der_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_file_store_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ml_dsa_44_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ml_dsa_44_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ml_dsa_65_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ml_dsa_65_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_PrivateKeyInfo_der_to_ml_dsa_87_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_SubjectPublicKeyInfo_der_to_ml_dsa_87_decoder_functions[];

c_global extern const OSSL_DISPATCH ossl_generic_skeymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_aes_skeymgmt_functions[];

c_struct ag_capable_st {
  OSSL_ALGORITHM alg;
  int (*capable)(void);
};

c_typedef struct ag_capable_st OSSL_ALGORITHM_CAPABLE;

c_proto void ossl_prov_cache_exported_algorithms(const OSSL_ALGORITHM_CAPABLE * in, OSSL_ALGORITHM * out);

c_proto int ossl_prov_seeding_from_dispatch(const OSSL_DISPATCH * fns);

c_proto static const OSSL_PARAM * deflt_gettable_params(void * arg0);

c_proto static int deflt_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_ALGORITHM * deflt_query(void * arg0, int arg1, int * arg2);

c_global static const OSSL_PARAM deflt_param_types[5] = { { ("name"), (6), (((void *)0)), (0), ((size_t)-1) }, { ("version"), (6), (((void *)0)), (0), ((size_t)-1) }, { ("buildinfo"), (6), (((void *)0)), (0), ((size_t)-1) }, { ("status"), (1), (((void *)0)), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_fn static const OSSL_PARAM * deflt_gettable_params(void * provctx) {
  return deflt_param_types;
}

c_fn static int deflt_get_params(void * provctx, OSSL_PARAM * params) {
  OSSL_PARAM * p;
  p = OSSL_PARAM_locate(params, "name");
  if (p != ((void *)0) && !OSSL_PARAM_set_utf8_ptr(p, "OpenSSL Default Provider"))
    return 0;
  p = OSSL_PARAM_locate(params, "version");
  if (p != ((void *)0) && !OSSL_PARAM_set_utf8_ptr(p, "4.2.0"))
    return 0;
  p = OSSL_PARAM_locate(params, "buildinfo");
  if (p != ((void *)0) && !OSSL_PARAM_set_utf8_ptr(p, "4.2.0-dev"))
    return 0;
  p = OSSL_PARAM_locate(params, "status");
  if (p != ((void *)0) && !OSSL_PARAM_set_int(p, ossl_prov_is_running()))
    return 0;
  return 1;
}

c_global static const OSSL_ALGORITHM deflt_digests[35] = {
  { "SHA1:SHA-1:SSL3-SHA1:1.3.14.3.2.26", "provider=default", ossl_sha1_functions }, { "SHA2-224:SHA-224:SHA224:2.16.840.1.101.3.4.2.4", "provider=default", ossl_sha224_functions }, { "SHA2-256:SHA-256:SHA256:2.16.840.1.101.3.4.2.1", "provider=default", ossl_sha256_functions }, { "SHA2-256/192:SHA-256/192:SHA256-192", "provider=default", ossl_sha256_192_internal_functions }, { "SHA2-384:SHA-384:SHA384:2.16.840.1.101.3.4.2.2", "provider=default", ossl_sha384_functions }, { "SHA2-512:SHA-512:SHA512:2.16.840.1.101.3.4.2.3", "provider=default", ossl_sha512_functions }, { "SHA2-512/224:SHA-512/224:SHA512-224:2.16.840.1.101.3.4.2.5", "provider=default", ossl_sha512_224_functions }, { "SHA2-512/256:SHA-512/256:SHA512-256:2.16.840.1.101.3.4.2.6", "provider=default", ossl_sha512_256_functions },
  { "SHA3-224:2.16.840.1.101.3.4.2.7", "provider=default", ossl_sha3_224_functions }, { "SHA3-256:2.16.840.1.101.3.4.2.8", "provider=default", ossl_sha3_256_functions }, { "SHA3-384:2.16.840.1.101.3.4.2.9", "provider=default", ossl_sha3_384_functions }, { "SHA3-512:2.16.840.1.101.3.4.2.10", "provider=default", ossl_sha3_512_functions }, { "KECCAK-224", "provider=default", ossl_keccak_224_functions }, { "KECCAK-256", "provider=default", ossl_keccak_256_functions }, { "KECCAK-384", "provider=default", ossl_keccak_384_functions }, { "KECCAK-512", "provider=default", ossl_keccak_512_functions },
  { "CSHAKE-KECCAK-128:KECCAK-KMAC-128:KECCAK-KMAC128", "provider=default", ossl_cshake_keccak_128_functions }, { "CSHAKE-KECCAK-256:KECCAK-KMAC-256:KECCAK-KMAC256", "provider=default", ossl_cshake_keccak_256_functions }, { "SHAKE-128:SHAKE128:2.16.840.1.101.3.4.2.11", "provider=default", ossl_shake_128_functions }, { "SHAKE-256:SHAKE256:2.16.840.1.101.3.4.2.12", "provider=default", ossl_shake_256_functions }, { "CSHAKE-128:CSHAKE128", "provider=default", ossl_cshake_128_functions }, { "CSHAKE-256:CSHAKE256", "provider=default", ossl_cshake_256_functions }, { "TURBOSHAKE-128:TURBOSHAKE128", "provider=default", ossl_turboshake_128_functions }, { "TURBOSHAKE-256:TURBOSHAKE256", "provider=default", ossl_turboshake_256_functions },
  { "KT-128:KT128", "provider=default", ossl_kt_128_functions }, { "KT-256:KT256", "provider=default", ossl_kt_256_functions }, { "BLAKE2S-256:BLAKE2s256:1.3.6.1.4.1.1722.12.2.2.8", "provider=default", ossl_blake2s256_functions }, { "BLAKE2B-512:BLAKE2b512:1.3.6.1.4.1.1722.12.2.1.16", "provider=default", ossl_blake2b512_functions }, { "SM3:1.2.156.10197.1.401", "provider=default", ossl_sm3_functions }, { "MD5:SSL3-MD5:1.2.840.113549.2.5", "provider=default", ossl_md5_functions }, { "MD5-SHA1", "provider=default", ossl_md5_sha1_functions }, { "RIPEMD-160:RIPEMD160:RIPEMD:RMD160:1.3.36.3.2.1", "provider=default", ossl_ripemd160_functions },
  { "NULL", "provider=default", ossl_nullmd_functions }, { "ML-DSA-MU", "provider=default", ossl_ml_dsa_mu_functions }, { ((void *)0), ((void *)0), ((void *)0) }
};

c_global static const OSSL_ALGORITHM_CAPABLE deflt_ciphers[141] = {
  { { "NULL", "provider=default", ossl_null_functions }, ((void *)0) }, { { "AES-256-ECB:2.16.840.1.101.3.4.1.41", "provider=default", ossl_aes256ecb_functions }, ((void *)0) }, { { "AES-192-ECB:2.16.840.1.101.3.4.1.21", "provider=default", ossl_aes192ecb_functions }, ((void *)0) }, { { "AES-128-ECB:2.16.840.1.101.3.4.1.1", "provider=default", ossl_aes128ecb_functions }, ((void *)0) }, { { "AES-256-CBC:AES256:2.16.840.1.101.3.4.1.42", "provider=default", ossl_aes256cbc_functions }, ((void *)0) }, { { "AES-192-CBC:AES192:2.16.840.1.101.3.4.1.22", "provider=default", ossl_aes192cbc_functions }, ((void *)0) }, { { "AES-128-CBC:AES128:2.16.840.1.101.3.4.1.2", "provider=default", ossl_aes128cbc_functions }, ((void *)0) }, { { "AES-128-CBC-CTS", "provider=default", ossl_aes128cbc_cts_functions }, ((void *)0) },
  { { "AES-192-CBC-CTS", "provider=default", ossl_aes192cbc_cts_functions }, ((void *)0) }, { { "AES-256-CBC-CTS", "provider=default", ossl_aes256cbc_cts_functions }, ((void *)0) }, { { "AES-256-OFB:2.16.840.1.101.3.4.1.43", "provider=default", ossl_aes256ofb_functions }, ((void *)0) }, { { "AES-192-OFB:2.16.840.1.101.3.4.1.23", "provider=default", ossl_aes192ofb_functions }, ((void *)0) }, { { "AES-128-OFB:2.16.840.1.101.3.4.1.3", "provider=default", ossl_aes128ofb_functions }, ((void *)0) }, { { "AES-256-CFB:2.16.840.1.101.3.4.1.44", "provider=default", ossl_aes256cfb_functions }, ((void *)0) }, { { "AES-192-CFB:2.16.840.1.101.3.4.1.24", "provider=default", ossl_aes192cfb_functions }, ((void *)0) }, { { "AES-128-CFB:2.16.840.1.101.3.4.1.4", "provider=default", ossl_aes128cfb_functions }, ((void *)0) },
  { { "AES-256-CFB1", "provider=default", ossl_aes256cfb1_functions }, ((void *)0) }, { { "AES-192-CFB1", "provider=default", ossl_aes192cfb1_functions }, ((void *)0) }, { { "AES-128-CFB1", "provider=default", ossl_aes128cfb1_functions }, ((void *)0) }, { { "AES-256-CFB8", "provider=default", ossl_aes256cfb8_functions }, ((void *)0) }, { { "AES-192-CFB8", "provider=default", ossl_aes192cfb8_functions }, ((void *)0) }, { { "AES-128-CFB8", "provider=default", ossl_aes128cfb8_functions }, ((void *)0) }, { { "AES-256-CTR", "provider=default", ossl_aes256ctr_functions }, ((void *)0) }, { { "AES-192-CTR", "provider=default", ossl_aes192ctr_functions }, ((void *)0) },
  { { "AES-128-CTR", "provider=default", ossl_aes128ctr_functions }, ((void *)0) }, { { "AES-256-XTS:1.3.111.2.1619.0.1.2", "provider=default", ossl_aes256xts_functions }, ((void *)0) }, { { "AES-128-XTS:1.3.111.2.1619.0.1.1", "provider=default", ossl_aes128xts_functions }, ((void *)0) }, { { "AES-256-OCB", "provider=default", ossl_aes256ocb_functions }, ((void *)0) }, { { "AES-192-OCB", "provider=default", ossl_aes192ocb_functions }, ((void *)0) }, { { "AES-128-OCB", "provider=default", ossl_aes128ocb_functions }, ((void *)0) }, { { "AES-128-SIV", "provider=default", ossl_aes128siv_functions }, ((void *)0) }, { { "AES-192-SIV", "provider=default", ossl_aes192siv_functions }, ((void *)0) },
  { { "AES-256-SIV", "provider=default", ossl_aes256siv_functions }, ((void *)0) }, { { "AES-128-GCM-SIV", "provider=default", ossl_aes128gcm_siv_functions }, ((void *)0) }, { { "AES-192-GCM-SIV", "provider=default", ossl_aes192gcm_siv_functions }, ((void *)0) }, { { "AES-256-GCM-SIV", "provider=default", ossl_aes256gcm_siv_functions }, ((void *)0) }, { { "ASCON-AEAD128:ascon-aead128", "provider=default", ossl_ascon_aead128_functions }, ((void *)0) }, { { "AES-256-GCM:id-aes256-GCM:2.16.840.1.101.3.4.1.46", "provider=default", ossl_aes256gcm_functions }, ((void *)0) }, { { "AES-192-GCM:id-aes192-GCM:2.16.840.1.101.3.4.1.26", "provider=default", ossl_aes192gcm_functions }, ((void *)0) }, { { "AES-128-GCM:id-aes128-GCM:2.16.840.1.101.3.4.1.6", "provider=default", ossl_aes128gcm_functions }, ((void *)0) },
  { { "AES-256-CCM:id-aes256-CCM:2.16.840.1.101.3.4.1.47", "provider=default", ossl_aes256ccm_functions }, ((void *)0) }, { { "AES-192-CCM:id-aes192-CCM:2.16.840.1.101.3.4.1.27", "provider=default", ossl_aes192ccm_functions }, ((void *)0) }, { { "AES-128-CCM:id-aes128-CCM:2.16.840.1.101.3.4.1.7", "provider=default", ossl_aes128ccm_functions }, ((void *)0) }, { { "AES-256-WRAP:id-aes256-wrap:AES256-WRAP:2.16.840.1.101.3.4.1.45", "provider=default", ossl_aes256wrap_functions }, ((void *)0) }, { { "AES-192-WRAP:id-aes192-wrap:AES192-WRAP:2.16.840.1.101.3.4.1.25", "provider=default", ossl_aes192wrap_functions }, ((void *)0) }, { { "AES-128-WRAP:id-aes128-wrap:AES128-WRAP:2.16.840.1.101.3.4.1.5", "provider=default", ossl_aes128wrap_functions }, ((void *)0) }, { { "AES-256-WRAP-PAD:id-aes256-wrap-pad:AES256-WRAP-PAD:2.16.840.1.101.3.4.1.48", "provider=default", ossl_aes256wrappad_functions }, ((void *)0) }, { { "AES-192-WRAP-PAD:id-aes192-wrap-pad:AES192-WRAP-PAD:2.16.840.1.101.3.4.1.28", "provider=default", ossl_aes192wrappad_functions }, ((void *)0) },
  { { "AES-128-WRAP-PAD:id-aes128-wrap-pad:AES128-WRAP-PAD:2.16.840.1.101.3.4.1.8", "provider=default", ossl_aes128wrappad_functions }, ((void *)0) }, { { "AES-256-WRAP-INV:AES256-WRAP-INV", "provider=default", ossl_aes256wrapinv_functions }, ((void *)0) }, { { "AES-192-WRAP-INV:AES192-WRAP-INV", "provider=default", ossl_aes192wrapinv_functions }, ((void *)0) }, { { "AES-128-WRAP-INV:AES128-WRAP-INV", "provider=default", ossl_aes128wrapinv_functions }, ((void *)0) }, { { "AES-256-WRAP-PAD-INV:AES256-WRAP-PAD-INV", "provider=default", ossl_aes256wrappadinv_functions }, ((void *)0) }, { { "AES-192-WRAP-PAD-INV:AES192-WRAP-PAD-INV", "provider=default", ossl_aes192wrappadinv_functions }, ((void *)0) }, { { "AES-128-WRAP-PAD-INV:AES128-WRAP-PAD-INV", "provider=default", ossl_aes128wrappadinv_functions }, ((void *)0) }, { { "AES-128-CBC-HMAC-SHA1", "provider=default", ossl_aes128cbc_hmac_sha1_functions }, ossl_cipher_capable_aes_cbc_hmac_sha1 },
  { { "AES-256-CBC-HMAC-SHA1", "provider=default", ossl_aes256cbc_hmac_sha1_functions }, ossl_cipher_capable_aes_cbc_hmac_sha1 }, { { "AES-128-CBC-HMAC-SHA256", "provider=default", ossl_aes128cbc_hmac_sha256_functions }, ossl_cipher_capable_aes_cbc_hmac_sha256 }, { { "AES-256-CBC-HMAC-SHA256", "provider=default", ossl_aes256cbc_hmac_sha256_functions }, ossl_cipher_capable_aes_cbc_hmac_sha256 }, { { "AES-128-CBC-HMAC-SHA1-ETM", "provider=default", ossl_aes128cbc_hmac_sha1_etm_functions }, ossl_cipher_capable_aes_cbc_hmac_sha1_etm }, { { "AES-192-CBC-HMAC-SHA1-ETM", "provider=default", ossl_aes192cbc_hmac_sha1_etm_functions }, ossl_cipher_capable_aes_cbc_hmac_sha1_etm }, { { "AES-256-CBC-HMAC-SHA1-ETM", "provider=default", ossl_aes256cbc_hmac_sha1_etm_functions }, ossl_cipher_capable_aes_cbc_hmac_sha1_etm }, { { "AES-128-CBC-HMAC-SHA256-ETM", "provider=default", ossl_aes128cbc_hmac_sha256_etm_functions }, ossl_cipher_capable_aes_cbc_hmac_sha256_etm }, { { "AES-192-CBC-HMAC-SHA256-ETM", "provider=default", ossl_aes192cbc_hmac_sha256_etm_functions }, ossl_cipher_capable_aes_cbc_hmac_sha256_etm },
  { { "AES-256-CBC-HMAC-SHA256-ETM", "provider=default", ossl_aes256cbc_hmac_sha256_etm_functions }, ossl_cipher_capable_aes_cbc_hmac_sha256_etm }, { { "AES-128-CBC-HMAC-SHA512-ETM", "provider=default", ossl_aes128cbc_hmac_sha512_etm_functions }, ossl_cipher_capable_aes_cbc_hmac_sha512_etm }, { { "AES-192-CBC-HMAC-SHA512-ETM", "provider=default", ossl_aes192cbc_hmac_sha512_etm_functions }, ossl_cipher_capable_aes_cbc_hmac_sha512_etm }, { { "AES-256-CBC-HMAC-SHA512-ETM", "provider=default", ossl_aes256cbc_hmac_sha512_etm_functions }, ossl_cipher_capable_aes_cbc_hmac_sha512_etm }, { { "ARIA-256-GCM:1.2.410.200046.1.1.36", "provider=default", ossl_aria256gcm_functions }, ((void *)0) }, { { "ARIA-192-GCM:1.2.410.200046.1.1.35", "provider=default", ossl_aria192gcm_functions }, ((void *)0) }, { { "ARIA-128-GCM:1.2.410.200046.1.1.34", "provider=default", ossl_aria128gcm_functions }, ((void *)0) }, { { "ARIA-256-CCM:1.2.410.200046.1.1.39", "provider=default", ossl_aria256ccm_functions }, ((void *)0) },
  { { "ARIA-192-CCM:1.2.410.200046.1.1.38", "provider=default", ossl_aria192ccm_functions }, ((void *)0) }, { { "ARIA-128-CCM:1.2.410.200046.1.1.37", "provider=default", ossl_aria128ccm_functions }, ((void *)0) }, { { "ARIA-256-ECB:1.2.410.200046.1.1.11", "provider=default", ossl_aria256ecb_functions }, ((void *)0) }, { { "ARIA-192-ECB:1.2.410.200046.1.1.6", "provider=default", ossl_aria192ecb_functions }, ((void *)0) }, { { "ARIA-128-ECB:1.2.410.200046.1.1.1", "provider=default", ossl_aria128ecb_functions }, ((void *)0) }, { { "ARIA-256-CBC:ARIA256:1.2.410.200046.1.1.12", "provider=default", ossl_aria256cbc_functions }, ((void *)0) }, { { "ARIA-192-CBC:ARIA192:1.2.410.200046.1.1.7", "provider=default", ossl_aria192cbc_functions }, ((void *)0) }, { { "ARIA-128-CBC:ARIA128:1.2.410.200046.1.1.2", "provider=default", ossl_aria128cbc_functions }, ((void *)0) },
  { { "ARIA-256-OFB:1.2.410.200046.1.1.14", "provider=default", ossl_aria256ofb_functions }, ((void *)0) }, { { "ARIA-192-OFB:1.2.410.200046.1.1.9", "provider=default", ossl_aria192ofb_functions }, ((void *)0) }, { { "ARIA-128-OFB:1.2.410.200046.1.1.4", "provider=default", ossl_aria128ofb_functions }, ((void *)0) }, { { "ARIA-256-CFB:1.2.410.200046.1.1.13", "provider=default", ossl_aria256cfb_functions }, ((void *)0) }, { { "ARIA-192-CFB:1.2.410.200046.1.1.8", "provider=default", ossl_aria192cfb_functions }, ((void *)0) }, { { "ARIA-128-CFB:1.2.410.200046.1.1.3", "provider=default", ossl_aria128cfb_functions }, ((void *)0) }, { { "ARIA-256-CFB1", "provider=default", ossl_aria256cfb1_functions }, ((void *)0) }, { { "ARIA-192-CFB1", "provider=default", ossl_aria192cfb1_functions }, ((void *)0) },
  { { "ARIA-128-CFB1", "provider=default", ossl_aria128cfb1_functions }, ((void *)0) }, { { "ARIA-256-CFB8", "provider=default", ossl_aria256cfb8_functions }, ((void *)0) }, { { "ARIA-192-CFB8", "provider=default", ossl_aria192cfb8_functions }, ((void *)0) }, { { "ARIA-128-CFB8", "provider=default", ossl_aria128cfb8_functions }, ((void *)0) }, { { "ARIA-256-CTR:1.2.410.200046.1.1.15", "provider=default", ossl_aria256ctr_functions }, ((void *)0) }, { { "ARIA-192-CTR:1.2.410.200046.1.1.10", "provider=default", ossl_aria192ctr_functions }, ((void *)0) }, { { "ARIA-128-CTR:1.2.410.200046.1.1.5", "provider=default", ossl_aria128ctr_functions }, ((void *)0) }, { { "CAMELLIA-256-ECB:0.3.4401.5.3.1.9.41", "provider=default", ossl_camellia256ecb_functions }, ((void *)0) },
  { { "CAMELLIA-192-ECB:0.3.4401.5.3.1.9.21", "provider=default", ossl_camellia192ecb_functions }, ((void *)0) }, { { "CAMELLIA-128-ECB:0.3.4401.5.3.1.9.1", "provider=default", ossl_camellia128ecb_functions }, ((void *)0) }, { { "CAMELLIA-256-CBC:CAMELLIA256:1.2.392.200011.61.1.1.1.4", "provider=default", ossl_camellia256cbc_functions }, ((void *)0) }, { { "CAMELLIA-192-CBC:CAMELLIA192:1.2.392.200011.61.1.1.1.3", "provider=default", ossl_camellia192cbc_functions }, ((void *)0) }, { { "CAMELLIA-128-CBC:CAMELLIA128:1.2.392.200011.61.1.1.1.2", "provider=default", ossl_camellia128cbc_functions }, ((void *)0) }, { { "CAMELLIA-128-CBC-CTS", "provider=default", ossl_camellia128cbc_cts_functions }, ((void *)0) }, { { "CAMELLIA-192-CBC-CTS", "provider=default", ossl_camellia192cbc_cts_functions }, ((void *)0) }, { { "CAMELLIA-256-CBC-CTS", "provider=default", ossl_camellia256cbc_cts_functions }, ((void *)0) },
  { { "CAMELLIA-256-OFB:0.3.4401.5.3.1.9.43", "provider=default", ossl_camellia256ofb_functions }, ((void *)0) }, { { "CAMELLIA-192-OFB:0.3.4401.5.3.1.9.23", "provider=default", ossl_camellia192ofb_functions }, ((void *)0) }, { { "CAMELLIA-128-OFB:0.3.4401.5.3.1.9.3", "provider=default", ossl_camellia128ofb_functions }, ((void *)0) }, { { "CAMELLIA-256-CFB:0.3.4401.5.3.1.9.44", "provider=default", ossl_camellia256cfb_functions }, ((void *)0) }, { { "CAMELLIA-192-CFB:0.3.4401.5.3.1.9.24", "provider=default", ossl_camellia192cfb_functions }, ((void *)0) }, { { "CAMELLIA-128-CFB:0.3.4401.5.3.1.9.4", "provider=default", ossl_camellia128cfb_functions }, ((void *)0) }, { { "CAMELLIA-256-CFB1", "provider=default", ossl_camellia256cfb1_functions }, ((void *)0) }, { { "CAMELLIA-192-CFB1", "provider=default", ossl_camellia192cfb1_functions }, ((void *)0) },
  { { "CAMELLIA-128-CFB1", "provider=default", ossl_camellia128cfb1_functions }, ((void *)0) }, { { "CAMELLIA-256-CFB8", "provider=default", ossl_camellia256cfb8_functions }, ((void *)0) }, { { "CAMELLIA-192-CFB8", "provider=default", ossl_camellia192cfb8_functions }, ((void *)0) }, { { "CAMELLIA-128-CFB8", "provider=default", ossl_camellia128cfb8_functions }, ((void *)0) }, { { "CAMELLIA-256-CTR:0.3.4401.5.3.1.9.49", "provider=default", ossl_camellia256ctr_functions }, ((void *)0) }, { { "CAMELLIA-192-CTR:0.3.4401.5.3.1.9.29", "provider=default", ossl_camellia192ctr_functions }, ((void *)0) }, { { "CAMELLIA-128-CTR:0.3.4401.5.3.1.9.9", "provider=default", ossl_camellia128ctr_functions }, ((void *)0) }, { { "DES-EDE3-ECB:DES-EDE3", "provider=default", ossl_tdes_ede3_ecb_functions }, ((void *)0) },
  { { "DES-EDE3-CBC:DES3:1.2.840.113549.3.7", "provider=default", ossl_tdes_ede3_cbc_functions }, ((void *)0) }, { { "DES-EDE3-OFB", "provider=default", ossl_tdes_ede3_ofb_functions }, ((void *)0) }, { { "DES-EDE3-CFB", "provider=default", ossl_tdes_ede3_cfb_functions }, ((void *)0) }, { { "DES-EDE3-CFB8", "provider=default", ossl_tdes_ede3_cfb8_functions }, ((void *)0) }, { { "DES-EDE3-CFB1", "provider=default", ossl_tdes_ede3_cfb1_functions }, ((void *)0) }, { { "DES3-WRAP:id-smime-alg-CMS3DESwrap:1.2.840.113549.1.9.16.3.6", "provider=default", ossl_tdes_wrap_cbc_functions }, ((void *)0) }, { { "DES-EDE-ECB:DES-EDE:1.3.14.3.2.17", "provider=default", ossl_tdes_ede2_ecb_functions }, ((void *)0) }, { { "DES-EDE-CBC", "provider=default", ossl_tdes_ede2_cbc_functions }, ((void *)0) },
  { { "DES-EDE-OFB", "provider=default", ossl_tdes_ede2_ofb_functions }, ((void *)0) }, { { "DES-EDE-CFB", "provider=default", ossl_tdes_ede2_cfb_functions }, ((void *)0) }, { { "SM4-GCM:1.2.156.10197.1.104.8", "provider=default", ossl_sm4128gcm_functions }, ((void *)0) }, { { "SM4-CCM:1.2.156.10197.1.104.9", "provider=default", ossl_sm4128ccm_functions }, ((void *)0) }, { { "SM4-ECB:1.2.156.10197.1.104.1", "provider=default", ossl_sm4128ecb_functions }, ((void *)0) }, { { "SM4-CBC:SM4:1.2.156.10197.1.104.2", "provider=default", ossl_sm4128cbc_functions }, ((void *)0) }, { { "SM4-CTR:1.2.156.10197.1.104.7", "provider=default", ossl_sm4128ctr_functions }, ((void *)0) }, { { "SM4-OFB:SM4-OFB128:1.2.156.10197.1.104.3", "provider=default", ossl_sm4128ofb128_functions }, ((void *)0) },
  { { "SM4-CFB:SM4-CFB128:1.2.156.10197.1.104.4", "provider=default", ossl_sm4128cfb128_functions }, ((void *)0) }, { { "SM4-XTS:1.2.156.10197.1.104.10", "provider=default", ossl_sm4128xts_functions }, ((void *)0) }, { { "ChaCha20", "provider=default", ossl_chacha20_functions }, ((void *)0) }, { { "ChaCha20-Poly1305", "provider=default", ossl_chacha20_ossl_poly1305_functions }, ((void *)0) }, { { ((void *)0), ((void *)0), ((void *)0) }, ((void *)0) }
};

c_global static OSSL_ALGORITHM exported_ciphers[141];

c_global static const OSSL_ALGORITHM deflt_macs[10] = {
  { "BLAKE2BMAC:1.3.6.1.4.1.1722.12.2.1", "provider=default", ossl_blake2bmac_functions }, { "BLAKE2SMAC:1.3.6.1.4.1.1722.12.2.2", "provider=default", ossl_blake2smac_functions }, { "CMAC", "provider=default", ossl_cmac_functions }, { "GMAC:1.0.9797.3.4", "provider=default", ossl_gmac_functions }, { "HMAC", "provider=default", ossl_hmac_functions }, { "KMAC-128:KMAC128:2.16.840.1.101.3.4.2.19", "provider=default", ossl_kmac128_functions }, { "KMAC-256:KMAC256:2.16.840.1.101.3.4.2.20", "provider=default", ossl_kmac256_functions }, { "SIPHASH", "provider=default", ossl_siphash_functions },
  { "POLY1305", "provider=default", ossl_poly1305_functions }, { ((void *)0), ((void *)0), ((void *)0) }
};

c_global static const OSSL_ALGORITHM deflt_kdfs[23] = {
  { "HKDF", "provider=default", ossl_kdf_hkdf_functions }, { "HKDF-SHA256:id-alg-hkdf-with-sha256:1.2.840.113549.1.9.16.3.28", "provider=default", ossl_kdf_hkdf_sha256_functions }, { "HKDF-SHA384:id-alg-hkdf-with-sha384:1.2.840.113549.1.9.16.3.29", "provider=default", ossl_kdf_hkdf_sha384_functions }, { "HKDF-SHA512:id-alg-hkdf-with-sha512:1.2.840.113549.1.9.16.3.30", "provider=default", ossl_kdf_hkdf_sha512_functions }, { "TLS13-KDF", "provider=default", ossl_kdf_tls1_3_kdf_functions }, { "TLS1-PRF", "provider=default", ossl_kdf_tls1_prf_functions }, { "PBKDF2:1.2.840.113549.1.5.12", "provider=default", ossl_kdf_pbkdf2_functions }, { "PKCS12KDF", "provider=default", ossl_kdf_pkcs12_functions },
  { "IKEV2KDF", "provider=default", ossl_kdf_ikev2kdf_functions }, { "SSKDF", "provider=default", ossl_kdf_sskdf_functions }, { "SNMPKDF", "provider=default", ossl_kdf_snmpkdf_functions }, { "SRTPKDF", "provider=default", ossl_kdf_srtpkdf_functions }, { "SSHKDF", "provider=default", ossl_kdf_sshkdf_functions }, { "X963KDF:X942KDF-CONCAT", "provider=default", ossl_kdf_x963_kdf_functions }, { "KBKDF", "provider=default", ossl_kdf_kbkdf_functions }, { "X942KDF-ASN1:X942KDF", "provider=default", ossl_kdf_x942_kdf_functions },
  { "SCRYPT:id-scrypt:1.3.6.1.4.1.11591.4.11", "provider=default", ossl_kdf_scrypt_functions }, { "KRB5KDF", "provider=default", ossl_kdf_krb5kdf_functions }, { "HMAC-DRBG-KDF", "provider=default", ossl_kdf_hmac_drbg_functions }, { "ARGON2I", "provider=default", ossl_kdf_argon2i_functions }, { "ARGON2D", "provider=default", ossl_kdf_argon2d_functions }, { "ARGON2ID", "provider=default", ossl_kdf_argon2id_functions }, { ((void *)0), ((void *)0), ((void *)0) }
};

c_global static const OSSL_ALGORITHM deflt_keyexch[8] = { { "DH:dhKeyAgreement:1.2.840.113549.1.3.1", "provider=default", ossl_dh_keyexch_functions }, { "ECDH", "provider=default", ossl_ecdh_keyexch_functions }, { "X25519:1.3.101.110", "provider=default", ossl_x25519_keyexch_functions }, { "X448:1.3.101.111", "provider=default", ossl_x448_keyexch_functions }, { "TLS1-PRF", "provider=default", ossl_kdf_tls1_prf_keyexch_functions }, { "HKDF", "provider=default", ossl_kdf_hkdf_keyexch_functions }, { "SCRYPT:id-scrypt:1.3.6.1.4.1.11591.4.11", "provider=default", ossl_kdf_scrypt_keyexch_functions }, { ((void *)0), ((void *)0), ((void *)0) } };

c_global static const OSSL_ALGORITHM deflt_rands[6] = { { "CTR-DRBG", "provider=default", ossl_drbg_ctr_functions }, { "HASH-DRBG", "provider=default", ossl_drbg_hash_functions }, { "HMAC-DRBG", "provider=default", ossl_drbg_ossl_hmac_functions }, { "SEED-SRC", "provider=default", ossl_seed_src_functions }, { "TEST-RAND", "provider=default", ossl_test_rng_functions }, { ((void *)0), ((void *)0), ((void *)0) } };

c_global static const OSSL_ALGORITHM deflt_signature[60] = {
  { "DSA:dsaEncryption:1.2.840.10040.4.1", "provider=default", ossl_dsa_signature_functions }, { "DSA-SHA1:DSA-SHA-1:dsaWithSHA1:1.2.840.10040.4.3", "provider=default", ossl_dsa_sha1_signature_functions }, { "DSA-SHA2-224:DSA-SHA224:dsa_with_SHA224:2.16.840.1.101.3.4.3.1", "provider=default", ossl_dsa_sha224_signature_functions }, { "DSA-SHA2-256:DSA-SHA256:dsa_with_SHA256:2.16.840.1.101.3.4.3.2", "provider=default", ossl_dsa_sha256_signature_functions }, { "DSA-SHA2-384:DSA-SHA384:dsa_with_SHA384:id-dsa-with-sha384:1.2.840.1.101.3.4.3.3", "provider=default", ossl_dsa_sha384_signature_functions }, { "DSA-SHA2-512:DSA-SHA512:dsa_with_SHA512:id-dsa-with-sha512:1.2.840.1.101.3.4.3.4", "provider=default", ossl_dsa_sha512_signature_functions }, { "DSA-SHA3-224:dsa_with_SHA3-224:id-dsa-with-sha3-224:2.16.840.1.101.3.4.3.5", "provider=default", ossl_dsa_sha3_224_signature_functions }, { "DSA-SHA3-256:dsa_with_SHA3-256:id-dsa-with-sha3-256:2.16.840.1.101.3.4.3.6", "provider=default", ossl_dsa_sha3_256_signature_functions },
  { "DSA-SHA3-384:dsa_with_SHA3-384:id-dsa-with-sha3-384:2.16.840.1.101.3.4.3.7", "provider=default", ossl_dsa_sha3_384_signature_functions }, { "DSA-SHA3-512:dsa_with_SHA3-512:id-dsa-with-sha3-512:2.16.840.1.101.3.4.3.8", "provider=default", ossl_dsa_sha3_512_signature_functions }, { "RSA:rsaEncryption:1.2.840.113549.1.1.1", "provider=default", ossl_rsa_signature_functions }, { "RSA-RIPEMD160:ripemd160WithRSA:1.3.36.3.3.1.2", "provider=default", ossl_rsa_ripemd160_signature_functions }, { "RSA-SHA1:RSA-SHA-1:sha1WithRSAEncryption:1.2.840.113549.1.1.5", "provider=default", ossl_rsa_sha1_signature_functions }, { "RSA-SHA2-224:RSA-SHA224:sha224WithRSAEncryption:1.2.840.113549.1.1.14", "provider=default", ossl_rsa_sha224_signature_functions }, { "RSA-SHA2-256:RSA-SHA256:sha256WithRSAEncryption:1.2.840.113549.1.1.11", "provider=default", ossl_rsa_sha256_signature_functions }, { "RSA-SHA2-384:RSA-SHA384:sha384WithRSAEncryption:1.2.840.113549.1.1.12", "provider=default", ossl_rsa_sha384_signature_functions },
  { "RSA-SHA2-512:RSA-SHA512:sha512WithRSAEncryption:1.2.840.113549.1.1.13", "provider=default", ossl_rsa_sha512_signature_functions }, { "RSA-SHA2-512/224:RSA-SHA512-224:sha512-224WithRSAEncryption:1.2.840.113549.1.1.15", "provider=default", ossl_rsa_sha512_224_signature_functions }, { "RSA-SHA2-512/256:RSA-SHA512-256:sha512-256WithRSAEncryption:1.2.840.113549.1.1.16", "provider=default", ossl_rsa_sha512_256_signature_functions }, { "RSA-SHA3-224:id-rsassa-pkcs1-v1_5-with-sha3-224:2.16.840.1.101.3.4.3.13", "provider=default", ossl_rsa_sha3_224_signature_functions }, { "RSA-SHA3-256:id-rsassa-pkcs1-v1_5-with-sha3-256:2.16.840.1.101.3.4.3.14", "provider=default", ossl_rsa_sha3_256_signature_functions }, { "RSA-SHA3-384:id-rsassa-pkcs1-v1_5-with-sha3-384:2.16.840.1.101.3.4.3.15", "provider=default", ossl_rsa_sha3_384_signature_functions }, { "RSA-SHA3-512:id-rsassa-pkcs1-v1_5-with-sha3-512:2.16.840.1.101.3.4.3.16", "provider=default", ossl_rsa_sha3_512_signature_functions }, { "RSA-SM3:sm3WithRSAEncryption:1.2.156.10197.1.504", "provider=default", ossl_rsa_sm3_signature_functions },
  { "ED25519:1.3.101.112", "provider=default", ossl_ed25519_signature_functions }, { "ED25519ph", "provider=default", ossl_ed25519ph_signature_functions }, { "ED25519ctx", "provider=default", ossl_ed25519ctx_signature_functions }, { "ED448:1.3.101.113", "provider=default", ossl_ed448_signature_functions }, { "ED448ph", "provider=default", ossl_ed448ph_signature_functions }, { "ECDSA", "provider=default", ossl_ecdsa_signature_functions }, { "ECDSA-SHA1:ECDSA-SHA-1:ecdsa-with-SHA1:1.2.840.10045.4.1", "provider=default", ossl_ecdsa_sha1_signature_functions }, { "ECDSA-SHA2-224:ECDSA-SHA224:ecdsa-with-SHA224:1.2.840.10045.4.3.1", "provider=default", ossl_ecdsa_sha224_signature_functions },
  { "ECDSA-SHA2-256:ECDSA-SHA256:ecdsa-with-SHA256:1.2.840.10045.4.3.2", "provider=default", ossl_ecdsa_sha256_signature_functions }, { "ECDSA-SHA2-384:ECDSA-SHA384:ecdsa-with-SHA384:1.2.840.10045.4.3.3", "provider=default", ossl_ecdsa_sha384_signature_functions }, { "ECDSA-SHA2-512:ECDSA-SHA512:ecdsa-with-SHA512:1.2.840.10045.4.3.4", "provider=default", ossl_ecdsa_sha512_signature_functions }, { "ECDSA-SHA3-224:ecdsa_with_SHA3-224:id-ecdsa-with-sha3-224:2.16.840.1.101.3.4.3.9", "provider=default", ossl_ecdsa_sha3_224_signature_functions }, { "ECDSA-SHA3-256:ecdsa_with_SHA3-256:id-ecdsa-with-sha3-256:2.16.840.1.101.3.4.3.10", "provider=default", ossl_ecdsa_sha3_256_signature_functions }, { "ECDSA-SHA3-384:ecdsa_with_SHA3-384:id-ecdsa-with-sha3-384:2.16.840.1.101.3.4.3.11", "provider=default", ossl_ecdsa_sha3_384_signature_functions }, { "ECDSA-SHA3-512:ecdsa_with_SHA3-512:id-ecdsa-with-sha3-512:2.16.840.1.101.3.4.3.12", "provider=default", ossl_ecdsa_sha3_512_signature_functions }, { "SM2:1.2.156.10197.1.301", "provider=default", ossl_sm2_signature_functions },
  { "ML-DSA-44:MLDSA44:2.16.840.1.101.3.4.3.17:id-ml-dsa-44", "provider=default", ossl_ml_dsa_44_signature_functions }, { "ML-DSA-65:MLDSA65:2.16.840.1.101.3.4.3.18:id-ml-dsa-65", "provider=default", ossl_ml_dsa_65_signature_functions }, { "ML-DSA-87:MLDSA87:2.16.840.1.101.3.4.3.19:id-ml-dsa-87", "provider=default", ossl_ml_dsa_87_signature_functions }, { "HMAC", "provider=default", ossl_mac_legacy_hmac_signature_functions }, { "SIPHASH", "provider=default", ossl_mac_legacy_siphash_signature_functions }, { "POLY1305", "provider=default", ossl_mac_legacy_poly1305_signature_functions }, { "CMAC", "provider=default", ossl_mac_legacy_cmac_signature_functions }, { "SLH-DSA-SHA2-128s:id-slh-dsa-sha2-128s:2.16.840.1.101.3.4.3.20", "provider=default", ossl_slh_dsa_sha2_128s_signature_functions, "OpenSSL SLH-DSA-SHA2-128s implementation" },
  { "SLH-DSA-SHA2-128f:id-slh-dsa-sha2-128f:2.16.840.1.101.3.4.3.21", "provider=default", ossl_slh_dsa_sha2_128f_signature_functions, "OpenSSL SLH-DSA-SHA2-128f implementation" }, { "SLH-DSA-SHA2-192s:id-slh-dsa-sha2-192s:2.16.840.1.101.3.4.3.22", "provider=default", ossl_slh_dsa_sha2_192s_signature_functions, "OpenSSL SLH-DSA-SHA2-192s implementation" }, { "SLH-DSA-SHA2-192f:id-slh-dsa-sha2-192f:2.16.840.1.101.3.4.3.23", "provider=default", ossl_slh_dsa_sha2_192f_signature_functions, "OpenSSL SLH-DSA-SHA2-192f implementation" }, { "SLH-DSA-SHA2-256s:id-slh-dsa-sha2-256s:2.16.840.1.101.3.4.3.24", "provider=default", ossl_slh_dsa_sha2_256s_signature_functions, "OpenSSL SLH-DSA-SHA2-256s implementation" }, { "SLH-DSA-SHA2-256f:id-slh-dsa-sha2-256f:2.16.840.1.101.3.4.3.25", "provider=default", ossl_slh_dsa_sha2_256f_signature_functions, "OpenSSL SLH-DSA-SHA2-256f implementation" }, { "SLH-DSA-SHAKE-128s:id-slh-dsa-shake-128s:2.16.840.1.101.3.4.3.26", "provider=default", ossl_slh_dsa_shake_128s_signature_functions, "OpenSSL SLH-DSA-SHAKE-128s implementation" }, { "SLH-DSA-SHAKE-128f:id-slh-dsa-shake-128f:2.16.840.1.101.3.4.3.27", "provider=default", ossl_slh_dsa_shake_128f_signature_functions, "OpenSSL SLH-DSA-SHAKE-128f implementation" }, { "SLH-DSA-SHAKE-192s:id-slh-dsa-shake-192s:2.16.840.1.101.3.4.3.28", "provider=default", ossl_slh_dsa_shake_192s_signature_functions, "OpenSSL SLH-DSA-SHAKE-192s implementation" },
  { "SLH-DSA-SHAKE-192f:id-slh-dsa-shake-192f:2.16.840.1.101.3.4.3.29", "provider=default", ossl_slh_dsa_shake_192f_signature_functions, "OpenSSL SLH-DSA-SHAKE-192f implementation" }, { "SLH-DSA-SHAKE-256s:id-slh-dsa-shake-256s:2.16.840.1.101.3.4.3.30", "provider=default", ossl_slh_dsa_shake_256s_signature_functions, "OpenSSL SLH-DSA-SHAKE-256s implementation" }, { "SLH-DSA-SHAKE-256f:id-slh-dsa-shake-256f:2.16.840.1.101.3.4.3.31", "provider=default", ossl_slh_dsa_shake_256f_signature_functions, "OpenSSL SLH-DSA-SHAKE-256f implementation" }, { ((void *)0), ((void *)0), ((void *)0) }
};

c_global static const OSSL_ALGORITHM deflt_asym_cipher[3] = { { "RSA:rsaEncryption:1.2.840.113549.1.1.1", "provider=default", ossl_rsa_asym_cipher_functions }, { "SM2:1.2.156.10197.1.301", "provider=default", ossl_sm2_asym_cipher_functions }, { ((void *)0), ((void *)0), ((void *)0) } };

c_global static const OSSL_ALGORITHM deflt_asym_kem[15] = {
  { "RSA:rsaEncryption:1.2.840.113549.1.1.1", "provider=default", ossl_rsa_asym_kem_functions }, { "X25519:1.3.101.110", "provider=default", ossl_ecx_asym_kem_functions }, { "X448:1.3.101.111", "provider=default", ossl_ecx_asym_kem_functions }, { "EC:id-ecPublicKey:1.2.840.10045.2.1", "provider=default", ossl_ec_asym_kem_functions }, { "ML-KEM-512:MLKEM512:id-alg-ml-kem-512:2.16.840.1.101.3.4.4.1", "provider=default", ossl_ml_kem_asym_kem_functions }, { "ML-KEM-768:MLKEM768:id-alg-ml-kem-768:2.16.840.1.101.3.4.4.2", "provider=default", ossl_ml_kem_asym_kem_functions }, { "ML-KEM-1024:MLKEM1024:id-alg-ml-kem-1024:2.16.840.1.101.3.4.4.3", "provider=default", ossl_ml_kem_asym_kem_functions }, { "MLKEM512X25519", "provider=default", ossl_mlx_kem_asym_kem_functions },
  { "X25519MLKEM768", "provider=default", ossl_mlx_kem_asym_kem_functions }, { "X448MLKEM1024", "provider=default", ossl_mlx_kem_asym_kem_functions }, { "SecP256r1MLKEM512", "provider=default", ossl_mlx_kem_asym_kem_functions }, { "SecP256r1MLKEM768", "provider=default", ossl_mlx_kem_asym_kem_functions }, { "SecP384r1MLKEM1024", "provider=default", ossl_mlx_kem_asym_kem_functions }, { "curveSM2MLKEM768", "provider=default", ossl_mlx_kem_asym_kem_functions }, { ((void *)0), ((void *)0), ((void *)0) }
};

c_global static const OSSL_ALGORITHM deflt_keymgmt[45] = {
  { "DH:dhKeyAgreement:1.2.840.113549.1.3.1", "provider=default", ossl_dh_keymgmt_functions, "OpenSSL PKCS#3 DH implementation" }, { "DHX:X9.42 DH:dhpublicnumber:1.2.840.10046.2.1", "provider=default", ossl_dhx_keymgmt_functions, "OpenSSL X9.42 DH implementation" }, { "DSA:dsaEncryption:1.2.840.10040.4.1", "provider=default", ossl_dsa_keymgmt_functions, "OpenSSL DSA implementation" }, { "RSA:rsaEncryption:1.2.840.113549.1.1.1", "provider=default", ossl_rsa_keymgmt_functions, "OpenSSL RSA implementation" }, { "RSA-PSS:RSASSA-PSS:rsassaPss:1.2.840.113549.1.1.10", "provider=default", ossl_rsapss_keymgmt_functions, "OpenSSL RSA-PSS implementation" }, { "EC:id-ecPublicKey:1.2.840.10045.2.1", "provider=default", ossl_ec_keymgmt_functions, "OpenSSL EC implementation" }, { "X25519:1.3.101.110", "provider=default", ossl_x25519_keymgmt_functions, "OpenSSL X25519 implementation" }, { "X448:1.3.101.111", "provider=default", ossl_x448_keymgmt_functions, "OpenSSL X448 implementation" },
  { "ED25519:1.3.101.112", "provider=default", ossl_ed25519_keymgmt_functions, "OpenSSL ED25519 implementation" }, { "ED448:1.3.101.113", "provider=default", ossl_ed448_keymgmt_functions, "OpenSSL ED448 implementation" }, { "ML-DSA-44:MLDSA44:2.16.840.1.101.3.4.3.17:id-ml-dsa-44", "provider=default", ossl_ml_dsa_44_keymgmt_functions, "OpenSSL ML-DSA-44 implementation" }, { "ML-DSA-65:MLDSA65:2.16.840.1.101.3.4.3.18:id-ml-dsa-65", "provider=default", ossl_ml_dsa_65_keymgmt_functions, "OpenSSL ML-DSA-65 implementation" }, { "ML-DSA-87:MLDSA87:2.16.840.1.101.3.4.3.19:id-ml-dsa-87", "provider=default", ossl_ml_dsa_87_keymgmt_functions, "OpenSSL ML-DSA-87 implementation" }, { "TLS1-PRF", "provider=default", ossl_kdf_keymgmt_functions, "OpenSSL TLS1_PRF via EVP_PKEY implementation" }, { "HKDF", "provider=default", ossl_kdf_keymgmt_functions, "OpenSSL HKDF via EVP_PKEY implementation" }, { "SCRYPT:id-scrypt:1.3.6.1.4.1.11591.4.11", "provider=default", ossl_kdf_keymgmt_functions, "OpenSSL SCRYPT via EVP_PKEY implementation" },
  { "HMAC", "provider=default", ossl_mac_legacy_keymgmt_functions, "OpenSSL HMAC via EVP_PKEY implementation" }, { "SIPHASH", "provider=default", ossl_mac_legacy_keymgmt_functions, "OpenSSL SIPHASH via EVP_PKEY implementation" }, { "POLY1305", "provider=default", ossl_mac_legacy_keymgmt_functions, "OpenSSL POLY1305 via EVP_PKEY implementation" }, { "CMAC", "provider=default", ossl_cmac_legacy_keymgmt_functions, "OpenSSL CMAC via EVP_PKEY implementation" }, { "SM2:1.2.156.10197.1.301", "provider=default", ossl_sm2_keymgmt_functions, "OpenSSL SM2 implementation" }, { "curveSM2", "provider=default", ossl_curve_sm2_keymgmt_functions, "OpenSSL curveSM2 implementation" }, { "ML-KEM-512:MLKEM512:id-alg-ml-kem-512:2.16.840.1.101.3.4.4.1", "provider=default", ossl_ml_kem_512_keymgmt_functions, "OpenSSL ML-KEM-512 implementation" }, { "ML-KEM-768:MLKEM768:id-alg-ml-kem-768:2.16.840.1.101.3.4.4.2", "provider=default", ossl_ml_kem_768_keymgmt_functions, "OpenSSL ML-KEM-768 implementation" },
  { "ML-KEM-1024:MLKEM1024:id-alg-ml-kem-1024:2.16.840.1.101.3.4.4.3", "provider=default", ossl_ml_kem_1024_keymgmt_functions, "OpenSSL ML-KEM-1024 implementation" }, { "MLKEM512X25519", "provider=default", ossl_mlx_x25519_512_kem_kmgmt_functions, "ML-KEM-512+X25519 TLS hybrid implementation" }, { "X25519MLKEM768", "provider=default", ossl_mlx_x25519_kem_kmgmt_functions, "X25519+ML-KEM-768 TLS hybrid implementation" }, { "X448MLKEM1024", "provider=default", ossl_mlx_x448_kem_kmgmt_functions, "X448+ML-KEM-1024 TLS hybrid implementation" }, { "SecP256r1MLKEM512", "provider=default", ossl_mlx_p256_512_kem_kmgmt_functions, "P-256+ML-KEM-512 TLS hybrid implementation" }, { "SecP256r1MLKEM768", "provider=default", ossl_mlx_p256_kem_kmgmt_functions, "P-256+ML-KEM-768 TLS hybrid implementation" }, { "SecP384r1MLKEM1024", "provider=default", ossl_mlx_p384_kem_kmgmt_functions, "P-384+ML-KEM-1024 TLS hybrid implementation" }, { "curveSM2MLKEM768", "provider=default", ossl_mlx_curve_sm2_kem_kmgmt_functions, "curveSM2+ML-KEM-768 TLS hybrid implementation" },
  { "SLH-DSA-SHA2-128s:id-slh-dsa-sha2-128s:2.16.840.1.101.3.4.3.20", "provider=default", ossl_slh_dsa_sha2_128s_keymgmt_functions, "OpenSSL SLH-DSA-SHA2-128s implementation" }, { "SLH-DSA-SHA2-128f:id-slh-dsa-sha2-128f:2.16.840.1.101.3.4.3.21", "provider=default", ossl_slh_dsa_sha2_128f_keymgmt_functions, "OpenSSL SLH-DSA-SHA2-128f implementation" }, { "SLH-DSA-SHA2-192s:id-slh-dsa-sha2-192s:2.16.840.1.101.3.4.3.22", "provider=default", ossl_slh_dsa_sha2_192s_keymgmt_functions, "OpenSSL SLH-DSA-SHA2-192s implementation" }, { "SLH-DSA-SHA2-192f:id-slh-dsa-sha2-192f:2.16.840.1.101.3.4.3.23", "provider=default", ossl_slh_dsa_sha2_192f_keymgmt_functions, "OpenSSL SLH-DSA-SHA2-192f implementation" }, { "SLH-DSA-SHA2-256s:id-slh-dsa-sha2-256s:2.16.840.1.101.3.4.3.24", "provider=default", ossl_slh_dsa_sha2_256s_keymgmt_functions, "OpenSSL SLH-DSA-SHA2-256s implementation" }, { "SLH-DSA-SHA2-256f:id-slh-dsa-sha2-256f:2.16.840.1.101.3.4.3.25", "provider=default", ossl_slh_dsa_sha2_256f_keymgmt_functions, "OpenSSL SLH-DSA-SHA2-256f implementation" }, { "SLH-DSA-SHAKE-128s:id-slh-dsa-shake-128s:2.16.840.1.101.3.4.3.26", "provider=default", ossl_slh_dsa_shake_128s_keymgmt_functions, "OpenSSL SLH-DSA-SHAKE-128s implementation" }, { "SLH-DSA-SHAKE-128f:id-slh-dsa-shake-128f:2.16.840.1.101.3.4.3.27", "provider=default", ossl_slh_dsa_shake_128f_keymgmt_functions, "OpenSSL SLH-DSA-SHAKE-128f implementation" },
  { "SLH-DSA-SHAKE-192s:id-slh-dsa-shake-192s:2.16.840.1.101.3.4.3.28", "provider=default", ossl_slh_dsa_shake_192s_keymgmt_functions, "OpenSSL SLH-DSA-SHAKE-192s implementation" }, { "SLH-DSA-SHAKE-192f:id-slh-dsa-shake-192f:2.16.840.1.101.3.4.3.29", "provider=default", ossl_slh_dsa_shake_192f_keymgmt_functions, "OpenSSL SLH-DSA-SHAKE-192f implementation" }, { "SLH-DSA-SHAKE-256s:id-slh-dsa-shake-256s:2.16.840.1.101.3.4.3.30", "provider=default", ossl_slh_dsa_shake_256s_keymgmt_functions, "OpenSSL SLH-DSA-SHAKE-256s implementation" }, { "SLH-DSA-SHAKE-256f:id-slh-dsa-shake-256f:2.16.840.1.101.3.4.3.31", "provider=default", ossl_slh_dsa_shake_256f_keymgmt_functions, "OpenSSL SLH-DSA-SHAKE-256f implementation" }, { ((void *)0), ((void *)0), ((void *)0) }
};

c_global static const OSSL_ALGORITHM deflt_skeymgmt[3] = { { "AES:2.16.840.1.101.3.4.1", "provider=default", ossl_aes_skeymgmt_functions, "OpenSSL AES opaque secret key" }, { "GENERIC-SECRET", "provider=default", ossl_generic_skeymgmt_functions, "OpenSSL generic opaque secret key" }, { ((void *)0), ((void *)0), ((void *)0) } };

c_global static const OSSL_ALGORITHM deflt_encoder[242] = {
  { "RSA", "provider=default,fips=yes,output=text", (ossl_rsa_to_text_encoder_functions) }, { "RSA-PSS", "provider=default,fips=yes,output=text", (ossl_rsapss_to_text_encoder_functions) }, { "DH", "provider=default,fips=yes,output=text", (ossl_dh_to_text_encoder_functions) }, { "DHX", "provider=default,fips=yes,output=text", (ossl_dhx_to_text_encoder_functions) }, { "DSA", "provider=default,fips=yes,output=text", (ossl_dsa_to_text_encoder_functions) }, { "EC", "provider=default,fips=yes,output=text", (ossl_ec_to_text_encoder_functions) }, { "ED25519", "provider=default,fips=yes,output=text", (ossl_ed25519_to_text_encoder_functions) }, { "ED448", "provider=default,fips=yes,output=text", (ossl_ed448_to_text_encoder_functions) },
  { "X25519", "provider=default,fips=yes,output=text", (ossl_x25519_to_text_encoder_functions) }, { "X448", "provider=default,fips=yes,output=text", (ossl_x448_to_text_encoder_functions) }, { "SM2", "provider=default,fips=no,output=text", (ossl_sm2_to_text_encoder_functions) }, { "ML-KEM-512", "provider=default,fips=yes,output=text", (ossl_ml_kem_512_to_text_encoder_functions) }, { "ML-KEM-768", "provider=default,fips=yes,output=text", (ossl_ml_kem_768_to_text_encoder_functions) }, { "ML-KEM-1024", "provider=default,fips=yes,output=text", (ossl_ml_kem_1024_to_text_encoder_functions) }, { "ML-DSA-44", "provider=default,fips=yes,output=text", (ossl_ml_dsa_44_to_text_encoder_functions) }, { "ML-DSA-65", "provider=default,fips=yes,output=text", (ossl_ml_dsa_65_to_text_encoder_functions) },
  { "ML-DSA-87", "provider=default,fips=yes,output=text", (ossl_ml_dsa_87_to_text_encoder_functions) }, { "SLH-DSA-SHA2-128s", "provider=default,fips=yes,output=text", (ossl_slh_dsa_sha2_128s_to_text_encoder_functions) }, { "SLH-DSA-SHA2-128f", "provider=default,fips=yes,output=text", (ossl_slh_dsa_sha2_128f_to_text_encoder_functions) }, { "SLH-DSA-SHA2-192s", "provider=default,fips=yes,output=text", (ossl_slh_dsa_sha2_192s_to_text_encoder_functions) }, { "SLH-DSA-SHA2-192f", "provider=default,fips=yes,output=text", (ossl_slh_dsa_sha2_192f_to_text_encoder_functions) }, { "SLH-DSA-SHA2-256s", "provider=default,fips=yes,output=text", (ossl_slh_dsa_sha2_256s_to_text_encoder_functions) }, { "SLH-DSA-SHA2-256f", "provider=default,fips=yes,output=text", (ossl_slh_dsa_sha2_256f_to_text_encoder_functions) }, { "SLH-DSA-SHAKE-128s", "provider=default,fips=yes,output=text", (ossl_slh_dsa_shake_128s_to_text_encoder_functions) },
  { "SLH-DSA-SHAKE-128f", "provider=default,fips=yes,output=text", (ossl_slh_dsa_shake_128f_to_text_encoder_functions) }, { "SLH-DSA-SHAKE-192s", "provider=default,fips=yes,output=text", (ossl_slh_dsa_shake_192s_to_text_encoder_functions) }, { "SLH-DSA-SHAKE-192f", "provider=default,fips=yes,output=text", (ossl_slh_dsa_shake_192f_to_text_encoder_functions) }, { "SLH-DSA-SHAKE-256s", "provider=default,fips=yes,output=text", (ossl_slh_dsa_shake_256s_to_text_encoder_functions) }, { "SLH-DSA-SHAKE-256f", "provider=default,fips=yes,output=text", (ossl_slh_dsa_shake_256f_to_text_encoder_functions) }, { "RSA", "provider=default,fips=yes,output=der,structure=type-specific", (ossl_rsa_to_type_specific_keypair_der_encoder_functions) }, { "RSA", "provider=default,fips=yes,output=pem,structure=type-specific", (ossl_rsa_to_type_specific_keypair_pem_encoder_functions) }, { "DH", "provider=default,fips=yes,output=der,structure=type-specific", (ossl_dh_to_type_specific_params_der_encoder_functions) },
  { "DH", "provider=default,fips=yes,output=pem,structure=type-specific", (ossl_dh_to_type_specific_params_pem_encoder_functions) }, { "DHX", "provider=default,fips=yes,output=der,structure=type-specific", (ossl_dhx_to_type_specific_params_der_encoder_functions) }, { "DHX", "provider=default,fips=yes,output=pem,structure=type-specific", (ossl_dhx_to_type_specific_params_pem_encoder_functions) }, { "DSA", "provider=default,fips=yes,output=der,structure=type-specific", (ossl_dsa_to_type_specific_der_encoder_functions) }, { "DSA", "provider=default,fips=yes,output=pem,structure=type-specific", (ossl_dsa_to_type_specific_pem_encoder_functions) }, { "EC", "provider=default,fips=yes,output=der,structure=type-specific", (ossl_ec_to_type_specific_no_pub_der_encoder_functions) }, { "EC", "provider=default,fips=yes,output=pem,structure=type-specific", (ossl_ec_to_type_specific_no_pub_pem_encoder_functions) }, { "EC", "provider=default,fips=yes,output=blob", (ossl_ec_to_blob_encoder_functions) },
  { "SM2", "provider=default,fips=no,output=der,structure=type-specific", (ossl_sm2_to_type_specific_no_pub_der_encoder_functions) }, { "SM2", "provider=default,fips=no,output=pem,structure=type-specific", (ossl_sm2_to_type_specific_no_pub_pem_encoder_functions) }, { "SM2", "provider=default,fips=no,output=blob", (ossl_sm2_to_blob_encoder_functions) }, { "RSA", "provider=default,fips=yes,output=msblob", (ossl_rsa_to_msblob_encoder_functions) }, { "RSA", "provider=default,fips=yes,output=pvk", (ossl_rsa_to_pvk_encoder_functions) }, { "DSA", "provider=default,fips=yes,output=msblob", (ossl_dsa_to_msblob_encoder_functions) }, { "DSA", "provider=default,fips=yes,output=pvk", (ossl_dsa_to_pvk_encoder_functions) }, { "RSA", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_rsa_to_EncryptedPrivateKeyInfo_der_encoder_functions) },
  { "RSA", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_rsa_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "RSA", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_rsa_to_PrivateKeyInfo_der_encoder_functions) }, { "RSA", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_rsa_to_PrivateKeyInfo_pem_encoder_functions) }, { "RSA", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_rsa_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "RSA", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_rsa_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "RSA-PSS", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_rsapss_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "RSA-PSS", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_rsapss_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "RSA-PSS", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_rsapss_to_PrivateKeyInfo_der_encoder_functions) },
  { "RSA-PSS", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_rsapss_to_PrivateKeyInfo_pem_encoder_functions) }, { "RSA-PSS", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_rsapss_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "RSA-PSS", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_rsapss_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "DH", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_dh_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "DH", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_dh_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "DH", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_dh_to_PrivateKeyInfo_der_encoder_functions) }, { "DH", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_dh_to_PrivateKeyInfo_pem_encoder_functions) }, { "DH", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_dh_to_SubjectPublicKeyInfo_der_encoder_functions) },
  { "DH", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_dh_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "DHX", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_dhx_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "DHX", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_dhx_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "DHX", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_dhx_to_PrivateKeyInfo_der_encoder_functions) }, { "DHX", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_dhx_to_PrivateKeyInfo_pem_encoder_functions) }, { "DHX", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_dhx_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "DHX", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_dhx_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "DSA", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_dsa_to_EncryptedPrivateKeyInfo_der_encoder_functions) },
  { "DSA", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_dsa_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "DSA", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_dsa_to_PrivateKeyInfo_der_encoder_functions) }, { "DSA", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_dsa_to_PrivateKeyInfo_pem_encoder_functions) }, { "DSA", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_dsa_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "DSA", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_dsa_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "EC", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ec_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "EC", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ec_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "EC", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ec_to_PrivateKeyInfo_der_encoder_functions) },
  { "EC", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ec_to_PrivateKeyInfo_pem_encoder_functions) }, { "EC", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ec_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "EC", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ec_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SM2", "provider=default,fips=no,output=der,structure=EncryptedPrivateKeyInfo", (ossl_sm2_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SM2", "provider=default,fips=no,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_sm2_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SM2", "provider=default,fips=no,output=der,structure=PrivateKeyInfo", (ossl_sm2_to_PrivateKeyInfo_der_encoder_functions) }, { "SM2", "provider=default,fips=no,output=pem,structure=PrivateKeyInfo", (ossl_sm2_to_PrivateKeyInfo_pem_encoder_functions) }, { "SM2", "provider=default,fips=no,output=der,structure=SubjectPublicKeyInfo", (ossl_sm2_to_SubjectPublicKeyInfo_der_encoder_functions) },
  { "SM2", "provider=default,fips=no,output=pem,structure=SubjectPublicKeyInfo", (ossl_sm2_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "X25519", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_x25519_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "X25519", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_x25519_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "X25519", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_x25519_to_PrivateKeyInfo_der_encoder_functions) }, { "X25519", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_x25519_to_PrivateKeyInfo_pem_encoder_functions) }, { "X25519", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_x25519_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "X25519", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_x25519_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "X448", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_x448_to_EncryptedPrivateKeyInfo_der_encoder_functions) },
  { "X448", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_x448_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "X448", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_x448_to_PrivateKeyInfo_der_encoder_functions) }, { "X448", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_x448_to_PrivateKeyInfo_pem_encoder_functions) }, { "X448", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_x448_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "X448", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_x448_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "ED25519", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ed25519_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "ED25519", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ed25519_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "ED25519", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ed25519_to_PrivateKeyInfo_der_encoder_functions) },
  { "ED25519", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ed25519_to_PrivateKeyInfo_pem_encoder_functions) }, { "ED25519", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ed25519_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "ED25519", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ed25519_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "ED448", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ed448_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "ED448", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ed448_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "ED448", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ed448_to_PrivateKeyInfo_der_encoder_functions) }, { "ED448", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ed448_to_PrivateKeyInfo_pem_encoder_functions) }, { "ED448", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ed448_to_SubjectPublicKeyInfo_der_encoder_functions) },
  { "ED448", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ed448_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-128s", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-128f", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-192s", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-192f", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-256s", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-256f", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-128s", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_der_encoder_functions) },
  { "SLH-DSA-SHAKE-128f", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-192s", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-192f", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-256s", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-256f", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-128s", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-128f", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-192s", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_pem_encoder_functions) },
  { "SLH-DSA-SHA2-192f", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-256s", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-256f", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-128s", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-128f", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-192s", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-192f", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-256s", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_pem_encoder_functions) },
  { "SLH-DSA-SHAKE-256f", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-128s", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_128s_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-128f", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_128f_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-192s", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_192s_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-192f", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_192f_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-256s", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_256s_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-256f", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_256f_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-128s", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_128s_to_PrivateKeyInfo_der_encoder_functions) },
  { "SLH-DSA-SHAKE-128f", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_128f_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-192s", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_192s_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-192f", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_192f_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-256s", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_256s_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-256f", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_256f_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-128s", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_128s_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-128f", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_128f_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-192s", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_192s_to_PrivateKeyInfo_pem_encoder_functions) },
  { "SLH-DSA-SHA2-192f", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_192f_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-256s", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_256s_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-256f", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_256f_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-128s", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_128s_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-128f", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_128f_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-192s", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_192s_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-192f", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_192f_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-256s", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_256s_to_PrivateKeyInfo_pem_encoder_functions) },
  { "SLH-DSA-SHAKE-256f", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_256f_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-128s", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-128f", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-192s", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-192f", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-256s", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-256f", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-128s", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_128s_to_SubjectPublicKeyInfo_der_encoder_functions) },
  { "SLH-DSA-SHAKE-128f", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_128f_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-192s", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_192s_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-192f", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_192f_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-256s", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_256s_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-256f", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_256f_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-128s", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-128f", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-192s", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_pem_encoder_functions) },
  { "SLH-DSA-SHA2-192f", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-256s", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-256f", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-128s", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_128s_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-128f", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_128f_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-192s", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_192s_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-192f", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_192f_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-256s", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_256s_to_SubjectPublicKeyInfo_pem_encoder_functions) },
  { "SLH-DSA-SHAKE-256f", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_256f_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "ML-KEM-512", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ml_kem_512_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "ML-KEM-512", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ml_kem_512_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "ML-KEM-512", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ml_kem_512_to_PrivateKeyInfo_der_encoder_functions) }, { "ML-KEM-512", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ml_kem_512_to_PrivateKeyInfo_pem_encoder_functions) }, { "ML-KEM-512", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ml_kem_512_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "ML-KEM-512", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ml_kem_512_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "ML-KEM-768", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ml_kem_768_to_EncryptedPrivateKeyInfo_der_encoder_functions) },
  { "ML-KEM-768", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ml_kem_768_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "ML-KEM-768", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ml_kem_768_to_PrivateKeyInfo_der_encoder_functions) }, { "ML-KEM-768", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ml_kem_768_to_PrivateKeyInfo_pem_encoder_functions) }, { "ML-KEM-768", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ml_kem_768_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "ML-KEM-768", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ml_kem_768_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "ML-KEM-1024", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ml_kem_1024_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "ML-KEM-1024", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ml_kem_1024_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "ML-KEM-1024", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ml_kem_1024_to_PrivateKeyInfo_der_encoder_functions) },
  { "ML-KEM-1024", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ml_kem_1024_to_PrivateKeyInfo_pem_encoder_functions) }, { "ML-KEM-1024", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ml_kem_1024_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "ML-KEM-1024", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ml_kem_1024_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "ML-DSA-44", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ml_dsa_44_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "ML-DSA-44", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ml_dsa_44_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "ML-DSA-44", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ml_dsa_44_to_PrivateKeyInfo_der_encoder_functions) }, { "ML-DSA-44", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ml_dsa_44_to_PrivateKeyInfo_pem_encoder_functions) }, { "ML-DSA-44", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ml_dsa_44_to_SubjectPublicKeyInfo_der_encoder_functions) },
  { "ML-DSA-44", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ml_dsa_44_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "ML-DSA-65", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ml_dsa_65_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "ML-DSA-65", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ml_dsa_65_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "ML-DSA-65", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ml_dsa_65_to_PrivateKeyInfo_der_encoder_functions) }, { "ML-DSA-65", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ml_dsa_65_to_PrivateKeyInfo_pem_encoder_functions) }, { "ML-DSA-65", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ml_dsa_65_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "ML-DSA-65", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ml_dsa_65_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "ML-DSA-87", "provider=default,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ml_dsa_87_to_EncryptedPrivateKeyInfo_der_encoder_functions) },
  { "ML-DSA-87", "provider=default,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ml_dsa_87_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "ML-DSA-87", "provider=default,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ml_dsa_87_to_PrivateKeyInfo_der_encoder_functions) }, { "ML-DSA-87", "provider=default,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ml_dsa_87_to_PrivateKeyInfo_pem_encoder_functions) }, { "ML-DSA-87", "provider=default,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ml_dsa_87_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "ML-DSA-87", "provider=default,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ml_dsa_87_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "RSA", "provider=default,fips=yes,output=der,structure=rsa", (ossl_rsa_to_RSA_der_encoder_functions) }, { "RSA", "provider=default,fips=yes,output=pem,structure=rsa", (ossl_rsa_to_RSA_pem_encoder_functions) }, { "DH", "provider=default,fips=yes,output=der,structure=dh", (ossl_dh_to_DH_der_encoder_functions) },
  { "DH", "provider=default,fips=yes,output=pem,structure=dh", (ossl_dh_to_DH_pem_encoder_functions) }, { "DHX", "provider=default,fips=yes,output=der,structure=dhx", (ossl_dhx_to_DHX_der_encoder_functions) }, { "DHX", "provider=default,fips=yes,output=pem,structure=dhx", (ossl_dhx_to_DHX_pem_encoder_functions) }, { "DSA", "provider=default,fips=yes,output=der,structure=dsa", (ossl_dsa_to_DSA_der_encoder_functions) }, { "DSA", "provider=default,fips=yes,output=pem,structure=dsa", (ossl_dsa_to_DSA_pem_encoder_functions) }, { "EC", "provider=default,fips=yes,output=der,structure=ec", (ossl_ec_to_EC_der_encoder_functions) }, { "EC", "provider=default,fips=yes,output=pem,structure=ec", (ossl_ec_to_EC_pem_encoder_functions) }, { "RSA", "provider=default,fips=yes,output=der,structure=pkcs1", (ossl_rsa_to_PKCS1_der_encoder_functions) },
  { "RSA", "provider=default,fips=yes,output=pem,structure=pkcs1", (ossl_rsa_to_PKCS1_pem_encoder_functions) }, { "RSA-PSS", "provider=default,fips=yes,output=der,structure=pkcs1", (ossl_rsapss_to_PKCS1_der_encoder_functions) }, { "RSA-PSS", "provider=default,fips=yes,output=pem,structure=pkcs1", (ossl_rsapss_to_PKCS1_pem_encoder_functions) }, { "DH", "provider=default,fips=yes,output=der,structure=pkcs3", (ossl_dh_to_PKCS3_der_encoder_functions) }, { "DH", "provider=default,fips=yes,output=pem,structure=pkcs3", (ossl_dh_to_PKCS3_pem_encoder_functions) }, { "DHX", "provider=default,fips=yes,output=der,structure=X9.42", (ossl_dhx_to_X9_42_der_encoder_functions) }, { "DHX", "provider=default,fips=yes,output=pem,structure=X9.42", (ossl_dhx_to_X9_42_pem_encoder_functions) }, { "EC", "provider=default,fips=yes,output=der,structure=X9.62", (ossl_ec_to_X9_62_der_encoder_functions) },
  { "EC", "provider=default,fips=yes,output=pem,structure=X9.62", (ossl_ec_to_X9_62_pem_encoder_functions) }, { ((void *)0), ((void *)0), ((void *)0) }
};

c_global static const OSSL_ALGORITHM deflt_decoder[77] = {
  { "DH", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_dh_decoder_functions), "PKItoDH-DER" }, { "DH", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_dh_decoder_functions), "SPKItoDH-DER" }, { "DH", "provider=default,fips=yes,input=der,structure=type-specific", (ossl_type_specific_params_der_to_dh_decoder_functions), "TStoDH-DER" }, { "DH", "provider=default,fips=yes,input=der,structure=dh", (ossl_DH_der_to_dh_decoder_functions), "DERtoDH" }, { "DHX", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_dhx_decoder_functions), "PKItoDHX-DER" }, { "DHX", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_dhx_decoder_functions), "SPKItoDHX-DER" }, { "DHX", "provider=default,fips=yes,input=der,structure=type-specific", (ossl_type_specific_params_der_to_dhx_decoder_functions), "TStoDHX-DER" }, { "DHX", "provider=default,fips=yes,input=der,structure=dhx", (ossl_DHX_der_to_dhx_decoder_functions), "DERtoDHX" },
  { "DSA", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_dsa_decoder_functions), "PKItoDSA-DER" }, { "DSA", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_dsa_decoder_functions), "SPKItoDSA-DER" }, { "DSA", "provider=default,fips=yes,input=der,structure=type-specific", (ossl_type_specific_der_to_dsa_decoder_functions), "TStoDSA-DER" }, { "DSA", "provider=default,fips=yes,input=der,structure=dsa", (ossl_DSA_der_to_dsa_decoder_functions), "DERtoDSA" }, { "DSA", "provider=default,fips=yes,input=msblob", (ossl_msblob_to_dsa_decoder_functions), "MSBLOBtoDSA" }, { "DSA", "provider=default,fips=yes,input=pvk", (ossl_pvk_to_dsa_decoder_functions), "PVKtoDSA" }, { "EC", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ec_decoder_functions), "PKItoEC-DER" }, { "EC", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ec_decoder_functions), "SPKItoEC-DER" },
  { "EC", "provider=default,fips=yes,input=der,structure=type-specific", (ossl_type_specific_no_pub_der_to_ec_decoder_functions), "TStoEC-DER" }, { "EC", "provider=default,fips=yes,input=der,structure=ec", (ossl_EC_der_to_ec_decoder_functions), "DERtoEC" }, { "ED25519", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ed25519_decoder_functions), "PKItoED25519-DER" }, { "ED25519", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ed25519_decoder_functions), "SPKItoED25519-DER" }, { "ED448", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ed448_decoder_functions), "PKItoED448-DER" }, { "ED448", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ed448_decoder_functions), "SPKItoED448-DER" }, { "X25519", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_x25519_decoder_functions), "PKItoX25519-DER" }, { "X25519", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_x25519_decoder_functions), "SPKItoX25519-DER" },
  { "X448", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_x448_decoder_functions), "PKItoX448-DER" }, { "X448", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_x448_decoder_functions), "SPKItoX448-DER" }, { "SM2", "provider=default,fips=no,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_sm2_decoder_functions), "PKItoSM2-DER" }, { "SM2", "provider=default,fips=no,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_sm2_decoder_functions), "SPKItoSM2-DER" }, { "SM2", "provider=default,fips=no,input=der,structure=type-specific", (ossl_type_specific_no_pub_der_to_sm2_decoder_functions), "TStoSM2-DER" }, { "ML-KEM-512", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ml_kem_512_decoder_functions), "PKItoML-KEM-512-DER" }, { "ML-KEM-512", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ml_kem_512_decoder_functions), "SPKItoML-KEM-512-DER" }, { "ML-KEM-768", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ml_kem_768_decoder_functions), "PKItoML-KEM-768-DER" },
  { "ML-KEM-768", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ml_kem_768_decoder_functions), "SPKItoML-KEM-768-DER" }, { "ML-KEM-1024", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ml_kem_1024_decoder_functions), "PKItoML-KEM-1024-DER" }, { "ML-KEM-1024", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ml_kem_1024_decoder_functions), "SPKItoML-KEM-1024-DER" }, { "SLH-DSA-SHA2-128s", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_128s_decoder_functions), "PKItoSLH-DSA-SHA2-128s" }, { "SLH-DSA-SHA2-128f", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_128f_decoder_functions), "PKItoSLH-DSA-SHA2-128f" }, { "SLH-DSA-SHA2-192s", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_192s_decoder_functions), "PKItoSLH-DSA-SHA2-192s" }, { "SLH-DSA-SHA2-192f", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_192f_decoder_functions), "PKItoSLH-DSA-SHA2-192f" }, { "SLH-DSA-SHA2-256s", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_256s_decoder_functions), "PKItoSLH-DSA-SHA2-256s" },
  { "SLH-DSA-SHA2-256f", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_256f_decoder_functions), "PKItoSLH-DSA-SHA2-256f" }, { "SLH-DSA-SHAKE-128s", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_shake_128s_decoder_functions), "PKItoSLH-DSA-SHAKE-128s" }, { "SLH-DSA-SHAKE-128f", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_shake_128f_decoder_functions), "PKItoSLH-DSA-SHAKE-128f" }, { "SLH-DSA-SHAKE-192s", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_shake_192s_decoder_functions), "PKItoSLH-DSA-SHAKE-192s" }, { "SLH-DSA-SHAKE-192f", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_shake_192f_decoder_functions), "PKItoSLH-DSA-SHAKE-192f" }, { "SLH-DSA-SHAKE-256s", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_shake_256s_decoder_functions), "PKItoSLH-DSA-SHAKE-256s" }, { "SLH-DSA-SHAKE-256f", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_shake_256f_decoder_functions), "PKItoSLH-DSA-SHAKE-256f" }, { "SLH-DSA-SHA2-128s", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_128s_decoder_functions), "SPKItoSLH-DSA-SHA2-128s" },
  { "SLH-DSA-SHA2-128f", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_128f_decoder_functions), "SPKItoSLH-DSA-SHA2-128f" }, { "SLH-DSA-SHA2-192s", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_192s_decoder_functions), "SPKItoSLH-DSA-SHA2-192s" }, { "SLH-DSA-SHA2-192f", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_192f_decoder_functions), "SPKItoSLH-DSA-SHA2-192f" }, { "SLH-DSA-SHA2-256s", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_256s_decoder_functions), "SPKItoSLH-DSA-SHA2-256s" }, { "SLH-DSA-SHA2-256f", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_256f_decoder_functions), "SPKItoSLH-DSA-SHA2-256f" }, { "SLH-DSA-SHAKE-128s", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_128s_decoder_functions), "SPKItoSLH-DSA-SHAKE-128s" }, { "SLH-DSA-SHAKE-128f", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_128f_decoder_functions), "SPKItoSLH-DSA-SHAKE-128f" }, { "SLH-DSA-SHAKE-192s", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_192s_decoder_functions), "SPKItoSLH-DSA-SHAKE-192s" },
  { "SLH-DSA-SHAKE-192f", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_192f_decoder_functions), "SPKItoSLH-DSA-SHAKE-192f" }, { "SLH-DSA-SHAKE-256s", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_256s_decoder_functions), "SPKItoSLH-DSA-SHAKE-256s" }, { "SLH-DSA-SHAKE-256f", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_256f_decoder_functions), "SPKItoSLH-DSA-SHAKE-256f" }, { "RSA", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_rsa_decoder_functions), "PKItoRSA-DER" }, { "RSA", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_rsa_decoder_functions), "SPKItoRSA-DER" }, { "RSA", "provider=default,fips=yes,input=der,structure=type-specific", (ossl_type_specific_keypair_der_to_rsa_decoder_functions), "TStoKEYPAIRtoRSA-DER" }, { "RSA", "provider=default,fips=yes,input=der,structure=rsa", (ossl_RSA_der_to_rsa_decoder_functions), "DERtoRSA" }, { "RSA-PSS", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_rsapss_decoder_functions), "PKItoRSA-PSS-DER" },
  { "RSA-PSS", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_rsapss_decoder_functions), "SPKItoRSA-PSS-DER" }, { "RSA", "provider=default,fips=yes,input=msblob", (ossl_msblob_to_rsa_decoder_functions), "MSBLOBtoRSA" }, { "RSA", "provider=default,fips=yes,input=pvk", (ossl_pvk_to_rsa_decoder_functions), "PVKtoRSA" }, { "ML-DSA-44", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ml_dsa_44_decoder_functions), "PKItoML-DSA-44-DER" }, { "ML-DSA-65", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ml_dsa_65_decoder_functions), "PKItoML-DSA-65-DER" }, { "ML-DSA-87", "provider=default,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ml_dsa_87_decoder_functions), "PKItoML-DSA-87-DER" }, { "ML-DSA-44", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ml_dsa_44_decoder_functions), "SPKItoML-DSA-44-DER" }, { "ML-DSA-65", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ml_dsa_65_decoder_functions), "SPKItoML-DSA-65-DER" },
  { "ML-DSA-87", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ml_dsa_87_decoder_functions), "SPKItoML-DSA-87-DER" }, { "DER", "provider=default,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_der_decoder_functions), "SPKItoDER" }, { "DER", "provider=default,fips=yes,input=pem", (ossl_pem_to_der_decoder_functions), "PEMtoDER" }, { "DER", "provider=default,fips=yes,input=der,structure=EncryptedPrivateKeyInfo", (ossl_EncryptedPrivateKeyInfo_der_to_der_decoder_functions), "EPKItoDER" }, { ((void *)0), ((void *)0), ((void *)0) }
};

c_global static const OSSL_ALGORITHM deflt_store[2] = { { "file", "provider=default,fips=yes", (ossl_file_store_functions) }, { ((void *)0), ((void *)0), ((void *)0) } };

c_fn static const OSSL_ALGORITHM * deflt_query(void * provctx, int operation_id, int * no_cache) {
  *no_cache = 0;
  switch (operation_id) {
  case 1:
    return deflt_digests;
  case 2:
    return exported_ciphers;
  case 3:
    return deflt_macs;
  case 4:
    return deflt_kdfs;
  case 5:
    return deflt_rands;
  case 10:
    return deflt_keymgmt;
  case 11:
    return deflt_keyexch;
  case 12:
    return deflt_signature;
  case 13:
    return deflt_asym_cipher;
  case 14:
    return deflt_asym_kem;
  case 20:
    return deflt_encoder;
  case 21:
    return deflt_decoder;
  case 22:
    return deflt_store;
  case 15:
    return deflt_skeymgmt;
  }
  return ((void *)0);
}

c_fn static void deflt_teardown(void * provctx) {
  BIO_meth_free(ossl_prov_ctx_get0_core_bio_method(provctx));
  ossl_prov_ctx_free(provctx);
}

c_global static const OSSL_DISPATCH deflt_dispatch_table[6] = { { 1024, (void (*)(void))deflt_teardown }, { 1025, (void (*)(void))deflt_gettable_params }, { 1026, (void (*)(void))deflt_get_params }, { 1027, (void (*)(void))deflt_query }, { 1030, (void (*)(void))ossl_prov_get_capabilities }, { 0, ((void *)0) } };

c_proto int ossl_default_provider_init(const OSSL_CORE_HANDLE * arg0, const OSSL_DISPATCH * arg1, const OSSL_DISPATCH * * arg2, void * * arg3);

c_fn int ossl_default_provider_init(const OSSL_CORE_HANDLE * handle, const OSSL_DISPATCH * in, const OSSL_DISPATCH * * out, void * * provctx) {
  OSSL_FUNC_core_get_libctx_fn * c_get_libctx = ((void *)0);
  OSSL_FUNC_core_get_params_fn * c_get_params = ((void *)0);
  BIO_METHOD * corebiometh;
  if (!ossl_prov_bio_from_dispatch(in) || !ossl_prov_seeding_from_dispatch(in))
    return 0;
  for (; in->function_id != 0; in++) {
    switch (in->function_id) {
    case 2:
      c_get_params = OSSL_FUNC_core_get_params(in);
    break;
    case 4:
      c_get_libctx = OSSL_FUNC_core_get_libctx(in);
    break;
    default:
      break;
    }
  }
  if (c_get_libctx == ((void *)0))
    return 0;
  if ((*provctx = ossl_prov_ctx_new()) == ((void *)0) || (corebiometh = ossl_bio_prov_init_bio_method()) == ((void *)0)) {
    ossl_prov_ctx_free(*provctx);
    *provctx = ((void *)0);
    return 0;
  }
  ossl_prov_ctx_set0_libctx(*provctx, (OSSL_LIB_CTX *)c_get_libctx(handle));
  ossl_prov_ctx_set0_handle(*provctx, handle);
  ossl_prov_ctx_set0_core_bio_method(*provctx, corebiometh);
  ossl_prov_ctx_set0_core_get_params(*provctx, c_get_params);
  *out = deflt_dispatch_table;
  ossl_prov_cache_exported_algorithms(deflt_ciphers, exported_ciphers);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.Providers.Defltprov
