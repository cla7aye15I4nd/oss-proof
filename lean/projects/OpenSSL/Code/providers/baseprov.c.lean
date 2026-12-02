import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Providers.Baseprov

open C99

c_tu_begin sourceTU "providers/baseprov.c"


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

c_proto int ossl_prov_is_running(void);

c_global extern const OSSL_DISPATCH ossl_seed_src_functions[];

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

c_proto static const OSSL_PARAM * base_gettable_params(void * arg0);

c_proto static int base_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_ALGORITHM * base_query(void * arg0, int arg1, int * arg2);

c_global static const OSSL_PARAM base_param_types[5] = { { ("name"), (6), (((void *)0)), (0), ((size_t)-1) }, { ("version"), (6), (((void *)0)), (0), ((size_t)-1) }, { ("buildinfo"), (6), (((void *)0)), (0), ((size_t)-1) }, { ("status"), (1), (((void *)0)), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_fn static const OSSL_PARAM * base_gettable_params(void * provctx) {
  return base_param_types;
}

c_fn static int base_get_params(void * provctx, OSSL_PARAM * params) {
  OSSL_PARAM * p;
  p = OSSL_PARAM_locate(params, "name");
  if (p != ((void *)0) && !OSSL_PARAM_set_utf8_ptr(p, "OpenSSL Base Provider"))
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

c_global static const OSSL_ALGORITHM base_encoder[242] = {
  { "RSA", "provider=base,fips=yes,output=text", (ossl_rsa_to_text_encoder_functions) }, { "RSA-PSS", "provider=base,fips=yes,output=text", (ossl_rsapss_to_text_encoder_functions) }, { "DH", "provider=base,fips=yes,output=text", (ossl_dh_to_text_encoder_functions) }, { "DHX", "provider=base,fips=yes,output=text", (ossl_dhx_to_text_encoder_functions) }, { "DSA", "provider=base,fips=yes,output=text", (ossl_dsa_to_text_encoder_functions) }, { "EC", "provider=base,fips=yes,output=text", (ossl_ec_to_text_encoder_functions) }, { "ED25519", "provider=base,fips=yes,output=text", (ossl_ed25519_to_text_encoder_functions) }, { "ED448", "provider=base,fips=yes,output=text", (ossl_ed448_to_text_encoder_functions) },
  { "X25519", "provider=base,fips=yes,output=text", (ossl_x25519_to_text_encoder_functions) }, { "X448", "provider=base,fips=yes,output=text", (ossl_x448_to_text_encoder_functions) }, { "SM2", "provider=base,fips=no,output=text", (ossl_sm2_to_text_encoder_functions) }, { "ML-KEM-512", "provider=base,fips=yes,output=text", (ossl_ml_kem_512_to_text_encoder_functions) }, { "ML-KEM-768", "provider=base,fips=yes,output=text", (ossl_ml_kem_768_to_text_encoder_functions) }, { "ML-KEM-1024", "provider=base,fips=yes,output=text", (ossl_ml_kem_1024_to_text_encoder_functions) }, { "ML-DSA-44", "provider=base,fips=yes,output=text", (ossl_ml_dsa_44_to_text_encoder_functions) }, { "ML-DSA-65", "provider=base,fips=yes,output=text", (ossl_ml_dsa_65_to_text_encoder_functions) },
  { "ML-DSA-87", "provider=base,fips=yes,output=text", (ossl_ml_dsa_87_to_text_encoder_functions) }, { "SLH-DSA-SHA2-128s", "provider=base,fips=yes,output=text", (ossl_slh_dsa_sha2_128s_to_text_encoder_functions) }, { "SLH-DSA-SHA2-128f", "provider=base,fips=yes,output=text", (ossl_slh_dsa_sha2_128f_to_text_encoder_functions) }, { "SLH-DSA-SHA2-192s", "provider=base,fips=yes,output=text", (ossl_slh_dsa_sha2_192s_to_text_encoder_functions) }, { "SLH-DSA-SHA2-192f", "provider=base,fips=yes,output=text", (ossl_slh_dsa_sha2_192f_to_text_encoder_functions) }, { "SLH-DSA-SHA2-256s", "provider=base,fips=yes,output=text", (ossl_slh_dsa_sha2_256s_to_text_encoder_functions) }, { "SLH-DSA-SHA2-256f", "provider=base,fips=yes,output=text", (ossl_slh_dsa_sha2_256f_to_text_encoder_functions) }, { "SLH-DSA-SHAKE-128s", "provider=base,fips=yes,output=text", (ossl_slh_dsa_shake_128s_to_text_encoder_functions) },
  { "SLH-DSA-SHAKE-128f", "provider=base,fips=yes,output=text", (ossl_slh_dsa_shake_128f_to_text_encoder_functions) }, { "SLH-DSA-SHAKE-192s", "provider=base,fips=yes,output=text", (ossl_slh_dsa_shake_192s_to_text_encoder_functions) }, { "SLH-DSA-SHAKE-192f", "provider=base,fips=yes,output=text", (ossl_slh_dsa_shake_192f_to_text_encoder_functions) }, { "SLH-DSA-SHAKE-256s", "provider=base,fips=yes,output=text", (ossl_slh_dsa_shake_256s_to_text_encoder_functions) }, { "SLH-DSA-SHAKE-256f", "provider=base,fips=yes,output=text", (ossl_slh_dsa_shake_256f_to_text_encoder_functions) }, { "RSA", "provider=base,fips=yes,output=der,structure=type-specific", (ossl_rsa_to_type_specific_keypair_der_encoder_functions) }, { "RSA", "provider=base,fips=yes,output=pem,structure=type-specific", (ossl_rsa_to_type_specific_keypair_pem_encoder_functions) }, { "DH", "provider=base,fips=yes,output=der,structure=type-specific", (ossl_dh_to_type_specific_params_der_encoder_functions) },
  { "DH", "provider=base,fips=yes,output=pem,structure=type-specific", (ossl_dh_to_type_specific_params_pem_encoder_functions) }, { "DHX", "provider=base,fips=yes,output=der,structure=type-specific", (ossl_dhx_to_type_specific_params_der_encoder_functions) }, { "DHX", "provider=base,fips=yes,output=pem,structure=type-specific", (ossl_dhx_to_type_specific_params_pem_encoder_functions) }, { "DSA", "provider=base,fips=yes,output=der,structure=type-specific", (ossl_dsa_to_type_specific_der_encoder_functions) }, { "DSA", "provider=base,fips=yes,output=pem,structure=type-specific", (ossl_dsa_to_type_specific_pem_encoder_functions) }, { "EC", "provider=base,fips=yes,output=der,structure=type-specific", (ossl_ec_to_type_specific_no_pub_der_encoder_functions) }, { "EC", "provider=base,fips=yes,output=pem,structure=type-specific", (ossl_ec_to_type_specific_no_pub_pem_encoder_functions) }, { "EC", "provider=base,fips=yes,output=blob", (ossl_ec_to_blob_encoder_functions) },
  { "SM2", "provider=base,fips=no,output=der,structure=type-specific", (ossl_sm2_to_type_specific_no_pub_der_encoder_functions) }, { "SM2", "provider=base,fips=no,output=pem,structure=type-specific", (ossl_sm2_to_type_specific_no_pub_pem_encoder_functions) }, { "SM2", "provider=base,fips=no,output=blob", (ossl_sm2_to_blob_encoder_functions) }, { "RSA", "provider=base,fips=yes,output=msblob", (ossl_rsa_to_msblob_encoder_functions) }, { "RSA", "provider=base,fips=yes,output=pvk", (ossl_rsa_to_pvk_encoder_functions) }, { "DSA", "provider=base,fips=yes,output=msblob", (ossl_dsa_to_msblob_encoder_functions) }, { "DSA", "provider=base,fips=yes,output=pvk", (ossl_dsa_to_pvk_encoder_functions) }, { "RSA", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_rsa_to_EncryptedPrivateKeyInfo_der_encoder_functions) },
  { "RSA", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_rsa_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "RSA", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_rsa_to_PrivateKeyInfo_der_encoder_functions) }, { "RSA", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_rsa_to_PrivateKeyInfo_pem_encoder_functions) }, { "RSA", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_rsa_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "RSA", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_rsa_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "RSA-PSS", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_rsapss_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "RSA-PSS", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_rsapss_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "RSA-PSS", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_rsapss_to_PrivateKeyInfo_der_encoder_functions) },
  { "RSA-PSS", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_rsapss_to_PrivateKeyInfo_pem_encoder_functions) }, { "RSA-PSS", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_rsapss_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "RSA-PSS", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_rsapss_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "DH", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_dh_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "DH", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_dh_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "DH", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_dh_to_PrivateKeyInfo_der_encoder_functions) }, { "DH", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_dh_to_PrivateKeyInfo_pem_encoder_functions) }, { "DH", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_dh_to_SubjectPublicKeyInfo_der_encoder_functions) },
  { "DH", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_dh_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "DHX", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_dhx_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "DHX", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_dhx_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "DHX", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_dhx_to_PrivateKeyInfo_der_encoder_functions) }, { "DHX", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_dhx_to_PrivateKeyInfo_pem_encoder_functions) }, { "DHX", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_dhx_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "DHX", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_dhx_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "DSA", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_dsa_to_EncryptedPrivateKeyInfo_der_encoder_functions) },
  { "DSA", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_dsa_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "DSA", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_dsa_to_PrivateKeyInfo_der_encoder_functions) }, { "DSA", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_dsa_to_PrivateKeyInfo_pem_encoder_functions) }, { "DSA", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_dsa_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "DSA", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_dsa_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "EC", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ec_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "EC", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ec_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "EC", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ec_to_PrivateKeyInfo_der_encoder_functions) },
  { "EC", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ec_to_PrivateKeyInfo_pem_encoder_functions) }, { "EC", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ec_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "EC", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ec_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SM2", "provider=base,fips=no,output=der,structure=EncryptedPrivateKeyInfo", (ossl_sm2_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SM2", "provider=base,fips=no,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_sm2_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SM2", "provider=base,fips=no,output=der,structure=PrivateKeyInfo", (ossl_sm2_to_PrivateKeyInfo_der_encoder_functions) }, { "SM2", "provider=base,fips=no,output=pem,structure=PrivateKeyInfo", (ossl_sm2_to_PrivateKeyInfo_pem_encoder_functions) }, { "SM2", "provider=base,fips=no,output=der,structure=SubjectPublicKeyInfo", (ossl_sm2_to_SubjectPublicKeyInfo_der_encoder_functions) },
  { "SM2", "provider=base,fips=no,output=pem,structure=SubjectPublicKeyInfo", (ossl_sm2_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "X25519", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_x25519_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "X25519", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_x25519_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "X25519", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_x25519_to_PrivateKeyInfo_der_encoder_functions) }, { "X25519", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_x25519_to_PrivateKeyInfo_pem_encoder_functions) }, { "X25519", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_x25519_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "X25519", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_x25519_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "X448", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_x448_to_EncryptedPrivateKeyInfo_der_encoder_functions) },
  { "X448", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_x448_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "X448", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_x448_to_PrivateKeyInfo_der_encoder_functions) }, { "X448", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_x448_to_PrivateKeyInfo_pem_encoder_functions) }, { "X448", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_x448_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "X448", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_x448_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "ED25519", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ed25519_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "ED25519", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ed25519_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "ED25519", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ed25519_to_PrivateKeyInfo_der_encoder_functions) },
  { "ED25519", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ed25519_to_PrivateKeyInfo_pem_encoder_functions) }, { "ED25519", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ed25519_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "ED25519", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ed25519_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "ED448", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ed448_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "ED448", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ed448_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "ED448", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ed448_to_PrivateKeyInfo_der_encoder_functions) }, { "ED448", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ed448_to_PrivateKeyInfo_pem_encoder_functions) }, { "ED448", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ed448_to_SubjectPublicKeyInfo_der_encoder_functions) },
  { "ED448", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ed448_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-128s", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-128f", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-192s", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-192f", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-256s", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-256f", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-128s", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_der_encoder_functions) },
  { "SLH-DSA-SHAKE-128f", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-192s", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-192f", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-256s", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-256f", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-128s", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-128f", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-192s", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_pem_encoder_functions) },
  { "SLH-DSA-SHA2-192f", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-256s", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-256f", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-128s", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-128f", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-192s", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-192f", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-256s", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_pem_encoder_functions) },
  { "SLH-DSA-SHAKE-256f", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-128s", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_128s_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-128f", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_128f_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-192s", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_192s_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-192f", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_192f_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-256s", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_256s_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-256f", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_256f_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-128s", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_128s_to_PrivateKeyInfo_der_encoder_functions) },
  { "SLH-DSA-SHAKE-128f", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_128f_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-192s", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_192s_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-192f", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_192f_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-256s", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_256s_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-256f", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_256f_to_PrivateKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-128s", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_128s_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-128f", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_128f_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-192s", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_192s_to_PrivateKeyInfo_pem_encoder_functions) },
  { "SLH-DSA-SHA2-192f", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_192f_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-256s", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_256s_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-256f", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_sha2_256f_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-128s", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_128s_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-128f", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_128f_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-192s", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_192s_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-192f", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_192f_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-256s", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_256s_to_PrivateKeyInfo_pem_encoder_functions) },
  { "SLH-DSA-SHAKE-256f", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_slh_dsa_shake_256f_to_PrivateKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-128s", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-128f", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-192s", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-192f", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-256s", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-256f", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-128s", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_128s_to_SubjectPublicKeyInfo_der_encoder_functions) },
  { "SLH-DSA-SHAKE-128f", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_128f_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-192s", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_192s_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-192f", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_192f_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-256s", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_256s_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHAKE-256f", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_256f_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "SLH-DSA-SHA2-128s", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-128f", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-192s", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_pem_encoder_functions) },
  { "SLH-DSA-SHA2-192f", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-256s", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHA2-256f", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-128s", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_128s_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-128f", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_128f_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-192s", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_192s_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-192f", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_192f_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "SLH-DSA-SHAKE-256s", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_256s_to_SubjectPublicKeyInfo_pem_encoder_functions) },
  { "SLH-DSA-SHAKE-256f", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_slh_dsa_shake_256f_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "ML-KEM-512", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ml_kem_512_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "ML-KEM-512", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ml_kem_512_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "ML-KEM-512", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ml_kem_512_to_PrivateKeyInfo_der_encoder_functions) }, { "ML-KEM-512", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ml_kem_512_to_PrivateKeyInfo_pem_encoder_functions) }, { "ML-KEM-512", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ml_kem_512_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "ML-KEM-512", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ml_kem_512_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "ML-KEM-768", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ml_kem_768_to_EncryptedPrivateKeyInfo_der_encoder_functions) },
  { "ML-KEM-768", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ml_kem_768_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "ML-KEM-768", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ml_kem_768_to_PrivateKeyInfo_der_encoder_functions) }, { "ML-KEM-768", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ml_kem_768_to_PrivateKeyInfo_pem_encoder_functions) }, { "ML-KEM-768", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ml_kem_768_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "ML-KEM-768", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ml_kem_768_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "ML-KEM-1024", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ml_kem_1024_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "ML-KEM-1024", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ml_kem_1024_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "ML-KEM-1024", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ml_kem_1024_to_PrivateKeyInfo_der_encoder_functions) },
  { "ML-KEM-1024", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ml_kem_1024_to_PrivateKeyInfo_pem_encoder_functions) }, { "ML-KEM-1024", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ml_kem_1024_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "ML-KEM-1024", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ml_kem_1024_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "ML-DSA-44", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ml_dsa_44_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "ML-DSA-44", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ml_dsa_44_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "ML-DSA-44", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ml_dsa_44_to_PrivateKeyInfo_der_encoder_functions) }, { "ML-DSA-44", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ml_dsa_44_to_PrivateKeyInfo_pem_encoder_functions) }, { "ML-DSA-44", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ml_dsa_44_to_SubjectPublicKeyInfo_der_encoder_functions) },
  { "ML-DSA-44", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ml_dsa_44_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "ML-DSA-65", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ml_dsa_65_to_EncryptedPrivateKeyInfo_der_encoder_functions) }, { "ML-DSA-65", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ml_dsa_65_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "ML-DSA-65", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ml_dsa_65_to_PrivateKeyInfo_der_encoder_functions) }, { "ML-DSA-65", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ml_dsa_65_to_PrivateKeyInfo_pem_encoder_functions) }, { "ML-DSA-65", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ml_dsa_65_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "ML-DSA-65", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ml_dsa_65_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "ML-DSA-87", "provider=base,fips=yes,output=der,structure=EncryptedPrivateKeyInfo", (ossl_ml_dsa_87_to_EncryptedPrivateKeyInfo_der_encoder_functions) },
  { "ML-DSA-87", "provider=base,fips=yes,output=pem,structure=EncryptedPrivateKeyInfo", (ossl_ml_dsa_87_to_EncryptedPrivateKeyInfo_pem_encoder_functions) }, { "ML-DSA-87", "provider=base,fips=yes,output=der,structure=PrivateKeyInfo", (ossl_ml_dsa_87_to_PrivateKeyInfo_der_encoder_functions) }, { "ML-DSA-87", "provider=base,fips=yes,output=pem,structure=PrivateKeyInfo", (ossl_ml_dsa_87_to_PrivateKeyInfo_pem_encoder_functions) }, { "ML-DSA-87", "provider=base,fips=yes,output=der,structure=SubjectPublicKeyInfo", (ossl_ml_dsa_87_to_SubjectPublicKeyInfo_der_encoder_functions) }, { "ML-DSA-87", "provider=base,fips=yes,output=pem,structure=SubjectPublicKeyInfo", (ossl_ml_dsa_87_to_SubjectPublicKeyInfo_pem_encoder_functions) }, { "RSA", "provider=base,fips=yes,output=der,structure=rsa", (ossl_rsa_to_RSA_der_encoder_functions) }, { "RSA", "provider=base,fips=yes,output=pem,structure=rsa", (ossl_rsa_to_RSA_pem_encoder_functions) }, { "DH", "provider=base,fips=yes,output=der,structure=dh", (ossl_dh_to_DH_der_encoder_functions) },
  { "DH", "provider=base,fips=yes,output=pem,structure=dh", (ossl_dh_to_DH_pem_encoder_functions) }, { "DHX", "provider=base,fips=yes,output=der,structure=dhx", (ossl_dhx_to_DHX_der_encoder_functions) }, { "DHX", "provider=base,fips=yes,output=pem,structure=dhx", (ossl_dhx_to_DHX_pem_encoder_functions) }, { "DSA", "provider=base,fips=yes,output=der,structure=dsa", (ossl_dsa_to_DSA_der_encoder_functions) }, { "DSA", "provider=base,fips=yes,output=pem,structure=dsa", (ossl_dsa_to_DSA_pem_encoder_functions) }, { "EC", "provider=base,fips=yes,output=der,structure=ec", (ossl_ec_to_EC_der_encoder_functions) }, { "EC", "provider=base,fips=yes,output=pem,structure=ec", (ossl_ec_to_EC_pem_encoder_functions) }, { "RSA", "provider=base,fips=yes,output=der,structure=pkcs1", (ossl_rsa_to_PKCS1_der_encoder_functions) },
  { "RSA", "provider=base,fips=yes,output=pem,structure=pkcs1", (ossl_rsa_to_PKCS1_pem_encoder_functions) }, { "RSA-PSS", "provider=base,fips=yes,output=der,structure=pkcs1", (ossl_rsapss_to_PKCS1_der_encoder_functions) }, { "RSA-PSS", "provider=base,fips=yes,output=pem,structure=pkcs1", (ossl_rsapss_to_PKCS1_pem_encoder_functions) }, { "DH", "provider=base,fips=yes,output=der,structure=pkcs3", (ossl_dh_to_PKCS3_der_encoder_functions) }, { "DH", "provider=base,fips=yes,output=pem,structure=pkcs3", (ossl_dh_to_PKCS3_pem_encoder_functions) }, { "DHX", "provider=base,fips=yes,output=der,structure=X9.42", (ossl_dhx_to_X9_42_der_encoder_functions) }, { "DHX", "provider=base,fips=yes,output=pem,structure=X9.42", (ossl_dhx_to_X9_42_pem_encoder_functions) }, { "EC", "provider=base,fips=yes,output=der,structure=X9.62", (ossl_ec_to_X9_62_der_encoder_functions) },
  { "EC", "provider=base,fips=yes,output=pem,structure=X9.62", (ossl_ec_to_X9_62_pem_encoder_functions) }, { ((void *)0), ((void *)0), ((void *)0) }
};

c_global static const OSSL_ALGORITHM base_decoder[77] = {
  { "DH", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_dh_decoder_functions), "PKItoDH-DER" }, { "DH", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_dh_decoder_functions), "SPKItoDH-DER" }, { "DH", "provider=base,fips=yes,input=der,structure=type-specific", (ossl_type_specific_params_der_to_dh_decoder_functions), "TStoDH-DER" }, { "DH", "provider=base,fips=yes,input=der,structure=dh", (ossl_DH_der_to_dh_decoder_functions), "DERtoDH" }, { "DHX", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_dhx_decoder_functions), "PKItoDHX-DER" }, { "DHX", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_dhx_decoder_functions), "SPKItoDHX-DER" }, { "DHX", "provider=base,fips=yes,input=der,structure=type-specific", (ossl_type_specific_params_der_to_dhx_decoder_functions), "TStoDHX-DER" }, { "DHX", "provider=base,fips=yes,input=der,structure=dhx", (ossl_DHX_der_to_dhx_decoder_functions), "DERtoDHX" },
  { "DSA", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_dsa_decoder_functions), "PKItoDSA-DER" }, { "DSA", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_dsa_decoder_functions), "SPKItoDSA-DER" }, { "DSA", "provider=base,fips=yes,input=der,structure=type-specific", (ossl_type_specific_der_to_dsa_decoder_functions), "TStoDSA-DER" }, { "DSA", "provider=base,fips=yes,input=der,structure=dsa", (ossl_DSA_der_to_dsa_decoder_functions), "DERtoDSA" }, { "DSA", "provider=base,fips=yes,input=msblob", (ossl_msblob_to_dsa_decoder_functions), "MSBLOBtoDSA" }, { "DSA", "provider=base,fips=yes,input=pvk", (ossl_pvk_to_dsa_decoder_functions), "PVKtoDSA" }, { "EC", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ec_decoder_functions), "PKItoEC-DER" }, { "EC", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ec_decoder_functions), "SPKItoEC-DER" },
  { "EC", "provider=base,fips=yes,input=der,structure=type-specific", (ossl_type_specific_no_pub_der_to_ec_decoder_functions), "TStoEC-DER" }, { "EC", "provider=base,fips=yes,input=der,structure=ec", (ossl_EC_der_to_ec_decoder_functions), "DERtoEC" }, { "ED25519", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ed25519_decoder_functions), "PKItoED25519-DER" }, { "ED25519", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ed25519_decoder_functions), "SPKItoED25519-DER" }, { "ED448", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ed448_decoder_functions), "PKItoED448-DER" }, { "ED448", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ed448_decoder_functions), "SPKItoED448-DER" }, { "X25519", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_x25519_decoder_functions), "PKItoX25519-DER" }, { "X25519", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_x25519_decoder_functions), "SPKItoX25519-DER" },
  { "X448", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_x448_decoder_functions), "PKItoX448-DER" }, { "X448", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_x448_decoder_functions), "SPKItoX448-DER" }, { "SM2", "provider=base,fips=no,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_sm2_decoder_functions), "PKItoSM2-DER" }, { "SM2", "provider=base,fips=no,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_sm2_decoder_functions), "SPKItoSM2-DER" }, { "SM2", "provider=base,fips=no,input=der,structure=type-specific", (ossl_type_specific_no_pub_der_to_sm2_decoder_functions), "TStoSM2-DER" }, { "ML-KEM-512", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ml_kem_512_decoder_functions), "PKItoML-KEM-512-DER" }, { "ML-KEM-512", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ml_kem_512_decoder_functions), "SPKItoML-KEM-512-DER" }, { "ML-KEM-768", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ml_kem_768_decoder_functions), "PKItoML-KEM-768-DER" },
  { "ML-KEM-768", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ml_kem_768_decoder_functions), "SPKItoML-KEM-768-DER" }, { "ML-KEM-1024", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ml_kem_1024_decoder_functions), "PKItoML-KEM-1024-DER" }, { "ML-KEM-1024", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ml_kem_1024_decoder_functions), "SPKItoML-KEM-1024-DER" }, { "SLH-DSA-SHA2-128s", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_128s_decoder_functions), "PKItoSLH-DSA-SHA2-128s" }, { "SLH-DSA-SHA2-128f", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_128f_decoder_functions), "PKItoSLH-DSA-SHA2-128f" }, { "SLH-DSA-SHA2-192s", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_192s_decoder_functions), "PKItoSLH-DSA-SHA2-192s" }, { "SLH-DSA-SHA2-192f", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_192f_decoder_functions), "PKItoSLH-DSA-SHA2-192f" }, { "SLH-DSA-SHA2-256s", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_256s_decoder_functions), "PKItoSLH-DSA-SHA2-256s" },
  { "SLH-DSA-SHA2-256f", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_sha2_256f_decoder_functions), "PKItoSLH-DSA-SHA2-256f" }, { "SLH-DSA-SHAKE-128s", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_shake_128s_decoder_functions), "PKItoSLH-DSA-SHAKE-128s" }, { "SLH-DSA-SHAKE-128f", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_shake_128f_decoder_functions), "PKItoSLH-DSA-SHAKE-128f" }, { "SLH-DSA-SHAKE-192s", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_shake_192s_decoder_functions), "PKItoSLH-DSA-SHAKE-192s" }, { "SLH-DSA-SHAKE-192f", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_shake_192f_decoder_functions), "PKItoSLH-DSA-SHAKE-192f" }, { "SLH-DSA-SHAKE-256s", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_shake_256s_decoder_functions), "PKItoSLH-DSA-SHAKE-256s" }, { "SLH-DSA-SHAKE-256f", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_slh_dsa_shake_256f_decoder_functions), "PKItoSLH-DSA-SHAKE-256f" }, { "SLH-DSA-SHA2-128s", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_128s_decoder_functions), "SPKItoSLH-DSA-SHA2-128s" },
  { "SLH-DSA-SHA2-128f", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_128f_decoder_functions), "SPKItoSLH-DSA-SHA2-128f" }, { "SLH-DSA-SHA2-192s", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_192s_decoder_functions), "SPKItoSLH-DSA-SHA2-192s" }, { "SLH-DSA-SHA2-192f", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_192f_decoder_functions), "SPKItoSLH-DSA-SHA2-192f" }, { "SLH-DSA-SHA2-256s", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_256s_decoder_functions), "SPKItoSLH-DSA-SHA2-256s" }, { "SLH-DSA-SHA2-256f", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_sha2_256f_decoder_functions), "SPKItoSLH-DSA-SHA2-256f" }, { "SLH-DSA-SHAKE-128s", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_128s_decoder_functions), "SPKItoSLH-DSA-SHAKE-128s" }, { "SLH-DSA-SHAKE-128f", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_128f_decoder_functions), "SPKItoSLH-DSA-SHAKE-128f" }, { "SLH-DSA-SHAKE-192s", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_192s_decoder_functions), "SPKItoSLH-DSA-SHAKE-192s" },
  { "SLH-DSA-SHAKE-192f", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_192f_decoder_functions), "SPKItoSLH-DSA-SHAKE-192f" }, { "SLH-DSA-SHAKE-256s", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_256s_decoder_functions), "SPKItoSLH-DSA-SHAKE-256s" }, { "SLH-DSA-SHAKE-256f", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_slh_dsa_shake_256f_decoder_functions), "SPKItoSLH-DSA-SHAKE-256f" }, { "RSA", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_rsa_decoder_functions), "PKItoRSA-DER" }, { "RSA", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_rsa_decoder_functions), "SPKItoRSA-DER" }, { "RSA", "provider=base,fips=yes,input=der,structure=type-specific", (ossl_type_specific_keypair_der_to_rsa_decoder_functions), "TStoKEYPAIRtoRSA-DER" }, { "RSA", "provider=base,fips=yes,input=der,structure=rsa", (ossl_RSA_der_to_rsa_decoder_functions), "DERtoRSA" }, { "RSA-PSS", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_rsapss_decoder_functions), "PKItoRSA-PSS-DER" },
  { "RSA-PSS", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_rsapss_decoder_functions), "SPKItoRSA-PSS-DER" }, { "RSA", "provider=base,fips=yes,input=msblob", (ossl_msblob_to_rsa_decoder_functions), "MSBLOBtoRSA" }, { "RSA", "provider=base,fips=yes,input=pvk", (ossl_pvk_to_rsa_decoder_functions), "PVKtoRSA" }, { "ML-DSA-44", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ml_dsa_44_decoder_functions), "PKItoML-DSA-44-DER" }, { "ML-DSA-65", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ml_dsa_65_decoder_functions), "PKItoML-DSA-65-DER" }, { "ML-DSA-87", "provider=base,fips=yes,input=der,structure=PrivateKeyInfo", (ossl_PrivateKeyInfo_der_to_ml_dsa_87_decoder_functions), "PKItoML-DSA-87-DER" }, { "ML-DSA-44", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ml_dsa_44_decoder_functions), "SPKItoML-DSA-44-DER" }, { "ML-DSA-65", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ml_dsa_65_decoder_functions), "SPKItoML-DSA-65-DER" },
  { "ML-DSA-87", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_ml_dsa_87_decoder_functions), "SPKItoML-DSA-87-DER" }, { "DER", "provider=base,fips=yes,input=der,structure=SubjectPublicKeyInfo", (ossl_SubjectPublicKeyInfo_der_to_der_decoder_functions), "SPKItoDER" }, { "DER", "provider=base,fips=yes,input=pem", (ossl_pem_to_der_decoder_functions), "PEMtoDER" }, { "DER", "provider=base,fips=yes,input=der,structure=EncryptedPrivateKeyInfo", (ossl_EncryptedPrivateKeyInfo_der_to_der_decoder_functions), "EPKItoDER" }, { ((void *)0), ((void *)0), ((void *)0) }
};

c_global static const OSSL_ALGORITHM base_store[2] = { { "file", "provider=base,fips=yes", (ossl_file_store_functions) }, { ((void *)0), ((void *)0), ((void *)0) } };

c_global static const OSSL_ALGORITHM base_rands[2] = { { "SEED-SRC", "provider=base", ossl_seed_src_functions }, { ((void *)0), ((void *)0), ((void *)0) } };

c_fn static const OSSL_ALGORITHM * base_query(void * provctx, int operation_id, int * no_cache) {
  *no_cache = 0;
  switch (operation_id) {
  case 20:
    return base_encoder;
  case 21:
    return base_decoder;
  case 22:
    return base_store;
  case 5:
    return base_rands;
  }
  return ((void *)0);
}

c_fn static void base_teardown(void * provctx) {
  BIO_meth_free(ossl_prov_ctx_get0_core_bio_method(provctx));
  ossl_prov_ctx_free(provctx);
}

c_global static const OSSL_DISPATCH base_dispatch_table[5] = { { 1024, (void (*)(void))base_teardown }, { 1025, (void (*)(void))base_gettable_params }, { 1026, (void (*)(void))base_get_params }, { 1027, (void (*)(void))base_query }, { 0, ((void *)0) } };

c_proto int ossl_base_provider_init(const OSSL_CORE_HANDLE * arg0, const OSSL_DISPATCH * arg1, const OSSL_DISPATCH * * arg2, void * * arg3);

c_fn int ossl_base_provider_init(const OSSL_CORE_HANDLE * handle, const OSSL_DISPATCH * in, const OSSL_DISPATCH * * out, void * * provctx) {
  OSSL_FUNC_core_get_libctx_fn * c_get_libctx = ((void *)0);
  OSSL_FUNC_core_get_params_fn * c_get_params = ((void *)0);
  BIO_METHOD * corebiometh;
  if (!ossl_prov_bio_from_dispatch(in))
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
  *out = base_dispatch_table;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.Providers.Baseprov
