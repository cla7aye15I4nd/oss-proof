import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsEncodeDecode.EncodeKey2any

open C99

c_tu_begin sourceTU "providers/implementations/encode_decode/encode_key2any.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct dh_st;

c_typedef struct dh_st DH;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct ui_method_st;

c_typedef struct ui_method_st UI_METHOD;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_fwd struct ossl_core_bio_st;

c_typedef struct ossl_core_bio_st OSSL_CORE_BIO;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_PASSPHRASE_CALLBACK(char *, size_t, size_t *, const OSSL_PARAM *, void *);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_get_utf8_string(const OSSL_PARAM * p, char * * val, size_t max_len);

c_proto int OSSL_PARAM_get_utf8_string_ptr(const OSSL_PARAM * p, const char * * val);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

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

c_typedef_fn int OSSL_FUNC_encoder_encode_fn(void *, OSSL_CORE_BIO *, const void *, const OSSL_PARAM *, int, OSSL_PASSPHRASE_CALLBACK *, void *);

c_typedef_fn void * OSSL_FUNC_encoder_import_object_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn void OSSL_FUNC_encoder_free_object_fn(void *);

c_typedef_fn void * OSSL_FUNC_decoder_newctx_fn(void *);

c_typedef_fn void OSSL_FUNC_decoder_freectx_fn(void *);

c_global extern const char *const OSSL_ENCODER_PARAM_cipher;

c_global extern const char *const OSSL_ENCODER_PARAM_properties;

c_global extern const char *const OSSL_ENCODER_PARAM_save_parameters;

c_global extern const char *const OSSL_PKEY_PARAM_output_formats;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int BIO_free(BIO * a);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_typedef_fn int OSSL_i2d_of_void_ctx(const void *, unsigned char * *, void *);

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto ASN1_STRING * ASN1_STRING_new(void);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto void ASN1_STRING_clear_free(ASN1_STRING * a);

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto extern int i2d_ASN1_INTEGER(const ASN1_INTEGER * a, unsigned char * * out);

c_proto extern int i2d_ASN1_OCTET_STRING(const ASN1_OCTET_STRING * a, unsigned char * * out);

c_proto ASN1_INTEGER * BN_to_ASN1_INTEGER(const BIGNUM * bn, ASN1_INTEGER * ai);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto size_t OBJ_length(const ASN1_OBJECT * obj);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto int EC_GROUP_get_curve_name(const EC_GROUP * group);

c_proto int EC_GROUP_get_asn1_flag(const EC_GROUP * group);

c_proto extern const EC_GROUP * EC_KEY_get0_group(const EC_KEY * key);

c_proto extern const EC_POINT * EC_KEY_get0_public_key(const EC_KEY * key);

c_proto extern unsigned int EC_KEY_get_enc_flags(const EC_KEY * key);

c_proto extern void EC_KEY_set_enc_flags(EC_KEY * eckey, unsigned int flags);

c_proto extern int i2d_ECPrivateKey(const EC_KEY * key, unsigned char * * out);

c_proto extern int i2d_ECParameters(const EC_KEY * key, unsigned char * * out);

c_proto extern int i2o_ECPublicKey(const EC_KEY * key, unsigned char * * out);

c_proto extern int RSA_test_flags(const RSA * r, int flags);

c_proto extern int i2d_RSAPublicKey(const RSA * a, unsigned char * * out);

c_proto extern int i2d_RSAPrivateKey(const RSA * a, unsigned char * * out);

c_proto extern int i2d_DHparams(const DH * a, unsigned char * * out);

c_proto extern int i2d_DHxparams(const DH * a, unsigned char * * out);

c_proto extern const BIGNUM * DH_get0_priv_key(const DH * dh);

c_proto extern const BIGNUM * DH_get0_pub_key(const DH * dh);

c_proto extern int DH_test_flags(const DH * dh, int flags);

c_proto extern int i2d_DSAPublicKey(const DSA * a, unsigned char * * out);

c_proto extern int i2d_DSAPrivateKey(const DSA * a, unsigned char * * out);

c_proto extern int i2d_DSAparams(const DSA * a, unsigned char * * out);

c_proto extern const BIGNUM * DSA_get0_p(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_q(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_g(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_pub_key(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_priv_key(const DSA * d);

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

c_proto int i2d_PKCS8_bio(BIO * bp, const X509_SIG * p8);

c_proto int i2d_X509_PUBKEY_bio(BIO * bp, const X509_PUBKEY * xpk);

c_proto int i2d_PKCS8_PRIV_KEY_INFO_bio(BIO * bp, const PKCS8_PRIV_KEY_INFO * p8inf);

c_proto extern X509_PUBKEY * X509_PUBKEY_new(void);

c_proto extern void X509_PUBKEY_free(X509_PUBKEY * a);

c_proto extern void X509_SIG_free(X509_SIG * a);

c_proto extern PKCS8_PRIV_KEY_INFO * PKCS8_PRIV_KEY_INFO_new(void);

c_proto extern void PKCS8_PRIV_KEY_INFO_free(PKCS8_PRIV_KEY_INFO * a);

c_proto int PKCS8_pkey_set0(PKCS8_PRIV_KEY_INFO * priv, ASN1_OBJECT * aobj, int version, int ptype, void * pval, unsigned char * penc, int penclen);

c_proto int X509_PUBKEY_set0_param(X509_PUBKEY * pub, ASN1_OBJECT * aobj, int ptype, void * pval, unsigned char * penc, int penclen);

c_proto int PEM_ASN1_write_bio_ctx(OSSL_i2d_of_void_ctx * i2d, void * vctx, const char * name, BIO * bp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u);

c_proto extern int PEM_write_bio_X509_PUBKEY(BIO * out, const X509_PUBKEY * x);

c_proto extern int PEM_write_bio_PKCS8(BIO * out, const X509_SIG * x);

c_proto extern int PEM_write_bio_PKCS8_PRIV_KEY_INFO(BIO * out, const PKCS8_PRIV_KEY_INFO * x);

c_proto X509_SIG * PKCS8_encrypt_ex(int pbe_nid, const EVP_CIPHER * cipher, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, PKCS8_PRIV_KEY_INFO * p8, OSSL_LIB_CTX * ctx, const char * propq);

c_enum { is_expl_passphrase = 1, is_pem_password, is_ossl_passphrase, is_ui_method };

c_struct ossl_passphrase_data_st {
  unsigned int type;
  union {
    struct {
      char * passphrase_copy;
      size_t passphrase_len;
    } expl_passphrase;
    struct {
      pem_password_cb * password_cb;
      void * password_cbarg;
    } pem_password;
    struct {
      OSSL_PASSPHRASE_CALLBACK * passphrase_cb;
      void * passphrase_cbarg;
    } ossl_passphrase;
    struct {
      const UI_METHOD * ui_method;
      void * ui_method_data;
    } ui_method;
  } _;
  unsigned int flag_cache_passphrase : 1;
  char * cached_passphrase;
  size_t cached_passphrase_len;
};

c_proto void ossl_pw_clear_passphrase_data(struct ossl_passphrase_data_st * data);

c_proto int ossl_pw_set_ossl_passphrase_cb(struct ossl_passphrase_data_st * data, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg);

c_proto int ossl_pw_get_passphrase(char * pass, size_t pass_size, size_t * pass_len, const OSSL_PARAM * params, int verify, struct ossl_passphrase_data_st * data);

c_proto int ossl_pw_pem_password(char * arg0, int arg1, int arg2, void * arg3);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_typedef enum { ECX_KEY_TYPE_X25519, ECX_KEY_TYPE_X448, ECX_KEY_TYPE_ED25519, ECX_KEY_TYPE_ED448 } ECX_KEY_TYPE;

c_struct ecx_key_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned int haspubkey : 1;
  unsigned char pubkey[57];
  unsigned char * privkey;
  size_t keylen;
  ECX_KEY_TYPE type;
  CRYPTO_REF_COUNT references;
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

c_struct ossl_ml_kem_scalar_st {
  uint16_t c[256];
};

c_typedef struct {
  const char * algorithm_name;
  size_t prvkey_bytes;
  size_t prvalloc;
  size_t pubkey_bytes;
  size_t puballoc;
  size_t ctext_bytes;
  size_t vector_bytes;
  size_t u_vector_bytes;
  int evp_type;
  int bits;
  int rank;
  int du;
  int dv;
  int secbits;
  int security_category;
} ML_KEM_VINFO;

c_struct ossl_ml_kem_key_st {
  const ML_KEM_VINFO * vinfo;
  OSSL_LIB_CTX * libctx;
  EVP_MD * shake128_md;
  EVP_MD * shake256_md;
  EVP_MD * sha3_256_md;
  EVP_MD * sha3_512_md;
  uint8_t * rho;
  uint8_t * pkhash;
  struct ossl_ml_kem_scalar_st * t;
  struct ossl_ml_kem_scalar_st * m;
  struct ossl_ml_kem_scalar_st * s;
  uint8_t * z;
  uint8_t * d;
  int prov_flags;
  uint8_t rho_pkhash[64];
  uint8_t * seedbuf;
  uint8_t * encoded_dk;
};

c_typedef struct ossl_ml_kem_key_st ML_KEM_KEY;

c_struct rsa_pss_params_30_st {
  int hash_algorithm_nid;
  struct {
    int algorithm_nid;
    int hash_algorithm_nid;
  } mask_gen;
  int salt_len;
  int trailer_field;
};

c_typedef struct rsa_pss_params_30_st RSA_PSS_PARAMS_30;

c_proto RSA_PSS_PARAMS_30 * ossl_rsa_get0_pss_params_30(RSA * r);

c_proto int ossl_rsa_pss_params_30_is_unrestricted(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_fwd struct ml_dsa_key_st;

c_typedef struct ml_dsa_key_st ML_DSA_KEY;

c_fwd struct slh_dsa_key_st;

c_typedef struct slh_dsa_key_st SLH_DSA_KEY;

c_proto const uint8_t * ossl_slh_dsa_key_get_pub(const SLH_DSA_KEY * key);

c_proto const uint8_t * ossl_slh_dsa_key_get_priv(const SLH_DSA_KEY * key);

c_proto size_t ossl_slh_dsa_key_get_pub_len(const SLH_DSA_KEY * key);

c_proto size_t ossl_slh_dsa_key_get_priv_len(const SLH_DSA_KEY * key);

c_global extern const OSSL_DISPATCH ossl_dh_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_dhx_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_rsapss_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_x25519_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_x448_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ed25519_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ed448_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_sm2_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_44_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_65_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_87_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_512_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_768_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_1024_keymgmt_functions[];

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

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto BIO * ossl_bio_new_from_core_bio(PROV_CTX * provctx, OSSL_CORE_BIO * corebio);

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_quic_vlint_encode_len(uint64_t v) {
  if (v < 64)
    return 1;
  if (v < 16384)
    return 2;
  if (v < 1073741824)
    return 4;
  if (v <= (((uint64_t)1 << 62) - 1))
    return 8;
  return 0;
}

c_proto void ossl_quic_vlint_encode_n(unsigned char * buf, uint64_t v, int n);

c_fwd struct wpacket_sub;

c_typedef struct wpacket_sub WPACKET_SUB;

c_struct wpacket_sub {
  WPACKET_SUB * parent;
  size_t packet_len;
  size_t lenbytes;
  size_t pwritten;
  unsigned int flags;
};

c_fwd struct wpacket_st;

c_typedef struct wpacket_st WPACKET;

c_struct wpacket_st {
  BUF_MEM * buf;
  unsigned char * staticbuf;
  size_t curr;
  size_t written;
  size_t maxsize;
  WPACKET_SUB * subs;
  WPACKET_SUB inline_subs[6];
  unsigned int nsubs;
  unsigned int endfirst : 1;
};

c_pp "__attribute__((unused))"
c_fn static inline WPACKET_SUB * wpacket_sub_new(WPACKET * pkt) {
  WPACKET_SUB * sub;
  uint32_t idx;
  if (pkt->nsubs != 0) {
    idx = __builtin_ffs(pkt->nsubs) - 1;
    pkt->nsubs &= (~(1 << idx));
    sub = &pkt->inline_subs[idx];
    memset(sub, 0, (sizeof((*sub))));
    sub->flags = 8;
  } else {
    sub = CRYPTO_zalloc((sizeof((*sub))), "include/internal/packet_inline.h", 143);
    if (sub == ((void *)0))
      return ((void *)0);
  }
  return sub;
}

c_pp "__attribute__((unused))"
c_fn static inline void wpacket_sub_free(WPACKET * pkt, WPACKET_SUB * sub) {
  if (sub == ((void *)0))
    return;
  if (sub->flags & 8) {
    uintptr_t idx = ((uintptr_t)sub - (uintptr_t)pkt->inline_subs) / (sizeof(WPACKET_SUB));
    pkt->nsubs |= (1 << idx);
    return;
  }
  CRYPTO_free(sub, "include/internal/packet_inline.h", 160);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * WPACKET_get_curr_int(WPACKET * pkt) {
  unsigned char * buf = (((pkt)->staticbuf != ((void *)0)) ? (pkt)->staticbuf : ((pkt)->buf != ((void *)0) ? (unsigned char *)(pkt)->buf->data : ((void *)0)));
  if (buf == ((void *)0))
    return ((void *)0);
  if (pkt->endfirst)
    return buf + pkt->maxsize - pkt->curr;
  return buf + pkt->curr;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_reserve_bytes_int(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  if (!__builtin_expect(!!((pkt->subs != ((void *)0) && len != 0) != 0), 1))
    return 0;
  if (pkt->maxsize - pkt->written < len)
    return 0;
  if (pkt->buf != ((void *)0) && (pkt->buf->length - pkt->written < len)) {
    size_t newlen;
    size_t reflen;
    reflen = (len > pkt->buf->length) ? len : pkt->buf->length;
    if (reflen > (18446744073709551615UL) / 2) {
      newlen = (18446744073709551615UL);
    } else {
      newlen = reflen * 2;
      if (newlen < 256)
        newlen = 256;
    }
    if (BUF_MEM_grow(pkt->buf, newlen) == 0)
      return 0;
  }
  if (allocbytes != ((void *)0)) {
    *allocbytes = WPACKET_get_curr_int(pkt);
    if (pkt->endfirst && *allocbytes != ((void *)0))
      *allocbytes -= len;
  }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_allocate_bytes_int(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  if (!WPACKET_reserve_bytes_int(pkt, len, allocbytes))
    return 0;
  pkt->written += len;
  pkt->curr += len;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int wpacket_intern_init_len(WPACKET * pkt, size_t lenbytes) {
  unsigned char * lenchars;
  pkt->curr = 0;
  pkt->written = 0;
  pkt->nsubs = (1 << 6) - 1;
  if ((pkt->subs = wpacket_sub_new(pkt)) == ((void *)0))
    return 0;
  if (lenbytes == 0)
    return 1;
  pkt->subs->pwritten = lenbytes;
  pkt->subs->lenbytes = lenbytes;
  if (!WPACKET_allocate_bytes_int(pkt, lenbytes, &lenchars)) {
    wpacket_sub_free(pkt, pkt->subs);
    pkt->subs = ((void *)0);
    return 0;
  }
  pkt->subs->packet_len = 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_init_null_der_int(WPACKET * pkt) {
  pkt->staticbuf = ((void *)0);
  pkt->buf = ((void *)0);
  pkt->maxsize = (18446744073709551615UL);
  pkt->endfirst = 1;
  return wpacket_intern_init_len(pkt, 0);
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_init_der_int(WPACKET * pkt, unsigned char * buf, size_t len) {
  if (!__builtin_expect(!!((buf != ((void *)0) && len > 0) != 0), 1))
    return 0;
  pkt->staticbuf = buf;
  pkt->buf = ((void *)0);
  pkt->maxsize = len;
  pkt->endfirst = 1;
  return wpacket_intern_init_len(pkt, 0);
}

c_pp "__attribute__((unused))"
c_fn static inline int put_quic_value(unsigned char * data, size_t value, size_t len) {
  if (data == ((void *)0))
    return 1;
  if (ossl_quic_vlint_encode_len(value) > len)
    return 0;
  ossl_quic_vlint_encode_n(data, value, (int)len);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int put_value(unsigned char * data, uint64_t value, size_t len) {
  if (data == ((void *)0))
    return 1;
  for (data += len - 1; len > 0; len.-) {
    *data = (unsigned char)(value & 255);
    data.-;
    value >>= 8;
  }
  if (value > 0)
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_put_bytes___int(WPACKET * pkt, uint64_t val, size_t size) {
  unsigned char * data;
  if (!__builtin_expect(!!((size <= (sizeof(uint64_t))) != 0), 1) || !WPACKET_allocate_bytes_int(pkt, size, &data) || !put_value(data, val, size))
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int wpacket_intern_close(WPACKET * pkt, WPACKET_SUB * sub, int doclose) {
  size_t packlen = pkt->written - sub->pwritten;
  if (packlen == 0 && (sub->flags & 1) != 0)
    return 0;
  if (packlen == 0 && sub->flags & 2) {
    if (!doclose)
      return 0;
    if ((pkt->curr - sub->lenbytes) == sub->packet_len) {
      pkt->written -= sub->lenbytes;
      pkt->curr -= sub->lenbytes;
    }
    sub->packet_len = 0;
    sub->lenbytes = 0;
  }
  if (sub->lenbytes > 0) {
    unsigned char * buf = (((pkt)->staticbuf != ((void *)0)) ? (pkt)->staticbuf : ((pkt)->buf != ((void *)0) ? (unsigned char *)(pkt)->buf->data : ((void *)0)));
    if (buf != ((void *)0)) {
      if ((sub->flags & 4) == 0) {
        if (!put_value(&buf[sub->packet_len], packlen, sub->lenbytes))
          return 0;
      } else {
        if (!put_quic_value(&buf[sub->packet_len], packlen, sub->lenbytes))
          return 0;
      }
    }
  } else
    if (pkt->endfirst && sub->parent != ((void *)0) && (packlen != 0 || (sub->flags & 2) == 0)) {
      size_t tmplen = packlen;
      size_t numlenbytes = 1;
      while ((tmplen = tmplen >> 8) > 0)
        numlenbytes++;
      if (!WPACKET_put_bytes___int(pkt, packlen, numlenbytes))
        return 0;
      if (packlen > 127) {
        numlenbytes |= 128;
        if (!WPACKET_put_bytes___int(pkt, numlenbytes, 1))
          return 0;
      }
    }
  if (doclose) {
    pkt->subs = sub->parent;
    wpacket_sub_free(pkt, sub);
  }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_finish_int(WPACKET * pkt) {
  int ret;
  if (pkt->subs == ((void *)0) || pkt->subs->parent != ((void *)0))
    return 0;
  ret = wpacket_intern_close(pkt, pkt->subs, 1);
  if (ret) {
    wpacket_sub_free(pkt, pkt->subs);
    pkt->subs = ((void *)0);
  }
  return ret;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_get_total_written_int(WPACKET * pkt, size_t * written) {
  if (!__builtin_expect(!!((written != ((void *)0)) != 0), 1))
    return 0;
  *written = pkt->written;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void WPACKET_cleanup_int(WPACKET * pkt) {
  WPACKET_SUB * sub;
  WPACKET_SUB * parent;
  for (sub = pkt->subs; sub != ((void *)0); sub = parent) {
    parent = sub->parent;
    wpacket_sub_free(pkt, sub);
  }
  pkt->subs = ((void *)0);
}

c_fn static inline int WPACKET_init_null_der(WPACKET * pkt) {
  return WPACKET_init_null_der_int(pkt);
}

c_fn static inline int WPACKET_init_der(WPACKET * pkt, unsigned char * buf, size_t len) {
  return WPACKET_init_der_int(pkt, buf, len);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
}

c_fn static inline void WPACKET_cleanup(WPACKET * pkt) {
  WPACKET_cleanup_int(pkt);
}

c_proto int ossl_DER_w_RSASSA_PSS_params(WPACKET * pkt, int tag, const RSA_PSS_PARAMS_30 * pss);

c_proto void * ossl_prov_import_key(const OSSL_DISPATCH * fns, void * provctx, int selection, const OSSL_PARAM * params);

c_proto void ossl_prov_free_key(const OSSL_DISPATCH * fns, void * key);

c_proto int ossl_ml_dsa_i2d_pubkey(const ML_DSA_KEY * key, unsigned char * * out);

c_proto int ossl_ml_dsa_i2d_prvkey(const ML_DSA_KEY * key, unsigned char * * out, PROV_CTX * provctx, const char * formats);

c_proto int ossl_ml_kem_i2d_pubkey(const ML_KEM_KEY * key, unsigned char * * out);

c_proto int ossl_ml_kem_i2d_prvkey(const ML_KEM_KEY * key, unsigned char * * out, PROV_CTX * provctx, const char * formats);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM key2any_set_ctx_params_list[5] = { { (("cipher")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("save-parameters")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("output_formats")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct key2any_set_ctx_params_st {
  OSSL_PARAM * cipher;
  OSSL_PARAM * output_formats;
  OSSL_PARAM * propq;
  OSSL_PARAM * svprm;
};

c_pp "__attribute__((unused))"
c_fn static int key2any_set_ctx_params_decoder(const OSSL_PARAM * p, struct key2any_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_ENCODER_PARAM_cipher ? 3802 : s == OSSL_ENCODER_PARAM_properties ? 1599 : s == OSSL_ENCODER_PARAM_save_parameters ? 1658 : s == OSSL_PKEY_PARAM_output_formats ? 312 : -1) {
        default:
          break;
        case 3802:
          goto ossl_encoder_param_cipher;
        case 1599:
          goto ossl_encoder_param_properties;
        case 1658:
          goto ossl_encoder_param_save_parameters;
        case 312:
          goto ossl_pkey_param_output_formats;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ipher", s + 1) == 0), 1)) {
          ossl_encoder_param_cipher:
          if (__builtin_expect(!!(r->cipher != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/encode_decode/encode_key2any.inc", 74, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cipher = (OSSL_PARAM *)p;
        }
      break;
      case 'o':
        if (__builtin_expect(!!(strcmp("utput_formats", s + 1) == 0), 1)) {
          ossl_pkey_param_output_formats:
          if (__builtin_expect(!!(r->output_formats != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/encode_decode/encode_key2any.inc", 86, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->output_formats = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_encoder_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/encode_decode/encode_key2any.inc", 98, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("ave-parameters", s + 1) == 0), 1)) {
          ossl_encoder_param_save_parameters:
          if (__builtin_expect(!!(r->svprm != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/encode_decode/encode_key2any.inc", 110, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->svprm = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_struct key2any_ctx_st {
  PROV_CTX * provctx;
  int save_parameters;
  int cipher_intent;
  EVP_CIPHER * cipher;
  struct ossl_passphrase_data_st pwdata;
  char * output_formats;
};

c_typedef struct key2any_ctx_st KEY2ANY_CTX;

c_typedef_fn int check_key_type_fn(const void *, int);

c_typedef_fn int key_to_paramstring_fn(const void *, int, int, void * *, int *);

c_typedef_fn int key_to_der_fn(BIO *, const void *, int, const char *, key_to_paramstring_fn *, OSSL_i2d_of_void_ctx *, KEY2ANY_CTX *);

c_typedef_fn int write_bio_of_void_fn(BIO *, const void *);

c_fn static void free_asn1_data(int type, void * data) {
  switch (type) {
  case 6:
    ASN1_OBJECT_free(data);
  break;
  case 16:
    ASN1_STRING_free(data);
  break;
  }
}

c_fn static PKCS8_PRIV_KEY_INFO * key_to_p8info(const void * key, int key_nid, void * params, int params_type, OSSL_i2d_of_void_ctx * k2d, KEY2ANY_CTX * ctx) {
  unsigned char * der = ((void *)0);
  int derlen = 0;
  PKCS8_PRIV_KEY_INFO * p8info = ((void *)0);
  if ((p8info = PKCS8_PRIV_KEY_INFO_new()) == ((void *)0) || (derlen = k2d(key, &der, (void *)ctx)) <= 0 || !PKCS8_pkey_set0(p8info, OBJ_nid2obj(key_nid), 0, params_type, params, der, derlen)) {
    if (der != ((void *)0) && derlen > 0)
      OPENSSL_cleanse(der, derlen);
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 109, __func__), ERR_set_error)((57), ((13 | (2 << 18L))), ((void *)0));
    PKCS8_PRIV_KEY_INFO_free(p8info);
    free_asn1_data(params_type, params);
    CRYPTO_free(der, "providers/implementations/encode_decode/encode_key2any.c", 112);
    p8info = ((void *)0);
  }
  return p8info;
}

c_fn static X509_SIG * p8info_to_encp8(PKCS8_PRIV_KEY_INFO * p8info, KEY2ANY_CTX * ctx) {
  X509_SIG * p8 = ((void *)0);
  char kstr[1024];
  size_t klen = 0;
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  if (ctx->cipher == ((void *)0))
    return ((void *)0);
  if (!ossl_pw_get_passphrase(kstr, (sizeof((kstr))), &klen, ((void *)0), 1, &ctx->pwdata)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 132, __func__), ERR_set_error)((57), (159), ((void *)0));
    return ((void *)0);
  }
  p8 = PKCS8_encrypt_ex(-1, ctx->cipher, kstr, (int)klen, ((void *)0), 0, 0, p8info, libctx, ((void *)0));
  OPENSSL_cleanse(kstr, klen);
  return p8;
}

c_fn static X509_SIG * key_to_encp8(const void * key, int key_nid, void * params, int params_type, OSSL_i2d_of_void_ctx * k2d, KEY2ANY_CTX * ctx) {
  PKCS8_PRIV_KEY_INFO * p8info = key_to_p8info(key, key_nid, params, params_type, k2d, ctx);
  X509_SIG * p8 = ((void *)0);
  if (p8info != ((void *)0)) {
    p8 = p8info_to_encp8(p8info, ctx);
    PKCS8_PRIV_KEY_INFO_free(p8info);
  }
  return p8;
}

c_fn static X509_PUBKEY * key_to_pubkey(const void * key, int key_nid, void * params, int params_type, OSSL_i2d_of_void_ctx * k2d, KEY2ANY_CTX * ctx) {
  unsigned char * der = ((void *)0);
  int derlen;
  X509_PUBKEY * xpk = ((void *)0);
  if ((xpk = X509_PUBKEY_new()) == ((void *)0) || (derlen = k2d(key, &der, (void *)ctx)) <= 0 || !X509_PUBKEY_set0_param(xpk, OBJ_nid2obj(key_nid), params_type, params, der, derlen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 172, __func__), ERR_set_error)((57), ((11 | (2 << 18L))), ((void *)0));
    X509_PUBKEY_free(xpk);
    CRYPTO_free(der, "providers/implementations/encode_decode/encode_key2any.c", 174);
    free_asn1_data(params_type, params);
    xpk = ((void *)0);
  }
  return xpk;
}

c_fn static int key_to_epki_der_priv_bio(BIO * out, const void * key, int key_nid, const char * pemname, key_to_paramstring_fn * p2s, OSSL_i2d_of_void_ctx * k2d, KEY2ANY_CTX * ctx) {
  int ret = 0;
  void * str = ((void *)0);
  int strtype = -1;
  X509_SIG * p8;
  if (!ctx->cipher_intent)
    return 0;
  if (p2s != ((void *)0) && !p2s(key, key_nid, ctx->save_parameters, &str, &strtype))
    return 0;
  p8 = key_to_encp8(key, key_nid, str, strtype, k2d, ctx);
  if (p8 != ((void *)0))
    ret = i2d_PKCS8_bio(out, p8);
  X509_SIG_free(p8);
  return ret;
}

c_fn static int key_to_epki_pem_priv_bio(BIO * out, const void * key, int key_nid, const char * pemname, key_to_paramstring_fn * p2s, OSSL_i2d_of_void_ctx * k2d, KEY2ANY_CTX * ctx) {
  int ret = 0;
  void * str = ((void *)0);
  int strtype = -1;
  X509_SIG * p8;
  if (!ctx->cipher_intent)
    return 0;
  if (p2s != ((void *)0) && !p2s(key, key_nid, ctx->save_parameters, &str, &strtype))
    return 0;
  p8 = key_to_encp8(key, key_nid, str, strtype, k2d, ctx);
  if (p8 != ((void *)0))
    ret = PEM_write_bio_PKCS8(out, p8);
  X509_SIG_free(p8);
  return ret;
}

c_fn static int key_to_pki_der_priv_bio(BIO * out, const void * key, int key_nid, const char * pemname, key_to_paramstring_fn * p2s, OSSL_i2d_of_void_ctx * k2d, KEY2ANY_CTX * ctx) {
  int ret = 0;
  void * str = ((void *)0);
  int strtype = -1;
  PKCS8_PRIV_KEY_INFO * p8info;
  if (ctx->cipher_intent)
    return key_to_epki_der_priv_bio(out, key, key_nid, pemname, p2s, k2d, ctx);
  if (p2s != ((void *)0) && !p2s(key, key_nid, ctx->save_parameters, &str, &strtype))
    return 0;
  p8info = key_to_p8info(key, key_nid, str, strtype, k2d, ctx);
  if (p8info != ((void *)0))
    ret = i2d_PKCS8_PRIV_KEY_INFO_bio(out, p8info);
  PKCS8_PRIV_KEY_INFO_free(p8info);
  return ret;
}

c_fn static int key_to_pki_pem_priv_bio(BIO * out, const void * key, int key_nid, const char * pemname, key_to_paramstring_fn * p2s, OSSL_i2d_of_void_ctx * k2d, KEY2ANY_CTX * ctx) {
  int ret = 0;
  void * str = ((void *)0);
  int strtype = -1;
  PKCS8_PRIV_KEY_INFO * p8info;
  if (ctx->cipher_intent)
    return key_to_epki_pem_priv_bio(out, key, key_nid, pemname, p2s, k2d, ctx);
  if (p2s != ((void *)0) && !p2s(key, key_nid, ctx->save_parameters, &str, &strtype))
    return 0;
  p8info = key_to_p8info(key, key_nid, str, strtype, k2d, ctx);
  if (p8info != ((void *)0))
    ret = PEM_write_bio_PKCS8_PRIV_KEY_INFO(out, p8info);
  PKCS8_PRIV_KEY_INFO_free(p8info);
  return ret;
}

c_fn static int key_to_spki_der_pub_bio(BIO * out, const void * key, int key_nid, const char * pemname, key_to_paramstring_fn * p2s, OSSL_i2d_of_void_ctx * k2d, KEY2ANY_CTX * ctx) {
  int ret = 0;
  void * str = ((void *)0);
  int strtype = -1;
  X509_PUBKEY * xpk = ((void *)0);
  if (p2s != ((void *)0) && !p2s(key, key_nid, ctx->save_parameters, &str, &strtype))
    return 0;
  xpk = key_to_pubkey(key, key_nid, str, strtype, k2d, ctx);
  if (xpk != ((void *)0))
    ret = i2d_X509_PUBKEY_bio(out, xpk);
  X509_PUBKEY_free(xpk);
  return ret;
}

c_fn static int key_to_spki_pem_pub_bio(BIO * out, const void * key, int key_nid, const char * pemname, key_to_paramstring_fn * p2s, OSSL_i2d_of_void_ctx * k2d, KEY2ANY_CTX * ctx) {
  int ret = 0;
  void * str = ((void *)0);
  int strtype = -1;
  X509_PUBKEY * xpk = ((void *)0);
  if (p2s != ((void *)0) && !p2s(key, key_nid, ctx->save_parameters, &str, &strtype))
    return 0;
  xpk = key_to_pubkey(key, key_nid, str, strtype, k2d, ctx);
  if (xpk != ((void *)0))
    ret = PEM_write_bio_X509_PUBKEY(out, xpk);
  X509_PUBKEY_free(xpk);
  return ret;
}

c_fn static int key_to_type_specific_der_bio(BIO * out, const void * key, int key_nid, const char * pemname, key_to_paramstring_fn * p2s, OSSL_i2d_of_void_ctx * k2d, KEY2ANY_CTX * ctx) {
  unsigned char * der = ((void *)0);
  int derlen;
  int ret;
  if ((derlen = k2d(key, &der, (void *)ctx)) <= 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 387, __func__), ERR_set_error)((57), ((57 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ret = BIO_write(out, der, derlen);
  CRYPTO_free(der, "providers/implementations/encode_decode/encode_key2any.c", 392);
  return ret > 0;
}

c_fn static int key_to_type_specific_pem_bio_cb(BIO * out, const void * key, int key_nid, const char * pemname, key_to_paramstring_fn * p2s, OSSL_i2d_of_void_ctx * k2d, KEY2ANY_CTX * ctx, pem_password_cb * cb, void * cbarg) {
  return PEM_ASN1_write_bio_ctx(k2d, (void *)ctx, pemname, out, key, ctx->cipher, ((void *)0), 0, cb, cbarg) > 0;
}

c_fn static int key_to_type_specific_pem_priv_bio(BIO * out, const void * key, int key_nid, const char * pemname, key_to_paramstring_fn * p2s, OSSL_i2d_of_void_ctx * k2d, KEY2ANY_CTX * ctx) {
  return key_to_type_specific_pem_bio_cb(out, key, key_nid, pemname, p2s, k2d, ctx, ossl_pw_pem_password, &ctx->pwdata);
}

c_fn static int key_to_type_specific_pem_pub_bio(BIO * out, const void * key, int key_nid, const char * pemname, key_to_paramstring_fn * p2s, OSSL_i2d_of_void_ctx * k2d, KEY2ANY_CTX * ctx) {
  return key_to_type_specific_pem_bio_cb(out, key, key_nid, pemname, p2s, k2d, ctx, ((void *)0), ((void *)0));
}

c_fn static int key_to_type_specific_pem_param_bio(BIO * out, const void * key, int key_nid, const char * pemname, key_to_paramstring_fn * p2s, OSSL_i2d_of_void_ctx * k2d, KEY2ANY_CTX * ctx) {
  return key_to_type_specific_pem_bio_cb(out, key, key_nid, pemname, p2s, k2d, ctx, ((void *)0), ((void *)0));
}

c_fn static int prepare_dh_params(const void * dh, int nid, int save, void * * pstr, int * pstrtype) {
  ASN1_STRING * params = ASN1_STRING_new();
  if (params == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 463, __func__), ERR_set_error)((57), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (nid == 920)
    params->length = i2d_DHxparams(dh, &params->data);
  else
    params->length = i2d_DHparams(dh, &params->data);
  if (params->length <= 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 473, __func__), ERR_set_error)((57), ((13 | (2 << 18L))), ((void *)0));
    ASN1_STRING_free(params);
    return 0;
  }
  params->type = 16;
  *pstr = params;
  *pstrtype = 16;
  return 1;
}

c_fn static int dh_spki_pub_to_der(const void * dh, unsigned char * * pder, void * ctx) {
  const BIGNUM * bn = ((void *)0);
  ASN1_INTEGER * pub_key = ((void *)0);
  int ret;
  if ((bn = DH_get0_pub_key(dh)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 492, __func__), ERR_set_error)((57), (220), ((void *)0));
    return 0;
  }
  if ((pub_key = BN_to_ASN1_INTEGER(bn, ((void *)0))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 496, __func__), ERR_set_error)((57), (160), ((void *)0));
    return 0;
  }
  ret = i2d_ASN1_INTEGER(pub_key, pder);
  ASN1_STRING_clear_free(pub_key);
  return ret;
}

c_fn static int dh_pki_priv_to_der(const void * dh, unsigned char * * pder, void * ctx) {
  const BIGNUM * bn = ((void *)0);
  ASN1_INTEGER * priv_key = ((void *)0);
  int ret;
  if ((bn = DH_get0_priv_key(dh)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 514, __func__), ERR_set_error)((57), (221), ((void *)0));
    return 0;
  }
  if ((priv_key = BN_to_ASN1_INTEGER(bn, ((void *)0))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 518, __func__), ERR_set_error)((57), (160), ((void *)0));
    return 0;
  }
  ret = i2d_ASN1_INTEGER(priv_key, pder);
  ASN1_STRING_clear_free(priv_key);
  return ret;
}

c_fn static int dh_type_specific_params_to_der(const void * dh, unsigned char * * pder, void * ctx) {
  if (DH_test_flags(dh, 4096))
    return i2d_DHxparams(dh, pder);
  return i2d_DHparams(dh, pder);
}

c_fn static int dh_check_key_type(const void * dh, int expected_type) {
  int type = DH_test_flags(dh, 4096) ? 920 : 28;
  return type == expected_type;
}

c_fn static int encode_dsa_params(const void * dsa, int nid, void * * pstr, int * pstrtype) {
  ASN1_STRING * params = ASN1_STRING_new();
  if (params == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 568, __func__), ERR_set_error)((57), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  params->length = i2d_DSAparams(dsa, &params->data);
  if (params->length <= 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 575, __func__), ERR_set_error)((57), ((13 | (2 << 18L))), ((void *)0));
    ASN1_STRING_free(params);
    return 0;
  }
  *pstrtype = 16;
  *pstr = params;
  return 1;
}

c_fn static int prepare_dsa_params(const void * dsa, int nid, int save, void * * pstr, int * pstrtype) {
  const BIGNUM * p = DSA_get0_p(dsa);
  const BIGNUM * q = DSA_get0_q(dsa);
  const BIGNUM * g = DSA_get0_g(dsa);
  if (save && p != ((void *)0) && q != ((void *)0) && g != ((void *)0))
    return encode_dsa_params(dsa, nid, pstr, pstrtype);
  *pstr = ((void *)0);
  *pstrtype = -1;
  return 1;
}

c_fn static int dsa_spki_pub_to_der(const void * dsa, unsigned char * * pder, void * ctx) {
  const BIGNUM * bn = ((void *)0);
  ASN1_INTEGER * pub_key = ((void *)0);
  int ret;
  if ((bn = DSA_get0_pub_key(dsa)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 608, __func__), ERR_set_error)((57), (220), ((void *)0));
    return 0;
  }
  if ((pub_key = BN_to_ASN1_INTEGER(bn, ((void *)0))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 612, __func__), ERR_set_error)((57), (160), ((void *)0));
    return 0;
  }
  ret = i2d_ASN1_INTEGER(pub_key, pder);
  ASN1_STRING_clear_free(pub_key);
  return ret;
}

c_fn static int dsa_pki_priv_to_der(const void * dsa, unsigned char * * pder, void * ctx) {
  const BIGNUM * bn = ((void *)0);
  ASN1_INTEGER * priv_key = ((void *)0);
  int ret;
  if ((bn = DSA_get0_priv_key(dsa)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 630, __func__), ERR_set_error)((57), (221), ((void *)0));
    return 0;
  }
  if ((priv_key = BN_to_ASN1_INTEGER(bn, ((void *)0))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 634, __func__), ERR_set_error)((57), (160), ((void *)0));
    return 0;
  }
  ret = i2d_ASN1_INTEGER(priv_key, pder);
  ASN1_STRING_clear_free(priv_key);
  return ret;
}

c_fn static int dsa_prv_k2d(const void * key, unsigned char * * pder, void * ctx) {
  return i2d_DSAPrivateKey(key, pder);
}

c_fn static int dsa_pub_k2d(const void * key, unsigned char * * pder, void * ctx) {
  return i2d_DSAPublicKey(key, pder);
}

c_fn static int dsa_param_k2d(const void * key, unsigned char * * pder, void * ctx) {
  return i2d_DSAparams(key, pder);
}

c_fn static int prepare_ec_explicit_params(const void * eckey, void * * pstr, int * pstrtype) {
  ASN1_STRING * params = ASN1_STRING_new();
  if (params == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 669, __func__), ERR_set_error)((57), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  params->length = i2d_ECParameters(eckey, &params->data);
  if (params->length <= 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 675, __func__), ERR_set_error)((57), ((13 | (2 << 18L))), ((void *)0));
    ASN1_STRING_free(params);
    return 0;
  }
  *pstrtype = 16;
  *pstr = params;
  return 1;
}

c_fn static int prepare_ec_params(const void * eckey, int nid, int save, void * * pstr, int * pstrtype) {
  int curve_nid;
  const EC_GROUP * group = EC_KEY_get0_group(eckey);
  ASN1_OBJECT * params = ((void *)0);
  if (group == ((void *)0))
    return 0;
  curve_nid = EC_GROUP_get_curve_name(group);
  if (curve_nid != 0) {
    params = OBJ_nid2obj(curve_nid);
    if (params == ((void *)0))
      return 0;
  }
  if (curve_nid != 0 && (EC_GROUP_get_asn1_flag(group) & 1)) {
    if (OBJ_length(params) == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 710, __func__), ERR_set_error)((57), (209), ((void *)0));
      ASN1_OBJECT_free(params);
      return 0;
    }
    *pstr = params;
    *pstrtype = 6;
    return 1;
  } else {
    return prepare_ec_explicit_params(eckey, pstr, pstrtype);
  }
}

c_fn static int ec_spki_pub_to_der(const void * eckey, unsigned char * * pder, void * ctx) {
  if (EC_KEY_get0_public_key(eckey) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 727, __func__), ERR_set_error)((57), (220), ((void *)0));
    return 0;
  }
  return i2o_ECPublicKey(eckey, pder);
}

c_fn static int ec_pki_priv_to_der(const void * veckey, unsigned char * * pder, void * ctx) {
  EC_KEY * eckey = (EC_KEY *)veckey;
  unsigned int old_flags;
  int ret = 0;
  old_flags = EC_KEY_get_enc_flags(eckey);
  EC_KEY_set_enc_flags(eckey, old_flags | 1);
  ret = i2d_ECPrivateKey(eckey, pder);
  EC_KEY_set_enc_flags(eckey, old_flags);
  return ret;
}

c_fn static int ec_param_k2d(const void * key, unsigned char * * pder, void * ctx) {
  return i2d_ECParameters(key, pder);
}

c_fn static int ec_prv_k2d(const void * key, unsigned char * * pder, void * ctx) {
  return i2d_ECPrivateKey(key, pder);
}

c_fn static int ecx_spki_pub_to_der(const void * vecxkey, unsigned char * * pder, void * ctx) {
  const ECX_KEY * ecxkey = vecxkey;
  unsigned char * keyblob;
  if (ecxkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 793, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  keyblob = CRYPTO_memdup((ecxkey->pubkey), ecxkey->keylen, "providers/implementations/encode_decode/encode_key2any.c", 797);
  if (keyblob == ((void *)0))
    return 0;
  *pder = keyblob;
  return (int)ecxkey->keylen;
}

c_fn static int ecx_pki_priv_to_der(const void * vecxkey, unsigned char * * pder, void * ctx) {
  const ECX_KEY * ecxkey = vecxkey;
  ASN1_OCTET_STRING oct;
  int keybloblen;
  if (ecxkey == ((void *)0) || ecxkey->privkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 813, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  oct.data = ecxkey->privkey;
  oct.length = (int)ecxkey->keylen;
  oct.flags = 0;
  keybloblen = i2d_ASN1_OCTET_STRING(&oct, pder);
  if (keybloblen < 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 823, __func__), ERR_set_error)((57), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return keybloblen;
}

c_fn static int ml_dsa_spki_pub_to_der(const void * vkey, unsigned char * * pder, void * ctx) {
  return ossl_ml_dsa_i2d_pubkey(vkey, pder);
}

c_fn static int ml_dsa_pki_priv_to_der(const void * vkey, unsigned char * * pder, void * vctx) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_ml_dsa_i2d_prvkey(vkey, pder, ctx->provctx, ctx->output_formats);
}

c_fn static int ml_kem_spki_pub_to_der(const void * vkey, unsigned char * * pder, void * ctx) {
  return ossl_ml_kem_i2d_pubkey(vkey, pder);
}

c_fn static int ml_kem_pki_priv_to_der(const void * vkey, unsigned char * * pder, void * vctx) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_ml_kem_i2d_prvkey(vkey, pder, ctx->provctx, ctx->output_formats);
}

c_fn static int prepare_rsa_params(const void * rsa, int nid, int save, void * * pstr, int * pstrtype) {
  const RSA_PSS_PARAMS_30 * pss = ossl_rsa_get0_pss_params_30((RSA *)rsa);
  *pstr = ((void *)0);
  switch (RSA_test_flags(rsa, 61440)) {
  case 0:
    *pstrtype = 5;
  return 1;
  case 4096:
    if (ossl_rsa_pss_params_30_is_unrestricted(pss)) {
      *pstrtype = -1;
      return 1;
    } else {
      ASN1_STRING * astr = ((void *)0);
      WPACKET pkt;
      unsigned char * str = ((void *)0);
      size_t str_sz = 0;
      int i;
      for (i = 0; i < 2; i++) {
        switch (i) {
        case 0:
          if (!WPACKET_init_null_der(&pkt))
            goto err;
        break;
        case 1:
          if ((str = CRYPTO_malloc(str_sz, "providers/implementations/encode_decode/encode_key2any.c", 948)) == ((void *)0) || !WPACKET_init_der(&pkt, str, str_sz)) {
            WPACKET_cleanup(&pkt);
            goto err;
          }
        break;
        }
        if (!ossl_DER_w_RSASSA_PSS_params(&pkt, -1, pss) || !WPACKET_finish(&pkt) || !WPACKET_get_total_written(&pkt, &str_sz)) {
          WPACKET_cleanup(&pkt);
          goto err;
        }
        WPACKET_cleanup(&pkt);
        if (str_sz == 0)
          break;
      }
      if ((astr = ASN1_STRING_new()) == ((void *)0))
        goto err;
      *pstrtype = 16;
      ASN1_STRING_set0(astr, str, (int)str_sz);
      *pstr = astr;
      return 1;
      err:
      CRYPTO_free(str, "providers/implementations/encode_decode/encode_key2any.c", 981);
      return 0;
    }
  }
  return 0;
}

c_fn static int rsa_prv_k2d(const void * key, unsigned char * * pder, void * ctx) {
  return i2d_RSAPrivateKey(key, pder);
}

c_fn static int rsa_pub_k2d(const void * key, unsigned char * * pder, void * ctx) {
  return i2d_RSAPublicKey(key, pder);
}

c_fn static int rsa_check_key_type(const void * rsa, int expected_type) {
  switch (RSA_test_flags(rsa, 61440)) {
  case 0:
    return expected_type == 6;
  case 4096:
    return expected_type == 912;
  }
  return 0;
}

c_fn static int slh_dsa_spki_pub_to_der(const void * vkey, unsigned char * * pder, void * ctx) {
  const SLH_DSA_KEY * key = vkey;
  uint8_t * key_blob;
  size_t key_len;
  if (key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1035, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  key_len = ossl_slh_dsa_key_get_pub_len(key);
  key_blob = CRYPTO_memdup((ossl_slh_dsa_key_get_pub(key)), key_len, "providers/implementations/encode_decode/encode_key2any.c", 1039);
  if (key_blob == ((void *)0))
    return 0;
  *pder = key_blob;
  return (int)key_len;
}

c_fn static int slh_dsa_pki_priv_to_der(const void * vkey, unsigned char * * pder, void * ctx) {
  const SLH_DSA_KEY * key = vkey;
  size_t len;
  if (ossl_slh_dsa_key_get_priv(key) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1054, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  len = ossl_slh_dsa_key_get_priv_len(key);
  if (pder != ((void *)0) && ((*pder = CRYPTO_memdup((ossl_slh_dsa_key_get_priv(key)), len, "providers/implementations/encode_decode/encode_key2any.c", 1060)) == ((void *)0)))
    return 0;
  return (int)len;
}

c_proto static void * key2any_newctx(void * arg0);

c_proto static void key2any_freectx(void * arg0);

c_fn static void * key2any_newctx(void * provctx) {
  KEY2ANY_CTX * ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/encode_decode/encode_key2any.c", 1128);
  if (ctx != ((void *)0)) {
    ctx->provctx = provctx;
    ctx->save_parameters = 1;
  }
  return ctx;
}

c_fn static void key2any_freectx(void * vctx) {
  KEY2ANY_CTX * ctx = vctx;
  ossl_pw_clear_passphrase_data(&ctx->pwdata);
  EVP_CIPHER_free(ctx->cipher);
  CRYPTO_free(ctx->output_formats, "providers/implementations/encode_decode/encode_key2any.c", 1144);
  CRYPTO_free(ctx, "providers/implementations/encode_decode/encode_key2any.c", 1145);
}

c_fn static const OSSL_PARAM * key2any_settable_ctx_params(void * provctx) {
  return key2any_set_ctx_params_list;
}

c_fn static int key2any_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  struct key2any_set_ctx_params_st p;
  if (ctx == ((void *)0) || !key2any_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.cipher != ((void *)0)) {
    const char * ciphername = ((void *)0);
    const char * props = ((void *)0);
    OSSL_LIB_CTX * libctx;
    if (!OSSL_PARAM_get_utf8_string_ptr(p.cipher, &ciphername))
      return 0;
    if (p.propq != ((void *)0) && !OSSL_PARAM_get_utf8_string_ptr(p.propq, &props))
      return 0;
    libctx = ossl_prov_ctx_get0_libctx(ctx->provctx);
    EVP_CIPHER_free(ctx->cipher);
    ctx->cipher = ((void *)0);
    ctx->cipher_intent = ciphername != ((void *)0);
    if (ciphername != ((void *)0) && ((ctx->cipher = EVP_CIPHER_fetch(libctx, ciphername, props)) == ((void *)0)))
      return 0;
  }
  if (p.svprm != ((void *)0) && !OSSL_PARAM_get_int(p.svprm, &ctx->save_parameters))
    return 0;
  if (p.output_formats != ((void *)0)) {
    char * val = ((void *)0);
    if (!OSSL_PARAM_get_utf8_string(p.output_formats, &val, 0))
      return 0;
    CRYPTO_free(ctx->output_formats, "providers/implementations/encode_decode/encode_key2any.c", 1188);
    if (*val != '\x00') {
      ctx->output_formats = val;
    } else {
      CRYPTO_free(val, "providers/implementations/encode_decode/encode_key2any.c", 1192);
      ctx->output_formats = ((void *)0);
    }
  }
  return 1;
}

c_fn static int key2any_check_selection(int selection, int selection_mask) {
  int checks[3] = { 1, 2, (4 | 128) };
  size_t i;
  if (selection == 0)
    return 1;
  for (i = 0; i < ((sizeof((checks))) / (sizeof(((checks)[0])))); i++) {
    int check1 = (selection & checks[i]) != 0;
    int check2 = (selection_mask & checks[i]) != 0;
    if (check1)
      return check2;
  }
  return 0;
}

c_fn static int key2any_encode(KEY2ANY_CTX * ctx, OSSL_CORE_BIO * cout, const void * key, int type, const char * pemname, check_key_type_fn * checker, key_to_der_fn * writer, OSSL_PASSPHRASE_CALLBACK * pwcb, void * pwcbarg, key_to_paramstring_fn * key2paramstring, OSSL_i2d_of_void_ctx * key2der) {
  int ret = 0;
  if (key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1244, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  } else
    if (writer != ((void *)0) && (checker == ((void *)0) || checker(key, type))) {
      BIO * out = ossl_bio_new_from_core_bio(ctx->provctx, cout);
      if (out != ((void *)0) && (pwcb == ((void *)0) || ossl_pw_set_ossl_passphrase_cb(&ctx->pwdata, pwcb, pwcbarg)))
        ret = writer(out, key, type, pemname, key2paramstring, key2der, ctx);
      BIO_free(out);
    } else {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1256, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    }
  return ret;
}

c_proto static void * rsa_to_type_specific_keypair_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsa_to_type_specific_keypair_der_free_object(void * arg0);

c_proto static int rsa_to_type_specific_keypair_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsa_to_type_specific_keypair_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsa_to_type_specific_keypair_der_free_object(void * key) {
  ossl_prov_free_key(ossl_rsa_keymgmt_functions, key);
}

c_fn static int rsa_to_type_specific_keypair_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | 2));
}

c_fn static int rsa_to_type_specific_keypair_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1499, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PRIVATE KEY", rsa_check_key_type, key_to_type_specific_der_bio, cb, cbarg, prepare_rsa_params, rsa_prv_k2d);
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PUBLIC KEY", rsa_check_key_type, key_to_type_specific_der_bio, cb, cbarg, prepare_rsa_params, rsa_pub_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1499, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsa_to_type_specific_keypair_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsa_to_type_specific_keypair_der_does_selection }, { 20, (void (*)(void))rsa_to_type_specific_keypair_der_import_object }, { 21, (void (*)(void))rsa_to_type_specific_keypair_der_free_object }, { 11, (void (*)(void))rsa_to_type_specific_keypair_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * dh_to_type_specific_params_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dh_to_type_specific_params_der_free_object(void * arg0);

c_proto static int dh_to_type_specific_params_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dh_to_type_specific_params_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dh_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dh_to_type_specific_params_der_free_object(void * key) {
  ossl_prov_free_key(ossl_dh_keymgmt_functions, key);
}

c_fn static int dh_to_type_specific_params_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (4 | 128));
}

c_fn static int dh_to_type_specific_params_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1501, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 28, "DH PARAMETERS", dh_check_key_type, key_to_type_specific_der_bio, ((void *)0), ((void *)0), ((void *)0), dh_type_specific_params_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1501, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dh_to_type_specific_params_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dh_to_type_specific_params_der_does_selection }, { 20, (void (*)(void))dh_to_type_specific_params_der_import_object }, { 21, (void (*)(void))dh_to_type_specific_params_der_free_object }, { 11, (void (*)(void))dh_to_type_specific_params_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * dhx_to_type_specific_params_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dhx_to_type_specific_params_der_free_object(void * arg0);

c_proto static int dhx_to_type_specific_params_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dhx_to_type_specific_params_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dhx_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dhx_to_type_specific_params_der_free_object(void * key) {
  ossl_prov_free_key(ossl_dhx_keymgmt_functions, key);
}

c_fn static int dhx_to_type_specific_params_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (4 | 128));
}

c_fn static int dhx_to_type_specific_params_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1502, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 920, "X9.42 DH PARAMETERS", dh_check_key_type, key_to_type_specific_der_bio, ((void *)0), ((void *)0), ((void *)0), dh_type_specific_params_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1502, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dhx_to_type_specific_params_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dhx_to_type_specific_params_der_does_selection }, { 20, (void (*)(void))dhx_to_type_specific_params_der_import_object }, { 21, (void (*)(void))dhx_to_type_specific_params_der_free_object }, { 11, (void (*)(void))dhx_to_type_specific_params_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * dsa_to_type_specific_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dsa_to_type_specific_der_free_object(void * arg0);

c_proto static int dsa_to_type_specific_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dsa_to_type_specific_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dsa_to_type_specific_der_free_object(void * key) {
  ossl_prov_free_key(ossl_dsa_keymgmt_functions, key);
}

c_fn static int dsa_to_type_specific_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, ((1 | 2) | (4 | 128)));
}

c_fn static int dsa_to_type_specific_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1505, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PRIVATE KEY", ((void *)0), key_to_type_specific_der_bio, cb, cbarg, prepare_dsa_params, dsa_prv_k2d);
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PUBLIC KEY", ((void *)0), key_to_type_specific_der_bio, cb, cbarg, prepare_dsa_params, dsa_pub_k2d);
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PARAMETERS", ((void *)0), key_to_type_specific_der_bio, ((void *)0), ((void *)0), ((void *)0), dsa_param_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1505, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dsa_to_type_specific_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dsa_to_type_specific_der_does_selection }, { 20, (void (*)(void))dsa_to_type_specific_der_import_object }, { 21, (void (*)(void))dsa_to_type_specific_der_free_object }, { 11, (void (*)(void))dsa_to_type_specific_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ec_to_type_specific_no_pub_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ec_to_type_specific_no_pub_der_free_object(void * arg0);

c_proto static int ec_to_type_specific_no_pub_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ec_to_type_specific_no_pub_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ec_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ec_to_type_specific_no_pub_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ec_keymgmt_functions, key);
}

c_fn static int ec_to_type_specific_no_pub_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | (4 | 128)));
}

c_fn static int ec_to_type_specific_no_pub_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1508, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PRIVATE KEY", ((void *)0), key_to_type_specific_der_bio, cb, cbarg, prepare_ec_params, ec_prv_k2d);
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PARAMETERS", ((void *)0), key_to_type_specific_der_bio, ((void *)0), ((void *)0), ((void *)0), ec_param_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1508, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ec_to_type_specific_no_pub_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ec_to_type_specific_no_pub_der_does_selection }, { 20, (void (*)(void))ec_to_type_specific_no_pub_der_import_object }, { 21, (void (*)(void))ec_to_type_specific_no_pub_der_free_object }, { 11, (void (*)(void))ec_to_type_specific_no_pub_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * sm2_to_type_specific_no_pub_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void sm2_to_type_specific_no_pub_der_free_object(void * arg0);

c_proto static int sm2_to_type_specific_no_pub_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * sm2_to_type_specific_no_pub_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_sm2_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void sm2_to_type_specific_no_pub_der_free_object(void * key) {
  ossl_prov_free_key(ossl_sm2_keymgmt_functions, key);
}

c_fn static int sm2_to_type_specific_no_pub_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | (4 | 128)));
}

c_fn static int sm2_to_type_specific_no_pub_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1510, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "SM2 PRIVATE KEY", ((void *)0), key_to_type_specific_der_bio, cb, cbarg, prepare_ec_params, ec_prv_k2d);
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 408, "SM2 PARAMETERS", ((void *)0), key_to_type_specific_der_bio, ((void *)0), ((void *)0), ((void *)0), ec_param_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1510, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_sm2_to_type_specific_no_pub_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))sm2_to_type_specific_no_pub_der_does_selection }, { 20, (void (*)(void))sm2_to_type_specific_no_pub_der_import_object }, { 21, (void (*)(void))sm2_to_type_specific_no_pub_der_free_object }, { 11, (void (*)(void))sm2_to_type_specific_no_pub_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsa_to_type_specific_keypair_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsa_to_type_specific_keypair_pem_free_object(void * arg0);

c_proto static int rsa_to_type_specific_keypair_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsa_to_type_specific_keypair_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsa_to_type_specific_keypair_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_rsa_keymgmt_functions, key);
}

c_fn static int rsa_to_type_specific_keypair_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | 2));
}

c_fn static int rsa_to_type_specific_keypair_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1518, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PRIVATE KEY", rsa_check_key_type, key_to_type_specific_pem_priv_bio, cb, cbarg, prepare_rsa_params, rsa_prv_k2d);
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PUBLIC KEY", rsa_check_key_type, key_to_type_specific_pem_pub_bio, cb, cbarg, prepare_rsa_params, rsa_pub_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1518, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsa_to_type_specific_keypair_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsa_to_type_specific_keypair_pem_does_selection }, { 20, (void (*)(void))rsa_to_type_specific_keypair_pem_import_object }, { 21, (void (*)(void))rsa_to_type_specific_keypair_pem_free_object }, { 11, (void (*)(void))rsa_to_type_specific_keypair_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * dh_to_type_specific_params_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dh_to_type_specific_params_pem_free_object(void * arg0);

c_proto static int dh_to_type_specific_params_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dh_to_type_specific_params_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dh_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dh_to_type_specific_params_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_dh_keymgmt_functions, key);
}

c_fn static int dh_to_type_specific_params_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (4 | 128));
}

c_fn static int dh_to_type_specific_params_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1520, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 28, "DH PARAMETERS", dh_check_key_type, key_to_type_specific_pem_param_bio, ((void *)0), ((void *)0), ((void *)0), dh_type_specific_params_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1520, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dh_to_type_specific_params_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dh_to_type_specific_params_pem_does_selection }, { 20, (void (*)(void))dh_to_type_specific_params_pem_import_object }, { 21, (void (*)(void))dh_to_type_specific_params_pem_free_object }, { 11, (void (*)(void))dh_to_type_specific_params_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * dhx_to_type_specific_params_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dhx_to_type_specific_params_pem_free_object(void * arg0);

c_proto static int dhx_to_type_specific_params_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dhx_to_type_specific_params_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dhx_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dhx_to_type_specific_params_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_dhx_keymgmt_functions, key);
}

c_fn static int dhx_to_type_specific_params_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (4 | 128));
}

c_fn static int dhx_to_type_specific_params_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1521, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 920, "X9.42 DH PARAMETERS", dh_check_key_type, key_to_type_specific_pem_param_bio, ((void *)0), ((void *)0), ((void *)0), dh_type_specific_params_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1521, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dhx_to_type_specific_params_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dhx_to_type_specific_params_pem_does_selection }, { 20, (void (*)(void))dhx_to_type_specific_params_pem_import_object }, { 21, (void (*)(void))dhx_to_type_specific_params_pem_free_object }, { 11, (void (*)(void))dhx_to_type_specific_params_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * dsa_to_type_specific_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dsa_to_type_specific_pem_free_object(void * arg0);

c_proto static int dsa_to_type_specific_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dsa_to_type_specific_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dsa_to_type_specific_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_dsa_keymgmt_functions, key);
}

c_fn static int dsa_to_type_specific_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, ((1 | 2) | (4 | 128)));
}

c_fn static int dsa_to_type_specific_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1524, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PRIVATE KEY", ((void *)0), key_to_type_specific_pem_priv_bio, cb, cbarg, prepare_dsa_params, dsa_prv_k2d);
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PUBLIC KEY", ((void *)0), key_to_type_specific_pem_pub_bio, cb, cbarg, prepare_dsa_params, dsa_pub_k2d);
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PARAMETERS", ((void *)0), key_to_type_specific_pem_param_bio, ((void *)0), ((void *)0), ((void *)0), dsa_param_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1524, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dsa_to_type_specific_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dsa_to_type_specific_pem_does_selection }, { 20, (void (*)(void))dsa_to_type_specific_pem_import_object }, { 21, (void (*)(void))dsa_to_type_specific_pem_free_object }, { 11, (void (*)(void))dsa_to_type_specific_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ec_to_type_specific_no_pub_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ec_to_type_specific_no_pub_pem_free_object(void * arg0);

c_proto static int ec_to_type_specific_no_pub_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ec_to_type_specific_no_pub_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ec_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ec_to_type_specific_no_pub_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ec_keymgmt_functions, key);
}

c_fn static int ec_to_type_specific_no_pub_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | (4 | 128)));
}

c_fn static int ec_to_type_specific_no_pub_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1527, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PRIVATE KEY", ((void *)0), key_to_type_specific_pem_priv_bio, cb, cbarg, prepare_ec_params, ec_prv_k2d);
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PARAMETERS", ((void *)0), key_to_type_specific_pem_param_bio, ((void *)0), ((void *)0), ((void *)0), ec_param_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1527, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ec_to_type_specific_no_pub_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ec_to_type_specific_no_pub_pem_does_selection }, { 20, (void (*)(void))ec_to_type_specific_no_pub_pem_import_object }, { 21, (void (*)(void))ec_to_type_specific_no_pub_pem_free_object }, { 11, (void (*)(void))ec_to_type_specific_no_pub_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * sm2_to_type_specific_no_pub_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void sm2_to_type_specific_no_pub_pem_free_object(void * arg0);

c_proto static int sm2_to_type_specific_no_pub_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * sm2_to_type_specific_no_pub_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_sm2_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void sm2_to_type_specific_no_pub_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_sm2_keymgmt_functions, key);
}

c_fn static int sm2_to_type_specific_no_pub_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | (4 | 128)));
}

c_fn static int sm2_to_type_specific_no_pub_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1529, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "SM2 PRIVATE KEY", ((void *)0), key_to_type_specific_pem_priv_bio, cb, cbarg, prepare_ec_params, ec_prv_k2d);
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 408, "SM2 PARAMETERS", ((void *)0), key_to_type_specific_pem_param_bio, ((void *)0), ((void *)0), ((void *)0), ec_param_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1529, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_sm2_to_type_specific_no_pub_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))sm2_to_type_specific_no_pub_pem_does_selection }, { 20, (void (*)(void))sm2_to_type_specific_no_pub_pem_import_object }, { 21, (void (*)(void))sm2_to_type_specific_no_pub_pem_free_object }, { 11, (void (*)(void))sm2_to_type_specific_no_pub_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsa_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsa_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int rsa_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsa_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsa_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_rsa_keymgmt_functions, key);
}

c_fn static int rsa_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int rsa_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1541, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PRIVATE KEY", rsa_check_key_type, key_to_epki_der_priv_bio, cb, cbarg, prepare_rsa_params, rsa_prv_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1541, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsa_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsa_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))rsa_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))rsa_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))rsa_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsa_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsa_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int rsa_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsa_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsa_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_rsa_keymgmt_functions, key);
}

c_fn static int rsa_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int rsa_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1542, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PRIVATE KEY", rsa_check_key_type, key_to_epki_pem_priv_bio, cb, cbarg, prepare_rsa_params, rsa_prv_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1542, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsa_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsa_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))rsa_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))rsa_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))rsa_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsa_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsa_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int rsa_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsa_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsa_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_rsa_keymgmt_functions, key);
}

c_fn static int rsa_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int rsa_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1543, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PRIVATE KEY", rsa_check_key_type, key_to_pki_der_priv_bio, cb, cbarg, prepare_rsa_params, rsa_prv_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1543, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsa_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsa_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))rsa_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))rsa_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))rsa_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsa_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsa_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int rsa_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsa_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsa_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_rsa_keymgmt_functions, key);
}

c_fn static int rsa_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int rsa_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1544, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PRIVATE KEY", rsa_check_key_type, key_to_pki_pem_priv_bio, cb, cbarg, prepare_rsa_params, rsa_prv_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1544, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsa_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsa_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))rsa_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))rsa_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))rsa_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsa_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsa_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int rsa_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsa_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsa_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_rsa_keymgmt_functions, key);
}

c_fn static int rsa_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int rsa_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1545, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PUBLIC KEY", rsa_check_key_type, key_to_spki_der_pub_bio, cb, cbarg, prepare_rsa_params, rsa_pub_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1545, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsa_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsa_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))rsa_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))rsa_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))rsa_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsa_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsa_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int rsa_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsa_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsa_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_rsa_keymgmt_functions, key);
}

c_fn static int rsa_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int rsa_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1546, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PUBLIC KEY", rsa_check_key_type, key_to_spki_pem_pub_bio, cb, cbarg, prepare_rsa_params, rsa_pub_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1546, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsa_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsa_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))rsa_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))rsa_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))rsa_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsapss_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsapss_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int rsapss_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsapss_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsapss_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsapss_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_rsapss_keymgmt_functions, key);
}

c_fn static int rsapss_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int rsapss_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1547, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 912, "RSA-PSS PRIVATE KEY", rsa_check_key_type, key_to_epki_der_priv_bio, cb, cbarg, prepare_rsa_params, rsa_prv_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1547, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsapss_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsapss_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))rsapss_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))rsapss_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))rsapss_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsapss_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsapss_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int rsapss_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsapss_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsapss_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsapss_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_rsapss_keymgmt_functions, key);
}

c_fn static int rsapss_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int rsapss_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1548, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 912, "RSA-PSS PRIVATE KEY", rsa_check_key_type, key_to_epki_pem_priv_bio, cb, cbarg, prepare_rsa_params, rsa_prv_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1548, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsapss_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsapss_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))rsapss_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))rsapss_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))rsapss_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsapss_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsapss_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int rsapss_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsapss_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsapss_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsapss_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_rsapss_keymgmt_functions, key);
}

c_fn static int rsapss_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int rsapss_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1549, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 912, "RSA-PSS PRIVATE KEY", rsa_check_key_type, key_to_pki_der_priv_bio, cb, cbarg, prepare_rsa_params, rsa_prv_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1549, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsapss_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsapss_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))rsapss_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))rsapss_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))rsapss_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsapss_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsapss_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int rsapss_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsapss_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsapss_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsapss_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_rsapss_keymgmt_functions, key);
}

c_fn static int rsapss_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int rsapss_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1550, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 912, "RSA-PSS PRIVATE KEY", rsa_check_key_type, key_to_pki_pem_priv_bio, cb, cbarg, prepare_rsa_params, rsa_prv_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1550, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsapss_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsapss_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))rsapss_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))rsapss_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))rsapss_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsapss_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsapss_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int rsapss_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsapss_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsapss_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsapss_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_rsapss_keymgmt_functions, key);
}

c_fn static int rsapss_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int rsapss_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1551, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 912, "RSA-PSS PUBLIC KEY", rsa_check_key_type, key_to_spki_der_pub_bio, cb, cbarg, prepare_rsa_params, rsa_pub_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1551, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsapss_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsapss_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))rsapss_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))rsapss_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))rsapss_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsapss_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsapss_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int rsapss_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsapss_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsapss_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsapss_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_rsapss_keymgmt_functions, key);
}

c_fn static int rsapss_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int rsapss_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1552, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 912, "RSA-PSS PUBLIC KEY", rsa_check_key_type, key_to_spki_pem_pub_bio, cb, cbarg, prepare_rsa_params, rsa_pub_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1552, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsapss_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsapss_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))rsapss_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))rsapss_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))rsapss_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * dh_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dh_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int dh_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dh_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dh_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dh_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_dh_keymgmt_functions, key);
}

c_fn static int dh_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int dh_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1554, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 28, "DH PRIVATE KEY", dh_check_key_type, key_to_epki_der_priv_bio, cb, cbarg, prepare_dh_params, dh_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1554, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dh_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dh_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))dh_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))dh_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))dh_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * dh_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dh_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int dh_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dh_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dh_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dh_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_dh_keymgmt_functions, key);
}

c_fn static int dh_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int dh_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1555, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 28, "DH PRIVATE KEY", dh_check_key_type, key_to_epki_pem_priv_bio, cb, cbarg, prepare_dh_params, dh_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1555, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dh_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dh_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))dh_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))dh_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))dh_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * dh_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dh_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int dh_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dh_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dh_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dh_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_dh_keymgmt_functions, key);
}

c_fn static int dh_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int dh_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1556, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 28, "DH PRIVATE KEY", dh_check_key_type, key_to_pki_der_priv_bio, cb, cbarg, prepare_dh_params, dh_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1556, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dh_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dh_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))dh_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))dh_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))dh_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * dh_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dh_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int dh_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dh_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dh_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dh_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_dh_keymgmt_functions, key);
}

c_fn static int dh_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int dh_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1557, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 28, "DH PRIVATE KEY", dh_check_key_type, key_to_pki_pem_priv_bio, cb, cbarg, prepare_dh_params, dh_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1557, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dh_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dh_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))dh_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))dh_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))dh_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * dh_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dh_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int dh_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dh_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dh_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dh_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_dh_keymgmt_functions, key);
}

c_fn static int dh_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int dh_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1558, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 28, "DH PUBLIC KEY", dh_check_key_type, key_to_spki_der_pub_bio, cb, cbarg, prepare_dh_params, dh_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1558, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dh_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dh_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))dh_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))dh_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))dh_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * dh_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dh_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int dh_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dh_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dh_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dh_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_dh_keymgmt_functions, key);
}

c_fn static int dh_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int dh_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1559, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 28, "DH PUBLIC KEY", dh_check_key_type, key_to_spki_pem_pub_bio, cb, cbarg, prepare_dh_params, dh_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1559, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dh_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dh_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))dh_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))dh_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))dh_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * dhx_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dhx_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int dhx_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dhx_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dhx_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dhx_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_dhx_keymgmt_functions, key);
}

c_fn static int dhx_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int dhx_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1560, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 920, "X9.42 DH PRIVATE KEY", dh_check_key_type, key_to_epki_der_priv_bio, cb, cbarg, prepare_dh_params, dh_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1560, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dhx_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dhx_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))dhx_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))dhx_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))dhx_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * dhx_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dhx_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int dhx_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dhx_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dhx_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dhx_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_dhx_keymgmt_functions, key);
}

c_fn static int dhx_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int dhx_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1561, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 920, "X9.42 DH PRIVATE KEY", dh_check_key_type, key_to_epki_pem_priv_bio, cb, cbarg, prepare_dh_params, dh_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1561, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dhx_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dhx_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))dhx_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))dhx_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))dhx_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * dhx_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dhx_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int dhx_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dhx_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dhx_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dhx_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_dhx_keymgmt_functions, key);
}

c_fn static int dhx_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int dhx_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1562, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 920, "X9.42 DH PRIVATE KEY", dh_check_key_type, key_to_pki_der_priv_bio, cb, cbarg, prepare_dh_params, dh_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1562, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dhx_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dhx_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))dhx_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))dhx_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))dhx_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * dhx_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dhx_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int dhx_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dhx_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dhx_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dhx_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_dhx_keymgmt_functions, key);
}

c_fn static int dhx_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int dhx_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1563, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 920, "X9.42 DH PRIVATE KEY", dh_check_key_type, key_to_pki_pem_priv_bio, cb, cbarg, prepare_dh_params, dh_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1563, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dhx_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dhx_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))dhx_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))dhx_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))dhx_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * dhx_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dhx_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int dhx_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dhx_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dhx_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dhx_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_dhx_keymgmt_functions, key);
}

c_fn static int dhx_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int dhx_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1564, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 920, "X9.42 DH PUBLIC KEY", dh_check_key_type, key_to_spki_der_pub_bio, cb, cbarg, prepare_dh_params, dh_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1564, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dhx_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dhx_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))dhx_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))dhx_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))dhx_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * dhx_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dhx_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int dhx_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dhx_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dhx_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dhx_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_dhx_keymgmt_functions, key);
}

c_fn static int dhx_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int dhx_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1565, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 920, "X9.42 DH PUBLIC KEY", dh_check_key_type, key_to_spki_pem_pub_bio, cb, cbarg, prepare_dh_params, dh_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1565, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dhx_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dhx_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))dhx_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))dhx_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))dhx_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * dsa_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dsa_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int dsa_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dsa_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dsa_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_dsa_keymgmt_functions, key);
}

c_fn static int dsa_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int dsa_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1568, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, prepare_dsa_params, dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1568, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dsa_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dsa_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))dsa_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))dsa_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))dsa_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * dsa_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dsa_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int dsa_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dsa_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dsa_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_dsa_keymgmt_functions, key);
}

c_fn static int dsa_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int dsa_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1569, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, prepare_dsa_params, dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1569, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dsa_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dsa_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))dsa_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))dsa_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))dsa_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * dsa_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dsa_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int dsa_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dsa_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dsa_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_dsa_keymgmt_functions, key);
}

c_fn static int dsa_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int dsa_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1570, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, prepare_dsa_params, dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1570, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dsa_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dsa_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))dsa_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))dsa_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))dsa_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * dsa_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dsa_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int dsa_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dsa_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dsa_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_dsa_keymgmt_functions, key);
}

c_fn static int dsa_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int dsa_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1571, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, prepare_dsa_params, dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1571, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dsa_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dsa_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))dsa_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))dsa_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))dsa_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * dsa_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dsa_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int dsa_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dsa_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dsa_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_dsa_keymgmt_functions, key);
}

c_fn static int dsa_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int dsa_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1572, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, prepare_dsa_params, dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1572, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dsa_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dsa_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))dsa_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))dsa_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))dsa_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * dsa_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dsa_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int dsa_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dsa_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dsa_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_dsa_keymgmt_functions, key);
}

c_fn static int dsa_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int dsa_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1573, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, prepare_dsa_params, dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1573, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dsa_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dsa_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))dsa_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))dsa_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))dsa_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ec_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ec_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ec_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ec_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ec_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ec_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ec_keymgmt_functions, key);
}

c_fn static int ec_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ec_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1576, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, prepare_ec_params, ec_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1576, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ec_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ec_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ec_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ec_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ec_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ec_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ec_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ec_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ec_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ec_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ec_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ec_keymgmt_functions, key);
}

c_fn static int ec_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ec_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1577, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, prepare_ec_params, ec_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1577, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ec_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ec_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ec_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ec_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ec_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ec_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ec_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ec_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ec_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ec_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ec_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ec_keymgmt_functions, key);
}

c_fn static int ec_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ec_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1578, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, prepare_ec_params, ec_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1578, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ec_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ec_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ec_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ec_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ec_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ec_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ec_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ec_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ec_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ec_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ec_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ec_keymgmt_functions, key);
}

c_fn static int ec_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ec_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1579, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, prepare_ec_params, ec_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1579, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ec_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ec_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ec_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ec_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ec_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ec_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ec_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int ec_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ec_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ec_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ec_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ec_keymgmt_functions, key);
}

c_fn static int ec_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ec_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1580, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, prepare_ec_params, ec_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1580, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ec_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ec_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))ec_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))ec_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))ec_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ec_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ec_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int ec_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ec_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ec_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ec_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ec_keymgmt_functions, key);
}

c_fn static int ec_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ec_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1581, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, prepare_ec_params, ec_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1581, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ec_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ec_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))ec_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))ec_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))ec_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * sm2_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void sm2_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int sm2_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * sm2_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_sm2_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void sm2_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_sm2_keymgmt_functions, key);
}

c_fn static int sm2_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int sm2_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1583, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "SM2 PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, prepare_ec_params, ec_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1583, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_sm2_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))sm2_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))sm2_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))sm2_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))sm2_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * sm2_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void sm2_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int sm2_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * sm2_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_sm2_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void sm2_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_sm2_keymgmt_functions, key);
}

c_fn static int sm2_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int sm2_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1584, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "SM2 PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, prepare_ec_params, ec_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1584, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_sm2_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))sm2_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))sm2_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))sm2_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))sm2_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * sm2_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void sm2_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int sm2_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * sm2_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_sm2_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void sm2_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_sm2_keymgmt_functions, key);
}

c_fn static int sm2_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int sm2_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1585, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "SM2 PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, prepare_ec_params, ec_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1585, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_sm2_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))sm2_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))sm2_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))sm2_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))sm2_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * sm2_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void sm2_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int sm2_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * sm2_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_sm2_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void sm2_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_sm2_keymgmt_functions, key);
}

c_fn static int sm2_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int sm2_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1586, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "SM2 PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, prepare_ec_params, ec_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1586, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_sm2_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))sm2_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))sm2_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))sm2_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))sm2_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * sm2_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void sm2_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int sm2_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * sm2_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_sm2_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void sm2_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_sm2_keymgmt_functions, key);
}

c_fn static int sm2_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int sm2_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1587, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 408, "SM2 PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, prepare_ec_params, ec_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1587, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_sm2_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))sm2_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))sm2_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))sm2_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))sm2_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * sm2_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void sm2_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int sm2_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * sm2_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_sm2_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void sm2_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_sm2_keymgmt_functions, key);
}

c_fn static int sm2_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int sm2_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1588, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 408, "SM2 PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, prepare_ec_params, ec_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1588, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_sm2_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))sm2_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))sm2_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))sm2_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))sm2_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ed25519_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ed25519_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ed25519_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ed25519_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ed25519_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ed25519_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ed25519_keymgmt_functions, key);
}

c_fn static int ed25519_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ed25519_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1591, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1087, "ED25519 PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), ecx_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1591, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ed25519_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ed25519_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ed25519_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ed25519_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ed25519_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ed25519_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ed25519_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ed25519_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ed25519_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ed25519_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ed25519_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ed25519_keymgmt_functions, key);
}

c_fn static int ed25519_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ed25519_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1592, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1087, "ED25519 PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), ecx_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1592, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ed25519_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ed25519_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ed25519_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ed25519_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ed25519_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ed25519_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ed25519_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ed25519_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ed25519_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ed25519_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ed25519_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ed25519_keymgmt_functions, key);
}

c_fn static int ed25519_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ed25519_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1593, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1087, "ED25519 PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), ecx_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1593, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ed25519_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ed25519_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ed25519_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ed25519_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ed25519_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ed25519_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ed25519_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ed25519_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ed25519_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ed25519_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ed25519_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ed25519_keymgmt_functions, key);
}

c_fn static int ed25519_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ed25519_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1594, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1087, "ED25519 PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), ecx_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1594, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ed25519_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ed25519_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ed25519_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ed25519_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ed25519_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ed25519_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ed25519_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int ed25519_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ed25519_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ed25519_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ed25519_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ed25519_keymgmt_functions, key);
}

c_fn static int ed25519_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ed25519_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1595, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1087, "ED25519 PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), ecx_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1595, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ed25519_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ed25519_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))ed25519_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))ed25519_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))ed25519_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ed25519_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ed25519_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int ed25519_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ed25519_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ed25519_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ed25519_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ed25519_keymgmt_functions, key);
}

c_fn static int ed25519_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ed25519_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1596, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1087, "ED25519 PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), ecx_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1596, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ed25519_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ed25519_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))ed25519_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))ed25519_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))ed25519_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ed448_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ed448_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ed448_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ed448_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ed448_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ed448_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ed448_keymgmt_functions, key);
}

c_fn static int ed448_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ed448_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1597, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1088, "ED448 PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), ecx_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1597, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ed448_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ed448_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ed448_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ed448_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ed448_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ed448_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ed448_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ed448_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ed448_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ed448_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ed448_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ed448_keymgmt_functions, key);
}

c_fn static int ed448_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ed448_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1598, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1088, "ED448 PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), ecx_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1598, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ed448_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ed448_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ed448_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ed448_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ed448_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ed448_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ed448_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ed448_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ed448_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ed448_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ed448_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ed448_keymgmt_functions, key);
}

c_fn static int ed448_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ed448_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1599, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1088, "ED448 PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), ecx_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1599, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ed448_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ed448_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ed448_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ed448_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ed448_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ed448_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ed448_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ed448_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ed448_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ed448_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ed448_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ed448_keymgmt_functions, key);
}

c_fn static int ed448_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ed448_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1600, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1088, "ED448 PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), ecx_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1600, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ed448_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ed448_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ed448_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ed448_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ed448_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ed448_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ed448_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int ed448_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ed448_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ed448_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ed448_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ed448_keymgmt_functions, key);
}

c_fn static int ed448_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ed448_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1601, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1088, "ED448 PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), ecx_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1601, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ed448_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ed448_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))ed448_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))ed448_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))ed448_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ed448_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ed448_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int ed448_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ed448_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ed448_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ed448_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ed448_keymgmt_functions, key);
}

c_fn static int ed448_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ed448_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1602, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1088, "ED448 PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), ecx_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1602, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ed448_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ed448_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))ed448_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))ed448_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))ed448_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * x25519_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void x25519_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int x25519_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * x25519_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_x25519_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void x25519_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_x25519_keymgmt_functions, key);
}

c_fn static int x25519_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int x25519_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1603, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1034, "X25519 PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), ecx_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1603, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_x25519_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))x25519_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))x25519_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))x25519_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))x25519_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * x25519_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void x25519_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int x25519_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * x25519_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_x25519_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void x25519_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_x25519_keymgmt_functions, key);
}

c_fn static int x25519_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int x25519_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1604, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1034, "X25519 PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), ecx_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1604, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_x25519_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))x25519_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))x25519_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))x25519_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))x25519_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * x25519_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void x25519_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int x25519_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * x25519_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_x25519_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void x25519_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_x25519_keymgmt_functions, key);
}

c_fn static int x25519_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int x25519_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1605, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1034, "X25519 PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), ecx_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1605, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_x25519_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))x25519_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))x25519_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))x25519_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))x25519_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * x25519_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void x25519_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int x25519_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * x25519_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_x25519_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void x25519_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_x25519_keymgmt_functions, key);
}

c_fn static int x25519_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int x25519_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1606, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1034, "X25519 PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), ecx_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1606, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_x25519_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))x25519_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))x25519_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))x25519_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))x25519_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * x25519_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void x25519_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int x25519_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * x25519_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_x25519_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void x25519_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_x25519_keymgmt_functions, key);
}

c_fn static int x25519_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int x25519_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1607, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1034, "X25519 PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), ecx_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1607, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_x25519_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))x25519_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))x25519_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))x25519_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))x25519_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * x25519_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void x25519_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int x25519_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * x25519_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_x25519_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void x25519_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_x25519_keymgmt_functions, key);
}

c_fn static int x25519_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int x25519_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1608, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1034, "X25519 PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), ecx_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1608, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_x25519_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))x25519_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))x25519_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))x25519_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))x25519_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * x448_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void x448_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int x448_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * x448_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_x448_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void x448_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_x448_keymgmt_functions, key);
}

c_fn static int x448_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int x448_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1609, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1035, "X448 PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), ecx_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1609, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_x448_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))x448_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))x448_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))x448_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))x448_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * x448_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void x448_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int x448_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * x448_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_x448_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void x448_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_x448_keymgmt_functions, key);
}

c_fn static int x448_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int x448_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1610, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1035, "X448 PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), ecx_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1610, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_x448_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))x448_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))x448_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))x448_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))x448_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * x448_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void x448_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int x448_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * x448_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_x448_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void x448_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_x448_keymgmt_functions, key);
}

c_fn static int x448_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int x448_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1611, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1035, "X448 PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), ecx_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1611, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_x448_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))x448_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))x448_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))x448_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))x448_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * x448_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void x448_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int x448_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * x448_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_x448_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void x448_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_x448_keymgmt_functions, key);
}

c_fn static int x448_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int x448_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1612, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1035, "X448 PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), ecx_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1612, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_x448_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))x448_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))x448_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))x448_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))x448_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * x448_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void x448_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int x448_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * x448_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_x448_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void x448_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_x448_keymgmt_functions, key);
}

c_fn static int x448_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int x448_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1613, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1035, "X448 PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), ecx_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1613, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_x448_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))x448_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))x448_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))x448_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))x448_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * x448_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void x448_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int x448_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * x448_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_x448_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void x448_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_x448_keymgmt_functions, key);
}

c_fn static int x448_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int x448_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1614, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1035, "X448 PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), ecx_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1614, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_x448_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))x448_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))x448_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))x448_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))x448_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_128s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_128s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1618, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1460, "SLH-DSA-SHA2-128s PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1618, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_128f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_128f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1619, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1461, "SLH-DSA-SHA2-128f PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1619, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_192s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_192s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1620, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1462, "SLH-DSA-SHA2-192s PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1620, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_192f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_192f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1621, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1463, "SLH-DSA-SHA2-192f PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1621, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_256s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_256s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1622, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1464, "SLH-DSA-SHA2-256s PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1622, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_256f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_256f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1623, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1465, "SLH-DSA-SHA2-256f PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1623, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_128s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_128s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1624, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1460, "SLH-DSA-SHA2-128s PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1624, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_128s_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_128f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_128f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1625, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1461, "SLH-DSA-SHA2-128f PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1625, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_128f_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_192s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_192s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1626, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1462, "SLH-DSA-SHA2-192s PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1626, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_192s_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_192f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_192f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1627, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1463, "SLH-DSA-SHA2-192f PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1627, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_192f_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_256s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_256s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1628, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1464, "SLH-DSA-SHA2-256s PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1628, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_256s_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_256f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_256f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1629, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1465, "SLH-DSA-SHA2-256f PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1629, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_256f_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_128s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_128s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1630, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1466, "SLH-DSA-SHAKE-128s PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1630, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_128f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_128f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1631, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1467, "SLH-DSA-SHAKE-128f PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1631, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_192s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_192s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1632, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1468, "SLH-DSA-SHAKE-192s PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1632, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_192f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_192f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1633, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1469, "SLH-DSA-SHAKE-192f PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1633, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_256s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_256s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1634, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1470, "SLH-DSA-SHAKE-256s PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1634, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_256f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_256f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1635, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1471, "SLH-DSA-SHAKE-256f PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1635, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_128s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_128s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1636, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1466, "SLH-DSA-SHAKE-128s PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1636, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_128s_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_128f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_128f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1637, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1467, "SLH-DSA-SHAKE-128f PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1637, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_128f_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_192s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_192s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1638, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1468, "SLH-DSA-SHAKE-192s PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1638, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_192s_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_192f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_192f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1639, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1469, "SLH-DSA-SHAKE-192f PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1639, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_192f_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_256s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_256s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1640, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1470, "SLH-DSA-SHAKE-256s PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1640, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_256s_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_256f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_256f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1641, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1471, "SLH-DSA-SHAKE-256f PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1641, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_256f_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_128s_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_128s_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_128s_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_128s_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_128s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_128s_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_128s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_128s_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_128s_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1642, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1460, "SLH-DSA-SHA2-128s PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1642, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_128s_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_128s_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_128s_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_128s_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_128f_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_128f_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_128f_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_128f_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_128f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_128f_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_128f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_128f_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_128f_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1643, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1461, "SLH-DSA-SHA2-128f PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1643, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_128f_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_128f_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_128f_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_128f_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_192s_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_192s_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_192s_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_192s_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_192s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_192s_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_192s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_192s_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_192s_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1644, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1462, "SLH-DSA-SHA2-192s PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1644, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_192s_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_192s_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_192s_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_192s_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_192f_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_192f_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_192f_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_192f_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_192f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_192f_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_192f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_192f_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_192f_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1645, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1463, "SLH-DSA-SHA2-192f PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1645, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_192f_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_192f_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_192f_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_192f_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_256s_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_256s_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_256s_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_256s_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_256s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_256s_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_256s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_256s_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_256s_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1646, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1464, "SLH-DSA-SHA2-256s PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1646, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_256s_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_256s_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_256s_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_256s_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_256f_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_256f_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_256f_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_256f_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_256f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_256f_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_256f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_256f_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_256f_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1647, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1465, "SLH-DSA-SHA2-256f PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1647, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_256f_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_256f_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_256f_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_256f_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_128s_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_128s_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_128s_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_128s_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_128s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_128s_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_128s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_128s_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_128s_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1648, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1460, "SLH-DSA-SHA2-128s PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1648, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_128s_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_128s_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_128s_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_128s_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_128f_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_128f_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_128f_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_128f_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_128f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_128f_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_128f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_128f_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_128f_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1649, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1461, "SLH-DSA-SHA2-128f PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1649, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_128f_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_128f_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_128f_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_128f_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_192s_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_192s_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_192s_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_192s_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_192s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_192s_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_192s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_192s_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_192s_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1650, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1462, "SLH-DSA-SHA2-192s PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1650, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_192s_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_192s_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_192s_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_192s_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_192f_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_192f_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_192f_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_192f_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_192f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_192f_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_192f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_192f_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_192f_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1651, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1463, "SLH-DSA-SHA2-192f PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1651, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_192f_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_192f_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_192f_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_192f_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_256s_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_256s_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_256s_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_256s_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_256s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_256s_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_256s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_256s_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_256s_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1652, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1464, "SLH-DSA-SHA2-256s PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1652, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_256s_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_256s_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_256s_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_256s_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_256f_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_256f_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_256f_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_256f_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_256f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_256f_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_256f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_256f_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_sha2_256f_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1653, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1465, "SLH-DSA-SHA2-256f PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1653, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_256f_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_256f_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_256f_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_256f_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_128s_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_128s_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_128s_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_128s_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_128s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_128s_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_128s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_128s_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_128s_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1654, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1466, "SLH-DSA-SHAKE-128s PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1654, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_128s_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_128s_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_128s_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_128s_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_128s_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_128f_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_128f_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_128f_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_128f_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_128f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_128f_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_128f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_128f_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_128f_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1655, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1467, "SLH-DSA-SHAKE-128f PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1655, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_128f_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_128f_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_128f_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_128f_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_128f_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_192s_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_192s_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_192s_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_192s_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_192s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_192s_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_192s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_192s_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_192s_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1656, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1468, "SLH-DSA-SHAKE-192s PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1656, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_192s_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_192s_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_192s_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_192s_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_192s_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_192f_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_192f_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_192f_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_192f_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_192f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_192f_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_192f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_192f_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_192f_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1657, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1469, "SLH-DSA-SHAKE-192f PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1657, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_192f_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_192f_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_192f_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_192f_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_192f_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_256s_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_256s_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_256s_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_256s_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_256s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_256s_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_256s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_256s_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_256s_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1658, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1470, "SLH-DSA-SHAKE-256s PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1658, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_256s_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_256s_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_256s_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_256s_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_256s_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_256f_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_256f_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_256f_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_256f_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_256f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_256f_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_256f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_256f_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_256f_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1659, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1471, "SLH-DSA-SHAKE-256f PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1659, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_256f_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_256f_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_256f_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_256f_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_256f_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_128s_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_128s_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_128s_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_128s_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_128s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_128s_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_128s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_128s_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_128s_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1660, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1466, "SLH-DSA-SHAKE-128s PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1660, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_128s_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_128s_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_128s_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_128s_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_128s_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_128f_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_128f_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_128f_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_128f_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_128f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_128f_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_128f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_128f_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_128f_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1661, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1467, "SLH-DSA-SHAKE-128f PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1661, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_128f_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_128f_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_128f_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_128f_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_128f_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_192s_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_192s_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_192s_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_192s_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_192s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_192s_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_192s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_192s_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_192s_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1662, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1468, "SLH-DSA-SHAKE-192s PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1662, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_192s_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_192s_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_192s_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_192s_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_192s_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_192f_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_192f_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_192f_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_192f_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_192f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_192f_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_192f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_192f_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_192f_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1663, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1469, "SLH-DSA-SHAKE-192f PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1663, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_192f_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_192f_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_192f_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_192f_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_192f_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_256s_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_256s_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_256s_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_256s_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_256s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_256s_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_256s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_256s_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_256s_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1664, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1470, "SLH-DSA-SHAKE-256s PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1664, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_256s_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_256s_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_256s_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_256s_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_256s_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_256f_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_256f_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_256f_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_256f_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_256f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_256f_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_256f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_256f_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int slh_dsa_shake_256f_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1665, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1471, "SLH-DSA-SHAKE-256f PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), slh_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1665, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_256f_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_256f_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_256f_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_256f_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_256f_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_128s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_128s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1666, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1460, "SLH-DSA-SHA2-128s PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1666, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_128f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_128f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1667, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1461, "SLH-DSA-SHA2-128f PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1667, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_192s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_192s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1668, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1462, "SLH-DSA-SHA2-192s PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1668, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_192f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_192f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1669, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1463, "SLH-DSA-SHA2-192f PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1669, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_256s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_256s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1670, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1464, "SLH-DSA-SHA2-256s PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1670, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_256f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_256f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1671, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1465, "SLH-DSA-SHA2-256f PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1671, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_128s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_128s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1672, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1460, "SLH-DSA-SHA2-128s PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1672, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_128s_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_128f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_128f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1673, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1461, "SLH-DSA-SHA2-128f PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1673, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_128f_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_192s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_192s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1674, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1462, "SLH-DSA-SHA2-192s PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1674, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_192s_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_192f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_192f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1675, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1463, "SLH-DSA-SHA2-192f PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1675, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_192f_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_256s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_256s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1676, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1464, "SLH-DSA-SHA2-256s PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1676, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_256s_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_sha2_256f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_256f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1677, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1465, "SLH-DSA-SHA2-256f PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1677, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_sha2_256f_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_128s_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_128s_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_128s_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_128s_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_128s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_128s_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_128s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_128s_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_shake_128s_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1678, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1466, "SLH-DSA-SHAKE-128s PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1678, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_128s_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_128s_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_128s_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_128s_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_128s_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_128f_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_128f_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_128f_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_128f_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_128f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_128f_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_128f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_128f_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_shake_128f_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1679, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1467, "SLH-DSA-SHAKE-128f PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1679, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_128f_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_128f_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_128f_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_128f_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_128f_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_192s_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_192s_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_192s_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_192s_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_192s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_192s_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_192s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_192s_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_shake_192s_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1680, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1468, "SLH-DSA-SHAKE-192s PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1680, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_192s_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_192s_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_192s_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_192s_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_192s_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_192f_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_192f_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_192f_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_192f_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_192f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_192f_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_192f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_192f_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_shake_192f_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1681, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1469, "SLH-DSA-SHAKE-192f PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1681, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_192f_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_192f_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_192f_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_192f_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_192f_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_256s_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_256s_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_256s_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_256s_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_256s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_256s_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_256s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_256s_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_shake_256s_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1682, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1470, "SLH-DSA-SHAKE-256s PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1682, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_256s_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_256s_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_256s_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_256s_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_256s_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_256f_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_256f_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int slh_dsa_shake_256f_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_256f_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_256f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_256f_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_256f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_256f_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_shake_256f_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1683, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1471, "SLH-DSA-SHAKE-256f PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1683, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_256f_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_256f_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))slh_dsa_shake_256f_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))slh_dsa_shake_256f_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))slh_dsa_shake_256f_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_128s_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_128s_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_128s_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_128s_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_128s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_128s_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_128s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_128s_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_shake_128s_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1684, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1466, "SLH-DSA-SHAKE-128s PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1684, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_128s_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_128s_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_128s_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_128s_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_128s_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_128f_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_128f_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_128f_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_128f_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_128f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_128f_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_128f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_128f_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_shake_128f_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1685, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1467, "SLH-DSA-SHAKE-128f PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1685, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_128f_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_128f_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_128f_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_128f_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_128f_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_192s_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_192s_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_192s_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_192s_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_192s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_192s_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_192s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_192s_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_shake_192s_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1686, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1468, "SLH-DSA-SHAKE-192s PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1686, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_192s_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_192s_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_192s_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_192s_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_192s_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_192f_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_192f_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_192f_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_192f_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_192f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_192f_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_192f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_192f_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_shake_192f_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1687, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1469, "SLH-DSA-SHAKE-192f PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1687, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_192f_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_192f_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_192f_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_192f_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_192f_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_256s_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_256s_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_256s_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_256s_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_256s_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_256s_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_256s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_256s_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_shake_256s_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1688, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1470, "SLH-DSA-SHAKE-256s PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1688, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_256s_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_256s_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_256s_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_256s_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_256s_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * slh_dsa_shake_256f_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_256f_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int slh_dsa_shake_256f_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_256f_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_slh_dsa_shake_256f_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void slh_dsa_shake_256f_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_256f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_256f_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int slh_dsa_shake_256f_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1689, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1471, "SLH-DSA-SHAKE-256f PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), slh_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1689, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_256f_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))slh_dsa_shake_256f_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))slh_dsa_shake_256f_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))slh_dsa_shake_256f_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))slh_dsa_shake_256f_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_512_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_512_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ml_kem_512_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_512_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_512_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_512_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_512_keymgmt_functions, key);
}

c_fn static int ml_kem_512_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_kem_512_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1693, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1454, "ML-KEM-512 PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), ml_kem_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1693, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_512_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_512_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_kem_512_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ml_kem_512_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ml_kem_512_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_512_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_512_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_kem_512_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_512_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_512_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_512_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_512_keymgmt_functions, key);
}

c_fn static int ml_kem_512_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_kem_512_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1694, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1454, "ML-KEM-512 PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), ml_kem_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1694, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_512_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_512_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_kem_512_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_kem_512_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_kem_512_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_512_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_512_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ml_kem_512_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_512_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_512_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_512_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_512_keymgmt_functions, key);
}

c_fn static int ml_kem_512_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_kem_512_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1695, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1454, "ML-KEM-512 PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), ml_kem_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1695, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_512_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_512_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_kem_512_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ml_kem_512_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ml_kem_512_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_512_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_512_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_kem_512_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_512_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_512_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_512_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_512_keymgmt_functions, key);
}

c_fn static int ml_kem_512_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_kem_512_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1696, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1454, "ML-KEM-512 PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), ml_kem_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1696, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_512_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_512_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_kem_512_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_kem_512_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_kem_512_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_512_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_512_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int ml_kem_512_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_512_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_512_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_512_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_512_keymgmt_functions, key);
}

c_fn static int ml_kem_512_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ml_kem_512_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1697, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1454, "ML-KEM-512 PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), ml_kem_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1697, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_512_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_512_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_kem_512_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))ml_kem_512_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))ml_kem_512_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_512_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_512_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_kem_512_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_512_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_512_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_512_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_512_keymgmt_functions, key);
}

c_fn static int ml_kem_512_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ml_kem_512_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1698, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1454, "ML-KEM-512 PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), ml_kem_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1698, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_512_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_512_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_kem_512_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_kem_512_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_kem_512_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_768_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_768_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ml_kem_768_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_768_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_768_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_768_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_768_keymgmt_functions, key);
}

c_fn static int ml_kem_768_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_kem_768_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1700, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1455, "ML-KEM-768 PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), ml_kem_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1700, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_768_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_768_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_kem_768_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ml_kem_768_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ml_kem_768_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_768_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_768_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_kem_768_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_768_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_768_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_768_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_768_keymgmt_functions, key);
}

c_fn static int ml_kem_768_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_kem_768_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1701, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1455, "ML-KEM-768 PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), ml_kem_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1701, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_768_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_768_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_kem_768_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_kem_768_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_kem_768_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_768_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_768_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ml_kem_768_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_768_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_768_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_768_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_768_keymgmt_functions, key);
}

c_fn static int ml_kem_768_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_kem_768_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1702, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1455, "ML-KEM-768 PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), ml_kem_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1702, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_768_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_768_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_kem_768_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ml_kem_768_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ml_kem_768_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_768_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_768_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_kem_768_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_768_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_768_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_768_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_768_keymgmt_functions, key);
}

c_fn static int ml_kem_768_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_kem_768_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1703, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1455, "ML-KEM-768 PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), ml_kem_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1703, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_768_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_768_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_kem_768_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_kem_768_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_kem_768_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_768_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_768_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int ml_kem_768_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_768_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_768_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_768_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_768_keymgmt_functions, key);
}

c_fn static int ml_kem_768_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ml_kem_768_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1704, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1455, "ML-KEM-768 PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), ml_kem_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1704, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_768_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_768_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_kem_768_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))ml_kem_768_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))ml_kem_768_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_768_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_768_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_kem_768_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_768_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_768_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_768_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_768_keymgmt_functions, key);
}

c_fn static int ml_kem_768_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ml_kem_768_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1705, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1455, "ML-KEM-768 PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), ml_kem_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1705, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_768_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_768_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_kem_768_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_kem_768_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_kem_768_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_1024_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_1024_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ml_kem_1024_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_1024_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_1024_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_1024_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_1024_keymgmt_functions, key);
}

c_fn static int ml_kem_1024_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_kem_1024_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1707, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1456, "ML-KEM-1024 PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), ml_kem_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1707, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_1024_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_1024_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_kem_1024_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ml_kem_1024_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ml_kem_1024_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_1024_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_1024_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_kem_1024_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_1024_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_1024_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_1024_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_1024_keymgmt_functions, key);
}

c_fn static int ml_kem_1024_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_kem_1024_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1708, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1456, "ML-KEM-1024 PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), ml_kem_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1708, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_1024_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_1024_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_kem_1024_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_kem_1024_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_kem_1024_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_1024_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_1024_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ml_kem_1024_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_1024_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_1024_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_1024_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_1024_keymgmt_functions, key);
}

c_fn static int ml_kem_1024_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_kem_1024_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1709, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1456, "ML-KEM-1024 PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), ml_kem_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1709, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_1024_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_1024_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_kem_1024_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ml_kem_1024_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ml_kem_1024_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_1024_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_1024_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_kem_1024_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_1024_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_1024_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_1024_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_1024_keymgmt_functions, key);
}

c_fn static int ml_kem_1024_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_kem_1024_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1710, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1456, "ML-KEM-1024 PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), ml_kem_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1710, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_1024_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_1024_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_kem_1024_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_kem_1024_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_kem_1024_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_1024_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_1024_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int ml_kem_1024_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_1024_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_1024_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_1024_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_1024_keymgmt_functions, key);
}

c_fn static int ml_kem_1024_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ml_kem_1024_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1711, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1456, "ML-KEM-1024 PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), ml_kem_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1711, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_1024_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_1024_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_kem_1024_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))ml_kem_1024_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))ml_kem_1024_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_kem_1024_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_1024_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_kem_1024_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_1024_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_kem_1024_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_kem_1024_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_1024_keymgmt_functions, key);
}

c_fn static int ml_kem_1024_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ml_kem_1024_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1712, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1456, "ML-KEM-1024 PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), ml_kem_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1712, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_kem_1024_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_kem_1024_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_kem_1024_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_kem_1024_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_kem_1024_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsa_to_RSA_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsa_to_RSA_der_free_object(void * arg0);

c_proto static int rsa_to_RSA_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsa_to_RSA_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsa_to_RSA_der_free_object(void * key) {
  ossl_prov_free_key(ossl_rsa_keymgmt_functions, key);
}

c_fn static int rsa_to_RSA_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | 2));
}

c_fn static int rsa_to_RSA_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1723, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PRIVATE KEY", rsa_check_key_type, key_to_type_specific_der_bio, cb, cbarg, prepare_rsa_params, rsa_prv_k2d);
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PUBLIC KEY", rsa_check_key_type, key_to_type_specific_der_bio, cb, cbarg, prepare_rsa_params, rsa_pub_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1723, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsa_to_RSA_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsa_to_RSA_der_does_selection }, { 20, (void (*)(void))rsa_to_RSA_der_import_object }, { 21, (void (*)(void))rsa_to_RSA_der_free_object }, { 11, (void (*)(void))rsa_to_RSA_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsa_to_RSA_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsa_to_RSA_pem_free_object(void * arg0);

c_proto static int rsa_to_RSA_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsa_to_RSA_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsa_to_RSA_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_rsa_keymgmt_functions, key);
}

c_fn static int rsa_to_RSA_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | 2));
}

c_fn static int rsa_to_RSA_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1724, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PRIVATE KEY", rsa_check_key_type, key_to_type_specific_pem_priv_bio, cb, cbarg, prepare_rsa_params, rsa_prv_k2d);
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PUBLIC KEY", rsa_check_key_type, key_to_type_specific_pem_pub_bio, cb, cbarg, prepare_rsa_params, rsa_pub_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1724, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsa_to_RSA_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsa_to_RSA_pem_does_selection }, { 20, (void (*)(void))rsa_to_RSA_pem_import_object }, { 21, (void (*)(void))rsa_to_RSA_pem_free_object }, { 11, (void (*)(void))rsa_to_RSA_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * dh_to_DH_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dh_to_DH_der_free_object(void * arg0);

c_proto static int dh_to_DH_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dh_to_DH_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dh_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dh_to_DH_der_free_object(void * key) {
  ossl_prov_free_key(ossl_dh_keymgmt_functions, key);
}

c_fn static int dh_to_DH_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (4 | 128));
}

c_fn static int dh_to_DH_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1726, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 28, "DH PARAMETERS", dh_check_key_type, key_to_type_specific_der_bio, ((void *)0), ((void *)0), ((void *)0), dh_type_specific_params_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1726, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dh_to_DH_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dh_to_DH_der_does_selection }, { 20, (void (*)(void))dh_to_DH_der_import_object }, { 21, (void (*)(void))dh_to_DH_der_free_object }, { 11, (void (*)(void))dh_to_DH_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * dh_to_DH_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dh_to_DH_pem_free_object(void * arg0);

c_proto static int dh_to_DH_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dh_to_DH_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dh_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dh_to_DH_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_dh_keymgmt_functions, key);
}

c_fn static int dh_to_DH_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (4 | 128));
}

c_fn static int dh_to_DH_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1727, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 28, "DH PARAMETERS", dh_check_key_type, key_to_type_specific_pem_param_bio, ((void *)0), ((void *)0), ((void *)0), dh_type_specific_params_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1727, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dh_to_DH_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dh_to_DH_pem_does_selection }, { 20, (void (*)(void))dh_to_DH_pem_import_object }, { 21, (void (*)(void))dh_to_DH_pem_free_object }, { 11, (void (*)(void))dh_to_DH_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * dhx_to_DHX_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dhx_to_DHX_der_free_object(void * arg0);

c_proto static int dhx_to_DHX_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dhx_to_DHX_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dhx_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dhx_to_DHX_der_free_object(void * key) {
  ossl_prov_free_key(ossl_dhx_keymgmt_functions, key);
}

c_fn static int dhx_to_DHX_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (4 | 128));
}

c_fn static int dhx_to_DHX_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1728, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 920, "X9.42 DH PARAMETERS", dh_check_key_type, key_to_type_specific_der_bio, ((void *)0), ((void *)0), ((void *)0), dh_type_specific_params_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1728, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dhx_to_DHX_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dhx_to_DHX_der_does_selection }, { 20, (void (*)(void))dhx_to_DHX_der_import_object }, { 21, (void (*)(void))dhx_to_DHX_der_free_object }, { 11, (void (*)(void))dhx_to_DHX_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * dhx_to_DHX_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dhx_to_DHX_pem_free_object(void * arg0);

c_proto static int dhx_to_DHX_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dhx_to_DHX_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dhx_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dhx_to_DHX_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_dhx_keymgmt_functions, key);
}

c_fn static int dhx_to_DHX_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (4 | 128));
}

c_fn static int dhx_to_DHX_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1729, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 920, "X9.42 DH PARAMETERS", dh_check_key_type, key_to_type_specific_pem_param_bio, ((void *)0), ((void *)0), ((void *)0), dh_type_specific_params_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1729, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dhx_to_DHX_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dhx_to_DHX_pem_does_selection }, { 20, (void (*)(void))dhx_to_DHX_pem_import_object }, { 21, (void (*)(void))dhx_to_DHX_pem_free_object }, { 11, (void (*)(void))dhx_to_DHX_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * dsa_to_DSA_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dsa_to_DSA_der_free_object(void * arg0);

c_proto static int dsa_to_DSA_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dsa_to_DSA_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dsa_to_DSA_der_free_object(void * key) {
  ossl_prov_free_key(ossl_dsa_keymgmt_functions, key);
}

c_fn static int dsa_to_DSA_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, ((1 | 2) | (4 | 128)));
}

c_fn static int dsa_to_DSA_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1732, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PRIVATE KEY", ((void *)0), key_to_type_specific_der_bio, cb, cbarg, prepare_dsa_params, dsa_prv_k2d);
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PUBLIC KEY", ((void *)0), key_to_type_specific_der_bio, cb, cbarg, prepare_dsa_params, dsa_pub_k2d);
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PARAMETERS", ((void *)0), key_to_type_specific_der_bio, ((void *)0), ((void *)0), ((void *)0), dsa_param_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1732, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dsa_to_DSA_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dsa_to_DSA_der_does_selection }, { 20, (void (*)(void))dsa_to_DSA_der_import_object }, { 21, (void (*)(void))dsa_to_DSA_der_free_object }, { 11, (void (*)(void))dsa_to_DSA_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * dsa_to_DSA_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dsa_to_DSA_pem_free_object(void * arg0);

c_proto static int dsa_to_DSA_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dsa_to_DSA_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dsa_to_DSA_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_dsa_keymgmt_functions, key);
}

c_fn static int dsa_to_DSA_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, ((1 | 2) | (4 | 128)));
}

c_fn static int dsa_to_DSA_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1733, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PRIVATE KEY", ((void *)0), key_to_type_specific_pem_priv_bio, cb, cbarg, prepare_dsa_params, dsa_prv_k2d);
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PUBLIC KEY", ((void *)0), key_to_type_specific_pem_pub_bio, cb, cbarg, prepare_dsa_params, dsa_pub_k2d);
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 116, "DSA PARAMETERS", ((void *)0), key_to_type_specific_pem_param_bio, ((void *)0), ((void *)0), ((void *)0), dsa_param_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1733, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dsa_to_DSA_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dsa_to_DSA_pem_does_selection }, { 20, (void (*)(void))dsa_to_DSA_pem_import_object }, { 21, (void (*)(void))dsa_to_DSA_pem_free_object }, { 11, (void (*)(void))dsa_to_DSA_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ec_to_EC_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ec_to_EC_der_free_object(void * arg0);

c_proto static int ec_to_EC_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ec_to_EC_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ec_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ec_to_EC_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ec_keymgmt_functions, key);
}

c_fn static int ec_to_EC_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | (4 | 128)));
}

c_fn static int ec_to_EC_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1736, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PRIVATE KEY", ((void *)0), key_to_type_specific_der_bio, cb, cbarg, prepare_ec_params, ec_prv_k2d);
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PARAMETERS", ((void *)0), key_to_type_specific_der_bio, ((void *)0), ((void *)0), ((void *)0), ec_param_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1736, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ec_to_EC_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ec_to_EC_der_does_selection }, { 20, (void (*)(void))ec_to_EC_der_import_object }, { 21, (void (*)(void))ec_to_EC_der_free_object }, { 11, (void (*)(void))ec_to_EC_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ec_to_EC_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ec_to_EC_pem_free_object(void * arg0);

c_proto static int ec_to_EC_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ec_to_EC_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ec_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ec_to_EC_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ec_keymgmt_functions, key);
}

c_fn static int ec_to_EC_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | (4 | 128)));
}

c_fn static int ec_to_EC_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1737, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PRIVATE KEY", ((void *)0), key_to_type_specific_pem_priv_bio, cb, cbarg, prepare_ec_params, ec_prv_k2d);
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PARAMETERS", ((void *)0), key_to_type_specific_pem_param_bio, ((void *)0), ((void *)0), ((void *)0), ec_param_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1737, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ec_to_EC_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ec_to_EC_pem_does_selection }, { 20, (void (*)(void))ec_to_EC_pem_import_object }, { 21, (void (*)(void))ec_to_EC_pem_free_object }, { 11, (void (*)(void))ec_to_EC_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * sm2_to_SM2_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void sm2_to_SM2_der_free_object(void * arg0);

c_proto static int sm2_to_SM2_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * sm2_to_SM2_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_sm2_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void sm2_to_SM2_der_free_object(void * key) {
  ossl_prov_free_key(ossl_sm2_keymgmt_functions, key);
}

c_fn static int sm2_to_SM2_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | (4 | 128)));
}

c_fn static int sm2_to_SM2_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1739, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "SM2 PRIVATE KEY", ((void *)0), key_to_type_specific_der_bio, cb, cbarg, prepare_ec_params, ec_prv_k2d);
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 408, "SM2 PARAMETERS", ((void *)0), key_to_type_specific_der_bio, ((void *)0), ((void *)0), ((void *)0), ec_param_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1739, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_sm2_to_SM2_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))sm2_to_SM2_der_does_selection }, { 20, (void (*)(void))sm2_to_SM2_der_import_object }, { 21, (void (*)(void))sm2_to_SM2_der_free_object }, { 11, (void (*)(void))sm2_to_SM2_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * sm2_to_SM2_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void sm2_to_SM2_pem_free_object(void * arg0);

c_proto static int sm2_to_SM2_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * sm2_to_SM2_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_sm2_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void sm2_to_SM2_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_sm2_keymgmt_functions, key);
}

c_fn static int sm2_to_SM2_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | (4 | 128)));
}

c_fn static int sm2_to_SM2_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1740, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "SM2 PRIVATE KEY", ((void *)0), key_to_type_specific_pem_priv_bio, cb, cbarg, prepare_ec_params, ec_prv_k2d);
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 408, "SM2 PARAMETERS", ((void *)0), key_to_type_specific_pem_param_bio, ((void *)0), ((void *)0), ((void *)0), ec_param_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1740, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_sm2_to_SM2_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))sm2_to_SM2_pem_does_selection }, { 20, (void (*)(void))sm2_to_SM2_pem_import_object }, { 21, (void (*)(void))sm2_to_SM2_pem_free_object }, { 11, (void (*)(void))sm2_to_SM2_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsa_to_PKCS1_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsa_to_PKCS1_der_free_object(void * arg0);

c_proto static int rsa_to_PKCS1_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsa_to_PKCS1_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsa_to_PKCS1_der_free_object(void * key) {
  ossl_prov_free_key(ossl_rsa_keymgmt_functions, key);
}

c_fn static int rsa_to_PKCS1_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | 2));
}

c_fn static int rsa_to_PKCS1_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1745, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PRIVATE KEY", rsa_check_key_type, key_to_type_specific_der_bio, cb, cbarg, prepare_rsa_params, rsa_prv_k2d);
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PUBLIC KEY", rsa_check_key_type, key_to_type_specific_der_bio, cb, cbarg, prepare_rsa_params, rsa_pub_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1745, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsa_to_PKCS1_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsa_to_PKCS1_der_does_selection }, { 20, (void (*)(void))rsa_to_PKCS1_der_import_object }, { 21, (void (*)(void))rsa_to_PKCS1_der_free_object }, { 11, (void (*)(void))rsa_to_PKCS1_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsa_to_PKCS1_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsa_to_PKCS1_pem_free_object(void * arg0);

c_proto static int rsa_to_PKCS1_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsa_to_PKCS1_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsa_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsa_to_PKCS1_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_rsa_keymgmt_functions, key);
}

c_fn static int rsa_to_PKCS1_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | 2));
}

c_fn static int rsa_to_PKCS1_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1746, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PRIVATE KEY", rsa_check_key_type, key_to_type_specific_pem_priv_bio, cb, cbarg, prepare_rsa_params, rsa_prv_k2d);
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 6, "RSA PUBLIC KEY", rsa_check_key_type, key_to_type_specific_pem_pub_bio, cb, cbarg, prepare_rsa_params, rsa_pub_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1746, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsa_to_PKCS1_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsa_to_PKCS1_pem_does_selection }, { 20, (void (*)(void))rsa_to_PKCS1_pem_import_object }, { 21, (void (*)(void))rsa_to_PKCS1_pem_free_object }, { 11, (void (*)(void))rsa_to_PKCS1_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsapss_to_PKCS1_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsapss_to_PKCS1_der_free_object(void * arg0);

c_proto static int rsapss_to_PKCS1_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsapss_to_PKCS1_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsapss_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsapss_to_PKCS1_der_free_object(void * key) {
  ossl_prov_free_key(ossl_rsapss_keymgmt_functions, key);
}

c_fn static int rsapss_to_PKCS1_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | 2));
}

c_fn static int rsapss_to_PKCS1_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1747, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 912, "RSA-PSS PRIVATE KEY", rsa_check_key_type, key_to_type_specific_der_bio, cb, cbarg, prepare_rsa_params, rsa_prv_k2d);
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 912, "RSA-PSS PUBLIC KEY", rsa_check_key_type, key_to_type_specific_der_bio, cb, cbarg, prepare_rsa_params, rsa_pub_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1747, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsapss_to_PKCS1_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsapss_to_PKCS1_der_does_selection }, { 20, (void (*)(void))rsapss_to_PKCS1_der_import_object }, { 21, (void (*)(void))rsapss_to_PKCS1_der_free_object }, { 11, (void (*)(void))rsapss_to_PKCS1_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * rsapss_to_PKCS1_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsapss_to_PKCS1_pem_free_object(void * arg0);

c_proto static int rsapss_to_PKCS1_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsapss_to_PKCS1_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_rsapss_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void rsapss_to_PKCS1_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_rsapss_keymgmt_functions, key);
}

c_fn static int rsapss_to_PKCS1_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | 2));
}

c_fn static int rsapss_to_PKCS1_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1748, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 912, "RSA-PSS PRIVATE KEY", rsa_check_key_type, key_to_type_specific_pem_priv_bio, cb, cbarg, prepare_rsa_params, rsa_prv_k2d);
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 912, "RSA-PSS PUBLIC KEY", rsa_check_key_type, key_to_type_specific_pem_pub_bio, cb, cbarg, prepare_rsa_params, rsa_pub_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1748, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_rsapss_to_PKCS1_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))rsapss_to_PKCS1_pem_does_selection }, { 20, (void (*)(void))rsapss_to_PKCS1_pem_import_object }, { 21, (void (*)(void))rsapss_to_PKCS1_pem_free_object }, { 11, (void (*)(void))rsapss_to_PKCS1_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * dh_to_PKCS3_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dh_to_PKCS3_der_free_object(void * arg0);

c_proto static int dh_to_PKCS3_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dh_to_PKCS3_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dh_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dh_to_PKCS3_der_free_object(void * key) {
  ossl_prov_free_key(ossl_dh_keymgmt_functions, key);
}

c_fn static int dh_to_PKCS3_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (4 | 128));
}

c_fn static int dh_to_PKCS3_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1750, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 28, "DH PARAMETERS", dh_check_key_type, key_to_type_specific_der_bio, ((void *)0), ((void *)0), ((void *)0), dh_type_specific_params_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1750, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dh_to_PKCS3_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dh_to_PKCS3_der_does_selection }, { 20, (void (*)(void))dh_to_PKCS3_der_import_object }, { 21, (void (*)(void))dh_to_PKCS3_der_free_object }, { 11, (void (*)(void))dh_to_PKCS3_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * dh_to_PKCS3_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dh_to_PKCS3_pem_free_object(void * arg0);

c_proto static int dh_to_PKCS3_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dh_to_PKCS3_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dh_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dh_to_PKCS3_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_dh_keymgmt_functions, key);
}

c_fn static int dh_to_PKCS3_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (4 | 128));
}

c_fn static int dh_to_PKCS3_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1751, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 28, "DH PARAMETERS", dh_check_key_type, key_to_type_specific_pem_param_bio, ((void *)0), ((void *)0), ((void *)0), dh_type_specific_params_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1751, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dh_to_PKCS3_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dh_to_PKCS3_pem_does_selection }, { 20, (void (*)(void))dh_to_PKCS3_pem_import_object }, { 21, (void (*)(void))dh_to_PKCS3_pem_free_object }, { 11, (void (*)(void))dh_to_PKCS3_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * dhx_to_X9_42_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dhx_to_X9_42_der_free_object(void * arg0);

c_proto static int dhx_to_X9_42_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dhx_to_X9_42_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dhx_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dhx_to_X9_42_der_free_object(void * key) {
  ossl_prov_free_key(ossl_dhx_keymgmt_functions, key);
}

c_fn static int dhx_to_X9_42_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (4 | 128));
}

c_fn static int dhx_to_X9_42_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1752, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 920, "X9.42 DH PARAMETERS", dh_check_key_type, key_to_type_specific_der_bio, ((void *)0), ((void *)0), ((void *)0), dh_type_specific_params_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1752, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dhx_to_X9_42_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dhx_to_X9_42_der_does_selection }, { 20, (void (*)(void))dhx_to_X9_42_der_import_object }, { 21, (void (*)(void))dhx_to_X9_42_der_free_object }, { 11, (void (*)(void))dhx_to_X9_42_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * dhx_to_X9_42_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dhx_to_X9_42_pem_free_object(void * arg0);

c_proto static int dhx_to_X9_42_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dhx_to_X9_42_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_dhx_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void dhx_to_X9_42_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_dhx_keymgmt_functions, key);
}

c_fn static int dhx_to_X9_42_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (4 | 128));
}

c_fn static int dhx_to_X9_42_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1753, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 920, "X9.42 DH PARAMETERS", dh_check_key_type, key_to_type_specific_pem_param_bio, ((void *)0), ((void *)0), ((void *)0), dh_type_specific_params_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1753, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_dhx_to_X9_42_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))dhx_to_X9_42_pem_does_selection }, { 20, (void (*)(void))dhx_to_X9_42_pem_import_object }, { 21, (void (*)(void))dhx_to_X9_42_pem_free_object }, { 11, (void (*)(void))dhx_to_X9_42_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ec_to_X9_62_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ec_to_X9_62_der_free_object(void * arg0);

c_proto static int ec_to_X9_62_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ec_to_X9_62_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ec_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ec_to_X9_62_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ec_keymgmt_functions, key);
}

c_fn static int ec_to_X9_62_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | (4 | 128)));
}

c_fn static int ec_to_X9_62_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1756, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PRIVATE KEY", ((void *)0), key_to_type_specific_der_bio, cb, cbarg, prepare_ec_params, ec_prv_k2d);
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PARAMETERS", ((void *)0), key_to_type_specific_der_bio, ((void *)0), ((void *)0), ((void *)0), ec_param_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1756, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ec_to_X9_62_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ec_to_X9_62_der_does_selection }, { 20, (void (*)(void))ec_to_X9_62_der_import_object }, { 21, (void (*)(void))ec_to_X9_62_der_free_object }, { 11, (void (*)(void))ec_to_X9_62_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ec_to_X9_62_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ec_to_X9_62_pem_free_object(void * arg0);

c_proto static int ec_to_X9_62_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ec_to_X9_62_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ec_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ec_to_X9_62_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ec_keymgmt_functions, key);
}

c_fn static int ec_to_X9_62_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, (1 | (4 | 128)));
}

c_fn static int ec_to_X9_62_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1757, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PRIVATE KEY", ((void *)0), key_to_type_specific_pem_priv_bio, cb, cbarg, prepare_ec_params, ec_prv_k2d);
  if ((selection & (4 | 128)) != 0)
    return key2any_encode(ctx, cout, key, 408, "EC PARAMETERS", ((void *)0), key_to_type_specific_pem_param_bio, ((void *)0), ((void *)0), ((void *)0), ec_param_k2d);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1757, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ec_to_X9_62_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ec_to_X9_62_pem_does_selection }, { 20, (void (*)(void))ec_to_X9_62_pem_import_object }, { 21, (void (*)(void))ec_to_X9_62_pem_free_object }, { 11, (void (*)(void))ec_to_X9_62_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_44_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_44_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ml_dsa_44_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_44_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_44_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_44_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_44_keymgmt_functions, key);
}

c_fn static int ml_dsa_44_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_dsa_44_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1761, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1457, "ML-DSA-44 PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), ml_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1761, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_44_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_44_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_dsa_44_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ml_dsa_44_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ml_dsa_44_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_44_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_44_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_dsa_44_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_44_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_44_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_44_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_44_keymgmt_functions, key);
}

c_fn static int ml_dsa_44_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_dsa_44_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1762, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1457, "ML-DSA-44 PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), ml_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1762, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_44_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_44_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_dsa_44_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_dsa_44_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_dsa_44_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_44_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_44_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ml_dsa_44_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_44_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_44_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_44_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_44_keymgmt_functions, key);
}

c_fn static int ml_dsa_44_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_dsa_44_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1763, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1457, "ML-DSA-44 PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), ml_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1763, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_44_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_44_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_dsa_44_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ml_dsa_44_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ml_dsa_44_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_44_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_44_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_dsa_44_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_44_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_44_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_44_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_44_keymgmt_functions, key);
}

c_fn static int ml_dsa_44_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_dsa_44_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1764, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1457, "ML-DSA-44 PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), ml_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1764, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_44_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_44_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_dsa_44_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_dsa_44_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_dsa_44_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_44_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_44_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int ml_dsa_44_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_44_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_44_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_44_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_44_keymgmt_functions, key);
}

c_fn static int ml_dsa_44_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ml_dsa_44_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1765, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1457, "ML-DSA-44 PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), ml_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1765, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_44_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_44_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_dsa_44_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))ml_dsa_44_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))ml_dsa_44_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_44_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_44_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_dsa_44_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_44_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_44_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_44_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_44_keymgmt_functions, key);
}

c_fn static int ml_dsa_44_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ml_dsa_44_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1766, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1457, "ML-DSA-44 PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), ml_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1766, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_44_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_44_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_dsa_44_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_dsa_44_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_dsa_44_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_65_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_65_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ml_dsa_65_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_65_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_65_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_65_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_65_keymgmt_functions, key);
}

c_fn static int ml_dsa_65_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_dsa_65_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1768, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1458, "ML-DSA-65 PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), ml_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1768, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_65_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_65_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_dsa_65_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ml_dsa_65_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ml_dsa_65_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_65_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_65_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_dsa_65_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_65_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_65_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_65_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_65_keymgmt_functions, key);
}

c_fn static int ml_dsa_65_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_dsa_65_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1769, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1458, "ML-DSA-65 PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), ml_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1769, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_65_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_65_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_dsa_65_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_dsa_65_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_dsa_65_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_65_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_65_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ml_dsa_65_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_65_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_65_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_65_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_65_keymgmt_functions, key);
}

c_fn static int ml_dsa_65_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_dsa_65_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1770, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1458, "ML-DSA-65 PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), ml_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1770, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_65_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_65_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_dsa_65_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ml_dsa_65_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ml_dsa_65_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_65_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_65_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_dsa_65_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_65_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_65_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_65_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_65_keymgmt_functions, key);
}

c_fn static int ml_dsa_65_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_dsa_65_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1771, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1458, "ML-DSA-65 PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), ml_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1771, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_65_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_65_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_dsa_65_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_dsa_65_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_dsa_65_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_65_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_65_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int ml_dsa_65_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_65_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_65_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_65_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_65_keymgmt_functions, key);
}

c_fn static int ml_dsa_65_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ml_dsa_65_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1772, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1458, "ML-DSA-65 PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), ml_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1772, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_65_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_65_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_dsa_65_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))ml_dsa_65_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))ml_dsa_65_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_65_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_65_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_dsa_65_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_65_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_65_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_65_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_65_keymgmt_functions, key);
}

c_fn static int ml_dsa_65_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ml_dsa_65_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1773, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1458, "ML-DSA-65 PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), ml_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1773, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_65_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_65_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_dsa_65_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_dsa_65_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_dsa_65_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_87_to_EncryptedPrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_87_to_EncryptedPrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ml_dsa_87_to_EncryptedPrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_87_to_EncryptedPrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_87_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_87_to_EncryptedPrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_87_keymgmt_functions, key);
}

c_fn static int ml_dsa_87_to_EncryptedPrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_dsa_87_to_EncryptedPrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1775, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1459, "ML-DSA-87 PRIVATE KEY", ((void *)0), key_to_epki_der_priv_bio, cb, cbarg, ((void *)0), ml_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1775, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_87_to_EncryptedPrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_87_to_EncryptedPrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_dsa_87_to_EncryptedPrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ml_dsa_87_to_EncryptedPrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ml_dsa_87_to_EncryptedPrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_87_to_EncryptedPrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_87_to_EncryptedPrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_dsa_87_to_EncryptedPrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_87_to_EncryptedPrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_87_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_87_to_EncryptedPrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_87_keymgmt_functions, key);
}

c_fn static int ml_dsa_87_to_EncryptedPrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_dsa_87_to_EncryptedPrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1776, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1459, "ML-DSA-87 PRIVATE KEY", ((void *)0), key_to_epki_pem_priv_bio, cb, cbarg, ((void *)0), ml_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1776, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_87_to_EncryptedPrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_87_to_EncryptedPrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_dsa_87_to_EncryptedPrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_dsa_87_to_EncryptedPrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_dsa_87_to_EncryptedPrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_87_to_PrivateKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_87_to_PrivateKeyInfo_der_free_object(void * arg0);

c_proto static int ml_dsa_87_to_PrivateKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_87_to_PrivateKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_87_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_87_to_PrivateKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_87_keymgmt_functions, key);
}

c_fn static int ml_dsa_87_to_PrivateKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_dsa_87_to_PrivateKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1777, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1459, "ML-DSA-87 PRIVATE KEY", ((void *)0), key_to_pki_der_priv_bio, cb, cbarg, ((void *)0), ml_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1777, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_87_to_PrivateKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_87_to_PrivateKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_dsa_87_to_PrivateKeyInfo_der_import_object }, { 21, (void (*)(void))ml_dsa_87_to_PrivateKeyInfo_der_free_object }, { 11, (void (*)(void))ml_dsa_87_to_PrivateKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_87_to_PrivateKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_87_to_PrivateKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_dsa_87_to_PrivateKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_87_to_PrivateKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_87_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_87_to_PrivateKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_87_keymgmt_functions, key);
}

c_fn static int ml_dsa_87_to_PrivateKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 1);
}

c_fn static int ml_dsa_87_to_PrivateKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1778, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    return key2any_encode(ctx, cout, key, 1459, "ML-DSA-87 PRIVATE KEY", ((void *)0), key_to_pki_pem_priv_bio, cb, cbarg, ((void *)0), ml_dsa_pki_priv_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1778, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_87_to_PrivateKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_87_to_PrivateKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_dsa_87_to_PrivateKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_dsa_87_to_PrivateKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_dsa_87_to_PrivateKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_87_to_SubjectPublicKeyInfo_der_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_87_to_SubjectPublicKeyInfo_der_free_object(void * arg0);

c_proto static int ml_dsa_87_to_SubjectPublicKeyInfo_der_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_87_to_SubjectPublicKeyInfo_der_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_87_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_87_to_SubjectPublicKeyInfo_der_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_87_keymgmt_functions, key);
}

c_fn static int ml_dsa_87_to_SubjectPublicKeyInfo_der_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ml_dsa_87_to_SubjectPublicKeyInfo_der_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1779, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1459, "ML-DSA-87 PUBLIC KEY", ((void *)0), key_to_spki_der_pub_bio, cb, cbarg, ((void *)0), ml_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1779, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_87_to_SubjectPublicKeyInfo_der_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_87_to_SubjectPublicKeyInfo_der_does_selection }, { 20, (void (*)(void))ml_dsa_87_to_SubjectPublicKeyInfo_der_import_object }, { 21, (void (*)(void))ml_dsa_87_to_SubjectPublicKeyInfo_der_free_object }, { 11, (void (*)(void))ml_dsa_87_to_SubjectPublicKeyInfo_der_encode },
  { 0, ((void *)0) }
};

c_proto static void * ml_dsa_87_to_SubjectPublicKeyInfo_pem_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_87_to_SubjectPublicKeyInfo_pem_free_object(void * arg0);

c_proto static int ml_dsa_87_to_SubjectPublicKeyInfo_pem_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_87_to_SubjectPublicKeyInfo_pem_import_object(void * vctx, int selection, const OSSL_PARAM * params) {
  KEY2ANY_CTX * ctx = vctx;
  return ossl_prov_import_key(ossl_ml_dsa_87_keymgmt_functions, ctx->provctx, selection, params);
}

c_fn static void ml_dsa_87_to_SubjectPublicKeyInfo_pem_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_87_keymgmt_functions, key);
}

c_fn static int ml_dsa_87_to_SubjectPublicKeyInfo_pem_does_selection(void * ctx, int selection) {
  return key2any_check_selection(selection, 2);
}

c_fn static int ml_dsa_87_to_SubjectPublicKeyInfo_pem_encode(void * ctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1780, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0)
    return key2any_encode(ctx, cout, key, 1459, "ML-DSA-87 PUBLIC KEY", ((void *)0), key_to_spki_pem_pub_bio, cb, cbarg, ((void *)0), ml_dsa_spki_pub_to_der);
  (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2any.c", 1780, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
  return 0;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_87_to_SubjectPublicKeyInfo_pem_encoder_functions[9] = {
  { 1, (void (*)(void))key2any_newctx }, { 2, (void (*)(void))key2any_freectx }, { 6, (void (*)(void))key2any_settable_ctx_params }, { 5, (void (*)(void))key2any_set_ctx_params }, { 10, (void (*)(void))ml_dsa_87_to_SubjectPublicKeyInfo_pem_does_selection }, { 20, (void (*)(void))ml_dsa_87_to_SubjectPublicKeyInfo_pem_import_object }, { 21, (void (*)(void))ml_dsa_87_to_SubjectPublicKeyInfo_pem_free_object }, { 11, (void (*)(void))ml_dsa_87_to_SubjectPublicKeyInfo_pem_encode },
  { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsEncodeDecode.EncodeKey2any
