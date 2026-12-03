import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs7.Pk7Doit

open C99

c_tu_begin sourceTU "crypto/pkcs7/pk7_doit.c"


c_typedef unsigned long size_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void * OPENSSL_sk_set(OPENSSL_STACK * st, int i, const void * data);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto OPENSSL_STACK * OPENSSL_sk_deep_copy(const OPENSSL_STACK * arg0, OPENSSL_sk_copyfunc c, OPENSSL_sk_freefunc f);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_PRINTABLESTRING;

c_typedef struct asn1_string_st ASN1_T61STRING;

c_typedef struct asn1_string_st ASN1_IA5STRING;

c_typedef struct asn1_string_st ASN1_GENERALSTRING;

c_typedef struct asn1_string_st ASN1_UNIVERSALSTRING;

c_typedef struct asn1_string_st ASN1_BMPSTRING;

c_typedef struct asn1_string_st ASN1_UTCTIME;

c_typedef struct asn1_string_st ASN1_TIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct asn1_pctx_st;

c_typedef struct asn1_pctx_st ASN1_PCTX;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct evp_keyexch_st;

c_typedef struct evp_keyexch_st EVP_KEYEXCH;

c_fwd struct evp_signature_st;

c_typedef struct evp_signature_st EVP_SIGNATURE;

c_fwd struct evp_asym_cipher_st;

c_typedef struct evp_asym_cipher_st EVP_ASYM_CIPHER;

c_fwd struct evp_kem_st;

c_typedef struct evp_kem_st EVP_KEM;

c_fwd struct dh_st;

c_fwd struct dsa_st;

c_fwd struct rsa_st;

c_fwd struct ec_key_st;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_store_st;

c_typedef struct x509_store_st X509_STORE;

c_fwd struct x509_store_ctx_st;

c_typedef struct x509_store_ctx_st X509_STORE_CTX;

c_fwd struct x509_sig_info_st;

c_typedef struct x509_sig_info_st X509_SIG_INFO;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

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

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_proto void BIO_set_flags(BIO * b, int flags);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto BIO * BIO_push(BIO * b, BIO * append);

c_proto void BIO_free_all(BIO * a);

c_proto BIO * BIO_find_type(BIO * b, int bio_type);

c_proto BIO * BIO_next(BIO * b);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_proto BIO * BIO_new_mem_buf(const void * buf, int len);

c_proto const BIO_METHOD * BIO_s_null(void);

c_fwd struct stack_st_X509_ALGOR;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_ALGOR_sk_type(const struct stack_st_X509_ALGOR * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_struct asn1_type_st {
  int type;
  union {
    char * ptr;
    ASN1_BOOLEAN boolean;
    ASN1_STRING * asn1_string;
    ASN1_OBJECT * object;
    ASN1_INTEGER * integer;
    ASN1_ENUMERATED * enumerated;
    ASN1_BIT_STRING * bit_string;
    ASN1_OCTET_STRING * octet_string;
    ASN1_PRINTABLESTRING * printablestring;
    ASN1_T61STRING * t61string;
    ASN1_IA5STRING * ia5string;
    ASN1_GENERALSTRING * generalstring;
    ASN1_BMPSTRING * bmpstring;
    ASN1_UNIVERSALSTRING * universalstring;
    ASN1_UTCTIME * utctime;
    ASN1_GENERALIZEDTIME * generalizedtime;
    ASN1_VISIBLESTRING * visiblestring;
    ASN1_UTF8STRING * utf8string;
    ASN1_STRING * set;
    ASN1_STRING * sequence;
    ASN1_VALUE * asn1_value;
  } value;
};

c_proto extern ASN1_TYPE * ASN1_TYPE_new(void);

c_proto extern void ASN1_TYPE_free(ASN1_TYPE * a);

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto int ASN1_INTEGER_cmp(const ASN1_INTEGER * x, const ASN1_INTEGER * y);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_dup(const ASN1_OCTET_STRING * a);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto int ASN1_get_object(const unsigned char * * pp, long * plength, int * ptag, int * pclass, long omax);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_get_pkey_type(const EVP_MD * md);

c_proto const EVP_MD * EVP_MD_CTX_get0_md(const EVP_MD_CTX * ctx);

c_proto const char * EVP_CIPHER_get0_name(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_key_length(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_iv_length(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_type(const EVP_CIPHER * cipher);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_CTX_get_key_length(const EVP_CIPHER_CTX * ctx);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_MD_CTX_copy_ex(EVP_MD_CTX * out, const EVP_MD_CTX * in);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc);

c_proto int EVP_SignFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s, EVP_PKEY * pkey, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int EVP_VerifyFinal_ex(EVP_MD_CTX * ctx, const unsigned char * sigbuf, unsigned int siglen, EVP_PKEY * pkey, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int EVP_DigestSignInit_ex(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const char * mdname, OSSL_LIB_CTX * libctx, const char * props, EVP_PKEY * pkey, const OSSL_PARAM * params);

c_proto int EVP_DigestSignUpdate(EVP_MD_CTX * ctx, const void * data, size_t dsize);

c_proto int EVP_DigestSignFinal(EVP_MD_CTX * ctx, unsigned char * sigret, size_t * siglen);

c_proto int EVP_CIPHER_CTX_set_key_length(EVP_CIPHER_CTX * x, int keylen);

c_proto int EVP_CIPHER_CTX_rand_key(EVP_CIPHER_CTX * ctx, unsigned char * key);

c_proto const BIO_METHOD * BIO_f_md(void);

c_proto const BIO_METHOD * BIO_f_cipher(void);

c_proto const EVP_MD * EVP_get_digestbyname(const char * name);

c_proto int EVP_PKEY_get_size(const EVP_PKEY * pkey);

c_proto int EVP_CIPHER_param_to_asn1(EVP_CIPHER_CTX * c, ASN1_TYPE * type);

c_proto int EVP_CIPHER_asn1_to_param(EVP_CIPHER_CTX * c, ASN1_TYPE * type);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_encrypt_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_encrypt(EVP_PKEY_CTX * ctx, unsigned char * out, size_t * outlen, const unsigned char * in, size_t inlen);

c_proto int EVP_PKEY_decrypt_init(EVP_PKEY_CTX * ctx);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_CRL;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct x509_attributes_st;

c_typedef struct x509_attributes_st X509_ATTRIBUTE;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_typedef void (*sk_X509_ATTRIBUTE_freefunc)(X509_ATTRIBUTE *);

c_typedef X509_ATTRIBUTE * (*sk_X509_ATTRIBUTE_copyfunc)(const X509_ATTRIBUTE *);

c_fn static inline void sk_X509_ATTRIBUTE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_ATTRIBUTE_freefunc freefunc = (sk_X509_ATTRIBUTE_freefunc)freefunc_arg;
  freefunc((X509_ATTRIBUTE *)ptr);
}

c_fn static inline void * sk_X509_ATTRIBUTE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_ATTRIBUTE_copyfunc copyfunc = (sk_X509_ATTRIBUTE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_ATTRIBUTE *)ptr);
}

c_fn static inline int sk_X509_ATTRIBUTE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_ATTRIBUTE *const *, const X509_ATTRIBUTE *const *) = (int (*)(const X509_ATTRIBUTE *const *, const X509_ATTRIBUTE *const *))(cmp);
  const X509_ATTRIBUTE *const * at = (const X509_ATTRIBUTE *const *)a;
  const X509_ATTRIBUTE *const * bt = (const X509_ATTRIBUTE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_ATTRIBUTE * ossl_check_X509_ATTRIBUTE_type(X509_ATTRIBUTE * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_ATTRIBUTE_sk_type(const struct stack_st_X509_ATTRIBUTE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_ATTRIBUTE_sk_type(struct stack_st_X509_ATTRIBUTE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_copyfunc ossl_check_X509_ATTRIBUTE_copyfunc_type(sk_X509_ATTRIBUTE_copyfunc cpy) {
  return (OPENSSL_sk_copyfunc)cpy;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_ATTRIBUTE_freefunc_type(sk_X509_ATTRIBUTE_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto int X509_verify_cert(X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_init(X509_STORE_CTX * ctx, X509_STORE * trust_store, const X509 * target, struct stack_st_X509 * untrusted);

c_proto void X509_STORE_CTX_set0_crls(X509_STORE_CTX * ctx, struct stack_st_X509_CRL * sk);

c_proto int X509_STORE_CTX_set_purpose(X509_STORE_CTX * ctx, int purpose);

c_struct PKCS7_CTX_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_typedef struct PKCS7_CTX_st PKCS7_CTX;

c_struct pkcs7_issuer_and_serial_st {
  X509_NAME * issuer;
  ASN1_INTEGER * serial;
};

c_typedef struct pkcs7_issuer_and_serial_st PKCS7_ISSUER_AND_SERIAL;

c_struct pkcs7_signer_info_st {
  ASN1_INTEGER * version;
  PKCS7_ISSUER_AND_SERIAL * issuer_and_serial;
  X509_ALGOR * digest_alg;
  struct stack_st_X509_ATTRIBUTE * auth_attr;
  X509_ALGOR * digest_enc_alg;
  ASN1_OCTET_STRING * enc_digest;
  struct stack_st_X509_ATTRIBUTE * unauth_attr;
  EVP_PKEY * pkey;
  const PKCS7_CTX * ctx;
};

c_typedef struct pkcs7_signer_info_st PKCS7_SIGNER_INFO;

c_fwd struct stack_st_PKCS7_SIGNER_INFO;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_PKCS7_SIGNER_INFO_sk_type(const struct stack_st_PKCS7_SIGNER_INFO * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_struct pkcs7_recip_info_st {
  ASN1_INTEGER * version;
  PKCS7_ISSUER_AND_SERIAL * issuer_and_serial;
  X509_ALGOR * key_enc_algor;
  ASN1_OCTET_STRING * enc_key;
  X509 * cert;
  const PKCS7_CTX * ctx;
};

c_typedef struct pkcs7_recip_info_st PKCS7_RECIP_INFO;

c_fwd struct stack_st_PKCS7_RECIP_INFO;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_PKCS7_RECIP_INFO_sk_type(const struct stack_st_PKCS7_RECIP_INFO * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct pkcs7_st;

c_struct pkcs7_signed_st {
  ASN1_INTEGER * version;
  struct stack_st_X509_ALGOR * md_algs;
  struct stack_st_X509 * cert;
  struct stack_st_X509_CRL * crl;
  struct stack_st_PKCS7_SIGNER_INFO * signer_info;
  struct pkcs7_st * contents;
};

c_typedef struct pkcs7_signed_st PKCS7_SIGNED;

c_struct pkcs7_enc_content_st {
  ASN1_OBJECT * content_type;
  X509_ALGOR * algorithm;
  ASN1_OCTET_STRING * enc_data;
  const EVP_CIPHER * cipher;
  const PKCS7_CTX * ctx;
};

c_typedef struct pkcs7_enc_content_st PKCS7_ENC_CONTENT;

c_struct pkcs7_enveloped_st {
  ASN1_INTEGER * version;
  struct stack_st_PKCS7_RECIP_INFO * recipientinfo;
  PKCS7_ENC_CONTENT * enc_data;
};

c_typedef struct pkcs7_enveloped_st PKCS7_ENVELOPE;

c_struct pkcs7_signedandenveloped_st {
  ASN1_INTEGER * version;
  struct stack_st_X509_ALGOR * md_algs;
  struct stack_st_X509 * cert;
  struct stack_st_X509_CRL * crl;
  struct stack_st_PKCS7_SIGNER_INFO * signer_info;
  PKCS7_ENC_CONTENT * enc_data;
  struct stack_st_PKCS7_RECIP_INFO * recipientinfo;
};

c_typedef struct pkcs7_signedandenveloped_st PKCS7_SIGN_ENVELOPE;

c_struct pkcs7_digest_st {
  ASN1_INTEGER * version;
  X509_ALGOR * md;
  struct pkcs7_st * contents;
  ASN1_OCTET_STRING * digest;
};

c_typedef struct pkcs7_digest_st PKCS7_DIGEST;

c_struct pkcs7_encrypted_st {
  ASN1_INTEGER * version;
  PKCS7_ENC_CONTENT * enc_data;
};

c_typedef struct pkcs7_encrypted_st PKCS7_ENCRYPT;

c_struct pkcs7_st {
  unsigned char * asn1;
  long length;
  int state;
  int detached;
  ASN1_OBJECT * type;
  union {
    char * ptr;
    ASN1_OCTET_STRING * data;
    PKCS7_SIGNED * sign;
    PKCS7_ENVELOPE * enveloped;
    PKCS7_SIGN_ENVELOPE * signed_and_enveloped;
    PKCS7_DIGEST * digest;
    PKCS7_ENCRYPT * encrypted;
    ASN1_TYPE * other;
  } d;
  PKCS7_CTX ctx;
};

c_typedef struct pkcs7_st PKCS7;

c_proto extern const ASN1_ITEM * PKCS7_ATTR_SIGN_it(void);

c_proto extern const ASN1_ITEM * PKCS7_ATTR_VERIFY_it(void);

c_proto long PKCS7_ctrl(PKCS7 * p7, int cmd, long larg, char * parg);

c_proto int PKCS7_type_is_other(PKCS7 * p7);

c_proto int PKCS7_SIGNER_INFO_sign(PKCS7_SIGNER_INFO * si);

c_proto int PKCS7_signatureVerify(BIO * bio, PKCS7 * p7, PKCS7_SIGNER_INFO * si, const X509 * signer);

c_proto ASN1_OCTET_STRING * PKCS7_get_octet_string(PKCS7 * p7);

c_proto const ASN1_OCTET_STRING * PKCS7_digest_from_attributes(struct stack_st_X509_ATTRIBUTE * sk);

c_proto const ASN1_TYPE * PKCS7_get_signed_attribute(const PKCS7_SIGNER_INFO * si, int nid);

c_proto int PKCS7_add0_attrib_signing_time(PKCS7_SIGNER_INFO * si, ASN1_TIME * t);

c_proto int PKCS7_add1_attrib_digest(PKCS7_SIGNER_INFO * si, const unsigned char * md, int mdlen);

c_proto extern X509_ATTRIBUTE * X509_ATTRIBUTE_dup(const X509_ATTRIBUTE * a);

c_proto extern void X509_ATTRIBUTE_free(X509_ATTRIBUTE * a);

c_proto X509_ATTRIBUTE * X509_ATTRIBUTE_create(int nid, int atrtype, void * value);

c_proto const ASN1_INTEGER * X509_get0_serialNumber(const X509 * x);

c_proto const X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_proto int X509_NAME_cmp(const X509_NAME * a, const X509_NAME * b);

c_proto int X509at_get_attr_by_NID(const struct stack_st_X509_ATTRIBUTE * x, int nid, int lastpos);

c_proto X509_ATTRIBUTE * X509at_get_attr(const struct stack_st_X509_ATTRIBUTE * x, int loc);

c_proto const ASN1_OBJECT * X509_ATTRIBUTE_get0_object(const X509_ATTRIBUTE * attr);

c_proto const ASN1_TYPE * X509_ATTRIBUTE_get0_type(const X509_ATTRIBUTE * attr, int idx);

c_proto X509 * X509_find_by_issuer_and_serial(const struct stack_st_X509 * sk, const X509_NAME * name, const ASN1_INTEGER * serial);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_clear_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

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

c_struct evp_pkey_ctx_st {
  int operation;
  OSSL_LIB_CTX * libctx;
  char * propquery;
  const char * keytype;
  EVP_KEYMGMT * keymgmt;
  union {
    struct {
      void * genctx;
    } keymgmt;
    struct {
      EVP_KEYEXCH * exchange;
      void * algctx;
    } kex;
    struct {
      EVP_SIGNATURE * signature;
      void * algctx;
    } sig;
    struct {
      EVP_ASYM_CIPHER * cipher;
      void * algctx;
    } ciph;
    struct {
      EVP_KEM * kem;
      void * algctx;
    } encap;
  } op;
  struct {
    char * dist_id_name;
    void * dist_id;
    size_t dist_id_len;
    unsigned int dist_id_set : 1;
  } cached_parameters;
  void * app_data;
  EVP_PKEY_gen_cb * pkey_gencb;
  int * keygen_info;
  int keygen_info_count;
  int legacy_keytype;
  EVP_PKEY * pkey;
  EVP_PKEY * peerkey;
  void * data;
  BIGNUM * rsa_pubexp;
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

c_fwd struct stack_st_OP_CACHE_ELEM;

c_union legacy_pkey_st {
  void * ptr;
  struct rsa_st * rsa;
  struct dsa_st * dsa;
  struct dh_st * dh;
  struct ec_key_st * ec;
  ECX_KEY * ecx;
};

c_struct evp_pkey_st {
  int type;
  int save_type;
  const EVP_PKEY_ASN1_METHOD * ameth;
  union legacy_pkey_st pkey;
  union legacy_pkey_st legacy_cache_pkey;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  struct stack_st_X509_ATTRIBUTE * attributes;
  int save_parameters;
  CRYPTO_EX_DATA ex_data;
  EVP_KEYMGMT * keymgmt;
  void * keydata;
  size_t dirty_cnt;
  struct stack_st_OP_CACHE_ELEM * operation_cache;
  size_t dirty_cnt_copy;
  struct {
    int bits;
    int security_bits;
    int security_category;
    int size;
  } cache;
};

c_proto int evp_pkey_decrypt_alloc(EVP_PKEY_CTX * ctx, unsigned char * * outp, size_t * outlenp, size_t expected_outlen, const unsigned char * in, size_t inlen);

c_proto const PKCS7_CTX * ossl_pkcs7_get0_ctx(const PKCS7 * p7);

c_proto OSSL_LIB_CTX * ossl_pkcs7_ctx_get0_libctx(const PKCS7_CTX * ctx);

c_proto const char * ossl_pkcs7_ctx_get0_propq(const PKCS7_CTX * ctx);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct evp_pkey_asn1_method_st {
  int pkey_id;
  int pkey_base_id;
  unsigned long pkey_flags;
  char * pem_str;
  char * info;
  int (*pub_decode)(EVP_PKEY *, const X509_PUBKEY *);
  int (*pub_encode)(X509_PUBKEY *, const EVP_PKEY *);
  int (*pub_cmp)(const EVP_PKEY *, const EVP_PKEY *);
  int (*pub_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*priv_decode)(EVP_PKEY *, const PKCS8_PRIV_KEY_INFO *);
  int (*priv_encode)(PKCS8_PRIV_KEY_INFO *, const EVP_PKEY *);
  int (*priv_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*pkey_size)(const EVP_PKEY *);
  int (*pkey_bits)(const EVP_PKEY *);
  int (*pkey_security_bits)(const EVP_PKEY *);
  int (*param_decode)(EVP_PKEY *, const unsigned char * *, int);
  int (*param_encode)(const EVP_PKEY *, unsigned char * *);
  int (*param_missing)(const EVP_PKEY *);
  int (*param_copy)(EVP_PKEY *, const EVP_PKEY *);
  int (*param_cmp)(const EVP_PKEY *, const EVP_PKEY *);
  int (*param_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*sig_print)(BIO *, const X509_ALGOR *, const ASN1_STRING *, int, ASN1_PCTX *);
  void (*pkey_free)(EVP_PKEY *);
  int (*pkey_ctrl)(EVP_PKEY *, int, long, void *);
  int (*old_priv_decode)(EVP_PKEY *, const unsigned char * *, int);
  int (*old_priv_encode)(const EVP_PKEY *, unsigned char * *);
  int (*item_verify)(EVP_MD_CTX *, const ASN1_ITEM *, const void *, const X509_ALGOR *, const ASN1_BIT_STRING *, EVP_PKEY *);
  int (*item_sign)(EVP_MD_CTX *, const ASN1_ITEM *, const void *, X509_ALGOR *, X509_ALGOR *, ASN1_BIT_STRING *);
  int (*siginf_set)(X509_SIG_INFO *, const X509_ALGOR *, const ASN1_STRING *);
  int (*pkey_check)(const EVP_PKEY *);
  int (*pkey_public_check)(const EVP_PKEY *);
  int (*pkey_param_check)(const EVP_PKEY *);
  int (*set_priv_key)(EVP_PKEY *, const unsigned char *, size_t);
  int (*set_pub_key)(EVP_PKEY *, const unsigned char *, size_t);
  int (*get_priv_key)(const EVP_PKEY *, unsigned char *, size_t *);
  int (*get_pub_key)(const EVP_PKEY *, unsigned char *, size_t *);
  size_t (*dirty_cnt)(const EVP_PKEY *);
  int (*export_to)(const EVP_PKEY *, void *, OSSL_FUNC_keymgmt_import_fn *, OSSL_LIB_CTX *, const char *);
  OSSL_CALLBACK * import_from;
  int (*copy)(EVP_PKEY *, EVP_PKEY *);
  int (*priv_decode_ex)(EVP_PKEY *, const PKCS8_PRIV_KEY_INFO *, OSSL_LIB_CTX *, const char *);
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_struct asn1_pctx_st {
  unsigned long flags;
  unsigned long nm_flags;
  unsigned long cert_flags;
  unsigned long oid_flags;
  unsigned long str_flags;
};

c_proto static int add_attribute(struct stack_st_X509_ATTRIBUTE * * sk, int nid, int atrtype, void * value);

c_proto static const ASN1_TYPE * get_attribute(const struct stack_st_X509_ATTRIBUTE * sk, int nid);

c_fn int PKCS7_type_is_other(PKCS7 * p7) {
  int isOther = 1;
  int nid = OBJ_obj2nid(p7->type);
  switch (nid) {
  case 21:
  case 22:
  case 23:
  case 24:
  case 25:
  case 26:
    isOther = 0;
  break;
  default:
    isOther = 1;
  }
  return isOther;
}

c_fn ASN1_OCTET_STRING * PKCS7_get_octet_string(PKCS7 * p7) {
  if (OBJ_obj2nid((p7)->type) == 21)
    return p7->d.data;
  if (PKCS7_type_is_other(p7) && p7->d.other && (p7->d.other->type == 4))
    return p7->d.other->value.octet_string;
  return ((void *)0);
}

c_fn static ASN1_OCTET_STRING * pkcs7_get1_data(PKCS7 * p7, int streaming) {
  ASN1_OCTET_STRING * os = PKCS7_get_octet_string(p7);
  if (os != ((void *)0)) {
    ASN1_OCTET_STRING * osdup = ASN1_OCTET_STRING_dup(os);
    if (osdup != ((void *)0) && streaming)
      ASN1_STRING_set0(osdup, ((void *)0), 0);
    return osdup;
  }
  if (PKCS7_type_is_other(p7) && (p7->d.other != ((void *)0)) && (p7->d.other->type == 16) && (p7->d.other->value.sequence != ((void *)0)) && (ASN1_STRING_get_length(p7->d.other->value.sequence) > 0)) {
    const unsigned char * data = ASN1_STRING_get0_data(p7->d.other->value.sequence);
    long len;
    int inf;
    int tag;
    int class;
    size_t tmp;
    tmp = ASN1_STRING_get_length(p7->d.other->value.sequence);
    if (tmp > 2147483647)
      return ((void *)0);
    os = ASN1_OCTET_STRING_new();
    if (os == ((void *)0))
      return ((void *)0);
    inf = ASN1_get_object(&data, &len, &tag, &class, (int)tmp);
    if (inf != 32 || tag != 16 || !ASN1_OCTET_STRING_set(os, data, len)) {
      ASN1_OCTET_STRING_free(os);
      os = ((void *)0);
    }
  }
  return os;
}

c_fn static int pkcs7_bio_add_digest(BIO * * pbio, X509_ALGOR * alg, const PKCS7_CTX * ctx) {
  BIO * btmp;
  char name[50];
  EVP_MD * md = ((void *)0);
  if ((btmp = BIO_new(BIO_f_md())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 106, __func__), ERR_set_error)((33), ((32 | (2 << 18L))), ((void *)0));
    goto err;
  }
  OBJ_obj2txt(name, (sizeof((name))), alg->algorithm, 0);
  md = EVP_MD_fetch(ossl_pkcs7_ctx_get0_libctx(ctx), name, ossl_pkcs7_ctx_get0_propq(ctx));
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 116, __func__), ERR_set_error)((33), (109), ((void *)0));
    goto err;
  }
  if (BIO_ctrl(btmp, 111, 0, (void *)(md)) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 121, __func__), ERR_set_error)((33), ((32 | (2 << 18L))), ((void *)0));
    EVP_MD_free(md);
    goto err;
  }
  EVP_MD_free(md);
  if (*pbio == ((void *)0))
    *pbio = btmp;
  else
    if (!BIO_push(*pbio, btmp)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 129, __func__), ERR_set_error)((33), ((32 | (2 << 18L))), ((void *)0));
      goto err;
    }
  btmp = ((void *)0);
  return 1;
  err:
  BIO_free(btmp);
  return 0;
}

c_fn static int pkcs7_encode_rinfo(PKCS7_RECIP_INFO * ri, unsigned char * key, int keylen) {
  EVP_PKEY_CTX * pctx = ((void *)0);
  EVP_PKEY * pkey = ((void *)0);
  unsigned char * ek = ((void *)0);
  int ret = 0;
  size_t eklen;
  const PKCS7_CTX * ctx = ri->ctx;
  pkey = X509_get0_pubkey(ri->cert);
  if (pkey == ((void *)0))
    return 0;
  pctx = EVP_PKEY_CTX_new_from_pkey(ossl_pkcs7_ctx_get0_libctx(ctx), pkey, ossl_pkcs7_ctx_get0_propq(ctx));
  if (pctx == ((void *)0))
    return 0;
  if (EVP_PKEY_encrypt_init(pctx) <= 0)
    goto err;
  if (EVP_PKEY_encrypt(pctx, ((void *)0), &eklen, key, keylen) <= 0)
    goto err;
  ek = CRYPTO_malloc(eklen, "crypto/pkcs7/pk7_doit.c", 166);
  if (ek == ((void *)0))
    goto err;
  if (EVP_PKEY_encrypt(pctx, ek, &eklen, key, keylen) <= 0)
    goto err;
  ASN1_STRING_set0(ri->enc_key, ek, (int)eklen);
  ek = ((void *)0);
  ret = 1;
  err:
  EVP_PKEY_CTX_free(pctx);
  CRYPTO_free(ek, "crypto/pkcs7/pk7_doit.c", 180);
  return ret;
}

c_fn static int pkcs7_decrypt_rinfo(unsigned char * * pek, int * peklen, PKCS7_RECIP_INFO * ri, EVP_PKEY * pkey, size_t fixlen) {
  EVP_PKEY_CTX * pctx = ((void *)0);
  unsigned char * ek = ((void *)0);
  size_t eklen;
  int ret = -1;
  const PKCS7_CTX * ctx = ri->ctx;
  pctx = EVP_PKEY_CTX_new_from_pkey(ossl_pkcs7_ctx_get0_libctx(ctx), pkey, ossl_pkcs7_ctx_get0_propq(ctx));
  if (pctx == ((void *)0))
    return -1;
  if (EVP_PKEY_decrypt_init(pctx) <= 0)
    goto err;
  ret = evp_pkey_decrypt_alloc(pctx, &ek, &eklen, fixlen, ASN1_STRING_get0_data(ri->enc_key), ASN1_STRING_get_length(ri->enc_key));
  if (ret <= 0)
    goto err;
  ret = 1;
  CRYPTO_clear_free(*pek, *peklen, "crypto/pkcs7/pk7_doit.c", 209);
  *pek = ek;
  *peklen = (int)eklen;
  err:
  EVP_PKEY_CTX_free(pctx);
  if (!ret)
    CRYPTO_free(ek, "crypto/pkcs7/pk7_doit.c", 216);
  return ret;
}

c_fn BIO * PKCS7_dataInit(PKCS7 * p7, BIO * bio) {
  int i;
  BIO * out = ((void *)0);
  BIO * btmp = ((void *)0);
  X509_ALGOR * xa = ((void *)0);
  EVP_CIPHER * fetched_cipher = ((void *)0);
  const EVP_CIPHER * cipher;
  const EVP_CIPHER * evp_cipher = ((void *)0);
  struct stack_st_X509_ALGOR * md_sk = ((void *)0);
  struct stack_st_PKCS7_RECIP_INFO * rsk = ((void *)0);
  X509_ALGOR * xalg = ((void *)0);
  PKCS7_RECIP_INFO * ri = ((void *)0);
  ASN1_OCTET_STRING * os = ((void *)0);
  const PKCS7_CTX * p7_ctx;
  OSSL_LIB_CTX * libctx;
  const char * propq;
  if (p7 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 239, __func__), ERR_set_error)((33), (143), ((void *)0));
    return ((void *)0);
  }
  p7_ctx = ossl_pkcs7_get0_ctx(p7);
  libctx = ossl_pkcs7_ctx_get0_libctx(p7_ctx);
  propq = ossl_pkcs7_ctx_get0_propq(p7_ctx);
  if (p7->d.ptr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 257, __func__), ERR_set_error)((33), (122), ((void *)0));
    return ((void *)0);
  }
  i = OBJ_obj2nid(p7->type);
  switch (i) {
  case 22:
    md_sk = p7->d.sign->md_algs;
  if (p7->d.sign->contents == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 267, __func__), ERR_set_error)((33), (122), ((void *)0));
    goto err;
  }
  os = pkcs7_get1_data(p7->d.sign->contents, (p7->state & 256) != 0);
  break;
  case 24:
    rsk = p7->d.signed_and_enveloped->recipientinfo;
  md_sk = p7->d.signed_and_enveloped->md_algs;
  xalg = p7->d.signed_and_enveloped->enc_data->algorithm;
  evp_cipher = p7->d.signed_and_enveloped->enc_data->cipher;
  if (evp_cipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 279, __func__), ERR_set_error)((33), (116), ((void *)0));
    goto err;
  }
  break;
  case 23:
    rsk = p7->d.enveloped->recipientinfo;
  xalg = p7->d.enveloped->enc_data->algorithm;
  evp_cipher = p7->d.enveloped->enc_data->cipher;
  if (evp_cipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 288, __func__), ERR_set_error)((33), (116), ((void *)0));
    goto err;
  }
  break;
  case 25:
    xa = p7->d.digest->md;
  if (p7->d.digest->contents == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 295, __func__), ERR_set_error)((33), (122), ((void *)0));
    goto err;
  }
  os = pkcs7_get1_data(p7->d.digest->contents, (p7->state & 256) != 0);
  break;
  case 21:
    break;
  default:
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 304, __func__), ERR_set_error)((33), (112), ((void *)0));
  goto err;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_ALGOR_sk_type(md_sk)); i++)
    if (!pkcs7_bio_add_digest(&out, ((X509_ALGOR *)OPENSSL_sk_value(ossl_check_const_X509_ALGOR_sk_type(md_sk), (i))), p7_ctx))
      goto err;
  if (xa && !pkcs7_bio_add_digest(&out, xa, p7_ctx))
    goto err;
  if (evp_cipher != ((void *)0)) {
    unsigned char key[64];
    unsigned char iv[16];
    int keylen;
    int ivlen;
    EVP_CIPHER_CTX * ctx;
    if ((btmp = BIO_new(BIO_f_cipher())) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 322, __func__), ERR_set_error)((33), ((32 | (2 << 18L))), ((void *)0));
      goto err;
    }
    BIO_ctrl(btmp, 129, 0, (&ctx));
    keylen = EVP_CIPHER_get_key_length(evp_cipher);
    ivlen = EVP_CIPHER_get_iv_length(evp_cipher);
    xalg->algorithm = OBJ_nid2obj(EVP_CIPHER_get_type(evp_cipher));
    if (ivlen > 0)
      if (RAND_bytes_ex(libctx, iv, ivlen, 0) <= 0)
        goto err;
    (void)ERR_set_mark();
    fetched_cipher = EVP_CIPHER_fetch(libctx, EVP_CIPHER_get0_name(evp_cipher), propq);
    (void)ERR_pop_to_mark();
    if (fetched_cipher != ((void *)0))
      cipher = fetched_cipher;
    else
      cipher = evp_cipher;
    if (EVP_CipherInit_ex(ctx, cipher, ((void *)0), ((void *)0), ((void *)0), 1) <= 0)
      goto err;
    EVP_CIPHER_free(fetched_cipher);
    fetched_cipher = ((void *)0);
    if (EVP_CIPHER_CTX_rand_key(ctx, key) <= 0)
      goto err;
    if (EVP_CipherInit_ex(ctx, ((void *)0), ((void *)0), key, iv, 1) <= 0)
      goto err;
    if (ivlen > 0) {
      if (xalg->parameter == ((void *)0)) {
        xalg->parameter = ASN1_TYPE_new();
        if (xalg->parameter == ((void *)0))
          goto err;
      }
      if (EVP_CIPHER_param_to_asn1(ctx, xalg->parameter) <= 0) {
        ASN1_TYPE_free(xalg->parameter);
        xalg->parameter = ((void *)0);
        goto err;
      }
    }
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_PKCS7_RECIP_INFO_sk_type(rsk)); i++) {
      ri = ((PKCS7_RECIP_INFO *)OPENSSL_sk_value(ossl_check_const_PKCS7_RECIP_INFO_sk_type(rsk), (i)));
      if (pkcs7_encode_rinfo(ri, key, keylen) <= 0)
        goto err;
    }
    OPENSSL_cleanse(key, keylen);
    if (out == ((void *)0))
      out = btmp;
    else
      BIO_push(out, btmp);
    btmp = ((void *)0);
  }
  if (bio == ((void *)0)) {
    if (((OBJ_obj2nid((p7)->type) == 22) && PKCS7_ctrl(p7, 2, 0, ((void *)0)))) {
      bio = BIO_new(BIO_s_null());
    } else
      if (os != ((void *)0) && ASN1_STRING_get_length(os) > 0) {
        bio = BIO_new(BIO_s_mem());
        if (bio != ((void *)0)) {
          BIO_ctrl(bio, 130, 0, ((void *)0));
          const unsigned char * os_data = ASN1_STRING_get0_data(os);
          size_t os_len = ASN1_STRING_get_length(os);
          if (os_len > 2147483647 || BIO_write(bio, os_data, (int)os_len) != (int)os_len) {
            BIO_free_all(bio);
            bio = ((void *)0);
          }
        }
      } else {
        bio = BIO_new(BIO_s_mem());
        if (bio == ((void *)0))
          goto err;
        BIO_ctrl(bio, 130, 0, ((void *)0));
      }
    if (bio == ((void *)0))
      goto err;
  }
  if (out)
    BIO_push(out, bio);
  else
    out = bio;
  ASN1_OCTET_STRING_free(os);
  return out;
  err:
  ASN1_OCTET_STRING_free(os);
  EVP_CIPHER_free(fetched_cipher);
  BIO_free_all(out);
  BIO_free_all(btmp);
  return ((void *)0);
}

c_fn static int pkcs7_cmp_ri(PKCS7_RECIP_INFO * ri, X509 * pcert) {
  int ret;
  ret = X509_NAME_cmp(ri->issuer_and_serial->issuer, X509_get_issuer_name(pcert));
  if (ret)
    return ret;
  return ASN1_INTEGER_cmp(X509_get0_serialNumber(pcert), ri->issuer_and_serial->serial);
}

c_fn BIO * PKCS7_dataDecode(PKCS7 * p7, EVP_PKEY * pkey, BIO * in_bio, X509 * pcert) {
  int i;
  int len;
  BIO * out = ((void *)0);
  BIO * btmp = ((void *)0);
  BIO * etmp = ((void *)0);
  BIO * bio = ((void *)0);
  X509_ALGOR * xa;
  ASN1_OCTET_STRING * data_body = ((void *)0);
  EVP_MD * md = ((void *)0);
  EVP_CIPHER * cipher = ((void *)0);
  EVP_CIPHER_CTX * evp_ctx = ((void *)0);
  X509_ALGOR * enc_alg = ((void *)0);
  struct stack_st_X509_ALGOR * md_sk = ((void *)0);
  struct stack_st_PKCS7_RECIP_INFO * rsk = ((void *)0);
  PKCS7_RECIP_INFO * ri = ((void *)0);
  unsigned char * ek = ((void *)0);
  unsigned char * tkey = ((void *)0);
  int eklen = 0;
  int tkeylen = 0;
  char name[50];
  const PKCS7_CTX * p7_ctx;
  OSSL_LIB_CTX * libctx;
  const char * propq;
  if (p7 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 458, __func__), ERR_set_error)((33), (143), ((void *)0));
    return ((void *)0);
  }
  p7_ctx = ossl_pkcs7_get0_ctx(p7);
  libctx = ossl_pkcs7_ctx_get0_libctx(p7_ctx);
  propq = ossl_pkcs7_ctx_get0_propq(p7_ctx);
  if (p7->d.ptr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 467, __func__), ERR_set_error)((33), (122), ((void *)0));
    return ((void *)0);
  }
  i = OBJ_obj2nid(p7->type);
  switch (i) {
  case 22:
    if (p7->d.sign->contents == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 482, __func__), ERR_set_error)((33), (122), ((void *)0));
      goto err;
    }
  data_body = PKCS7_get_octet_string(p7->d.sign->contents);
  if (!((OBJ_obj2nid((p7)->type) == 22) && PKCS7_ctrl(p7, 2, 0, ((void *)0))) && data_body == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 487, __func__), ERR_set_error)((33), (155), ((void *)0));
    goto err;
  }
  md_sk = p7->d.sign->md_algs;
  break;
  case 24:
    rsk = p7->d.signed_and_enveloped->recipientinfo;
  md_sk = p7->d.signed_and_enveloped->md_algs;
  data_body = p7->d.signed_and_enveloped->enc_data->enc_data;
  enc_alg = p7->d.signed_and_enveloped->enc_data->algorithm;
  OBJ_obj2txt(name, (sizeof((name))), enc_alg->algorithm, 0);
  cipher = EVP_CIPHER_fetch(libctx, name, propq);
  if (cipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 504, __func__), ERR_set_error)((33), (111), ((void *)0));
    goto err;
  }
  break;
  case 23:
    rsk = p7->d.enveloped->recipientinfo;
  enc_alg = p7->d.enveloped->enc_data->algorithm;
  data_body = p7->d.enveloped->enc_data->enc_data;
  OBJ_obj2txt(name, (sizeof((name))), enc_alg->algorithm, 0);
  cipher = EVP_CIPHER_fetch(libctx, name, propq);
  if (cipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 518, __func__), ERR_set_error)((33), (111), ((void *)0));
    goto err;
  }
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 523, __func__), ERR_set_error)((33), (112), ((void *)0));
  goto err;
  }
  if (data_body == ((void *)0) && in_bio == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 529, __func__), ERR_set_error)((33), (122), ((void *)0));
    goto err;
  }
  if (md_sk != ((void *)0)) {
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_ALGOR_sk_type(md_sk)); i++) {
      xa = ((X509_ALGOR *)OPENSSL_sk_value(ossl_check_const_X509_ALGOR_sk_type(md_sk), (i)));
      if ((btmp = BIO_new(BIO_f_md())) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 538, __func__), ERR_set_error)((33), ((32 | (2 << 18L))), ((void *)0));
        goto err;
      }
      OBJ_obj2txt(name, (sizeof((name))), xa->algorithm, 0);
      md = EVP_MD_fetch(libctx, name, propq);
      if (md == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 547, __func__), ERR_set_error)((33), (109), ((void *)0));
        goto err;
      }
      if (BIO_ctrl(btmp, 111, 0, (void *)(md)) <= 0) {
        EVP_MD_free(md);
        (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 553, __func__), ERR_set_error)((33), ((32 | (2 << 18L))), ((void *)0));
        goto err;
      }
      EVP_MD_free(md);
      if (out == ((void *)0))
        out = btmp;
      else
        BIO_push(out, btmp);
      btmp = ((void *)0);
    }
  }
  if (cipher != ((void *)0)) {
    if ((etmp = BIO_new(BIO_f_cipher())) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 567, __func__), ERR_set_error)((33), ((32 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (pcert) {
      for (i = 0; i < OPENSSL_sk_num(ossl_check_const_PKCS7_RECIP_INFO_sk_type(rsk)); i++) {
        ri = ((PKCS7_RECIP_INFO *)OPENSSL_sk_value(ossl_check_const_PKCS7_RECIP_INFO_sk_type(rsk), (i)));
        if (!pkcs7_cmp_ri(ri, pcert))
          break;
        ri = ((void *)0);
      }
      if (ri == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 590, __func__), ERR_set_error)((33), (115), ((void *)0));
        goto err;
      }
    }
    if (pcert == ((void *)0)) {
      for (i = 0; i < OPENSSL_sk_num(ossl_check_const_PKCS7_RECIP_INFO_sk_type(rsk)); i++) {
        ri = ((PKCS7_RECIP_INFO *)OPENSSL_sk_value(ossl_check_const_PKCS7_RECIP_INFO_sk_type(rsk), (i)));
        ri->ctx = p7_ctx;
        if (pkcs7_decrypt_rinfo(&ek, &eklen, ri, pkey, EVP_CIPHER_get_key_length(cipher)) < 0)
          goto err;
        ERR_clear_error();
      }
    } else {
      ri->ctx = p7_ctx;
      if (pkcs7_decrypt_rinfo(&ek, &eklen, ri, pkey, 0) < 0)
        goto err;
      ERR_clear_error();
    }
    evp_ctx = ((void *)0);
    BIO_ctrl(etmp, 129, 0, (&evp_ctx));
    if (EVP_CipherInit_ex(evp_ctx, cipher, ((void *)0), ((void *)0), ((void *)0), 0) <= 0)
      goto err;
    if (EVP_CIPHER_asn1_to_param(evp_ctx, enc_alg->parameter) <= 0)
      goto err;
    len = EVP_CIPHER_CTX_get_key_length(evp_ctx);
    if (len <= 0)
      goto err;
    tkeylen = (size_t)len;
    tkey = CRYPTO_malloc(tkeylen, "crypto/pkcs7/pk7_doit.c", 629);
    if (tkey == ((void *)0))
      goto err;
    if (EVP_CIPHER_CTX_rand_key(evp_ctx, tkey) <= 0)
      goto err;
    if (ek == ((void *)0)) {
      ek = tkey;
      eklen = tkeylen;
      tkey = ((void *)0);
    }
    if (eklen != EVP_CIPHER_CTX_get_key_length(evp_ctx)) {
      if (EVP_CIPHER_CTX_set_key_length(evp_ctx, eklen) <= 0) {
        CRYPTO_clear_free(ek, eklen, "crypto/pkcs7/pk7_doit.c", 648);
        ek = tkey;
        eklen = tkeylen;
        tkey = ((void *)0);
      }
    }
    ERR_clear_error();
    if (EVP_CipherInit_ex(evp_ctx, ((void *)0), ((void *)0), ek, ((void *)0), 0) <= 0)
      goto err;
    CRYPTO_clear_free(ek, eklen, "crypto/pkcs7/pk7_doit.c", 659);
    ek = ((void *)0);
    CRYPTO_clear_free(tkey, tkeylen, "crypto/pkcs7/pk7_doit.c", 661);
    tkey = ((void *)0);
    if (out == ((void *)0))
      out = etmp;
    else
      BIO_push(out, etmp);
    etmp = ((void *)0);
  }
  if (in_bio != ((void *)0)) {
    bio = in_bio;
  } else {
    size_t data_body_len = ASN1_STRING_get_length(data_body);
    if (data_body_len > 2147483647)
      goto err;
    if (data_body_len > 0)
      bio = BIO_new_mem_buf(ASN1_STRING_get0_data(data_body), (int)data_body_len);
    else {
      bio = BIO_new(BIO_s_mem());
      if (bio == ((void *)0))
        goto err;
      BIO_ctrl(bio, 130, 0, ((void *)0));
    }
    if (bio == ((void *)0))
      goto err;
  }
  if (out == ((void *)0))
    out = bio;
  else
    BIO_push(out, bio);
  bio = ((void *)0);
  EVP_CIPHER_free(cipher);
  return out;
  err:
  EVP_CIPHER_free(cipher);
  CRYPTO_clear_free(ek, eklen, "crypto/pkcs7/pk7_doit.c", 698);
  CRYPTO_clear_free(tkey, tkeylen, "crypto/pkcs7/pk7_doit.c", 699);
  BIO_free_all(out);
  BIO_free_all(btmp);
  BIO_free_all(etmp);
  BIO_free_all(bio);
  return ((void *)0);
}

c_fn static BIO * PKCS7_find_digest(EVP_MD_CTX * * pmd, BIO * bio, int nid) {
  for (; ; ) {
    bio = BIO_find_type(bio, (8 | 512));
    if (bio == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 712, __func__), ERR_set_error)((33), (108), ((void *)0));
      return ((void *)0);
    }
    BIO_ctrl(bio, 120, 0, (pmd));
    if (*pmd == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 717, __func__), ERR_set_error)((33), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return ((void *)0);
    }
    if (EVP_MD_get_type(EVP_MD_CTX_get0_md(*pmd)) == nid)
      return bio;
    bio = BIO_next(bio);
  }
  return ((void *)0);
}

c_fn static int do_pkcs7_signed_attrib(PKCS7_SIGNER_INFO * si, EVP_MD_CTX * mctx) {
  unsigned char md_data[64];
  unsigned int md_len;
  if (!PKCS7_get_signed_attribute(si, 52)) {
    if (!PKCS7_add0_attrib_signing_time(si, ((void *)0))) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 735, __func__), ERR_set_error)((33), ((33 | (2 << 18L))), ((void *)0));
      return 0;
    }
  }
  if (!EVP_DigestFinal_ex(mctx, md_data, &md_len)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 742, __func__), ERR_set_error)((33), ((6 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!PKCS7_add1_attrib_digest(si, md_data, md_len)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 746, __func__), ERR_set_error)((33), ((33 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!PKCS7_SIGNER_INFO_sign(si))
    return 0;
  return 1;
}

c_fn int PKCS7_dataFinal(PKCS7 * p7, BIO * bio) {
  int ret = 0;
  int i;
  int j;
  BIO * btmp;
  PKCS7_SIGNER_INFO * si;
  EVP_MD_CTX * mdc;
  EVP_MD_CTX * ctx_tmp;
  struct stack_st_X509_ATTRIBUTE * sk;
  struct stack_st_PKCS7_SIGNER_INFO * si_sk = ((void *)0);
  ASN1_OCTET_STRING * os = ((void *)0);
  const PKCS7_CTX * p7_ctx;
  if (p7 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 770, __func__), ERR_set_error)((33), (143), ((void *)0));
    return 0;
  }
  p7_ctx = ossl_pkcs7_get0_ctx(p7);
  if (p7->d.ptr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 777, __func__), ERR_set_error)((33), (122), ((void *)0));
    return 0;
  }
  ctx_tmp = EVP_MD_CTX_new();
  if (ctx_tmp == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 783, __func__), ERR_set_error)((33), ((6 | (2 << 18L))), ((void *)0));
    return 0;
  }
  i = OBJ_obj2nid(p7->type);
  switch (i) {
  case 21:
    os = p7->d.data;
  break;
  case 24:
    si_sk = p7->d.signed_and_enveloped->signer_info;
  os = p7->d.signed_and_enveloped->enc_data->enc_data;
  if (os == ((void *)0)) {
    os = ASN1_OCTET_STRING_new();
    if (os == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 800, __func__), ERR_set_error)((33), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    p7->d.signed_and_enveloped->enc_data->enc_data = os;
  }
  break;
  case 23:
    os = p7->d.enveloped->enc_data->enc_data;
  if (os == ((void *)0)) {
    os = ASN1_OCTET_STRING_new();
    if (os == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 812, __func__), ERR_set_error)((33), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    p7->d.enveloped->enc_data->enc_data = os;
  }
  break;
  case 22:
    si_sk = p7->d.sign->signer_info;
  if (p7->d.sign->contents == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 821, __func__), ERR_set_error)((33), (122), ((void *)0));
    goto err;
  }
  os = PKCS7_get_octet_string(p7->d.sign->contents);
  if ((OBJ_obj2nid((p7->d.sign->contents)->type) == 21) && p7->detached) {
    ASN1_OCTET_STRING_free(os);
    os = ((void *)0);
    p7->d.sign->contents->d.data = ((void *)0);
  }
  break;
  case 25:
    if (p7->d.digest->contents == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 835, __func__), ERR_set_error)((33), (122), ((void *)0));
      goto err;
    }
  os = PKCS7_get_octet_string(p7->d.digest->contents);
  if ((OBJ_obj2nid((p7->d.digest->contents)->type) == 21) && p7->detached) {
    ASN1_OCTET_STRING_free(os);
    os = ((void *)0);
    p7->d.digest->contents->d.data = ((void *)0);
  }
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 848, __func__), ERR_set_error)((33), (112), ((void *)0));
  goto err;
  }
  if (si_sk != ((void *)0)) {
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_PKCS7_SIGNER_INFO_sk_type(si_sk)); i++) {
      si = ((PKCS7_SIGNER_INFO *)OPENSSL_sk_value(ossl_check_const_PKCS7_SIGNER_INFO_sk_type(si_sk), (i)));
      if (si->pkey == ((void *)0))
        continue;
      j = OBJ_obj2nid(si->digest_alg->algorithm);
      btmp = bio;
      btmp = PKCS7_find_digest(&mdc, btmp, j);
      if (btmp == ((void *)0))
        goto err;
      if (!EVP_MD_CTX_copy_ex(ctx_tmp, mdc))
        goto err;
      sk = si->auth_attr;
      if (OPENSSL_sk_num(ossl_check_const_X509_ATTRIBUTE_sk_type(sk)) > 0) {
        if (!do_pkcs7_signed_attrib(si, ctx_tmp))
          goto err;
      } else {
        unsigned char * abuf = ((void *)0);
        unsigned int abuflen = EVP_PKEY_get_size(si->pkey);
        if (abuflen == 0 || (abuf = CRYPTO_malloc(abuflen, "crypto/pkcs7/pk7_doit.c", 886)) == ((void *)0))
          goto err;
        if (!EVP_SignFinal_ex(ctx_tmp, abuf, &abuflen, si->pkey, ossl_pkcs7_ctx_get0_libctx(p7_ctx), ossl_pkcs7_ctx_get0_propq(p7_ctx))) {
          CRYPTO_free(abuf, "crypto/pkcs7/pk7_doit.c", 892);
          (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 893, __func__), ERR_set_error)((33), ((6 | (2 << 18L))), ((void *)0));
          goto err;
        }
        ASN1_STRING_set0(si->enc_digest, abuf, abuflen);
      }
    }
  } else
    if (i == 25) {
      unsigned char md_data[64];
      unsigned int md_len;
      if (!PKCS7_find_digest(&mdc, bio, OBJ_obj2nid(p7->d.digest->md->algorithm)))
        goto err;
      if (!EVP_DigestFinal_ex(mdc, md_data, &md_len))
        goto err;
      if (!ASN1_OCTET_STRING_set(p7->d.digest->digest, md_data, md_len))
        goto err;
    }
  if (!((OBJ_obj2nid((p7)->type) == 22) && PKCS7_ctrl(p7, 2, 0, ((void *)0)))) {
    if (os == ((void *)0))
      goto err;
    if (!(p7->state & 256)) {
      char * cont;
      long contlen;
      btmp = BIO_find_type(bio, (1 | 1024));
      if (btmp == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 923, __func__), ERR_set_error)((33), (107), ((void *)0));
        goto err;
      }
      contlen = BIO_ctrl(btmp, 3, 0, (char *)(&cont));
      BIO_set_flags(btmp, 512);
      BIO_ctrl(btmp, 130, 0, ((void *)0));
      ASN1_STRING_set0(os, (unsigned char *)cont, contlen);
    }
  }
  ret = 1;
  err:
  EVP_MD_CTX_free(ctx_tmp);
  return ret;
}

c_fn int PKCS7_SIGNER_INFO_sign(PKCS7_SIGNER_INFO * si) {
  EVP_MD_CTX * mctx;
  EVP_PKEY_CTX * pctx = ((void *)0);
  unsigned char * abuf = ((void *)0);
  int alen;
  size_t siglen;
  const EVP_MD * md = ((void *)0);
  const PKCS7_CTX * ctx = si->ctx;
  md = EVP_get_digestbyname(OBJ_nid2sn(OBJ_obj2nid(si->digest_alg->algorithm)));
  if (md == ((void *)0))
    return 0;
  mctx = EVP_MD_CTX_new();
  if (mctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 958, __func__), ERR_set_error)((33), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_DigestSignInit_ex(mctx, &pctx, EVP_MD_get0_name(md), ossl_pkcs7_ctx_get0_libctx(ctx), ossl_pkcs7_ctx_get0_propq(ctx), si->pkey, ((void *)0)) <= 0)
    goto err;
  alen = ASN1_item_i2d((ASN1_VALUE *)si->auth_attr, &abuf, (PKCS7_ATTR_SIGN_it()));
  if (alen < 0 || abuf == ((void *)0))
    goto err;
  if (EVP_DigestSignUpdate(mctx, abuf, alen) <= 0)
    goto err;
  CRYPTO_free(abuf, "crypto/pkcs7/pk7_doit.c", 975);
  abuf = ((void *)0);
  if (EVP_DigestSignFinal(mctx, ((void *)0), &siglen) <= 0)
    goto err;
  abuf = CRYPTO_malloc(siglen, "crypto/pkcs7/pk7_doit.c", 979);
  if (abuf == ((void *)0))
    goto err;
  if (EVP_DigestSignFinal(mctx, abuf, &siglen) <= 0)
    goto err;
  EVP_MD_CTX_free(mctx);
  ASN1_STRING_set0(si->enc_digest, abuf, (int)siglen);
  return 1;
  err:
  CRYPTO_free(abuf, "crypto/pkcs7/pk7_doit.c", 992);
  EVP_MD_CTX_free(mctx);
  return 0;
}

c_fn int PKCS7_dataVerify(X509_STORE * cert_store, X509_STORE_CTX * ctx, BIO * bio, PKCS7 * p7, PKCS7_SIGNER_INFO * si) {
  PKCS7_ISSUER_AND_SERIAL * ias;
  int ret = 0;
  int i;
  struct stack_st_X509 * untrusted;
  struct stack_st_X509_CRL * crls;
  X509 * signer;
  if (p7 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 1008, __func__), ERR_set_error)((33), (143), ((void *)0));
    return 0;
  }
  if (p7->d.ptr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 1013, __func__), ERR_set_error)((33), (122), ((void *)0));
    return 0;
  }
  if (OBJ_obj2nid((p7)->type) == 22) {
    untrusted = p7->d.sign->cert;
    crls = p7->d.sign->crl;
  } else
    if (OBJ_obj2nid((p7)->type) == 24) {
      untrusted = p7->d.signed_and_enveloped->cert;
      crls = p7->d.signed_and_enveloped->crl;
    } else {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 1024, __func__), ERR_set_error)((33), (114), ((void *)0));
      goto err;
    }
  X509_STORE_CTX_set0_crls(ctx, crls);
  ias = si->issuer_and_serial;
  signer = X509_find_by_issuer_and_serial(untrusted, ias->issuer, ias->serial);
  if (signer == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 1036, __func__), ERR_set_error)((33), (106), ((void *)0));
    goto err;
  }
  if (!X509_STORE_CTX_init(ctx, cert_store, signer, untrusted)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 1042, __func__), ERR_set_error)((33), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  X509_STORE_CTX_set_purpose(ctx, 4);
  i = X509_verify_cert(ctx);
  if (i <= 0) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 1048, __func__), ERR_set_error)((33), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (PKCS7_signatureVerify(bio, p7, si, signer) <= 0)
    goto err;
  ret = 1;
  err:
  return ret;
}

c_fn int PKCS7_signatureVerify(BIO * bio, PKCS7 * p7, PKCS7_SIGNER_INFO * si, const X509 * signer) {
  ASN1_OCTET_STRING * os;
  EVP_MD_CTX * mdc_tmp;
  EVP_MD_CTX * mdc;
  EVP_MD * md = ((void *)0);
  int ret = 0;
  int i;
  int md_type;
  struct stack_st_X509_ATTRIBUTE * sk;
  BIO * btmp;
  EVP_PKEY * pkey;
  unsigned char * abuf = ((void *)0);
  const PKCS7_CTX * ctx = ossl_pkcs7_get0_ctx(p7);
  OSSL_LIB_CTX * libctx = ossl_pkcs7_ctx_get0_libctx(ctx);
  const char * propq = ossl_pkcs7_ctx_get0_propq(ctx);
  mdc_tmp = EVP_MD_CTX_new();
  if (mdc_tmp == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 1077, __func__), ERR_set_error)((33), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!(OBJ_obj2nid((p7)->type) == 22) && !(OBJ_obj2nid((p7)->type) == 24)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 1082, __func__), ERR_set_error)((33), (114), ((void *)0));
    goto err;
  }
  md_type = OBJ_obj2nid(si->digest_alg->algorithm);
  btmp = bio;
  for (; ; ) {
    if ((btmp == ((void *)0)) || ((btmp = BIO_find_type(btmp, (8 | 512))) == ((void *)0))) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 1091, __func__), ERR_set_error)((33), (108), ((void *)0));
      goto err;
    }
    BIO_ctrl(btmp, 120, 0, (&mdc));
    if (mdc == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 1096, __func__), ERR_set_error)((33), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (EVP_MD_get_type(EVP_MD_CTX_get0_md(mdc)) == md_type)
      break;
    if (EVP_MD_get_pkey_type(EVP_MD_CTX_get0_md(mdc)) == md_type)
      break;
    btmp = BIO_next(btmp);
  }
  if (!EVP_MD_CTX_copy_ex(mdc_tmp, mdc))
    goto err;
  sk = si->auth_attr;
  if ((sk != ((void *)0)) && (OPENSSL_sk_num(ossl_check_const_X509_ATTRIBUTE_sk_type(sk)) != 0)) {
    unsigned char md_dat[64];
    unsigned int md_len;
    int alen;
    const ASN1_OCTET_STRING * message_digest;
    if (!EVP_DigestFinal_ex(mdc_tmp, md_dat, &md_len))
      goto err;
    message_digest = PKCS7_digest_from_attributes(sk);
    if (!message_digest) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 1128, __func__), ERR_set_error)((33), (108), ((void *)0));
      goto err;
    }
    if ((ASN1_STRING_get_length(message_digest) != md_len) || (memcmp(ASN1_STRING_get0_data(message_digest), md_dat, md_len))) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 1133, __func__), ERR_set_error)((33), (101), ((void *)0));
      ret = -1;
      goto err;
    }
    md = EVP_MD_fetch(libctx, OBJ_nid2sn(md_type), propq);
    if (md == ((void *)0) || !EVP_DigestInit_ex(mdc_tmp, md, ((void *)0))) {
      goto err;
    }
    alen = ASN1_item_i2d((ASN1_VALUE *)sk, &abuf, (PKCS7_ATTR_VERIFY_it()));
    if (alen <= 0 || abuf == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 1147, __func__), ERR_set_error)((33), ((13 | (2 << 18L))), ((void *)0));
      ret = -1;
      goto err;
    }
    if (!EVP_DigestUpdate(mdc_tmp, abuf, alen))
      goto err;
  }
  os = si->enc_digest;
  pkey = X509_get0_pubkey(signer);
  if (pkey == ((void *)0)) {
    ret = -1;
    goto err;
  }
  const unsigned char * sig_data = ASN1_STRING_get0_data(os);
  size_t sig_len = ASN1_STRING_get_length(os);
  if (sig_len > 2147483647) {
    ret = -1;
    goto err;
  }
  i = EVP_VerifyFinal_ex(mdc_tmp, sig_data, (int)sig_len, pkey, libctx, propq);
  if (i <= 0) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_doit.c", 1170, __func__), ERR_set_error)((33), (105), ((void *)0));
    ret = -1;
    goto err;
  }
  ret = 1;
  err:
  CRYPTO_free(abuf, "crypto/pkcs7/pk7_doit.c", 1176);
  EVP_MD_CTX_free(mdc_tmp);
  EVP_MD_free(md);
  return ret;
}

c_fn PKCS7_ISSUER_AND_SERIAL * PKCS7_get_issuer_and_serial(PKCS7 * p7, int idx) {
  struct stack_st_PKCS7_RECIP_INFO * rsk;
  PKCS7_RECIP_INFO * ri;
  int i;
  i = OBJ_obj2nid(p7->type);
  if (i != 24)
    return ((void *)0);
  if (p7->d.signed_and_enveloped == ((void *)0))
    return ((void *)0);
  rsk = p7->d.signed_and_enveloped->recipientinfo;
  if (rsk == ((void *)0))
    return ((void *)0);
  if (idx < 0 || OPENSSL_sk_num(ossl_check_const_PKCS7_RECIP_INFO_sk_type(rsk)) <= idx)
    return ((void *)0);
  ri = ((PKCS7_RECIP_INFO *)OPENSSL_sk_value(ossl_check_const_PKCS7_RECIP_INFO_sk_type(rsk), (idx)));
  return ri->issuer_and_serial;
}

c_fn const ASN1_TYPE * PKCS7_get_signed_attribute(const PKCS7_SIGNER_INFO * si, int nid) {
  return get_attribute(si->auth_attr, nid);
}

c_fn const ASN1_TYPE * PKCS7_get_attribute(const PKCS7_SIGNER_INFO * si, int nid) {
  return get_attribute(si->unauth_attr, nid);
}

c_fn static const ASN1_TYPE * get_attribute(const struct stack_st_X509_ATTRIBUTE * sk, int nid) {
  int idx = X509at_get_attr_by_NID(sk, nid, -1);
  if (idx < 0)
    return ((void *)0);
  return X509_ATTRIBUTE_get0_type(X509at_get_attr(sk, idx), 0);
}

c_fn const ASN1_OCTET_STRING * PKCS7_digest_from_attributes(struct stack_st_X509_ATTRIBUTE * sk) {
  const ASN1_TYPE * astype;
  if ((astype = get_attribute(sk, 51)) == ((void *)0))
    return ((void *)0);
  if (astype->type != 4)
    return ((void *)0);
  return astype->value.octet_string;
}

c_fn int PKCS7_set_signed_attributes(PKCS7_SIGNER_INFO * p7si, struct stack_st_X509_ATTRIBUTE * sk) {
  OPENSSL_sk_pop_free(ossl_check_X509_ATTRIBUTE_sk_type(p7si->auth_attr), ossl_check_X509_ATTRIBUTE_freefunc_type(X509_ATTRIBUTE_free));
  p7si->auth_attr = ((struct stack_st_X509_ATTRIBUTE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_deep_copy(ossl_check_const_X509_ATTRIBUTE_sk_type(sk), ossl_check_X509_ATTRIBUTE_copyfunc_type(X509_ATTRIBUTE_dup), ossl_check_X509_ATTRIBUTE_freefunc_type(X509_ATTRIBUTE_free)), sk_X509_ATTRIBUTE_cmpfunc_thunk), sk_X509_ATTRIBUTE_copyfunc_thunk), sk_X509_ATTRIBUTE_freefunc_thunk));
  if (p7si->auth_attr == ((void *)0))
    return 0;
  return 1;
}

c_fn int PKCS7_set_attributes(PKCS7_SIGNER_INFO * p7si, struct stack_st_X509_ATTRIBUTE * sk) {
  OPENSSL_sk_pop_free(ossl_check_X509_ATTRIBUTE_sk_type(p7si->unauth_attr), ossl_check_X509_ATTRIBUTE_freefunc_type(X509_ATTRIBUTE_free));
  p7si->unauth_attr = ((struct stack_st_X509_ATTRIBUTE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_deep_copy(ossl_check_const_X509_ATTRIBUTE_sk_type(sk), ossl_check_X509_ATTRIBUTE_copyfunc_type(X509_ATTRIBUTE_dup), ossl_check_X509_ATTRIBUTE_freefunc_type(X509_ATTRIBUTE_free)), sk_X509_ATTRIBUTE_cmpfunc_thunk), sk_X509_ATTRIBUTE_copyfunc_thunk), sk_X509_ATTRIBUTE_freefunc_thunk));
  if (p7si->unauth_attr == ((void *)0))
    return 0;
  return 1;
}

c_fn int PKCS7_add_signed_attribute(PKCS7_SIGNER_INFO * p7si, int nid, int atrtype, void * value) {
  return add_attribute(&(p7si->auth_attr), nid, atrtype, value);
}

c_fn int PKCS7_add_attribute(PKCS7_SIGNER_INFO * p7si, int nid, int atrtype, void * value) {
  return add_attribute(&(p7si->unauth_attr), nid, atrtype, value);
}

c_fn static int add_attribute(struct stack_st_X509_ATTRIBUTE * * sk, int nid, int atrtype, void * value) {
  X509_ATTRIBUTE * attr = ((void *)0);
  int i;
  int n;
  if (*sk == ((void *)0)) {
    if ((*sk = ((struct stack_st_X509_ATTRIBUTE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_ATTRIBUTE_cmpfunc_thunk), sk_X509_ATTRIBUTE_copyfunc_thunk), sk_X509_ATTRIBUTE_freefunc_thunk))) == ((void *)0))
      return 0;
  }
  n = OPENSSL_sk_num(ossl_check_const_X509_ATTRIBUTE_sk_type(*sk));
  for (i = 0; i < n; i++) {
    attr = ((X509_ATTRIBUTE *)OPENSSL_sk_value(ossl_check_const_X509_ATTRIBUTE_sk_type(*sk), (i)));
    if (OBJ_obj2nid(X509_ATTRIBUTE_get0_object(attr)) == nid)
      goto end;
  }
  if (!OPENSSL_sk_push(ossl_check_X509_ATTRIBUTE_sk_type(*sk), ossl_check_X509_ATTRIBUTE_type(((void *)0))))
    return 0;
  end:
  attr = X509_ATTRIBUTE_create(nid, atrtype, value);
  if (attr == ((void *)0)) {
    if (i == n)
      ((X509_ATTRIBUTE *)OPENSSL_sk_pop(ossl_check_X509_ATTRIBUTE_sk_type(*sk)));
    return 0;
  }
  X509_ATTRIBUTE_free(((X509_ATTRIBUTE *)OPENSSL_sk_value(ossl_check_const_X509_ATTRIBUTE_sk_type(*sk), (i))));
  (void)((X509_ATTRIBUTE *)OPENSSL_sk_set(ossl_check_X509_ATTRIBUTE_sk_type(*sk), (i), ossl_check_X509_ATTRIBUTE_type(attr)));
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs7.Pk7Doit
