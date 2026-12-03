import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs7.Pk7Lib

open C99

c_tu_begin sourceTU "crypto/pkcs7/pk7_lib.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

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

c_typedef int ASN1_NULL;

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

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct dh_st;

c_fwd struct dsa_st;

c_fwd struct rsa_st;

c_fwd struct ec_key_st;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct x509_crl_method_st;

c_typedef struct x509_crl_method_st X509_CRL_METHOD;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_sig_info_st;

c_typedef struct x509_sig_info_st X509_SIG_INFO;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct X509_POLICY_CACHE_st;

c_typedef struct X509_POLICY_CACHE_st X509_POLICY_CACHE;

c_fwd struct AUTHORITY_KEYID_st;

c_typedef struct AUTHORITY_KEYID_st AUTHORITY_KEYID;

c_fwd struct ISSUING_DIST_POINT_st;

c_typedef struct ISSUING_DIST_POINT_st ISSUING_DIST_POINT;

c_fwd struct NAME_CONSTRAINTS_st;

c_typedef struct NAME_CONSTRAINTS_st NAME_CONSTRAINTS;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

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

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_fwd struct stack_st_X509_ALGOR;

c_pp "__attribute__((unused))"
c_fn static inline X509_ALGOR * ossl_check_X509_ALGOR_type(X509_ALGOR * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_ALGOR_sk_type(const struct stack_st_X509_ALGOR * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_ALGOR_sk_type(struct stack_st_X509_ALGOR * sk) {
  return (OPENSSL_STACK *)sk;
}

c_struct ASN1_ENCODING_st {
  unsigned char * enc;
  long len;
  int modified;
};

c_typedef struct ASN1_ENCODING_st ASN1_ENCODING;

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

c_fwd struct stack_st_ASN1_OBJECT;

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_dup(const ASN1_INTEGER * a);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern ASN1_OBJECT * OBJ_dup(const ASN1_OBJECT * a);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_proto int OBJ_find_sigid_by_algs(int * psignid, int dig_nid, int pkey_nid);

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

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto int EVP_CIPHER_get_type(const EVP_CIPHER * cipher);

c_proto const EVP_MD * EVP_get_digestbyname(const char * name);

c_proto int EVP_PKEY_is_a(const EVP_PKEY * pkey, const char * name);

c_proto int EVP_PKEY_get_id(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_up_ref(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_get_default_digest_nid(EVP_PKEY * pkey, int * pnid);

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_REVOKED;

c_fwd struct stack_st_X509_CRL;

c_typedef void (*sk_X509_CRL_freefunc)(X509_CRL *);

c_typedef X509_CRL * (*sk_X509_CRL_copyfunc)(const X509_CRL *);

c_fn static inline void sk_X509_CRL_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_CRL_freefunc freefunc = (sk_X509_CRL_freefunc)freefunc_arg;
  freefunc((X509_CRL *)ptr);
}

c_fn static inline void * sk_X509_CRL_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_CRL_copyfunc copyfunc = (sk_X509_CRL_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_CRL *)ptr);
}

c_fn static inline int sk_X509_CRL_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_CRL *const *, const X509_CRL *const *) = (int (*)(const X509_CRL *const *, const X509_CRL *const *))(cmp);
  const X509_CRL *const * at = (const X509_CRL *const *)a;
  const X509_CRL *const * bt = (const X509_CRL *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_CRL * ossl_check_X509_CRL_type(X509_CRL * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_CRL_sk_type(struct stack_st_X509_CRL * sk) {
  return (OPENSSL_STACK *)sk;
}

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_struct X509_val_st {
  ASN1_TIME * notBefore;
  ASN1_TIME * notAfter;
};

c_typedef struct X509_val_st X509_VAL;

c_fwd struct stack_st_X509_NAME_ENTRY;

c_fwd struct stack_st_X509_EXTENSION;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_fwd struct X509_crl_info_st;

c_typedef struct X509_crl_info_st X509_CRL_INFO;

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
c_fn static inline PKCS7_SIGNER_INFO * ossl_check_PKCS7_SIGNER_INFO_type(PKCS7_SIGNER_INFO * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_PKCS7_SIGNER_INFO_sk_type(const struct stack_st_PKCS7_SIGNER_INFO * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_PKCS7_SIGNER_INFO_sk_type(struct stack_st_PKCS7_SIGNER_INFO * sk) {
  return (OPENSSL_STACK *)sk;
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
c_fn static inline PKCS7_RECIP_INFO * ossl_check_PKCS7_RECIP_INFO_type(PKCS7_RECIP_INFO * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_PKCS7_RECIP_INFO_sk_type(struct stack_st_PKCS7_RECIP_INFO * sk) {
  return (OPENSSL_STACK *)sk;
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

c_proto extern PKCS7_SIGNER_INFO * PKCS7_SIGNER_INFO_new(void);

c_proto extern void PKCS7_SIGNER_INFO_free(PKCS7_SIGNER_INFO * a);

c_proto extern PKCS7_RECIP_INFO * PKCS7_RECIP_INFO_new(void);

c_proto extern void PKCS7_RECIP_INFO_free(PKCS7_RECIP_INFO * a);

c_proto extern PKCS7_SIGNED * PKCS7_SIGNED_new(void);

c_proto extern void PKCS7_SIGNED_free(PKCS7_SIGNED * a);

c_proto extern PKCS7_ENVELOPE * PKCS7_ENVELOPE_new(void);

c_proto extern void PKCS7_ENVELOPE_free(PKCS7_ENVELOPE * a);

c_proto extern PKCS7_SIGN_ENVELOPE * PKCS7_SIGN_ENVELOPE_new(void);

c_proto extern void PKCS7_SIGN_ENVELOPE_free(PKCS7_SIGN_ENVELOPE * a);

c_proto extern PKCS7_DIGEST * PKCS7_DIGEST_new(void);

c_proto extern void PKCS7_DIGEST_free(PKCS7_DIGEST * a);

c_proto extern PKCS7_ENCRYPT * PKCS7_ENCRYPT_new(void);

c_proto extern void PKCS7_ENCRYPT_free(PKCS7_ENCRYPT * a);

c_proto extern PKCS7 * PKCS7_new(void);

c_proto extern void PKCS7_free(PKCS7 * a);

c_proto int PKCS7_set_type(PKCS7 * p7, int type);

c_proto int PKCS7_set_content(PKCS7 * p7, PKCS7 * p7_data);

c_proto int PKCS7_SIGNER_INFO_set(PKCS7_SIGNER_INFO * p7i, X509 * x509, EVP_PKEY * pkey, const EVP_MD * dgst);

c_proto int PKCS7_add_signer(PKCS7 * p7, PKCS7_SIGNER_INFO * p7i);

c_proto struct stack_st_PKCS7_SIGNER_INFO * PKCS7_get_signer_info(PKCS7 * p7);

c_proto void PKCS7_SIGNER_INFO_get0_algs(PKCS7_SIGNER_INFO * si, EVP_PKEY * * pk, X509_ALGOR * * pdig, X509_ALGOR * * psig);

c_proto void PKCS7_RECIP_INFO_get0_alg(PKCS7_RECIP_INFO * ri, X509_ALGOR * * penc);

c_proto int PKCS7_add_recipient_info(PKCS7 * p7, PKCS7_RECIP_INFO * ri);

c_proto int PKCS7_RECIP_INFO_set(PKCS7_RECIP_INFO * p7i, X509 * x509);

c_proto ASN1_OCTET_STRING * PKCS7_get_octet_string(PKCS7 * p7);

c_proto int X509_ALGOR_set0(X509_ALGOR * alg, ASN1_OBJECT * aobj, int ptype, void * pval);

c_proto extern X509_ALGOR * X509_ALGOR_new(void);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto int X509_NAME_set(X509_NAME * * xn, const X509_NAME * name);

c_proto extern void X509_free(X509 * a);

c_proto extern void X509_CRL_free(X509_CRL * a);

c_proto const ASN1_INTEGER * X509_get0_serialNumber(const X509 * x);

c_proto const X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto int X509_up_ref(X509 * x);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_proto int X509_CRL_up_ref(X509_CRL * crl);

c_proto X509 * X509_find_by_issuer_and_serial(const struct stack_st_X509 * sk, const X509_NAME * name, const ASN1_INTEGER * serial);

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

c_fwd struct stack_st_GENERAL_NAME;

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_fwd struct stack_st_GENERAL_NAMES;

c_struct DIST_POINT_NAME_st {
  int type;
  union {
    GENERAL_NAMES * fullname;
    struct stack_st_X509_NAME_ENTRY * relativename;
  } name;
  X509_NAME * dpname;
};

c_typedef struct DIST_POINT_NAME_st DIST_POINT_NAME;

c_fwd struct stack_st_DIST_POINT;

c_struct AUTHORITY_KEYID_st {
  ASN1_OCTET_STRING * keyid;
  GENERAL_NAMES * issuer;
  ASN1_INTEGER * serial;
};

c_fwd struct stack_st_GENERAL_SUBTREE;

c_struct NAME_CONSTRAINTS_st {
  struct stack_st_GENERAL_SUBTREE * permittedSubtrees;
  struct stack_st_GENERAL_SUBTREE * excludedSubtrees;
};

c_struct ISSUING_DIST_POINT_st {
  DIST_POINT_NAME * distpoint;
  int onlyuser;
  int onlyCA;
  ASN1_BIT_STRING * onlysomereasons;
  int indirectCRL;
  int onlyattr;
};

c_fwd struct stack_st_ASIdOrRange;

c_typedef struct stack_st_ASIdOrRange ASIdOrRanges;

c_struct ASIdentifierChoice_st {
  int type;
  union {
    ASN1_NULL * inherit;
    ASIdOrRanges * asIdsOrRanges;
  } u;
};

c_typedef struct ASIdentifierChoice_st ASIdentifierChoice;

c_struct ASIdentifiers_st {
  ASIdentifierChoice * asnum;
  ASIdentifierChoice * rdi;
};

c_fwd struct stack_st_IPAddressFamily;

c_struct X509_name_st {
  struct stack_st_X509_NAME_ENTRY * entries;
  int modified;
  BUF_MEM * bytes;
  unsigned char * canon_enc;
  int canon_enclen;
  uint64_t canon_hash;
};

c_struct x509_sig_info_st {
  int mdnid;
  int pknid;
  int secbits;
  uint32_t flags;
};

c_struct X509_crl_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR sig_alg;
  X509_NAME * issuer;
  ASN1_TIME * lastUpdate;
  ASN1_TIME * nextUpdate;
  struct stack_st_X509_REVOKED * revoked;
  struct stack_st_X509_EXTENSION * extensions;
  ASN1_ENCODING enc;
};

c_struct X509_crl_st {
  X509_CRL_INFO crl;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING signature;
  CRYPTO_REF_COUNT references;
  int flags;
  AUTHORITY_KEYID * akid;
  ISSUING_DIST_POINT * idp;
  int idp_flags;
  int idp_reasons;
  ASN1_INTEGER * crl_number;
  ASN1_INTEGER * base_crl_number;
  struct stack_st_GENERAL_NAMES * issuers;
  unsigned char fingerprint[8];
  const X509_CRL_METHOD * meth;
  void * meth_data;
  CRYPTO_RWLOCK * lock;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_struct x509_cert_aux_st {
  struct stack_st_ASN1_OBJECT * trust;
  struct stack_st_ASN1_OBJECT * reject;
  ASN1_UTF8STRING * alias;
  ASN1_OCTET_STRING * keyid;
  struct stack_st_X509_ALGOR * other;
};

c_struct x509_cinf_st {
  ASN1_INTEGER * version;
  ASN1_INTEGER serialNumber;
  X509_ALGOR signature;
  X509_NAME * issuer;
  X509_VAL validity;
  X509_NAME * subject;
  X509_PUBKEY * key;
  ASN1_BIT_STRING * issuerUID;
  ASN1_BIT_STRING * subjectUID;
  struct stack_st_X509_EXTENSION * extensions;
  ASN1_ENCODING enc;
};

c_struct x509_st {
  X509_CINF cert_info;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING signature;
  CRYPTO_REF_COUNT references;
  CRYPTO_EX_DATA ex_data;
  long ex_pathlen;
  long ex_pcpathlen;
  uint32_t ex_flags;
  uint32_t ex_kusage;
  uint32_t ex_xkusage;
  uint32_t ex_nscert;
  ASN1_OCTET_STRING * skid;
  AUTHORITY_KEYID * akid;
  X509_POLICY_CACHE * policy_cache;
  struct stack_st_DIST_POINT * crldp;
  struct stack_st_GENERAL_NAME * altname;
  NAME_CONSTRAINTS * nc;
  struct stack_st_IPAddressFamily * rfc3779_addr;
  struct ASIdentifiers_st * rfc3779_asid;
  unsigned char fingerprint[8];
  X509_CERT_AUX * aux;
  CRYPTO_RWLOCK * lock;
  volatile int ex_cached;
  ASN1_OCTET_STRING * distinguishing_id;
};

c_struct pkcs8_priv_key_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR * pkeyalg;
  ASN1_OCTET_STRING * pkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
  ASN1_OCTET_STRING * kpub;
};

c_proto int ossl_x509_add_cert_new(struct stack_st_X509 * * sk, const X509 * cert, int flags);

c_proto void ossl_pkcs7_SignerInfos_set_ctx(PKCS7 * p7);

c_proto void ossl_pkcs7_set0_libctx(PKCS7 * p7, OSSL_LIB_CTX * ctx);

c_proto int ossl_pkcs7_set1_propq(PKCS7 * p7, const char * propq);

c_proto ASN1_OCTET_STRING * ossl_pkcs7_get0_stream_content(PKCS7 * p7);

c_proto int ossl_pkcs7_stream(PKCS7 * p7);

c_proto const PKCS7_CTX * ossl_pkcs7_get0_ctx(const PKCS7 * p7);

c_fn long PKCS7_ctrl(PKCS7 * p7, int cmd, long larg, char * parg) {
  int nid;
  long ret;
  nid = OBJ_obj2nid(p7->type);
  switch (cmd) {
  case 1:
    if (nid == 22) {
      if (p7->d.sign == ((void *)0) || p7->d.sign->contents == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 32, __func__), ERR_set_error)((33), (122), ((void *)0));
        ret = 0;
        break;
      }
      ret = p7->detached = (int)larg;
      if (ret && (OBJ_obj2nid((p7->d.sign->contents)->type) == 21)) {
        ASN1_OCTET_STRING * os;
        os = p7->d.sign->contents->d.data;
        ASN1_OCTET_STRING_free(os);
        p7->d.sign->contents->d.data = ((void *)0);
      }
    } else {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 45, __func__), ERR_set_error)((33), (104), ((void *)0));
      ret = 0;
    }
  break;
  case 2:
    if (nid == 22) {
      if (p7->d.sign == ((void *)0) || p7->d.sign->contents == ((void *)0) || p7->d.sign->contents->d.ptr == ((void *)0))
        ret = 1;
      else
        ret = 0;
      p7->detached = ret;
    } else {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 60, __func__), ERR_set_error)((33), (104), ((void *)0));
      ret = 0;
    }
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 66, __func__), ERR_set_error)((33), (110), ((void *)0));
  ret = 0;
  }
  return ret;
}

c_fn int PKCS7_content_new(PKCS7 * p7, int type) {
  PKCS7 * ret = ((void *)0);
  if ((ret = PKCS7_new()) == ((void *)0))
    goto err;
  if (!PKCS7_set_type(ret, type))
    goto err;
  if (!PKCS7_set_content(p7, ret))
    goto err;
  return 1;
  err:
  PKCS7_free(ret);
  return 0;
}

c_fn static int pkcs7_contains(const PKCS7 * root, const PKCS7 * target) {
  const PKCS7 * cur = root;
  while (cur != ((void *)0)) {
    int nid;
    if (cur == target)
      return 1;
    nid = OBJ_obj2nid(cur->type);
    if (nid == 22 && cur->d.sign != ((void *)0))
      cur = cur->d.sign->contents;
    else
      if (nid == 25 && cur->d.digest != ((void *)0))
        cur = cur->d.digest->contents;
      else
        break;
  }
  return 0;
}

c_fn int PKCS7_set_content(PKCS7 * p7, PKCS7 * p7_data) {
  int i;
  if (p7_data != ((void *)0) && pkcs7_contains(p7_data, p7)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 114, __func__), ERR_set_error)((33), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  i = OBJ_obj2nid(p7->type);
  switch (i) {
  case 22:
    if (p7->d.sign == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 122, __func__), ERR_set_error)((33), (122), ((void *)0));
      goto err;
    }
  if (p7->d.sign->contents == p7_data)
    break;
  PKCS7_free(p7->d.sign->contents);
  p7->d.sign->contents = p7_data;
  break;
  case 25:
    if (p7->d.digest == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 132, __func__), ERR_set_error)((33), (122), ((void *)0));
      goto err;
    }
  if (p7->d.digest->contents == p7_data)
    break;
  PKCS7_free(p7->d.digest->contents);
  p7->d.digest->contents = p7_data;
  break;
  case 21:
  case 23:
  case 24:
  case 26:
  default:
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 145, __func__), ERR_set_error)((33), (112), ((void *)0));
  goto err;
  }
  return 1;
  err:
  return 0;
}

c_fn static void pkcs7_content_free(PKCS7 * p7) {
  if (p7->type == ((void *)0) && p7->d.ptr == ((void *)0))
    return;
  switch (OBJ_obj2nid(p7->type)) {
  case 21:
    ASN1_OCTET_STRING_free(p7->d.data);
  break;
  case 22:
    PKCS7_SIGNED_free(p7->d.sign);
  break;
  case 23:
    PKCS7_ENVELOPE_free(p7->d.enveloped);
  break;
  case 24:
    PKCS7_SIGN_ENVELOPE_free(p7->d.signed_and_enveloped);
  break;
  case 25:
    PKCS7_DIGEST_free(p7->d.digest);
  break;
  case 26:
    PKCS7_ENCRYPT_free(p7->d.encrypted);
  break;
  default:
    ASN1_TYPE_free(p7->d.other);
  break;
  }
  p7->d.ptr = ((void *)0);
  ASN1_OBJECT_free(p7->type);
  p7->type = ((void *)0);
}

c_fn int PKCS7_set_type(PKCS7 * p7, int type) {
  ASN1_OBJECT * obj;
  obj = OBJ_nid2obj(type);
  switch (type) {
  case 22:
    pkcs7_content_free(p7);
  p7->type = obj;
  if ((p7->d.sign = PKCS7_SIGNED_new()) == ((void *)0))
    goto err;
  if (!ASN1_INTEGER_set(p7->d.sign->version, 1)) {
    PKCS7_SIGNED_free(p7->d.sign);
    p7->d.sign = ((void *)0);
    goto err;
  }
  break;
  case 21:
    pkcs7_content_free(p7);
  p7->type = obj;
  if ((p7->d.data = ASN1_OCTET_STRING_new()) == ((void *)0))
    goto err;
  break;
  case 24:
    pkcs7_content_free(p7);
  p7->type = obj;
  if ((p7->d.signed_and_enveloped = PKCS7_SIGN_ENVELOPE_new()) == ((void *)0))
    goto err;
  if (!ASN1_INTEGER_set(p7->d.signed_and_enveloped->version, 1))
    goto err;
  p7->d.signed_and_enveloped->enc_data->content_type = OBJ_nid2obj(21);
  break;
  case 23:
    pkcs7_content_free(p7);
  p7->type = obj;
  if ((p7->d.enveloped = PKCS7_ENVELOPE_new()) == ((void *)0))
    goto err;
  if (!ASN1_INTEGER_set(p7->d.enveloped->version, 0))
    goto err;
  p7->d.enveloped->enc_data->content_type = OBJ_nid2obj(21);
  break;
  case 26:
    pkcs7_content_free(p7);
  p7->type = obj;
  if ((p7->d.encrypted = PKCS7_ENCRYPT_new()) == ((void *)0))
    goto err;
  if (!ASN1_INTEGER_set(p7->d.encrypted->version, 0))
    goto err;
  p7->d.encrypted->enc_data->content_type = OBJ_nid2obj(21);
  break;
  case 25:
    pkcs7_content_free(p7);
  p7->type = obj;
  if ((p7->d.digest = PKCS7_DIGEST_new()) == ((void *)0))
    goto err;
  if (!ASN1_INTEGER_set(p7->d.digest->version, 0))
    goto err;
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 251, __func__), ERR_set_error)((33), (112), ((void *)0));
  goto err;
  }
  return 1;
  err:
  return 0;
}

c_fn int PKCS7_set0_type_other(PKCS7 * p7, int type, ASN1_TYPE * other) {
  switch (type) {
  case 21:
  case 22:
  case 23:
  case 24:
  case 25:
  case 26:
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 268, __func__), ERR_set_error)((33), (112), ((void *)0));
  return 0;
  default:
    break;
  }
  if (p7->d.other != other)
    pkcs7_content_free(p7);
  else
    ASN1_OBJECT_free(p7->type);
  p7->type = OBJ_nid2obj(type);
  p7->d.other = other;
  return 1;
}

c_fn int PKCS7_add_signer(PKCS7 * p7, PKCS7_SIGNER_INFO * psi) {
  int i;
  int j;
  ASN1_OBJECT * obj;
  X509_ALGOR * alg;
  struct stack_st_PKCS7_SIGNER_INFO * signer_sk;
  struct stack_st_X509_ALGOR * md_sk;
  i = OBJ_obj2nid(p7->type);
  switch (i) {
  case 22:
    if (p7->d.sign == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 294, __func__), ERR_set_error)((33), (122), ((void *)0));
      return 0;
    }
  signer_sk = p7->d.sign->signer_info;
  md_sk = p7->d.sign->md_algs;
  break;
  case 24:
    if (p7->d.signed_and_enveloped == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 302, __func__), ERR_set_error)((33), (122), ((void *)0));
      return 0;
    }
  signer_sk = p7->d.signed_and_enveloped->signer_info;
  md_sk = p7->d.signed_and_enveloped->md_algs;
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 309, __func__), ERR_set_error)((33), (113), ((void *)0));
  return 0;
  }
  obj = psi->digest_alg->algorithm;
  j = 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_ALGOR_sk_type(md_sk)); i++) {
    alg = ((X509_ALGOR *)OPENSSL_sk_value(ossl_check_const_X509_ALGOR_sk_type(md_sk), (i)));
    if (OBJ_cmp(obj, alg->algorithm) == 0) {
      j = 1;
      break;
    }
  }
  if (!j) {
    int nid;
    if ((alg = X509_ALGOR_new()) == ((void *)0) || (alg->parameter = ASN1_TYPE_new()) == ((void *)0)) {
      X509_ALGOR_free(alg);
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 329, __func__), ERR_set_error)((33), ((13 | (2 << 18L))), ((void *)0));
      return 0;
    }
    if ((nid = OBJ_obj2nid(obj)) != 0)
      alg->algorithm = OBJ_nid2obj(nid);
    else
      alg->algorithm = OBJ_dup(obj);
    alg->parameter->type = 5;
    if (alg->algorithm == ((void *)0) || !OPENSSL_sk_push(ossl_check_X509_ALGOR_sk_type(md_sk), ossl_check_X509_ALGOR_type(alg))) {
      X509_ALGOR_free(alg);
      return 0;
    }
  }
  psi->ctx = ossl_pkcs7_get0_ctx(p7);
  if (!OPENSSL_sk_push(ossl_check_PKCS7_SIGNER_INFO_sk_type(signer_sk), ossl_check_PKCS7_SIGNER_INFO_type(psi)))
    return 0;
  return 1;
}

c_fn int PKCS7_add_certificate(PKCS7 * p7, X509 * x509) {
  int i;
  struct stack_st_X509 * * sk;
  i = OBJ_obj2nid(p7->type);
  switch (i) {
  case 22:
    if (p7->d.sign == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 362, __func__), ERR_set_error)((33), (122), ((void *)0));
      return 0;
    }
  sk = &(p7->d.sign->cert);
  break;
  case 24:
    if (p7->d.signed_and_enveloped == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 369, __func__), ERR_set_error)((33), (122), ((void *)0));
      return 0;
    }
  sk = &(p7->d.signed_and_enveloped->cert);
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 375, __func__), ERR_set_error)((33), (113), ((void *)0));
  return 0;
  }
  return ossl_x509_add_cert_new(sk, x509, 1);
}

c_fn int PKCS7_add_crl(PKCS7 * p7, X509_CRL * crl) {
  int i;
  struct stack_st_X509_CRL * * sk;
  i = OBJ_obj2nid(p7->type);
  switch (i) {
  case 22:
    if (p7->d.sign == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 391, __func__), ERR_set_error)((33), (122), ((void *)0));
      return 0;
    }
  sk = &(p7->d.sign->crl);
  break;
  case 24:
    if (p7->d.signed_and_enveloped == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 398, __func__), ERR_set_error)((33), (122), ((void *)0));
      return 0;
    }
  sk = &(p7->d.signed_and_enveloped->crl);
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 404, __func__), ERR_set_error)((33), (113), ((void *)0));
  return 0;
  }
  if (*sk == ((void *)0))
    *sk = ((struct stack_st_X509_CRL *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_CRL_cmpfunc_thunk), sk_X509_CRL_copyfunc_thunk), sk_X509_CRL_freefunc_thunk));
  if (*sk == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 411, __func__), ERR_set_error)((33), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!X509_CRL_up_ref(crl))
    return 0;
  if (!OPENSSL_sk_push(ossl_check_X509_CRL_sk_type(*sk), ossl_check_X509_CRL_type(crl))) {
    X509_CRL_free(crl);
    return 0;
  }
  return 1;
}

c_fn static int pkcs7_ecdsa_or_dsa_sign_verify_setup(PKCS7_SIGNER_INFO * si, int verify) {
  if (!verify) {
    int snid;
    int hnid;
    X509_ALGOR * alg1;
    X509_ALGOR * alg2;
    EVP_PKEY * pkey = si->pkey;
    PKCS7_SIGNER_INFO_get0_algs(si, ((void *)0), &alg1, &alg2);
    if (alg1 == ((void *)0) || alg1->algorithm == ((void *)0))
      return -1;
    hnid = OBJ_obj2nid(alg1->algorithm);
    if (hnid == 0)
      return -1;
    if (!OBJ_find_sigid_by_algs(&snid, hnid, EVP_PKEY_get_id(pkey)))
      return -1;
    return X509_ALGOR_set0(alg2, OBJ_nid2obj(snid), -1, ((void *)0));
  }
  return 1;
}

c_fn static int pkcs7_rsa_sign_verify_setup(PKCS7_SIGNER_INFO * si, int verify) {
  if (!verify) {
    X509_ALGOR * alg = ((void *)0);
    PKCS7_SIGNER_INFO_get0_algs(si, ((void *)0), ((void *)0), &alg);
    if (alg != ((void *)0))
      return X509_ALGOR_set0(alg, OBJ_nid2obj(6), 5, ((void *)0));
  }
  return 1;
}

c_fn int PKCS7_SIGNER_INFO_set(PKCS7_SIGNER_INFO * p7i, X509 * x509, EVP_PKEY * pkey, const EVP_MD * dgst) {
  int ret;
  if (!ASN1_INTEGER_set(p7i->version, 1))
    return 0;
  if (!X509_NAME_set(&p7i->issuer_and_serial->issuer, X509_get_issuer_name(x509)))
    return 0;
  ASN1_INTEGER_free(p7i->issuer_and_serial->serial);
  if (!(p7i->issuer_and_serial->serial = ASN1_INTEGER_dup(X509_get0_serialNumber(x509))))
    return 0;
  if (!EVP_PKEY_up_ref(pkey))
    return 0;
  EVP_PKEY_free(p7i->pkey);
  p7i->pkey = pkey;
  if (!X509_ALGOR_set0(p7i->digest_alg, OBJ_nid2obj(EVP_MD_get_type(dgst)), 5, ((void *)0)))
    return 0;
  if (EVP_PKEY_is_a(pkey, "EC") || EVP_PKEY_is_a(pkey, "DSA"))
    return pkcs7_ecdsa_or_dsa_sign_verify_setup(p7i, 0);
  if (EVP_PKEY_is_a(pkey, "RSA"))
    return pkcs7_rsa_sign_verify_setup(p7i, 0);
  if (pkey->ameth != ((void *)0) && pkey->ameth->pkey_ctrl != ((void *)0)) {
    ret = pkey->ameth->pkey_ctrl(pkey, 1, 0, p7i);
    if (ret > 0)
      return 1;
    if (ret != -2) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 501, __func__), ERR_set_error)((33), (147), ((void *)0));
      return 0;
    }
  }
  (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 505, __func__), ERR_set_error)((33), (148), ((void *)0));
  return 0;
}

c_fn PKCS7_SIGNER_INFO * PKCS7_add_signature(PKCS7 * p7, X509 * x509, EVP_PKEY * pkey, const EVP_MD * dgst) {
  PKCS7_SIGNER_INFO * si = ((void *)0);
  if (dgst == ((void *)0)) {
    int def_nid;
    if (EVP_PKEY_get_default_digest_nid(pkey, &def_nid) <= 0)
      goto err;
    dgst = EVP_get_digestbyname(OBJ_nid2sn(def_nid));
    if (dgst == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 520, __func__), ERR_set_error)((33), (151), ((void *)0));
      goto err;
    }
  }
  if ((si = PKCS7_SIGNER_INFO_new()) == ((void *)0))
    goto err;
  if (PKCS7_SIGNER_INFO_set(si, x509, pkey, dgst) <= 0)
    goto err;
  if (!PKCS7_add_signer(p7, si))
    goto err;
  return si;
  err:
  PKCS7_SIGNER_INFO_free(si);
  return ((void *)0);
}

c_fn struct stack_st_X509 * pkcs7_get0_certificates(const PKCS7 * p7) {
  if (p7->d.ptr == ((void *)0))
    return ((void *)0);
  if (OBJ_obj2nid((p7)->type) == 22)
    return p7->d.sign->cert;
  if (OBJ_obj2nid((p7)->type) == 24)
    return p7->d.signed_and_enveloped->cert;
  return ((void *)0);
}

c_fn void ossl_pkcs7_SignerInfos_set_ctx(PKCS7 * p7) {
  int i;
  const PKCS7_CTX * ctx = ossl_pkcs7_get0_ctx(p7);
  struct stack_st_PKCS7_SIGNER_INFO * sinfos;
  if (ctx == ((void *)0) || p7->d.ptr == ((void *)0))
    return;
  sinfos = PKCS7_get_signer_info(p7);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_PKCS7_SIGNER_INFO_sk_type(sinfos)); i++) {
    PKCS7_SIGNER_INFO * si = ((PKCS7_SIGNER_INFO *)OPENSSL_sk_value(ossl_check_const_PKCS7_SIGNER_INFO_sk_type(sinfos), (i)));
    if (si != ((void *)0))
      si->ctx = ctx;
  }
}

c_fn const PKCS7_CTX * ossl_pkcs7_get0_ctx(const PKCS7 * p7) {
  return p7 != ((void *)0) ? &p7->ctx : ((void *)0);
}

c_fn void ossl_pkcs7_set0_libctx(PKCS7 * p7, OSSL_LIB_CTX * ctx) {
  p7->ctx.libctx = ctx;
}

c_fn int ossl_pkcs7_set1_propq(PKCS7 * p7, const char * propq) {
  if (p7->ctx.propq != ((void *)0)) {
    CRYPTO_free(p7->ctx.propq, "crypto/pkcs7/pk7_lib.c", 581);
    p7->ctx.propq = ((void *)0);
  }
  if (propq != ((void *)0)) {
    p7->ctx.propq = CRYPTO_strdup(propq, "crypto/pkcs7/pk7_lib.c", 585);
    if (p7->ctx.propq == ((void *)0))
      return 0;
  }
  return 1;
}

c_fn int ossl_pkcs7_ctx_propagate(const PKCS7 * from, PKCS7 * to) {
  ossl_pkcs7_set0_libctx(to, from->ctx.libctx);
  if (!ossl_pkcs7_set1_propq(to, from->ctx.propq))
    return 0;
  ossl_pkcs7_SignerInfos_set_ctx(to);
  return 1;
}

c_fn OSSL_LIB_CTX * ossl_pkcs7_ctx_get0_libctx(const PKCS7_CTX * ctx) {
  return ctx != ((void *)0) ? ctx->libctx : ((void *)0);
}

c_fn const char * ossl_pkcs7_ctx_get0_propq(const PKCS7_CTX * ctx) {
  return ctx != ((void *)0) ? ctx->propq : ((void *)0);
}

c_fn int PKCS7_set_digest(PKCS7 * p7, const EVP_MD * md) {
  if (OBJ_obj2nid((p7)->type) == 25) {
    if (p7->d.digest == ((void *)0) || p7->d.digest->md == ((void *)0))
      return 0;
    if (!X509_ALGOR_set0(p7->d.digest->md, OBJ_nid2obj(EVP_MD_get_type(md)), 5, ((void *)0))) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 618, __func__), ERR_set_error)((33), ((13 | (2 << 18L))), ((void *)0));
      return 0;
    }
    return 1;
  }
  (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 624, __func__), ERR_set_error)((33), (113), ((void *)0));
  return 0;
}

c_fn struct stack_st_PKCS7_SIGNER_INFO * PKCS7_get_signer_info(PKCS7 * p7) {
  if (p7 == ((void *)0) || p7->d.ptr == ((void *)0))
    return ((void *)0);
  if (OBJ_obj2nid((p7)->type) == 22) {
    return p7->d.sign->signer_info;
  } else
    if (OBJ_obj2nid((p7)->type) == 24) {
      return p7->d.signed_and_enveloped->signer_info;
    } else
      return ((void *)0);
}

c_fn void PKCS7_SIGNER_INFO_get0_algs(PKCS7_SIGNER_INFO * si, EVP_PKEY * * pk, X509_ALGOR * * pdig, X509_ALGOR * * psig) {
  if (pk)
    *pk = si->pkey;
  if (pdig)
    *pdig = si->digest_alg;
  if (psig)
    *psig = si->digest_enc_alg;
}

c_fn void PKCS7_RECIP_INFO_get0_alg(PKCS7_RECIP_INFO * ri, X509_ALGOR * * penc) {
  if (penc)
    *penc = ri->key_enc_algor;
}

c_fn PKCS7_RECIP_INFO * PKCS7_add_recipient(PKCS7 * p7, X509 * x509) {
  PKCS7_RECIP_INFO * ri;
  if ((ri = PKCS7_RECIP_INFO_new()) == ((void *)0))
    goto err;
  if (PKCS7_RECIP_INFO_set(ri, x509) <= 0)
    goto err;
  if (!PKCS7_add_recipient_info(p7, ri))
    goto err;
  ri->ctx = ossl_pkcs7_get0_ctx(p7);
  return ri;
  err:
  PKCS7_RECIP_INFO_free(ri);
  return ((void *)0);
}

c_fn int PKCS7_add_recipient_info(PKCS7 * p7, PKCS7_RECIP_INFO * ri) {
  int i;
  struct stack_st_PKCS7_RECIP_INFO * sk;
  i = OBJ_obj2nid(p7->type);
  switch (i) {
  case 24:
    if (p7->d.signed_and_enveloped == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 683, __func__), ERR_set_error)((33), (122), ((void *)0));
      return 0;
    }
  sk = p7->d.signed_and_enveloped->recipientinfo;
  break;
  case 23:
    if (p7->d.enveloped == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 690, __func__), ERR_set_error)((33), (122), ((void *)0));
      return 0;
    }
  sk = p7->d.enveloped->recipientinfo;
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 696, __func__), ERR_set_error)((33), (113), ((void *)0));
  return 0;
  }
  if (!OPENSSL_sk_push(ossl_check_PKCS7_RECIP_INFO_sk_type(sk), ossl_check_PKCS7_RECIP_INFO_type(ri)))
    return 0;
  return 1;
}

c_fn static int pkcs7_rsa_encrypt_decrypt_setup(PKCS7_RECIP_INFO * ri, int decrypt) {
  X509_ALGOR * alg = ((void *)0);
  if (!decrypt) {
    PKCS7_RECIP_INFO_get0_alg(ri, &alg);
    if (alg != ((void *)0))
      return X509_ALGOR_set0(alg, OBJ_nid2obj(6), 5, ((void *)0));
  }
  return 1;
}

c_fn int PKCS7_RECIP_INFO_set(PKCS7_RECIP_INFO * p7i, X509 * x509) {
  int ret;
  EVP_PKEY * pkey = ((void *)0);
  if (!ASN1_INTEGER_set(p7i->version, 0))
    return 0;
  if (!X509_NAME_set(&p7i->issuer_and_serial->issuer, X509_get_issuer_name(x509)))
    return 0;
  ASN1_INTEGER_free(p7i->issuer_and_serial->serial);
  if (!(p7i->issuer_and_serial->serial = ASN1_INTEGER_dup(X509_get0_serialNumber(x509))))
    return 0;
  pkey = X509_get0_pubkey(x509);
  if (pkey == ((void *)0))
    return 0;
  if (EVP_PKEY_is_a(pkey, "RSA-PSS"))
    return -2;
  if (EVP_PKEY_is_a(pkey, "RSA")) {
    if (pkcs7_rsa_encrypt_decrypt_setup(p7i, 0) <= 0)
      goto err;
    goto finished;
  }
  if (pkey->ameth == ((void *)0) || pkey->ameth->pkey_ctrl == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 746, __func__), ERR_set_error)((33), (150), ((void *)0));
    goto err;
  }
  ret = pkey->ameth->pkey_ctrl(pkey, 2, 0, p7i);
  if (ret == -2) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 753, __func__), ERR_set_error)((33), (150), ((void *)0));
    goto err;
  }
  if (ret <= 0) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 757, __func__), ERR_set_error)((33), (149), ((void *)0));
    goto err;
  }
  finished:
  if (!X509_up_ref(x509))
    goto err;
  X509_free(p7i->cert);
  p7i->cert = x509;
  return 1;
  err:
  return 0;
}

c_fn X509 * PKCS7_cert_from_signer_info(PKCS7 * p7, PKCS7_SIGNER_INFO * si) {
  if ((OBJ_obj2nid((p7)->type) == 22) && p7->d.sign != ((void *)0))
    return (X509_find_by_issuer_and_serial(p7->d.sign->cert, si->issuer_and_serial->issuer, si->issuer_and_serial->serial));
  else
    return ((void *)0);
}

c_fn int PKCS7_set_cipher(PKCS7 * p7, const EVP_CIPHER * cipher) {
  int i;
  PKCS7_ENC_CONTENT * ec;
  i = OBJ_obj2nid(p7->type);
  switch (i) {
  case 24:
    if (p7->d.signed_and_enveloped == ((void *)0) || p7->d.signed_and_enveloped->enc_data == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 793, __func__), ERR_set_error)((33), (122), ((void *)0));
      return 0;
    }
  ec = p7->d.signed_and_enveloped->enc_data;
  break;
  case 23:
    if (p7->d.enveloped == ((void *)0) || p7->d.enveloped->enc_data == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 800, __func__), ERR_set_error)((33), (122), ((void *)0));
      return 0;
    }
  ec = p7->d.enveloped->enc_data;
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 806, __func__), ERR_set_error)((33), (113), ((void *)0));
  return 0;
  }
  i = EVP_CIPHER_get_type(cipher);
  if (i == 0) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 813, __func__), ERR_set_error)((33), (144), ((void *)0));
    return 0;
  }
  ec->cipher = cipher;
  ec->ctx = ossl_pkcs7_get0_ctx(p7);
  return 1;
}

c_fn ASN1_OCTET_STRING * ossl_pkcs7_get0_stream_content(PKCS7 * p7) {
  ASN1_OCTET_STRING * os = ((void *)0);
  switch (OBJ_obj2nid(p7->type)) {
  case 21:
    os = p7->d.data;
  break;
  case 24:
    if (p7->d.signed_and_enveloped == ((void *)0) || p7->d.signed_and_enveloped->enc_data == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 834, __func__), ERR_set_error)((33), (122), ((void *)0));
      break;
    }
  os = p7->d.signed_and_enveloped->enc_data->enc_data;
  if (os == ((void *)0)) {
    os = ASN1_OCTET_STRING_new();
    p7->d.signed_and_enveloped->enc_data->enc_data = os;
  }
  break;
  case 23:
    if (p7->d.enveloped == ((void *)0) || p7->d.enveloped->enc_data == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 846, __func__), ERR_set_error)((33), (122), ((void *)0));
      break;
    }
  os = p7->d.enveloped->enc_data->enc_data;
  if (os == ((void *)0)) {
    os = ASN1_OCTET_STRING_new();
    p7->d.enveloped->enc_data->enc_data = os;
  }
  break;
  case 22:
    if (p7->d.sign == ((void *)0) || p7->d.sign->contents == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 858, __func__), ERR_set_error)((33), (122), ((void *)0));
      break;
    }
  if (!(OBJ_obj2nid((p7->d.sign->contents)->type) == 21)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_lib.c", 863, __func__), ERR_set_error)((33), (112), ((void *)0));
    break;
  }
  os = PKCS7_get_octet_string(p7->d.sign->contents);
  break;
  default:
    os = ((void *)0);
  break;
  }
  return os;
}

c_fn int ossl_pkcs7_stream(PKCS7 * p7) {
  ASN1_OCTET_STRING * os = ossl_pkcs7_get0_stream_content(p7);
  if (os == ((void *)0))
    return 0;
  p7->state |= 256;
  return 1;
}

c_fn int PKCS7_stream(unsigned char * * * boundary, PKCS7 * p7) {
  if (boundary != ((void *)0))
    *boundary = ((void *)0);
  return ossl_pkcs7_stream(p7);
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs7.Pk7Lib
