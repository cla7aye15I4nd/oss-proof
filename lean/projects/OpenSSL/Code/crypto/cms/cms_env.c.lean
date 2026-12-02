import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCms.CmsEnv

open C99

c_tu_begin sourceTU "crypto/cms/cms_env.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_typedef __int32_t int32_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef ssize_t ossl_ssize_t;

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

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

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

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto BIO * BIO_find_type(BIO * b, int bio_type);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_fwd struct stack_st_X509_ALGOR;

c_struct ASN1_ENCODING_st {
  unsigned char * enc;
  long len;
  int modified;
};

c_typedef struct ASN1_ENCODING_st ASN1_ENCODING;

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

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

c_fwd struct stack_st_ASN1_OBJECT;

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto int ASN1_OCTET_STRING_cmp(const ASN1_OCTET_STRING * a, const ASN1_OCTET_STRING * b);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_struct ASN1_TEMPLATE_st {
  unsigned long flags;
  long tag;
  unsigned long offset;
  const char * field_name;
  ASN1_ITEM_EXP * item;
};

c_struct ASN1_ITEM_st {
  char itype;
  long utype;
  const ASN1_TEMPLATE * templates;
  long tcount;
  const void * funcs;
  long size;
  const char * sname;
};

c_proto OSSL_PARAM OSSL_PARAM_construct_uint(const char * key, unsigned int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_modified(const OSSL_PARAM * p);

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

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto int EVP_CIPHER_get_key_length(const EVP_CIPHER * cipher);

c_proto unsigned long EVP_CIPHER_get_flags(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_mode(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_type(const EVP_CIPHER * cipher);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto const EVP_CIPHER * EVP_CIPHER_CTX_get0_cipher(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_is_encrypting(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_tag_length(const EVP_CIPHER_CTX * ctx);

c_proto void EVP_CIPHER_CTX_set_flags(EVP_CIPHER_CTX * ctx, int flags);

c_proto int EVP_EncryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_EncryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_EncryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl);

c_proto int EVP_DecryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_DecryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_DecryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * outm, int * outl);

c_proto int EVP_CipherUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int EVP_CIPHER_CTX_set_key_length(EVP_CIPHER_CTX * x, int keylen);

c_proto int EVP_CIPHER_CTX_ctrl(EVP_CIPHER_CTX * ctx, int type, int arg, void * ptr);

c_proto const EVP_CIPHER * EVP_get_cipherbyname(const char * name);

c_proto int EVP_PKEY_is_a(const EVP_PKEY * pkey, const char * name);

c_proto int EVP_PKEY_up_ref(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new(EVP_PKEY * pkey, ENGINE * e);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_CTX_get_params(EVP_PKEY_CTX * ctx, OSSL_PARAM * params);

c_proto EVP_PKEY * EVP_PKEY_CTX_get0_pkey(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_encrypt_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_encrypt(EVP_PKEY_CTX * ctx, unsigned char * out, size_t * outlen, const unsigned char * in, size_t inlen);

c_proto int EVP_PKEY_decrypt_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_derive_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_encapsulate_init(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_proto int EVP_PKEY_get_int_param(const EVP_PKEY * pkey, const char * key_name, int * out);

c_proto int EVP_PKEY_CTX_get_rsa_padding(EVP_PKEY_CTX * ctx, int * pad_mode);

c_fwd struct stack_st_X509_REVOKED;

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

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_fwd struct X509_crl_info_st;

c_typedef struct X509_crl_info_st X509_CRL_INFO;

c_proto int X509_ALGOR_set0(X509_ALGOR * alg, ASN1_OBJECT * aobj, int ptype, void * pval);

c_proto extern void X509_free(X509 * a);

c_proto int X509_up_ref(X509 * x);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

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

c_fwd struct CMS_EnvelopedData_st;

c_typedef struct CMS_EnvelopedData_st CMS_EnvelopedData;

c_fwd struct CMS_ContentInfo_st;

c_typedef struct CMS_ContentInfo_st CMS_ContentInfo;

c_fwd struct CMS_SignedData_st;

c_typedef struct CMS_SignedData_st CMS_SignedData;

c_fwd struct CMS_CertificateChoices;

c_typedef struct CMS_CertificateChoices CMS_CertificateChoices;

c_fwd struct CMS_RevocationInfoChoice_st;

c_typedef struct CMS_RevocationInfoChoice_st CMS_RevocationInfoChoice;

c_fwd struct CMS_RecipientInfo_st;

c_typedef struct CMS_RecipientInfo_st CMS_RecipientInfo;

c_fwd struct CMS_OtherKeyAttribute_st;

c_typedef struct CMS_OtherKeyAttribute_st CMS_OtherKeyAttribute;

c_fwd struct stack_st_CMS_SignerInfo;

c_fwd struct stack_st_CMS_RecipientEncryptedKey;

c_fwd struct stack_st_CMS_RecipientInfo;

c_pp "__attribute__((unused))"
c_fn static inline CMS_RecipientInfo * ossl_check_CMS_RecipientInfo_type(CMS_RecipientInfo * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CMS_RecipientInfo_sk_type(const struct stack_st_CMS_RecipientInfo * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_CMS_RecipientInfo_sk_type(struct stack_st_CMS_RecipientInfo * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_CMS_RevocationInfoChoice;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CMS_RevocationInfoChoice_sk_type(const struct stack_st_CMS_RevocationInfoChoice * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto extern const ASN1_ITEM * CMS_EnvelopedData_it(void);

c_proto extern void CMS_ContentInfo_free(CMS_ContentInfo * a);

c_proto CMS_ContentInfo * CMS_ContentInfo_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto int CMS_decrypt(CMS_ContentInfo * cms, EVP_PKEY * pkey, X509 * cert, BIO * dcont, BIO * out, unsigned int flags);

c_proto int CMS_decrypt_set1_password(CMS_ContentInfo * cms, unsigned char * pass, ossl_ssize_t passlen);

c_proto struct stack_st_CMS_RecipientInfo * CMS_get0_RecipientInfos(CMS_ContentInfo * cms);

c_proto CMS_ContentInfo * CMS_AuthEnvelopedData_create_ex(const EVP_CIPHER * cipher, OSSL_LIB_CTX * libctx, const char * propq);

c_proto CMS_ContentInfo * CMS_EnvelopedData_create_ex(const EVP_CIPHER * cipher, OSSL_LIB_CTX * libctx, const char * propq);

c_proto CMS_RecipientInfo * CMS_add1_recipient(CMS_ContentInfo * cms, X509 * recip, EVP_PKEY * originatorPrivKey, X509 * originator, unsigned int flags);

c_proto int CMS_RecipientInfo_encrypt(const CMS_ContentInfo * cms, CMS_RecipientInfo * ri);

c_global extern const char *const OSSL_ASYM_CIPHER_PARAM_implicit_rejection;

c_global extern const char *const OSSL_PKEY_PARAM_cms_ri_type;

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

c_typedef struct {
  unsigned char iv[16];
  unsigned int iv_len;
  unsigned int tag_len;
} evp_cipher_aead_asn1_params;

c_proto int evp_cipher_asn1_to_param_ex(EVP_CIPHER_CTX * c, ASN1_TYPE * type, evp_cipher_aead_asn1_params * params);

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

c_fwd struct CMS_IssuerAndSerialNumber_st;

c_typedef struct CMS_IssuerAndSerialNumber_st CMS_IssuerAndSerialNumber;

c_fwd struct CMS_EncapsulatedContentInfo_st;

c_typedef struct CMS_EncapsulatedContentInfo_st CMS_EncapsulatedContentInfo;

c_fwd struct CMS_SignerIdentifier_st;

c_typedef struct CMS_SignerIdentifier_st CMS_SignerIdentifier;

c_fwd struct CMS_OtherRevocationInfoFormat_st;

c_typedef struct CMS_OtherRevocationInfoFormat_st CMS_OtherRevocationInfoFormat;

c_fwd struct CMS_OriginatorInfo_st;

c_typedef struct CMS_OriginatorInfo_st CMS_OriginatorInfo;

c_fwd struct CMS_EncryptedContentInfo_st;

c_typedef struct CMS_EncryptedContentInfo_st CMS_EncryptedContentInfo;

c_fwd struct CMS_DigestedData_st;

c_typedef struct CMS_DigestedData_st CMS_DigestedData;

c_fwd struct CMS_EncryptedData_st;

c_typedef struct CMS_EncryptedData_st CMS_EncryptedData;

c_fwd struct CMS_AuthenticatedData_st;

c_typedef struct CMS_AuthenticatedData_st CMS_AuthenticatedData;

c_fwd struct CMS_AuthEnvelopedData_st;

c_typedef struct CMS_AuthEnvelopedData_st CMS_AuthEnvelopedData;

c_fwd struct CMS_CompressedData_st;

c_typedef struct CMS_CompressedData_st CMS_CompressedData;

c_fwd struct CMS_OtherCertificateFormat_st;

c_typedef struct CMS_OtherCertificateFormat_st CMS_OtherCertificateFormat;

c_fwd struct CMS_KeyTransRecipientInfo_st;

c_typedef struct CMS_KeyTransRecipientInfo_st CMS_KeyTransRecipientInfo;

c_fwd struct CMS_OriginatorPublicKey_st;

c_typedef struct CMS_OriginatorPublicKey_st CMS_OriginatorPublicKey;

c_fwd struct CMS_OriginatorIdentifierOrKey_st;

c_typedef struct CMS_OriginatorIdentifierOrKey_st CMS_OriginatorIdentifierOrKey;

c_fwd struct CMS_KeyAgreeRecipientInfo_st;

c_typedef struct CMS_KeyAgreeRecipientInfo_st CMS_KeyAgreeRecipientInfo;

c_fwd struct CMS_KEKIdentifier_st;

c_typedef struct CMS_KEKIdentifier_st CMS_KEKIdentifier;

c_fwd struct CMS_KEKRecipientInfo_st;

c_typedef struct CMS_KEKRecipientInfo_st CMS_KEKRecipientInfo;

c_fwd struct CMS_PasswordRecipientInfo_st;

c_typedef struct CMS_PasswordRecipientInfo_st CMS_PasswordRecipientInfo;

c_fwd struct CMS_OtherRecipientInfo_st;

c_typedef struct CMS_OtherRecipientInfo_st CMS_OtherRecipientInfo;

c_fwd struct CMS_KEMRecipientInfo_st;

c_typedef struct CMS_KEMRecipientInfo_st CMS_KEMRecipientInfo;

c_fwd struct CMS_CTX_st;

c_typedef struct CMS_CTX_st CMS_CTX;

c_struct CMS_CTX_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_struct CMS_ContentInfo_st {
  ASN1_OBJECT * contentType;
  union {
    ASN1_OCTET_STRING * data;
    CMS_SignedData * signedData;
    CMS_EnvelopedData * envelopedData;
    CMS_DigestedData * digestedData;
    CMS_EncryptedData * encryptedData;
    CMS_AuthEnvelopedData * authEnvelopedData;
    CMS_AuthenticatedData * authenticatedData;
    CMS_CompressedData * compressedData;
    ASN1_TYPE * other;
    void * otherData;
  } d;
  CMS_CTX ctx;
  int contentIncomplete;
};

c_fwd struct stack_st_CMS_CertificateChoices;

c_pp "__attribute__((unused))"
c_fn static inline int sk_CMS_CertificateChoices_num(const struct stack_st_CMS_CertificateChoices * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline CMS_CertificateChoices * sk_CMS_CertificateChoices_value(const struct stack_st_CMS_CertificateChoices * sk, int idx) {
  return (CMS_CertificateChoices *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_struct CMS_SignedData_st {
  int32_t version;
  struct stack_st_X509_ALGOR * digestAlgorithms;
  CMS_EncapsulatedContentInfo * encapContentInfo;
  struct stack_st_CMS_CertificateChoices * certificates;
  struct stack_st_CMS_RevocationInfoChoice * crls;
  struct stack_st_CMS_SignerInfo * signerInfos;
};

c_struct CMS_EncapsulatedContentInfo_st {
  ASN1_OBJECT * eContentType;
  ASN1_OCTET_STRING * eContent;
  int partial;
};

c_struct CMS_SignerIdentifier_st {
  int type;
  union {
    CMS_IssuerAndSerialNumber * issuerAndSerialNumber;
    ASN1_OCTET_STRING * subjectKeyIdentifier;
  } d;
};

c_struct CMS_EnvelopedData_st {
  int32_t version;
  CMS_OriginatorInfo * originatorInfo;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  CMS_EncryptedContentInfo * encryptedContentInfo;
  struct stack_st_X509_ATTRIBUTE * unprotectedAttrs;
};

c_struct CMS_OriginatorInfo_st {
  struct stack_st_CMS_CertificateChoices * certificates;
  struct stack_st_CMS_RevocationInfoChoice * crls;
};

c_struct CMS_EncryptedContentInfo_st {
  ASN1_OBJECT * contentType;
  X509_ALGOR * contentEncryptionAlgorithm;
  ASN1_OCTET_STRING * encryptedContent;
  const EVP_CIPHER * cipher;
  unsigned char * key;
  size_t keylen;
  unsigned char * tag;
  size_t taglen;
  int debug;
  int havenocert;
  int harderr;
};

c_struct CMS_RecipientInfo_st {
  int encoded_type;
  union {
    CMS_KeyTransRecipientInfo * ktri;
    CMS_KeyAgreeRecipientInfo * kari;
    CMS_KEKRecipientInfo * kekri;
    CMS_PasswordRecipientInfo * pwri;
    CMS_OtherRecipientInfo * ori;
  } d;
  int type;
};

c_typedef CMS_SignerIdentifier CMS_RecipientIdentifier;

c_struct CMS_KeyTransRecipientInfo_st {
  int32_t version;
  CMS_RecipientIdentifier * rid;
  X509_ALGOR * keyEncryptionAlgorithm;
  ASN1_OCTET_STRING * encryptedKey;
  X509 * recip;
  EVP_PKEY * pkey;
  EVP_PKEY_CTX * pctx;
  const CMS_CTX * cms_ctx;
};

c_struct CMS_KeyAgreeRecipientInfo_st {
  int32_t version;
  CMS_OriginatorIdentifierOrKey * originator;
  ASN1_OCTET_STRING * ukm;
  X509_ALGOR * keyEncryptionAlgorithm;
  struct stack_st_CMS_RecipientEncryptedKey * recipientEncryptedKeys;
  EVP_PKEY_CTX * pctx;
  EVP_CIPHER_CTX * ctx;
  const CMS_CTX * cms_ctx;
};

c_struct CMS_OriginatorIdentifierOrKey_st {
  int type;
  union {
    CMS_IssuerAndSerialNumber * issuerAndSerialNumber;
    ASN1_OCTET_STRING * subjectKeyIdentifier;
    CMS_OriginatorPublicKey * originatorKey;
  } d;
};

c_struct CMS_OriginatorPublicKey_st {
  X509_ALGOR * algorithm;
  ASN1_BIT_STRING * publicKey;
};

c_struct CMS_KEKRecipientInfo_st {
  int32_t version;
  CMS_KEKIdentifier * kekid;
  X509_ALGOR * keyEncryptionAlgorithm;
  ASN1_OCTET_STRING * encryptedKey;
  unsigned char * key;
  size_t keylen;
  const CMS_CTX * cms_ctx;
};

c_struct CMS_KEKIdentifier_st {
  ASN1_OCTET_STRING * keyIdentifier;
  ASN1_GENERALIZEDTIME * date;
  CMS_OtherKeyAttribute * other;
};

c_struct CMS_PasswordRecipientInfo_st {
  int32_t version;
  X509_ALGOR * keyDerivationAlgorithm;
  X509_ALGOR * keyEncryptionAlgorithm;
  ASN1_OCTET_STRING * encryptedKey;
  unsigned char * pass;
  size_t passlen;
  const CMS_CTX * cms_ctx;
};

c_struct CMS_OtherRecipientInfo_st {
  ASN1_OBJECT * oriType;
  union {
    CMS_KEMRecipientInfo * kemri;
    ASN1_TYPE * other;
  } d;
};

c_struct CMS_KEMRecipientInfo_st {
  int32_t version;
  CMS_RecipientIdentifier * rid;
  X509_ALGOR * kem;
  ASN1_OCTET_STRING * kemct;
  X509_ALGOR * kdf;
  uint32_t kekLength;
  ASN1_OCTET_STRING * ukm;
  X509_ALGOR * wrap;
  ASN1_OCTET_STRING * encryptedKey;
  EVP_PKEY_CTX * pctx;
  EVP_CIPHER_CTX * ctx;
  const CMS_CTX * cms_ctx;
};

c_struct CMS_DigestedData_st {
  int32_t version;
  X509_ALGOR * digestAlgorithm;
  CMS_EncapsulatedContentInfo * encapContentInfo;
  ASN1_OCTET_STRING * digest;
};

c_struct CMS_EncryptedData_st {
  int32_t version;
  CMS_EncryptedContentInfo * encryptedContentInfo;
  struct stack_st_X509_ATTRIBUTE * unprotectedAttrs;
};

c_struct CMS_AuthenticatedData_st {
  int32_t version;
  CMS_OriginatorInfo * originatorInfo;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  X509_ALGOR * macAlgorithm;
  X509_ALGOR * digestAlgorithm;
  CMS_EncapsulatedContentInfo * encapContentInfo;
  struct stack_st_X509_ATTRIBUTE * authAttrs;
  ASN1_OCTET_STRING * mac;
  struct stack_st_X509_ATTRIBUTE * unauthAttrs;
};

c_struct CMS_AuthEnvelopedData_st {
  int32_t version;
  CMS_OriginatorInfo * originatorInfo;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  CMS_EncryptedContentInfo * authEncryptedContentInfo;
  struct stack_st_X509_ATTRIBUTE * authAttrs;
  ASN1_OCTET_STRING * mac;
  struct stack_st_X509_ATTRIBUTE * unauthAttrs;
};

c_struct CMS_CompressedData_st {
  int32_t version;
  X509_ALGOR * compressionAlgorithm;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  CMS_EncapsulatedContentInfo * encapContentInfo;
};

c_struct CMS_RevocationInfoChoice_st {
  int type;
  union {
    X509_CRL * crl;
    CMS_OtherRevocationInfoFormat * other;
  } d;
};

c_struct CMS_OtherRevocationInfoFormat_st {
  ASN1_OBJECT * otherRevInfoFormat;
  ASN1_TYPE * otherRevInfo;
};

c_struct CMS_CertificateChoices {
  int type;
  union {
    X509 * certificate;
    ASN1_STRING * extendedCertificate;
    ASN1_STRING * v1AttrCert;
    ASN1_STRING * v2AttrCert;
    CMS_OtherCertificateFormat * other;
  } d;
};

c_struct CMS_OtherCertificateFormat_st {
  ASN1_OBJECT * otherCertFormat;
  ASN1_TYPE * otherCert;
};

c_struct CMS_IssuerAndSerialNumber_st {
  X509_NAME * issuer;
  ASN1_INTEGER * serialNumber;
};

c_struct CMS_OtherKeyAttribute_st {
  ASN1_OBJECT * keyAttrId;
  ASN1_TYPE * keyAttr;
};

c_proto extern const ASN1_ITEM * CMS_Attributes_Sign_it(void);

c_proto extern const ASN1_ITEM * CMS_Attributes_Verify_it(void);

c_proto extern const ASN1_ITEM * CMS_RecipientInfo_it(void);

c_proto const CMS_CTX * ossl_cms_get0_cmsctx(const CMS_ContentInfo * cms);

c_proto OSSL_LIB_CTX * ossl_cms_ctx_get0_libctx(const CMS_CTX * ctx);

c_proto const char * ossl_cms_ctx_get0_propq(const CMS_CTX * ctx);

c_proto int ossl_cms_set1_SignerIdentifier(CMS_SignerIdentifier * sid, X509 * cert, int type, const CMS_CTX * ctx);

c_proto int ossl_cms_SignerIdentifier_get0_signer_id(CMS_SignerIdentifier * sid, ASN1_OCTET_STRING * * keyid, X509_NAME * * issuer, ASN1_INTEGER * * sno);

c_proto int ossl_cms_SignerIdentifier_cert_cmp(CMS_SignerIdentifier * sid, X509 * cert);

c_proto BIO * ossl_cms_EncryptedContent_init_bio(CMS_EncryptedContentInfo * ec, const CMS_CTX * ctx, int auth);

c_proto int ossl_cms_EncryptedContent_init(CMS_EncryptedContentInfo * ec, const EVP_CIPHER * cipher, const unsigned char * key, size_t keylen, const CMS_CTX * ctx);

c_proto CMS_EnvelopedData * ossl_cms_get0_enveloped(CMS_ContentInfo * cms);

c_proto CMS_AuthEnvelopedData * ossl_cms_get0_auth_enveloped(CMS_ContentInfo * cms);

c_proto CMS_EncryptedContentInfo * ossl_cms_get0_env_enc_content(const CMS_ContentInfo * cms);

c_proto int ossl_cms_env_asn1_ctrl(CMS_RecipientInfo * ri, int cmd);

c_proto int ossl_cms_pkey_get_ri_type(EVP_PKEY * pk);

c_proto int ossl_cms_RecipientInfo_kari_init(CMS_RecipientInfo * ri, X509 * recip, EVP_PKEY * recipPubKey, X509 * originator, EVP_PKEY * originatorPrivKey, unsigned int flags, const CMS_CTX * ctx);

c_proto int ossl_cms_RecipientInfo_kari_encrypt(const CMS_ContentInfo * cms, CMS_RecipientInfo * ri);

c_proto int ossl_cms_RecipientInfo_kemri_init(CMS_RecipientInfo * ri, X509 * recip, EVP_PKEY * recipPubKey, unsigned int flags, const CMS_CTX * ctx);

c_proto int ossl_cms_RecipientInfo_kemri_encrypt(const CMS_ContentInfo * cms, CMS_RecipientInfo * ri);

c_proto int ossl_cms_RecipientInfo_kemri_decrypt(const CMS_ContentInfo * cms, CMS_RecipientInfo * ri);

c_proto int ossl_cms_RecipientInfo_pwri_crypt(const CMS_ContentInfo * cms, CMS_RecipientInfo * ri, int en_de);

c_proto int ossl_cms_dh_envelope(CMS_RecipientInfo * ri, int decrypt);

c_proto int ossl_cms_ecdh_envelope(CMS_RecipientInfo * ri, int decrypt);

c_proto int ossl_cms_rsa_envelope(CMS_RecipientInfo * ri, int decrypt);

c_proto int ossl_cms_kem_envelope(CMS_RecipientInfo * ri, int decrypt);

c_proto extern const ASN1_ITEM * CMS_AuthEnvelopedData_it(void);

c_proto extern const ASN1_ITEM * CMS_KEKRecipientInfo_it(void);

c_proto extern const ASN1_ITEM * CMS_KeyTransRecipientInfo_it(void);

c_proto extern const ASN1_ITEM * CMS_OtherKeyAttribute_it(void);

c_proto static void cms_env_set_version(CMS_EnvelopedData * env);

c_fn static int cms_get_enveloped_type_simple(const CMS_ContentInfo * cms) {
  int nid = OBJ_obj2nid(cms->contentType);
  switch (nid) {
  case 23:
    return 1;
  case 1059:
    return 2;
  default:
    return 0;
  }
}

c_fn static int cms_get_enveloped_type(const CMS_ContentInfo * cms) {
  int ret = cms_get_enveloped_type_simple(cms);
  if (ret == 0)
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 59, __func__), ERR_set_error)((46), (107), ((void *)0));
  return ret;
}

c_fn CMS_EnvelopedData * ossl_cms_get0_enveloped(CMS_ContentInfo * cms) {
  if (OBJ_obj2nid(cms->contentType) != 23) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 66, __func__), ERR_set_error)((46), (107), ((void *)0));
    return ((void *)0);
  }
  return cms->d.envelopedData;
}

c_fn CMS_AuthEnvelopedData * ossl_cms_get0_auth_enveloped(CMS_ContentInfo * cms) {
  if (OBJ_obj2nid(cms->contentType) != 1059) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 75, __func__), ERR_set_error)((46), (107), ((void *)0));
    return ((void *)0);
  }
  return cms->d.authEnvelopedData;
}

c_fn static CMS_EnvelopedData * cms_enveloped_data_init(CMS_ContentInfo * cms) {
  if (cms->d.other == ((void *)0)) {
    cms->d.envelopedData = (CMS_EnvelopedData *)ASN1_item_new((CMS_EnvelopedData_it()));
    if (cms->d.envelopedData == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 86, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
    cms->d.envelopedData->version = 0;
    cms->d.envelopedData->encryptedContentInfo->contentType = OBJ_nid2obj(21);
    ASN1_OBJECT_free(cms->contentType);
    cms->contentType = OBJ_nid2obj(23);
    return cms->d.envelopedData;
  }
  return ossl_cms_get0_enveloped(cms);
}

c_fn static CMS_AuthEnvelopedData * cms_auth_enveloped_data_init(CMS_ContentInfo * cms) {
  if (cms->d.other == ((void *)0)) {
    cms->d.authEnvelopedData = (CMS_AuthEnvelopedData *)ASN1_item_new((CMS_AuthEnvelopedData_it()));
    if (cms->d.authEnvelopedData == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 104, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
    cms->d.authEnvelopedData->version = 0;
    cms->d.authEnvelopedData->authEncryptedContentInfo->contentType = OBJ_nid2obj(21);
    ASN1_OBJECT_free(cms->contentType);
    cms->contentType = OBJ_nid2obj(1059);
    return cms->d.authEnvelopedData;
  }
  return ossl_cms_get0_auth_enveloped(cms);
}

c_fn int ossl_cms_env_asn1_ctrl(CMS_RecipientInfo * ri, int cmd) {
  EVP_PKEY * pkey;
  int i;
  switch (ri->type) {
  case 0:
    pkey = ri->d.ktri->pkey;
  break;
  case 1:
    {
      EVP_PKEY_CTX * pctx = ri->d.kari->pctx;
      if (pctx == ((void *)0))
        return 0;
      pkey = EVP_PKEY_CTX_get0_pkey(pctx);
      if (pkey == ((void *)0))
        return 0;
      break;
    }
  case 5:
    return ossl_cms_kem_envelope(ri, cmd);
  default:
    return 0;
  }
  if (EVP_PKEY_is_a(pkey, "DHX") || EVP_PKEY_is_a(pkey, "DH"))
    return ossl_cms_dh_envelope(ri, cmd);
  else
    if (EVP_PKEY_is_a(pkey, "EC"))
      return ossl_cms_ecdh_envelope(ri, cmd);
    else
      if (EVP_PKEY_is_a(pkey, "RSA"))
        return ossl_cms_rsa_envelope(ri, cmd);
  if (pkey->ameth == ((void *)0) || pkey->ameth->pkey_ctrl == ((void *)0))
    return 1;
  i = pkey->ameth->pkey_ctrl(pkey, 7, cmd, ri);
  if (i == -2) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 154, __func__), ERR_set_error)((46), (125), ((void *)0));
    return 0;
  }
  if (i <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 158, __func__), ERR_set_error)((46), (111), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn CMS_EncryptedContentInfo * ossl_cms_get0_env_enc_content(const CMS_ContentInfo * cms) {
  switch (cms_get_enveloped_type(cms)) {
  case 1:
    return cms->d.envelopedData == ((void *)0) ? ((void *)0) : cms->d.envelopedData->encryptedContentInfo;
  case 2:
    return cms->d.authEnvelopedData == ((void *)0) ? ((void *)0) : cms->d.authEnvelopedData->authEncryptedContentInfo;
  default:
    return ((void *)0);
  }
}

c_fn struct stack_st_CMS_RecipientInfo * CMS_get0_RecipientInfos(CMS_ContentInfo * cms) {
  switch (cms_get_enveloped_type(cms)) {
  case 1:
    return cms->d.envelopedData->recipientInfos;
  case 2:
    return cms->d.authEnvelopedData->recipientInfos;
  default:
    return ((void *)0);
  }
}

c_fn void ossl_cms_RecipientInfos_set_cmsctx(CMS_ContentInfo * cms) {
  int i;
  CMS_RecipientInfo * ri;
  const CMS_CTX * ctx = ossl_cms_get0_cmsctx(cms);
  struct stack_st_CMS_RecipientInfo * rinfos = CMS_get0_RecipientInfos(cms);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_RecipientInfo_sk_type(rinfos)); i++) {
    ri = ((CMS_RecipientInfo *)OPENSSL_sk_value(ossl_check_const_CMS_RecipientInfo_sk_type(rinfos), (i)));
    if (ri != ((void *)0)) {
      switch (ri->type) {
      case 1:
        ri->d.kari->cms_ctx = ctx;
      break;
      case 0:
        ri->d.ktri->cms_ctx = ctx;
      break;
      case 2:
        ri->d.kekri->cms_ctx = ctx;
      break;
      case 3:
        ri->d.pwri->cms_ctx = ctx;
      break;
      case 5:
        ri->d.ori->d.kemri->cms_ctx = ctx;
      break;
      default:
        break;
      }
    }
  }
}

c_fn int CMS_RecipientInfo_type(CMS_RecipientInfo * ri) {
  return ri->type;
}

c_fn EVP_PKEY_CTX * CMS_RecipientInfo_get0_pkey_ctx(CMS_RecipientInfo * ri) {
  if (ri->type == 0)
    return ri->d.ktri->pctx;
  else
    if (ri->type == 1)
      return ri->d.kari->pctx;
    else
      if (ri->type == 5)
        return ri->d.ori->d.kemri->pctx;
  return ((void *)0);
}

c_fn CMS_ContentInfo * CMS_EnvelopedData_create_ex(const EVP_CIPHER * cipher, OSSL_LIB_CTX * libctx, const char * propq) {
  CMS_ContentInfo * cms;
  CMS_EnvelopedData * env;
  cms = CMS_ContentInfo_new_ex(libctx, propq);
  if (cms == ((void *)0))
    goto err;
  env = cms_enveloped_data_init(cms);
  if (env == ((void *)0))
    goto err;
  if (!ossl_cms_EncryptedContent_init(env->encryptedContentInfo, cipher, ((void *)0), 0, ossl_cms_get0_cmsctx(cms)))
    goto err;
  return cms;
  err:
  CMS_ContentInfo_free(cms);
  (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 263, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
  return ((void *)0);
}

c_fn CMS_ContentInfo * CMS_EnvelopedData_create(const EVP_CIPHER * cipher) {
  return CMS_EnvelopedData_create_ex(cipher, ((void *)0), ((void *)0));
}

c_fn BIO * CMS_EnvelopedData_decrypt(CMS_EnvelopedData * env, BIO * detached_data, EVP_PKEY * pkey, X509 * cert, ASN1_OCTET_STRING * secret, unsigned int flags, OSSL_LIB_CTX * libctx, const char * propq) {
  CMS_ContentInfo * ci;
  BIO * bio = ((void *)0);
  int res = 0;
  size_t secret_len = 0;
  if (env == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 283, __func__), ERR_set_error)((46), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (secret != ((void *)0) && (secret_len = ASN1_STRING_get_length(secret)) > 2147483647)
    return ((void *)0);
  if ((ci = CMS_ContentInfo_new_ex(libctx, propq)) == ((void *)0) || (bio = BIO_new(BIO_s_mem())) == ((void *)0))
    goto end;
  ci->contentType = OBJ_nid2obj(23);
  ci->d.envelopedData = env;
  if (secret != ((void *)0) && CMS_decrypt_set1_password(ci, (unsigned char *)ASN1_STRING_get0_data(secret), (int)secret_len) != 1)
    goto end;
  res = CMS_decrypt(ci, secret == ((void *)0) ? pkey : ((void *)0), secret == ((void *)0) ? cert : ((void *)0), detached_data, bio, flags);
  end:
  if (ci != ((void *)0)) {
    ci->d.envelopedData = ((void *)0);
    ci->contentType = ((void *)0);
  }
  CMS_ContentInfo_free(ci);
  if (!res) {
    BIO_free(bio);
    bio = ((void *)0);
  }
  return bio;
}

c_fn CMS_ContentInfo * CMS_AuthEnvelopedData_create_ex(const EVP_CIPHER * cipher, OSSL_LIB_CTX * libctx, const char * propq) {
  CMS_ContentInfo * cms;
  CMS_AuthEnvelopedData * aenv;
  cms = CMS_ContentInfo_new_ex(libctx, propq);
  if (cms == ((void *)0))
    goto merr;
  aenv = cms_auth_enveloped_data_init(cms);
  if (aenv == ((void *)0))
    goto merr;
  if (!ossl_cms_EncryptedContent_init(aenv->authEncryptedContentInfo, cipher, ((void *)0), 0, ossl_cms_get0_cmsctx(cms)))
    goto merr;
  return cms;
  merr:
  CMS_ContentInfo_free(cms);
  (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 337, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
  return ((void *)0);
}

c_fn CMS_ContentInfo * CMS_AuthEnvelopedData_create(const EVP_CIPHER * cipher) {
  return CMS_AuthEnvelopedData_create_ex(cipher, ((void *)0), ((void *)0));
}

c_fn static int cms_RecipientInfo_ktri_init(CMS_RecipientInfo * ri, X509 * recip, EVP_PKEY * pk, unsigned int flags, const CMS_CTX * ctx) {
  CMS_KeyTransRecipientInfo * ktri;
  int idtype;
  ri->d.ktri = (CMS_KeyTransRecipientInfo *)ASN1_item_new((CMS_KeyTransRecipientInfo_it()));
  if (!ri->d.ktri)
    return 0;
  ri->encoded_type = ri->type = 0;
  ktri = ri->d.ktri;
  ktri->cms_ctx = ctx;
  if (flags & 65536) {
    ktri->version = 2;
    idtype = 1;
  } else {
    ktri->version = 0;
    idtype = 0;
  }
  if (!ossl_cms_set1_SignerIdentifier(ktri->rid, recip, idtype, ctx))
    return 0;
  if (!X509_up_ref(recip))
    return 0;
  if (!EVP_PKEY_up_ref(pk)) {
    X509_free(recip);
    return 0;
  }
  ktri->pkey = pk;
  ktri->recip = recip;
  if (flags & 262144) {
    ktri->pctx = EVP_PKEY_CTX_new_from_pkey(ossl_cms_ctx_get0_libctx(ctx), ktri->pkey, ossl_cms_ctx_get0_propq(ctx));
    if (ktri->pctx == ((void *)0))
      return 0;
    if (EVP_PKEY_encrypt_init(ktri->pctx) <= 0)
      return 0;
  } else
    if (!ossl_cms_env_asn1_ctrl(ri, 0))
      return 0;
  return 1;
}

c_fn CMS_RecipientInfo * CMS_add1_recipient(CMS_ContentInfo * cms, X509 * recip, EVP_PKEY * originatorPrivKey, X509 * originator, unsigned int flags) {
  CMS_RecipientInfo * ri = ((void *)0);
  struct stack_st_CMS_RecipientInfo * ris;
  EVP_PKEY * pk = ((void *)0);
  const CMS_CTX * ctx = ossl_cms_get0_cmsctx(cms);
  ris = CMS_get0_RecipientInfos(cms);
  if (ris == ((void *)0))
    goto err;
  ri = (CMS_RecipientInfo *)ASN1_item_new((CMS_RecipientInfo_it()));
  if (ri == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 424, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  pk = X509_get0_pubkey(recip);
  if (pk == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 430, __func__), ERR_set_error)((46), (113), ((void *)0));
    goto err;
  }
  switch (ossl_cms_pkey_get_ri_type(pk)) {
  case 0:
    if (!cms_RecipientInfo_ktri_init(ri, recip, pk, flags, ctx))
      goto err;
  break;
  case 1:
    if (!ossl_cms_RecipientInfo_kari_init(ri, recip, pk, originator, originatorPrivKey, flags, ctx))
      goto err;
  break;
  case 5:
    if (!ossl_cms_RecipientInfo_kemri_init(ri, recip, pk, flags, ctx))
      goto err;
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 453, __func__), ERR_set_error)((46), (125), ((void *)0));
  goto err;
  }
  if (!OPENSSL_sk_push(ossl_check_CMS_RecipientInfo_sk_type(ris), ossl_check_CMS_RecipientInfo_type(ri))) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 458, __func__), ERR_set_error)((46), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  return ri;
  err:
  ASN1_item_free(((void *)(1 ? ri : (CMS_RecipientInfo *)0)), (CMS_RecipientInfo_it()));
  return ((void *)0);
}

c_fn CMS_RecipientInfo * CMS_add1_recipient_cert(CMS_ContentInfo * cms, X509 * recip, unsigned int flags) {
  return CMS_add1_recipient(cms, recip, ((void *)0), ((void *)0), flags);
}

c_fn int CMS_RecipientInfo_ktri_get0_algs(CMS_RecipientInfo * ri, EVP_PKEY * * pk, X509 * * recip, X509_ALGOR * * palg) {
  CMS_KeyTransRecipientInfo * ktri;
  if (ri->type != 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 481, __func__), ERR_set_error)((46), (124), ((void *)0));
    return 0;
  }
  ktri = ri->d.ktri;
  if (pk)
    *pk = ktri->pkey;
  if (recip)
    *recip = ktri->recip;
  if (palg)
    *palg = ktri->keyEncryptionAlgorithm;
  return 1;
}

c_fn int CMS_RecipientInfo_ktri_get0_signer_id(CMS_RecipientInfo * ri, ASN1_OCTET_STRING * * keyid, X509_NAME * * issuer, ASN1_INTEGER * * sno) {
  CMS_KeyTransRecipientInfo * ktri;
  if (ri->type != 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 503, __func__), ERR_set_error)((46), (124), ((void *)0));
    return 0;
  }
  ktri = ri->d.ktri;
  return ossl_cms_SignerIdentifier_get0_signer_id(ktri->rid, keyid, issuer, sno);
}

c_fn int CMS_RecipientInfo_ktri_cert_cmp(CMS_RecipientInfo * ri, X509 * cert) {
  if (ri->type != 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 515, __func__), ERR_set_error)((46), (124), ((void *)0));
    return -2;
  }
  return ossl_cms_SignerIdentifier_cert_cmp(ri->d.ktri->rid, cert);
}

c_fn int CMS_RecipientInfo_set0_pkey(CMS_RecipientInfo * ri, EVP_PKEY * pkey) {
  if (ri->type != 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 524, __func__), ERR_set_error)((46), (124), ((void *)0));
    return 0;
  }
  EVP_PKEY_free(ri->d.ktri->pkey);
  ri->d.ktri->pkey = pkey;
  return 1;
}

c_fn static int cms_RecipientInfo_ktri_encrypt(const CMS_ContentInfo * cms, CMS_RecipientInfo * ri) {
  CMS_KeyTransRecipientInfo * ktri;
  CMS_EncryptedContentInfo * ec;
  EVP_PKEY_CTX * pctx;
  unsigned char * ek = ((void *)0);
  size_t eklen;
  const CMS_CTX * ctx = ossl_cms_get0_cmsctx(cms);
  int ret = 0;
  if (ri->type != 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 547, __func__), ERR_set_error)((46), (124), ((void *)0));
    return 0;
  }
  ktri = ri->d.ktri;
  ec = ossl_cms_get0_env_enc_content(cms);
  pctx = ktri->pctx;
  if (pctx) {
    if (!ossl_cms_env_asn1_ctrl(ri, 0))
      goto err;
  } else {
    pctx = EVP_PKEY_CTX_new_from_pkey(ossl_cms_ctx_get0_libctx(ctx), ktri->pkey, ossl_cms_ctx_get0_propq(ctx));
    if (pctx == ((void *)0))
      return 0;
    if (EVP_PKEY_encrypt_init(pctx) <= 0)
      goto err;
  }
  if (EVP_PKEY_encrypt(pctx, ((void *)0), &eklen, ec->key, ec->keylen) <= 0)
    goto err;
  ek = CRYPTO_malloc(eklen, "crypto/cms/cms_env.c", 572);
  if (ek == ((void *)0))
    goto err;
  if (EVP_PKEY_encrypt(pctx, ek, &eklen, ec->key, ec->keylen) <= 0)
    goto err;
  ASN1_STRING_set0(ktri->encryptedKey, ek, (int)eklen);
  ek = ((void *)0);
  ret = 1;
  err:
  EVP_PKEY_CTX_free(pctx);
  ktri->pctx = ((void *)0);
  CRYPTO_free(ek, "crypto/cms/cms_env.c", 587);
  return ret;
}

c_fn static int cms_ktri_harderr_ok(EVP_PKEY_CTX * pctx, EVP_PKEY * pkey) {
  int pad_mode;
  unsigned int implicit_rejection = 0;
  OSSL_PARAM params[2];
  if (!EVP_PKEY_is_a(pkey, "RSA") || EVP_PKEY_CTX_get_rsa_padding(pctx, &pad_mode) <= 0)
    return 0;
  if (pad_mode == 4)
    return 1;
  if (pad_mode != 1)
    return 0;
  params[0] = OSSL_PARAM_construct_uint(OSSL_ASYM_CIPHER_PARAM_implicit_rejection, &implicit_rejection);
  params[1] = OSSL_PARAM_construct_end();
  if (EVP_PKEY_CTX_get_params(pctx, params) <= 0 || !OSSL_PARAM_modified(&params[0]))
    return 0;
  return implicit_rejection != 0;
}

c_fn static int cms_RecipientInfo_ktri_decrypt(CMS_ContentInfo * cms, CMS_RecipientInfo * ri) {
  CMS_KeyTransRecipientInfo * ktri = ri->d.ktri;
  EVP_PKEY * pkey = ktri->pkey;
  unsigned char * ek = ((void *)0);
  size_t eklen = 0;
  int ret = 0;
  EVP_CIPHER_CTX * cctx = ((void *)0);
  evp_cipher_aead_asn1_params aparams;
  const EVP_CIPHER * cipher = ((void *)0);
  EVP_CIPHER * fetched_cipher = ((void *)0);
  CMS_EncryptedContentInfo * ec;
  const CMS_CTX * ctx = ossl_cms_get0_cmsctx(cms);
  OSSL_LIB_CTX * libctx = ossl_cms_ctx_get0_libctx(ctx);
  const char * propq = ossl_cms_ctx_get0_propq(ctx);
  ec = ossl_cms_get0_env_enc_content(cms);
  if (ktri->pkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 642, __func__), ERR_set_error)((46), (133), ((void *)0));
    return 0;
  }
  if (cms->d.envelopedData->encryptedContentInfo->havenocert && !cms->d.envelopedData->encryptedContentInfo->debug) {
    X509_ALGOR * calg = ec->contentEncryptionAlgorithm;
    char name[50];
    OBJ_obj2txt(name, (sizeof((name))), calg->algorithm, 1);
    (void)ERR_set_mark();
    fetched_cipher = EVP_CIPHER_fetch(libctx, name, propq);
    if (fetched_cipher != ((void *)0))
      cipher = fetched_cipher;
    else
      cipher = EVP_get_cipherbyname(OBJ_nid2sn(OBJ_obj2nid(calg->algorithm)));
    if (cipher == ((void *)0)) {
      (void)ERR_clear_last_mark();
      (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 662, __func__), ERR_set_error)((46), (148), ((void *)0));
      return 0;
    }
    (void)ERR_pop_to_mark();
    cctx = EVP_CIPHER_CTX_new();
    if (cctx == ((void *)0) || EVP_DecryptInit_ex(cctx, cipher, ((void *)0), ((void *)0), ((void *)0)) <= 0 || evp_cipher_asn1_to_param_ex(cctx, calg->parameter, &aparams) <= 0) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 671, __func__), ERR_set_error)((46), (102), ((void *)0));
      goto err;
    }
  }
  ktri->pctx = EVP_PKEY_CTX_new_from_pkey(libctx, pkey, propq);
  if (ktri->pctx == ((void *)0))
    goto err;
  if (EVP_PKEY_decrypt_init(ktri->pctx) <= 0)
    goto err;
  if (!ossl_cms_env_asn1_ctrl(ri, 1))
    goto err;
  if (!ec->havenocert && !ec->debug)
    ec->harderr = cms_ktri_harderr_ok(ktri->pctx, pkey);
  if (evp_pkey_decrypt_alloc(ktri->pctx, &ek, &eklen, 0, ktri->encryptedKey->data, ktri->encryptedKey->length) <= 0)
    goto err;
  if (cctx != ((void *)0) && (eklen > 2147483647 || EVP_CIPHER_CTX_set_key_length(cctx, (int)eklen) <= 0))
    goto err;
  ret = 1;
  CRYPTO_clear_free(ec->key, ec->keylen, "crypto/cms/cms_env.c", 711);
  ec->key = ek;
  ec->keylen = eklen;
  err:
  EVP_CIPHER_CTX_free(cctx);
  EVP_CIPHER_free(fetched_cipher);
  EVP_PKEY_CTX_free(ktri->pctx);
  ktri->pctx = ((void *)0);
  if (!ret)
    CRYPTO_clear_free(ek, eklen, "crypto/cms/cms_env.c", 721);
  return ret;
}

c_fn int CMS_RecipientInfo_kekri_id_cmp(CMS_RecipientInfo * ri, const unsigned char * id, size_t idlen) {
  ASN1_OCTET_STRING tmp_os;
  CMS_KEKRecipientInfo * kekri;
  if (ri->type != 2) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 734, __func__), ERR_set_error)((46), (123), ((void *)0));
    return -2;
  }
  kekri = ri->d.kekri;
  tmp_os.type = 4;
  tmp_os.flags = 0;
  tmp_os.data = (unsigned char *)id;
  tmp_os.length = (int)idlen;
  return ASN1_OCTET_STRING_cmp(&tmp_os, kekri->kekid->keyIdentifier);
}

c_fn static size_t aes_wrap_keylen(int nid) {
  switch (nid) {
  case 788:
    return 16;
  case 789:
    return 24;
  case 790:
    return 32;
  default:
    return 0;
  }
}

c_fn CMS_RecipientInfo * CMS_add0_recipient_key(CMS_ContentInfo * cms, int nid, unsigned char * key, size_t keylen, unsigned char * id, size_t idlen, ASN1_GENERALIZEDTIME * date, ASN1_OBJECT * otherTypeId, ASN1_TYPE * otherType) {
  CMS_RecipientInfo * ri = ((void *)0);
  CMS_KEKRecipientInfo * kekri;
  struct stack_st_CMS_RecipientInfo * ris = CMS_get0_RecipientInfos(cms);
  if (ris == ((void *)0) || idlen > 2147483647)
    goto err;
  if (nid == 0) {
    switch (keylen) {
    case 16:
      nid = 788;
    break;
    case 24:
      nid = 789;
    break;
    case 32:
      nid = 790;
    break;
    default:
      (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 793, __func__), ERR_set_error)((46), (118), ((void *)0));
    goto err;
    }
  } else {
    size_t exp_keylen = aes_wrap_keylen(nid);
    if (!exp_keylen) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 802, __func__), ERR_set_error)((46), (153), ((void *)0));
      goto err;
    }
    if (keylen != exp_keylen) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 807, __func__), ERR_set_error)((46), (118), ((void *)0));
      goto err;
    }
  }
  ri = (CMS_RecipientInfo *)ASN1_item_new((CMS_RecipientInfo_it()));
  if (!ri) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 815, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ri->d.kekri = (CMS_KEKRecipientInfo *)ASN1_item_new((CMS_KEKRecipientInfo_it()));
  if (!ri->d.kekri) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 821, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ri->encoded_type = ri->type = 2;
  kekri = ri->d.kekri;
  if (otherTypeId) {
    kekri->kekid->other = (CMS_OtherKeyAttribute *)ASN1_item_new((CMS_OtherKeyAttribute_it()));
    if (kekri->kekid->other == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 831, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  if (!OPENSSL_sk_push(ossl_check_CMS_RecipientInfo_sk_type(ris), ossl_check_CMS_RecipientInfo_type(ri))) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 837, __func__), ERR_set_error)((46), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  kekri->version = 4;
  kekri->key = key;
  kekri->keylen = keylen;
  ASN1_STRING_set0(kekri->kekid->keyIdentifier, id, (int)idlen);
  kekri->kekid->date = date;
  if (kekri->kekid->other) {
    kekri->kekid->other->keyAttrId = otherTypeId;
    kekri->kekid->other->keyAttr = otherType;
  }
  (void)X509_ALGOR_set0(kekri->keyEncryptionAlgorithm, OBJ_nid2obj(nid), -1, ((void *)0));
  return ri;
  err:
  ASN1_item_free(((void *)(1 ? ri : (CMS_RecipientInfo *)0)), (CMS_RecipientInfo_it()));
  return ((void *)0);
}

c_fn int CMS_RecipientInfo_kekri_get0_id(CMS_RecipientInfo * ri, X509_ALGOR * * palg, ASN1_OCTET_STRING * * pid, ASN1_GENERALIZEDTIME * * pdate, ASN1_OBJECT * * potherid, ASN1_TYPE * * pothertype) {
  CMS_KEKIdentifier * rkid;
  if (ri->type != 2) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 876, __func__), ERR_set_error)((46), (123), ((void *)0));
    return 0;
  }
  rkid = ri->d.kekri->kekid;
  if (palg)
    *palg = ri->d.kekri->keyEncryptionAlgorithm;
  if (pid)
    *pid = rkid->keyIdentifier;
  if (pdate)
    *pdate = rkid->date;
  if (potherid) {
    if (rkid->other)
      *potherid = rkid->other->keyAttrId;
    else
      *potherid = ((void *)0);
  }
  if (pothertype) {
    if (rkid->other)
      *pothertype = rkid->other->keyAttr;
    else
      *pothertype = ((void *)0);
  }
  return 1;
}

c_fn int CMS_RecipientInfo_set0_key(CMS_RecipientInfo * ri, unsigned char * key, size_t keylen) {
  CMS_KEKRecipientInfo * kekri;
  if (ri->type != 2) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 906, __func__), ERR_set_error)((46), (123), ((void *)0));
    return 0;
  }
  kekri = ri->d.kekri;
  kekri->key = key;
  kekri->keylen = keylen;
  return 1;
}

c_fn static EVP_CIPHER * cms_get_key_wrap_cipher(size_t keylen, const CMS_CTX * ctx) {
  const char * alg = ((void *)0);
  switch (keylen) {
  case 16:
    alg = "AES-128-WRAP";
  break;
  case 24:
    alg = "AES-192-WRAP";
  break;
  case 32:
    alg = "AES-256-WRAP";
  break;
  default:
    return ((void *)0);
  }
  return EVP_CIPHER_fetch(ossl_cms_ctx_get0_libctx(ctx), alg, ossl_cms_ctx_get0_propq(ctx));
}

c_fn static int cms_RecipientInfo_kekri_encrypt(const CMS_ContentInfo * cms, CMS_RecipientInfo * ri) {
  CMS_EncryptedContentInfo * ec;
  CMS_KEKRecipientInfo * kekri;
  unsigned char * wkey = ((void *)0);
  int wkeylen;
  int r = 0;
  EVP_CIPHER * cipher = ((void *)0);
  int outlen = 0;
  EVP_CIPHER_CTX * ctx = ((void *)0);
  const CMS_CTX * cms_ctx = ossl_cms_get0_cmsctx(cms);
  ec = ossl_cms_get0_env_enc_content(cms);
  if (ec == ((void *)0))
    return 0;
  kekri = ri->d.kekri;
  if (kekri->key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 959, __func__), ERR_set_error)((46), (130), ((void *)0));
    return 0;
  }
  cipher = cms_get_key_wrap_cipher(kekri->keylen, cms_ctx);
  if (cipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 965, __func__), ERR_set_error)((46), (118), ((void *)0));
    goto err;
  }
  wkey = CRYPTO_malloc(ec->keylen + 8, "crypto/cms/cms_env.c", 970);
  if (wkey == ((void *)0))
    goto err;
  ctx = EVP_CIPHER_CTX_new();
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 976, __func__), ERR_set_error)((46), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  EVP_CIPHER_CTX_set_flags(ctx, 1);
  if (!EVP_EncryptInit_ex(ctx, cipher, ((void *)0), kekri->key, ((void *)0)) || !EVP_EncryptUpdate(ctx, wkey, &wkeylen, ec->key, (int)ec->keylen) || !EVP_EncryptFinal_ex(ctx, wkey + wkeylen, &outlen)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 984, __func__), ERR_set_error)((46), (159), ((void *)0));
    goto err;
  }
  wkeylen += outlen;
  if (!__builtin_expect(!!(((size_t)wkeylen == ec->keylen + 8) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 989, __func__), ERR_set_error)((46), (159), ((void *)0));
    goto err;
  }
  ASN1_STRING_set0(kekri->encryptedKey, wkey, wkeylen);
  r = 1;
  err:
  EVP_CIPHER_free(cipher);
  if (!r)
    CRYPTO_free(wkey, "crypto/cms/cms_env.c", 1000);
  EVP_CIPHER_CTX_free(ctx);
  return r;
}

c_fn static int cms_RecipientInfo_kekri_decrypt(CMS_ContentInfo * cms, CMS_RecipientInfo * ri) {
  CMS_EncryptedContentInfo * ec;
  CMS_KEKRecipientInfo * kekri;
  unsigned char * ukey = ((void *)0);
  size_t ukey_alloc_len = 0;
  int ukeylen;
  int r = 0;
  int wrap_nid;
  EVP_CIPHER * cipher = ((void *)0);
  int outlen = 0;
  EVP_CIPHER_CTX * ctx = ((void *)0);
  const CMS_CTX * cms_ctx = ossl_cms_get0_cmsctx(cms);
  ec = ossl_cms_get0_env_enc_content(cms);
  if (ec == ((void *)0))
    return 0;
  kekri = ri->d.kekri;
  if (!kekri->key) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1029, __func__), ERR_set_error)((46), (130), ((void *)0));
    return 0;
  }
  wrap_nid = OBJ_obj2nid(kekri->keyEncryptionAlgorithm->algorithm);
  if (aes_wrap_keylen(wrap_nid) != kekri->keylen) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1035, __func__), ERR_set_error)((46), (118), ((void *)0));
    return 0;
  }
  if (kekri->encryptedKey->length < 16) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1042, __func__), ERR_set_error)((46), (117), ((void *)0));
    goto err;
  }
  cipher = cms_get_key_wrap_cipher(kekri->keylen, cms_ctx);
  if (cipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1048, __func__), ERR_set_error)((46), (118), ((void *)0));
    goto err;
  }
  ukey_alloc_len = (size_t)kekri->encryptedKey->length - 8;
  ukey = CRYPTO_malloc(ukey_alloc_len, "crypto/cms/cms_env.c", 1053);
  if (ukey == ((void *)0))
    goto err;
  ctx = EVP_CIPHER_CTX_new();
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1059, __func__), ERR_set_error)((46), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EVP_DecryptInit_ex(ctx, cipher, ((void *)0), kekri->key, ((void *)0)) || !EVP_DecryptUpdate(ctx, ukey, &ukeylen, kekri->encryptedKey->data, kekri->encryptedKey->length) || !EVP_DecryptFinal_ex(ctx, ukey + ukeylen, &outlen)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1068, __func__), ERR_set_error)((46), (157), ((void *)0));
    goto err;
  }
  ukeylen += outlen;
  CRYPTO_clear_free(ec->key, ec->keylen, "crypto/cms/cms_env.c", 1073);
  ec->key = ukey;
  ec->keylen = ukeylen;
  r = 1;
  err:
  EVP_CIPHER_free(cipher);
  if (!r)
    CRYPTO_clear_free(ukey, ukey_alloc_len, "crypto/cms/cms_env.c", 1082);
  EVP_CIPHER_CTX_free(ctx);
  return r;
}

c_fn int CMS_RecipientInfo_decrypt(CMS_ContentInfo * cms, CMS_RecipientInfo * ri) {
  switch (ri->type) {
  case 0:
    return cms_RecipientInfo_ktri_decrypt(cms, ri);
  case 2:
    return cms_RecipientInfo_kekri_decrypt(cms, ri);
  case 3:
    return ossl_cms_RecipientInfo_pwri_crypt(cms, ri, 0);
  case 5:
    return ossl_cms_RecipientInfo_kemri_decrypt(cms, ri);
  default:
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1104, __func__), ERR_set_error)((46), (155), ((void *)0));
  return 0;
  }
}

c_fn int CMS_RecipientInfo_encrypt(const CMS_ContentInfo * cms, CMS_RecipientInfo * ri) {
  switch (ri->type) {
  case 0:
    return cms_RecipientInfo_ktri_encrypt(cms, ri);
  case 1:
    return ossl_cms_RecipientInfo_kari_encrypt(cms, ri);
  case 2:
    return cms_RecipientInfo_kekri_encrypt(cms, ri);
  case 3:
    return ossl_cms_RecipientInfo_pwri_crypt(cms, ri, 1);
  case 5:
    return ossl_cms_RecipientInfo_kemri_encrypt(cms, ri);
  default:
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1128, __func__), ERR_set_error)((46), (154), ((void *)0));
  return 0;
  }
}

c_fn static void cms_env_set_originfo_version(CMS_EnvelopedData * env) {
  CMS_OriginatorInfo * org = env->originatorInfo;
  int i;
  if (org == ((void *)0))
    return;
  for (i = 0; i < sk_CMS_CertificateChoices_num(org->certificates); i++) {
    CMS_CertificateChoices * cch;
    cch = sk_CMS_CertificateChoices_value(org->certificates, i);
    if (cch->type == 4) {
      env->version = 4;
      return;
    } else
      if (cch->type == 3) {
        if (env->version < 3)
          env->version = 3;
      }
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_RevocationInfoChoice_sk_type(org->crls)); i++) {
    CMS_RevocationInfoChoice * rch;
    rch = ((CMS_RevocationInfoChoice *)OPENSSL_sk_value(ossl_check_const_CMS_RevocationInfoChoice_sk_type(org->crls), (i)));
    if (rch->type == 1) {
      env->version = 4;
      return;
    }
  }
}

c_fn static void cms_env_set_version(CMS_EnvelopedData * env) {
  int i;
  CMS_RecipientInfo * ri;
  if (env->version >= 4)
    return;
  cms_env_set_originfo_version(env);
  if (env->version >= 3)
    return;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_RecipientInfo_sk_type(env->recipientInfos)); i++) {
    ri = ((CMS_RecipientInfo *)OPENSSL_sk_value(ossl_check_const_CMS_RecipientInfo_sk_type(env->recipientInfos), (i)));
    if (ri->type == 3 || ri->type == 4 || ri->type == 5) {
      env->version = 3;
      return;
    } else
      if (ri->type != 0 || ri->d.ktri->version != 0) {
        env->version = 2;
      }
  }
  if (env->originatorInfo || env->unprotectedAttrs)
    env->version = 2;
  if (env->version == 2)
    return;
  env->version = 0;
}

c_fn static int cms_env_encrypt_content_key(const CMS_ContentInfo * cms, struct stack_st_CMS_RecipientInfo * ris) {
  int i;
  CMS_RecipientInfo * ri;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_RecipientInfo_sk_type(ris)); i++) {
    ri = ((CMS_RecipientInfo *)OPENSSL_sk_value(ossl_check_const_CMS_RecipientInfo_sk_type(ris), (i)));
    if (CMS_RecipientInfo_encrypt(cms, ri) <= 0)
      return -1;
  }
  return 1;
}

c_fn static void cms_env_clear_ec(CMS_EncryptedContentInfo * ec) {
  ec->cipher = ((void *)0);
  CRYPTO_clear_free(ec->key, ec->keylen, "crypto/cms/cms_env.c", 1214);
  ec->key = ((void *)0);
  ec->keylen = 0;
}

c_fn static BIO * cms_EnvelopedData_Decryption_init_bio(CMS_ContentInfo * cms) {
  CMS_EncryptedContentInfo * ec = cms->d.envelopedData->encryptedContentInfo;
  BIO * contentBio = ossl_cms_EncryptedContent_init_bio(ec, ossl_cms_get0_cmsctx(cms), 0);
  EVP_CIPHER_CTX * ctx = ((void *)0);
  if (contentBio == ((void *)0))
    return ((void *)0);
  BIO_ctrl(contentBio, 129, 0, (&ctx));
  if (ctx == ((void *)0)) {
    BIO_free(contentBio);
    return ((void *)0);
  }
  if ((EVP_CIPHER_get_flags(EVP_CIPHER_CTX_get0_cipher(ctx)) & 33554432) != 0 && EVP_CIPHER_CTX_ctrl(ctx, 40, 0, cms->d.envelopedData->unprotectedAttrs) <= 0) {
    BIO_free(contentBio);
    return ((void *)0);
  }
  return contentBio;
}

c_fn static BIO * cms_EnvelopedData_Encryption_init_bio(CMS_ContentInfo * cms) {
  CMS_EncryptedContentInfo * ec;
  struct stack_st_CMS_RecipientInfo * rinfos;
  int ok = 0;
  BIO * ret;
  CMS_EnvelopedData * env = cms->d.envelopedData;
  ec = env->encryptedContentInfo;
  ret = ossl_cms_EncryptedContent_init_bio(ec, ossl_cms_get0_cmsctx(cms), 0);
  if (!ret)
    return ret;
  rinfos = env->recipientInfos;
  if (cms_env_encrypt_content_key(cms, rinfos) < 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1271, __func__), ERR_set_error)((46), (116), ((void *)0));
    goto err;
  }
  cms_env_set_version(env);
  ok = 1;
  err:
  cms_env_clear_ec(ec);
  if (ok)
    return ret;
  BIO_free(ret);
  return ((void *)0);
}

c_fn BIO * ossl_cms_EnvelopedData_init_bio(CMS_ContentInfo * cms) {
  if (cms->d.envelopedData->encryptedContentInfo->cipher != ((void *)0)) {
    return cms_EnvelopedData_Encryption_init_bio(cms);
  }
  return cms_EnvelopedData_Decryption_init_bio(cms);
}

c_fn static int cms_AuthEnvelopedData_set_aad(BIO * b, struct stack_st_X509_ATTRIBUTE * authAttrs) {
  EVP_CIPHER_CTX * ctx;
  unsigned char * aad = ((void *)0);
  int aadlen;
  int outl;
  int ok = 0;
  const ASN1_ITEM * item;
  if (!BIO_ctrl(b, 129, 0, (&ctx)))
    return 0;
  item = EVP_CIPHER_CTX_is_encrypting(ctx) ? (CMS_Attributes_Sign_it()) : (CMS_Attributes_Verify_it());
  aadlen = ASN1_item_i2d((ASN1_VALUE *)authAttrs, &aad, item);
  if (aadlen <= 0 || aad == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1315, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_CipherUpdate(ctx, ((void *)0), &outl, aad, aadlen) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1319, __func__), ERR_set_error)((46), (111), ((void *)0));
    goto err;
  }
  ok = 1;
  err:
  CRYPTO_free(aad, "crypto/cms/cms_env.c", 1324);
  return ok;
}

c_fn BIO * ossl_cms_AuthEnvelopedData_init_bio(CMS_ContentInfo * cms) {
  CMS_EncryptedContentInfo * ec;
  struct stack_st_CMS_RecipientInfo * rinfos;
  int ok = 0;
  BIO * ret;
  CMS_AuthEnvelopedData * aenv = cms->d.authEnvelopedData;
  ec = aenv->authEncryptedContentInfo;
  if (ec->cipher == ((void *)0)) {
    ec->tag = aenv->mac->data;
    ec->taglen = aenv->mac->length;
  }
  ret = ossl_cms_EncryptedContent_init_bio(ec, ossl_cms_get0_cmsctx(cms), 1);
  if (ret == ((void *)0))
    return ((void *)0);
  if (aenv->authAttrs != ((void *)0) && !cms_AuthEnvelopedData_set_aad(ret, aenv->authAttrs))
    goto err;
  if (ec->cipher == ((void *)0))
    return ret;
  rinfos = aenv->recipientInfos;
  if (cms_env_encrypt_content_key(cms, rinfos) < 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1359, __func__), ERR_set_error)((46), (116), ((void *)0));
    goto err;
  }
  aenv->version = 0;
  ok = 1;
  err:
  cms_env_clear_ec(ec);
  if (ok)
    return ret;
  BIO_free(ret);
  return ((void *)0);
}

c_fn int ossl_cms_EnvelopedData_final(CMS_ContentInfo * cms, BIO * chain) {
  CMS_EnvelopedData * env = ((void *)0);
  EVP_CIPHER_CTX * ctx = ((void *)0);
  BIO * mbio = BIO_find_type(chain, (10 | 512));
  env = ossl_cms_get0_enveloped(cms);
  if (env == ((void *)0))
    return 0;
  if (mbio == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1387, __func__), ERR_set_error)((46), (105), ((void *)0));
    return 0;
  }
  BIO_ctrl(mbio, 129, 0, (&ctx));
  if ((EVP_CIPHER_get_flags(EVP_CIPHER_CTX_get0_cipher(ctx)) & 33554432) != 0) {
    if (env->unprotectedAttrs == ((void *)0))
      env->unprotectedAttrs = ((struct stack_st_X509_ATTRIBUTE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_ATTRIBUTE_cmpfunc_thunk), sk_X509_ATTRIBUTE_copyfunc_thunk), sk_X509_ATTRIBUTE_freefunc_thunk));
    if (env->unprotectedAttrs == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1404, __func__), ERR_set_error)((46), ((15 | (2 << 18L))), ((void *)0));
      return 0;
    }
    if (EVP_CIPHER_CTX_ctrl(ctx, 40, 1, env->unprotectedAttrs) <= 0) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1411, __func__), ERR_set_error)((46), (111), ((void *)0));
      return 0;
    }
  }
  cms_env_set_version(cms->d.envelopedData);
  return 1;
}

c_fn int ossl_cms_AuthEnvelopedData_final(CMS_ContentInfo * cms, BIO * cmsbio) {
  EVP_CIPHER_CTX * ctx;
  unsigned char * tag = ((void *)0);
  int taglen;
  int ok = 0;
  BIO_ctrl(cmsbio, 129, 0, (&ctx));
  if (!EVP_CIPHER_CTX_is_encrypting(ctx))
    return 1;
  taglen = EVP_CIPHER_CTX_get_tag_length(ctx);
  if (taglen <= 0 || (tag = CRYPTO_malloc(taglen, "crypto/cms/cms_env.c", 1437)) == ((void *)0) || EVP_CIPHER_CTX_ctrl(ctx, 16, taglen, tag) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1441, __func__), ERR_set_error)((46), (185), ((void *)0));
    goto err;
  }
  if (!ASN1_OCTET_STRING_set(cms->d.authEnvelopedData->mac, tag, taglen))
    goto err;
  ok = 1;
  err:
  CRYPTO_free(tag, "crypto/cms/cms_env.c", 1450);
  return ok;
}

c_fn int ossl_cms_pkey_get_ri_type(EVP_PKEY * pk) {
  int ri_type;
  EVP_PKEY_CTX * ctx = ((void *)0);
  if (((pk)->keymgmt != ((void *)0)) && EVP_PKEY_get_int_param(pk, OSSL_PKEY_PARAM_cms_ri_type, &ri_type))
    return ri_type;
  if (EVP_PKEY_is_a(pk, "DH"))
    return 1;
  else
    if (EVP_PKEY_is_a(pk, "DHX"))
      return 1;
    else
      if (EVP_PKEY_is_a(pk, "DSA"))
        return -1;
      else
        if (EVP_PKEY_is_a(pk, "EC"))
          return 1;
        else
          if (EVP_PKEY_is_a(pk, "RSA"))
            return 0;
  if (pk->ameth && pk->ameth->pkey_ctrl) {
    int i;
    int r;
    i = pk->ameth->pkey_ctrl(pk, 8, 0, &r);
    if (i > 0)
      return r;
  }
  ri_type = 0;
  ctx = EVP_PKEY_CTX_new(pk, ((void *)0));
  if (ctx != ((void *)0)) {
    ERR_set_mark();
    if (EVP_PKEY_encrypt_init(ctx) > 0)
      ri_type = 0;
    else
      if (EVP_PKEY_derive_init(ctx) > 0)
        ri_type = 1;
      else
        if (EVP_PKEY_encapsulate_init(ctx, ((void *)0)) > 0)
          ri_type = 5;
    ERR_pop_to_mark();
  }
  EVP_PKEY_CTX_free(ctx);
  return ri_type;
}

c_fn int ossl_cms_pkey_is_ri_type_supported(EVP_PKEY * pk, int ri_type) {
  int supportedRiType;
  if (pk->ameth != ((void *)0) && pk->ameth->pkey_ctrl != ((void *)0)) {
    int i;
    int r;
    i = pk->ameth->pkey_ctrl(pk, 11, ri_type, &r);
    if (i > 0)
      return r;
  }
  supportedRiType = ossl_cms_pkey_get_ri_type(pk);
  if (supportedRiType < 0)
    return 0;
  return (supportedRiType == ri_type);
}

c_fn int ossl_cms_RecipientInfo_wrap_init(CMS_RecipientInfo * ri, const EVP_CIPHER * cipher) {
  const CMS_CTX * cms_ctx;
  EVP_CIPHER_CTX * ctx;
  const EVP_CIPHER * kekcipher;
  EVP_CIPHER * fetched_kekcipher;
  const char * kekcipher_name;
  int keylen;
  int ret;
  if (ri->type == 1) {
    cms_ctx = ri->d.kari->cms_ctx;
    ctx = ri->d.kari->ctx;
  } else
    if (ri->type == 5) {
      cms_ctx = ri->d.ori->d.kemri->cms_ctx;
      ctx = ri->d.ori->d.kemri->ctx;
    } else {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1554, __func__), ERR_set_error)((46), (155), ((void *)0));
      return 0;
    }
  kekcipher = EVP_CIPHER_CTX_get0_cipher(ctx);
  if (kekcipher != ((void *)0)) {
    if (EVP_CIPHER_get_mode(EVP_CIPHER_CTX_get0_cipher(ctx)) != 65538)
      return 0;
    return 1;
  }
  if (cipher == ((void *)0))
    return 0;
  keylen = EVP_CIPHER_get_key_length(cipher);
  if (keylen <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_env.c", 1569, __func__), ERR_set_error)((46), (118), ((void *)0));
    return 0;
  }
  if (EVP_CIPHER_get_type(cipher) == 44)
    kekcipher_name = "id-smime-alg-CMS3DESwrap";
  else
    if (keylen <= 16)
      kekcipher_name = "id-aes128-wrap";
    else
      if (keylen <= 24)
        kekcipher_name = "id-aes192-wrap";
      else
        kekcipher_name = "id-aes256-wrap";
  fetched_kekcipher = EVP_CIPHER_fetch(ossl_cms_ctx_get0_libctx(cms_ctx), kekcipher_name, ossl_cms_ctx_get0_propq(cms_ctx));
  if (fetched_kekcipher == ((void *)0))
    return 0;
  ret = EVP_EncryptInit_ex(ctx, fetched_kekcipher, ((void *)0), ((void *)0), ((void *)0));
  EVP_CIPHER_free(fetched_kekcipher);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoCms.CmsEnv
