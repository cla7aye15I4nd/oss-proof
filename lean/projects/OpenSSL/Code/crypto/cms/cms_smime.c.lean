import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCms.CmsSmime

open C99

c_tu_begin sourceTU "crypto/cms/cms_smime.c"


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

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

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

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

c_fwd struct ssl_dane_st;

c_typedef struct ssl_dane_st SSL_DANE;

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

c_fwd struct x509_store_st;

c_typedef struct x509_store_st X509_STORE;

c_fwd struct x509_store_ctx_st;

c_typedef struct x509_store_ctx_st X509_STORE_CTX;

c_fwd struct X509_VERIFY_PARAM_st;

c_typedef struct X509_VERIFY_PARAM_st X509_VERIFY_PARAM;

c_fwd struct X509_POLICY_TREE_st;

c_typedef struct X509_POLICY_TREE_st X509_POLICY_TREE;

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

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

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

c_proto int BIO_method_type(const BIO * b);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto BIO * BIO_pop(BIO * b);

c_proto void BIO_free_all(BIO * a);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_proto BIO * BIO_new_mem_buf(const void * buf, int len);

c_proto const BIO_METHOD * BIO_s_null(void);

c_fwd struct stack_st_X509_ALGOR;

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

c_fwd struct stack_st_ASN1_OBJECT;

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto int SMIME_crlf_copy(BIO * in, BIO * out, int flags);

c_proto int SMIME_text(BIO * in, BIO * out);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_clear_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto unsigned long EVP_CIPHER_get_flags(const EVP_CIPHER * cipher);

c_proto const EVP_CIPHER * EVP_CIPHER_CTX_get0_cipher(const EVP_CIPHER_CTX * ctx);

c_proto const EVP_MD * EVP_sha1(void);

c_proto int EVP_PKEY_up_ref(EVP_PKEY * pkey);

c_fwd struct stack_st_X509;

c_typedef void (*sk_X509_freefunc)(X509 *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_sk_type(struct stack_st_X509 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_freefunc_type(sk_X509_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_fwd struct stack_st_X509_REVOKED;

c_fwd struct stack_st_X509_CRL;

c_typedef void (*sk_X509_CRL_freefunc)(X509_CRL *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_CRL_sk_type(struct stack_st_X509_CRL * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_CRL_freefunc_type(sk_X509_CRL_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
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

c_fwd struct stack_st_OCSP_RESPONSE;

c_proto int X509_verify_cert(X509_STORE_CTX * ctx);

c_typedef int (*X509_STORE_CTX_get_issuer_fn)(X509 * *, X509_STORE_CTX *, const X509 *);

c_typedef int (*X509_STORE_CTX_check_issued_fn)(X509_STORE_CTX *, const X509 *, const X509 *);

c_proto X509_STORE_CTX * X509_STORE_CTX_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto void X509_STORE_CTX_free(X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_init(X509_STORE_CTX * ctx, X509_STORE * trust_store, const X509 * target, struct stack_st_X509 * untrusted);

c_proto int X509_STORE_CTX_get_error(const X509_STORE_CTX * ctx);

c_proto struct stack_st_X509 * X509_STORE_CTX_get1_chain(const X509_STORE_CTX * ctx);

c_proto void X509_STORE_CTX_set0_crls(X509_STORE_CTX * ctx, struct stack_st_X509_CRL * sk);

c_proto int X509_STORE_CTX_set_default(X509_STORE_CTX * ctx, const char * name);

c_proto const char * X509_verify_cert_error_string(long n);

c_proto extern void X509_free(X509 * a);

c_proto extern void X509_CRL_free(X509_CRL * a);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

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

c_fwd struct CMS_SignerInfo_st;

c_typedef struct CMS_SignerInfo_st CMS_SignerInfo;

c_fwd struct CMS_SignedData_st;

c_typedef struct CMS_SignedData_st CMS_SignedData;

c_fwd struct CMS_RecipientInfo_st;

c_typedef struct CMS_RecipientInfo_st CMS_RecipientInfo;

c_fwd struct CMS_RecipientEncryptedKey_st;

c_typedef struct CMS_RecipientEncryptedKey_st CMS_RecipientEncryptedKey;

c_fwd struct CMS_OtherKeyAttribute_st;

c_typedef struct CMS_OtherKeyAttribute_st CMS_OtherKeyAttribute;

c_fwd struct stack_st_CMS_SignerInfo;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CMS_SignerInfo_sk_type(const struct stack_st_CMS_SignerInfo * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_CMS_RecipientEncryptedKey;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CMS_RecipientEncryptedKey_sk_type(const struct stack_st_CMS_RecipientEncryptedKey * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_CMS_RecipientInfo;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CMS_RecipientInfo_sk_type(const struct stack_st_CMS_RecipientInfo * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_CMS_RevocationInfoChoice;

c_proto extern void CMS_ContentInfo_free(CMS_ContentInfo * a);

c_proto CMS_ContentInfo * CMS_ContentInfo_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto const ASN1_OBJECT * CMS_get0_type(const CMS_ContentInfo * cms);

c_proto BIO * CMS_dataInit(CMS_ContentInfo * cms, BIO * icont);

c_proto int CMS_dataFinal_ex(CMS_ContentInfo * cms, BIO * bio, BIO * data);

c_proto ASN1_OCTET_STRING * * CMS_get0_content(CMS_ContentInfo * cms);

c_proto int CMS_set_detached(CMS_ContentInfo * cms, int detached);

c_proto int CMS_final(CMS_ContentInfo * cms, BIO * data, BIO * dcont, unsigned int flags);

c_proto CMS_ContentInfo * CMS_sign_ex(X509 * signcert, EVP_PKEY * pkey, const struct stack_st_X509 * certs, BIO * data, unsigned int flags, OSSL_LIB_CTX * libctx, const char * propq);

c_proto CMS_ContentInfo * CMS_data_create_ex(BIO * in, unsigned int flags, OSSL_LIB_CTX * libctx, const char * propq);

c_proto CMS_ContentInfo * CMS_digest_create_ex(BIO * in, const EVP_MD * md, unsigned int flags, OSSL_LIB_CTX * libctx, const char * propq);

c_proto CMS_ContentInfo * CMS_EncryptedData_encrypt_ex(BIO * in, const EVP_CIPHER * cipher, const unsigned char * key, size_t keylen, unsigned int flags, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int CMS_EncryptedData_set1_key(CMS_ContentInfo * cms, const EVP_CIPHER * ciph, const unsigned char * key, size_t keylen);

c_proto int CMS_verify(CMS_ContentInfo * cms, const struct stack_st_X509 * certs, X509_STORE * store, BIO * dcont, BIO * out, unsigned int flags);

c_proto CMS_ContentInfo * CMS_encrypt_ex(const struct stack_st_X509 * certs, BIO * in, const EVP_CIPHER * cipher, unsigned int flags, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int CMS_decrypt_set1_pkey(CMS_ContentInfo * cms, EVP_PKEY * pk, X509 * cert);

c_proto int CMS_decrypt_set1_pkey_and_peer(CMS_ContentInfo * cms, EVP_PKEY * pk, X509 * cert, X509 * peer);

c_proto struct stack_st_CMS_RecipientInfo * CMS_get0_RecipientInfos(CMS_ContentInfo * cms);

c_proto int CMS_RecipientInfo_type(CMS_RecipientInfo * ri);

c_proto CMS_ContentInfo * CMS_AuthEnvelopedData_create_ex(const EVP_CIPHER * cipher, OSSL_LIB_CTX * libctx, const char * propq);

c_proto CMS_ContentInfo * CMS_EnvelopedData_create_ex(const EVP_CIPHER * cipher, OSSL_LIB_CTX * libctx, const char * propq);

c_proto CMS_RecipientInfo * CMS_add1_recipient_cert(CMS_ContentInfo * cms, X509 * recip, unsigned int flags);

c_proto int CMS_RecipientInfo_set0_pkey(CMS_RecipientInfo * ri, EVP_PKEY * pkey);

c_proto int CMS_RecipientInfo_ktri_cert_cmp(CMS_RecipientInfo * ri, X509 * cert);

c_proto int CMS_RecipientInfo_set0_key(CMS_RecipientInfo * ri, unsigned char * key, size_t keylen);

c_proto int CMS_RecipientInfo_kekri_id_cmp(CMS_RecipientInfo * ri, const unsigned char * id, size_t idlen);

c_proto int CMS_RecipientInfo_set0_password(CMS_RecipientInfo * ri, unsigned char * pass, ossl_ssize_t passlen);

c_proto int CMS_RecipientInfo_decrypt(CMS_ContentInfo * cms, CMS_RecipientInfo * ri);

c_proto int CMS_set1_eContentType(CMS_ContentInfo * cms, const ASN1_OBJECT * oid);

c_proto const ASN1_OBJECT * CMS_get0_eContentType(CMS_ContentInfo * cms);

c_proto int CMS_add1_cert(CMS_ContentInfo * cms, X509 * cert);

c_proto int CMS_SignedData_init(CMS_ContentInfo * cms);

c_proto CMS_SignerInfo * CMS_add1_signer(CMS_ContentInfo * cms, X509 * signer, EVP_PKEY * pk, const EVP_MD * md, unsigned int flags);

c_proto struct stack_st_CMS_SignerInfo * CMS_get0_SignerInfos(CMS_ContentInfo * cms);

c_proto int CMS_set1_signers_certs(CMS_ContentInfo * cms, const struct stack_st_X509 * certs, unsigned int flags);

c_proto void CMS_SignerInfo_get0_algs(CMS_SignerInfo * si, EVP_PKEY * * pk, X509 * * signer, X509_ALGOR * * pdig, X509_ALGOR * * psig);

c_proto int CMS_SignerInfo_verify(CMS_SignerInfo * si);

c_proto int CMS_SignerInfo_verify_ex(CMS_SignerInfo * si, BIO * chain, BIO * data);

c_proto int CMS_signed_get_attr_count(const CMS_SignerInfo * si);

c_proto struct stack_st_CMS_RecipientEncryptedKey * CMS_RecipientInfo_kari_get0_reks(CMS_RecipientInfo * ri);

c_proto int CMS_RecipientEncryptedKey_cert_cmp(CMS_RecipientEncryptedKey * rek, X509 * cert);

c_proto int CMS_RecipientInfo_kari_set0_pkey(CMS_RecipientInfo * ri, EVP_PKEY * pk);

c_proto int CMS_RecipientInfo_kari_set0_pkey_and_peer(CMS_RecipientInfo * ri, EVP_PKEY * pk, X509 * peer);

c_proto int CMS_RecipientInfo_kari_decrypt(CMS_ContentInfo * cms, CMS_RecipientInfo * ri, CMS_RecipientEncryptedKey * rek);

c_proto int CMS_RecipientInfo_kemri_cert_cmp(CMS_RecipientInfo * ri, X509 * cert);

c_proto int CMS_RecipientInfo_kemri_set0_pkey(CMS_RecipientInfo * ri, EVP_PKEY * pk);

c_fwd struct CMS_IssuerAndSerialNumber_st;

c_typedef struct CMS_IssuerAndSerialNumber_st CMS_IssuerAndSerialNumber;

c_fwd struct CMS_EncapsulatedContentInfo_st;

c_typedef struct CMS_EncapsulatedContentInfo_st CMS_EncapsulatedContentInfo;

c_fwd struct CMS_SignerIdentifier_st;

c_typedef struct CMS_SignerIdentifier_st CMS_SignerIdentifier;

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

c_fwd struct CMS_KeyTransRecipientInfo_st;

c_typedef struct CMS_KeyTransRecipientInfo_st CMS_KeyTransRecipientInfo;

c_fwd struct CMS_OriginatorPublicKey_st;

c_typedef struct CMS_OriginatorPublicKey_st CMS_OriginatorPublicKey;

c_fwd struct CMS_OriginatorIdentifierOrKey_st;

c_typedef struct CMS_OriginatorIdentifierOrKey_st CMS_OriginatorIdentifierOrKey;

c_fwd struct CMS_KeyAgreeRecipientInfo_st;

c_typedef struct CMS_KeyAgreeRecipientInfo_st CMS_KeyAgreeRecipientInfo;

c_fwd struct CMS_RecipientKeyIdentifier_st;

c_typedef struct CMS_RecipientKeyIdentifier_st CMS_RecipientKeyIdentifier;

c_fwd struct CMS_KeyAgreeRecipientIdentifier_st;

c_typedef struct CMS_KeyAgreeRecipientIdentifier_st CMS_KeyAgreeRecipientIdentifier;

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

c_struct CMS_SignerInfo_st {
  int32_t version;
  CMS_SignerIdentifier * sid;
  X509_ALGOR * digestAlgorithm;
  struct stack_st_X509_ATTRIBUTE * signedAttrs;
  X509_ALGOR * signatureAlgorithm;
  ASN1_OCTET_STRING * signature;
  struct stack_st_X509_ATTRIBUTE * unsignedAttrs;
  X509 * signer;
  EVP_PKEY * pkey;
  EVP_MD_CTX * mctx;
  EVP_PKEY_CTX * pctx;
  const CMS_CTX * cms_ctx;
  int omit_signing_time;
  int verify_result;
  int cert_verified;
  int attr_verified;
  int content_verified;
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

c_struct CMS_RecipientEncryptedKey_st {
  CMS_KeyAgreeRecipientIdentifier * rid;
  ASN1_OCTET_STRING * encryptedKey;
  EVP_PKEY * pkey;
};

c_struct CMS_KeyAgreeRecipientIdentifier_st {
  int type;
  union {
    CMS_IssuerAndSerialNumber * issuerAndSerialNumber;
    CMS_RecipientKeyIdentifier * rKeyId;
  } d;
};

c_struct CMS_RecipientKeyIdentifier_st {
  ASN1_OCTET_STRING * subjectKeyIdentifier;
  ASN1_GENERALIZEDTIME * date;
  CMS_OtherKeyAttribute * other;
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

c_struct CMS_IssuerAndSerialNumber_st {
  X509_NAME * issuer;
  ASN1_INTEGER * serialNumber;
};

c_struct CMS_OtherKeyAttribute_st {
  ASN1_OBJECT * keyAttrId;
  ASN1_TYPE * keyAttr;
};

c_proto const CMS_CTX * ossl_cms_get0_cmsctx(const CMS_ContentInfo * cms);

c_proto OSSL_LIB_CTX * ossl_cms_ctx_get0_libctx(const CMS_CTX * ctx);

c_proto const char * ossl_cms_ctx_get0_propq(const CMS_CTX * ctx);

c_proto CMS_ContentInfo * ossl_cms_Data_create(OSSL_LIB_CTX * ctx, const char * propq);

c_proto int ossl_cms_DataFinal(CMS_ContentInfo * cms, BIO * cmsbio, BIO * data, const unsigned char * precomp_md, unsigned int precomp_mdlen);

c_proto CMS_ContentInfo * ossl_cms_DigestedData_create(const EVP_MD * md, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_cms_DigestedData_do_final(const CMS_ContentInfo * cms, BIO * chain, int verify);

c_proto int ossl_cms_Receipt_verify(CMS_ContentInfo * cms, CMS_ContentInfo * req_cms);

c_proto int ossl_cms_msgSigDigest_add1(CMS_SignerInfo * dest, CMS_SignerInfo * src);

c_proto ASN1_OCTET_STRING * ossl_cms_encode_Receipt(CMS_SignerInfo * si);

c_proto CMS_EncryptedContentInfo * ossl_cms_get0_env_enc_content(const CMS_ContentInfo * cms);

c_proto int ossl_cms_pkey_get_ri_type(EVP_PKEY * pk);

c_proto int ossl_cms_pkey_is_ri_type_supported(EVP_PKEY * pk, int ri_type);

c_proto int ossl_cms_check_signing_certs(const CMS_SignerInfo * si, const struct stack_st_X509 * chain);

c_proto int ossl_cms_get1_certs_ex(CMS_ContentInfo * cms, struct stack_st_X509 * * certs);

c_proto int ossl_cms_get1_crls_ex(CMS_ContentInfo * cms, struct stack_st_X509_CRL * * crls);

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

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct X509_name_st {
  struct stack_st_X509_NAME_ENTRY * entries;
  int modified;
  BUF_MEM * bytes;
  unsigned char * canon_enc;
  int canon_enclen;
  uint64_t canon_hash;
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

c_struct x509_store_ctx_st {
  X509_STORE * store;
  X509 * cert;
  struct stack_st_X509 * untrusted;
  struct stack_st_X509_CRL * crls;
  struct stack_st_OCSP_RESPONSE * ocsp_resp;
  X509_VERIFY_PARAM * param;
  void * other_ctx;
  int (*verify)(X509_STORE_CTX *);
  int (*verify_cb)(int, X509_STORE_CTX *);
  X509_STORE_CTX_get_issuer_fn get_issuer;
  X509_STORE_CTX_check_issued_fn check_issued;
  int (*check_revocation)(X509_STORE_CTX *);
  int (*get_crl)(X509_STORE_CTX *, X509_CRL * *, X509 *);
  int (*check_crl)(X509_STORE_CTX *, X509_CRL *);
  int (*cert_crl)(X509_STORE_CTX *, X509_CRL *, X509 *);
  int (*check_policy)(X509_STORE_CTX *);
  struct stack_st_X509 * (*lookup_certs)(const X509_STORE_CTX *, const X509_NAME *);
  struct stack_st_X509_CRL * (*lookup_crls)(const X509_STORE_CTX *, const X509_NAME *);
  int (*cleanup)(X509_STORE_CTX *);
  int valid;
  int num_untrusted;
  struct stack_st_X509 * chain;
  X509_POLICY_TREE * tree;
  int explicit_policy;
  int error_depth;
  int error;
  X509 * current_cert;
  X509 * current_issuer;
  X509_CRL * current_crl;
  int current_crl_score;
  unsigned int current_reasons;
  X509_STORE_CTX * parent;
  CRYPTO_EX_DATA ex_data;
  SSL_DANE * dane;
  int bare_ta_signed;
  EVP_PKEY * rpk;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_proto int ossl_x509_add_certs_new(struct stack_st_X509 * * p_sk, const struct stack_st_X509 * certs, int flags);

c_fn static BIO * cms_get_text_bio(BIO * out, unsigned int flags) {
  BIO * rbio;
  if (out == ((void *)0))
    rbio = BIO_new(BIO_s_null());
  else
    if (flags & 1) {
      rbio = BIO_new(BIO_s_mem());
      BIO_ctrl(rbio, 130, 0, ((void *)0));
    } else
      rbio = out;
  return rbio;
}

c_fn static int cms_copy_content(BIO * out, BIO * in, unsigned int flags) {
  unsigned char buf[4096];
  int r = 0;
  int i;
  BIO * tmpout;
  BIO * aeadbuf = ((void *)0);
  tmpout = cms_get_text_bio(out, flags);
  if (tmpout == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 44, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (tmpout == out && BIO_method_type(in) == (10 | 512)) {
    EVP_CIPHER_CTX * ctx = ((void *)0);
    if (BIO_ctrl(in, 129, 0, (&ctx)) > 0 && ctx != ((void *)0) && (EVP_CIPHER_get_flags(EVP_CIPHER_CTX_get0_cipher(ctx)) & 2097152) != 0) {
      aeadbuf = BIO_new(BIO_s_mem());
      if (aeadbuf == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 66, __func__), ERR_set_error)((46), ((32 | (2 << 18L))), ((void *)0));
        goto err;
      }
      BIO_ctrl(aeadbuf, 130, 0, ((void *)0));
      tmpout = aeadbuf;
    }
  }
  for (; ; ) {
    i = BIO_read(in, buf, (sizeof((buf))));
    if (i <= 0) {
      if (BIO_method_type(in) == (10 | 512)) {
        if (BIO_ctrl(in, 113, 0, ((void *)0)) <= 0)
          goto err;
      }
      if (i < 0)
        goto err;
      break;
    }
    if (tmpout != ((void *)0) && (BIO_write(tmpout, buf, i) != i))
      goto err;
  }
  if (flags & 1) {
    if (!SMIME_text(tmpout, out)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 94, __func__), ERR_set_error)((46), (140), ((void *)0));
      goto err;
    }
  } else
    if (aeadbuf != ((void *)0)) {
      for (; ; ) {
        i = BIO_read(aeadbuf, buf, (sizeof((buf))));
        if (i < 0)
          goto err;
        if (i == 0)
          break;
        if (BIO_write(out, buf, i) != i)
          goto err;
      }
    }
  r = 1;
  err:
  if (tmpout != out)
    BIO_free(tmpout);
  return r;
}

c_fn static int check_content(CMS_ContentInfo * cms) {
  ASN1_OCTET_STRING * * pos = CMS_get0_content(cms);
  if (pos == ((void *)0) || *pos == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 122, __func__), ERR_set_error)((46), (127), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static void do_free_upto(BIO * f, BIO * upto) {
  if (upto != ((void *)0)) {
    BIO * tbio;
    do {
      tbio = BIO_pop(f);
      BIO_free(f);
      f = tbio;
    } while (f != ((void *)0) && f != upto);
  } else {
    BIO_free_all(f);
  }
}

c_fn int CMS_data(CMS_ContentInfo * cms, BIO * out, unsigned int flags) {
  BIO * cont;
  int r;
  if (OBJ_obj2nid(CMS_get0_type(cms)) != 21) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 149, __func__), ERR_set_error)((46), (143), ((void *)0));
    return 0;
  }
  cont = CMS_dataInit(cms, ((void *)0));
  if (cont == ((void *)0))
    return 0;
  r = cms_copy_content(out, cont, flags);
  BIO_free_all(cont);
  return r;
}

c_fn CMS_ContentInfo * CMS_data_create_ex(BIO * in, unsigned int flags, OSSL_LIB_CTX * libctx, const char * propq) {
  CMS_ContentInfo * cms = ossl_cms_Data_create(libctx, propq);
  if (cms == ((void *)0))
    return ((void *)0);
  if ((flags & 4096) || CMS_final(cms, in, ((void *)0), flags))
    return cms;
  CMS_ContentInfo_free(cms);
  return ((void *)0);
}

c_fn CMS_ContentInfo * CMS_data_create(BIO * in, unsigned int flags) {
  return CMS_data_create_ex(in, flags, ((void *)0), ((void *)0));
}

c_fn int CMS_digest_verify(CMS_ContentInfo * cms, BIO * dcont, BIO * out, unsigned int flags) {
  BIO * cont;
  int r;
  if (OBJ_obj2nid(CMS_get0_type(cms)) != 25) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 187, __func__), ERR_set_error)((46), (144), ((void *)0));
    return 0;
  }
  if (dcont == ((void *)0) && !check_content(cms))
    return 0;
  cont = CMS_dataInit(cms, dcont);
  if (cont == ((void *)0))
    return 0;
  r = cms_copy_content(out, cont, flags);
  if (r)
    r = ossl_cms_DigestedData_do_final(cms, cont, 1);
  do_free_upto(cont, dcont);
  return r;
}

c_fn CMS_ContentInfo * CMS_digest_create_ex(BIO * in, const EVP_MD * md, unsigned int flags, OSSL_LIB_CTX * ctx, const char * propq) {
  CMS_ContentInfo * cms;
  if (md == ((void *)0))
    md = EVP_sha1();
  cms = ossl_cms_DigestedData_create(md, ctx, propq);
  if (cms == ((void *)0))
    return ((void *)0);
  if (!(flags & 64))
    CMS_set_detached(cms, 0);
  if ((flags & 4096) || CMS_final(cms, in, ((void *)0), flags))
    return cms;
  CMS_ContentInfo_free(cms);
  return ((void *)0);
}

c_fn CMS_ContentInfo * CMS_digest_create(BIO * in, const EVP_MD * md, unsigned int flags) {
  return CMS_digest_create_ex(in, md, flags, ((void *)0), ((void *)0));
}

c_fn int CMS_EncryptedData_decrypt(CMS_ContentInfo * cms, const unsigned char * key, size_t keylen, BIO * dcont, BIO * out, unsigned int flags) {
  BIO * cont;
  int r;
  if (OBJ_obj2nid(CMS_get0_type(cms)) != 26) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 245, __func__), ERR_set_error)((46), (145), ((void *)0));
    return 0;
  }
  if (dcont == ((void *)0) && !check_content(cms))
    return 0;
  if (CMS_EncryptedData_set1_key(cms, ((void *)0), key, keylen) <= 0)
    return 0;
  cont = CMS_dataInit(cms, dcont);
  if (cont == ((void *)0))
    return 0;
  r = cms_copy_content(out, cont, flags);
  do_free_upto(cont, dcont);
  return r;
}

c_fn CMS_ContentInfo * CMS_EncryptedData_encrypt_ex(BIO * in, const EVP_CIPHER * cipher, const unsigned char * key, size_t keylen, unsigned int flags, OSSL_LIB_CTX * libctx, const char * propq) {
  CMS_ContentInfo * cms;
  if (cipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 271, __func__), ERR_set_error)((46), (126), ((void *)0));
    return ((void *)0);
  }
  cms = CMS_ContentInfo_new_ex(libctx, propq);
  if (cms == ((void *)0))
    return ((void *)0);
  if (!CMS_EncryptedData_set1_key(cms, cipher, key, keylen))
    goto err;
  if (!(flags & 64))
    CMS_set_detached(cms, 0);
  if ((flags & (4096 | 16384)) || CMS_final(cms, in, ((void *)0), flags))
    return cms;
  err:
  CMS_ContentInfo_free(cms);
  return ((void *)0);
}

c_fn CMS_ContentInfo * CMS_EncryptedData_encrypt(BIO * in, const EVP_CIPHER * cipher, const unsigned char * key, size_t keylen, unsigned int flags) {
  return CMS_EncryptedData_encrypt_ex(in, cipher, key, keylen, flags, ((void *)0), ((void *)0));
}

c_fn static int cms_signerinfo_verify_cert(CMS_SignerInfo * si, X509_STORE * store, struct stack_st_X509 * untrusted, struct stack_st_X509_CRL * crls, struct stack_st_X509 * * chain, const CMS_CTX * cms_ctx) {
  X509_STORE_CTX * ctx;
  X509 * signer;
  int i;
  int j;
  int r = 0;
  ctx = X509_STORE_CTX_new_ex(ossl_cms_ctx_get0_libctx(cms_ctx), ossl_cms_ctx_get0_propq(cms_ctx));
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 314, __func__), ERR_set_error)((46), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  CMS_SignerInfo_get0_algs(si, ((void *)0), &signer, ((void *)0), ((void *)0));
  if (!X509_STORE_CTX_init(ctx, store, signer, untrusted)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 319, __func__), ERR_set_error)((46), (141), ((void *)0));
    goto err;
  }
  X509_STORE_CTX_set_default(ctx, "smime_sign");
  if (crls != ((void *)0))
    X509_STORE_CTX_set0_crls(ctx, crls);
  i = X509_verify_cert(ctx);
  if (i <= 0) {
    j = X509_STORE_CTX_get_error(ctx);
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 329, __func__), ERR_set_error)(46, 100, "Verify error: %s", X509_verify_cert_error_string(j));
    goto err;
  }
  r = 1;
  if (chain != ((void *)0))
    *chain = X509_STORE_CTX_get1_chain(ctx);
  err:
  X509_STORE_CTX_free(ctx);
  return r;
}

c_fn int CMS_verify(CMS_ContentInfo * cms, const struct stack_st_X509 * certs, X509_STORE * store, BIO * dcont, BIO * out, unsigned int flags) {
  CMS_SignerInfo * si;
  struct stack_st_CMS_SignerInfo * sinfos;
  struct stack_st_X509 * untrusted = ((void *)0);
  struct stack_st_X509_CRL * crls = ((void *)0);
  struct stack_st_X509 * * si_chains = ((void *)0);
  X509 * signer;
  int i;
  int n = 0;
  int scount = 0;
  int ret = 0;
  BIO * cmsbio = ((void *)0);
  BIO * tmpin = ((void *)0);
  BIO * tmpout = ((void *)0);
  int cadesVerify = (flags & 1048576) != 0;
  int partial = (flags & 8388608) != 0;
  const CMS_CTX * ctx = ossl_cms_get0_cmsctx(cms);
  if (dcont == ((void *)0) && !check_content(cms)) {
    sinfos = CMS_get0_SignerInfos(cms);
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_SignerInfo_sk_type(sinfos)); i++) {
      si = ((CMS_SignerInfo *)OPENSSL_sk_value(ossl_check_const_CMS_SignerInfo_sk_type(sinfos), (i)));
      si->verify_result = 0;
      si->cert_verified = 0;
      si->attr_verified = 0;
      si->content_verified = 0;
    }
    return 0;
  }
  (void)ERR_set_mark();
  if (dcont != ((void *)0) && !(flags & 128)) {
    const ASN1_OBJECT * coid = CMS_get0_eContentType(cms);
    if (OBJ_obj2nid(coid) == 787)
      flags |= 524288;
  }
  sinfos = CMS_get0_SignerInfos(cms);
  if (OPENSSL_sk_num(ossl_check_const_CMS_SignerInfo_sk_type(sinfos)) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 392, __func__), ERR_set_error)((46), (135), ((void *)0));
    goto err;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_SignerInfo_sk_type(sinfos)); i++) {
    si = ((CMS_SignerInfo *)OPENSSL_sk_value(ossl_check_const_CMS_SignerInfo_sk_type(sinfos), (i)));
    CMS_SignerInfo_get0_algs(si, ((void *)0), &signer, ((void *)0), ((void *)0));
    if (signer != ((void *)0))
      scount++;
    si->verify_result = 1;
    si->cert_verified = 0;
    si->attr_verified = 0;
    si->content_verified = 0;
  }
  if (scount != OPENSSL_sk_num(ossl_check_const_CMS_SignerInfo_sk_type(sinfos)))
    scount += CMS_set1_signers_certs(cms, certs, flags);
  if (scount != OPENSSL_sk_num(ossl_check_const_CMS_SignerInfo_sk_type(sinfos))) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 412, __func__), ERR_set_error)((46), (138), ((void *)0));
    goto err;
  }
  if ((flags & 32) == 0 || cadesVerify) {
    if (cadesVerify) {
      si_chains = CRYPTO_calloc(scount, (sizeof((si_chains[0]))), "crypto/cms/cms_smime.c", 422);
      if (si_chains == ((void *)0))
        goto err;
    }
    if (!ossl_cms_get1_certs_ex(cms, &untrusted))
      goto err;
    if (OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)) > 0 && !ossl_x509_add_certs_new(&untrusted, certs, 1 | 4))
      goto err;
    if ((flags & 8192) == 0 && !ossl_cms_get1_crls_ex(cms, &crls))
      goto err;
    for (i = 0; i < scount; i++) {
      si = ((CMS_SignerInfo *)OPENSSL_sk_value(ossl_check_const_CMS_SignerInfo_sk_type(sinfos), (i)));
      if (!cms_signerinfo_verify_cert(si, store, untrusted, crls, si_chains ? &si_chains[i] : ((void *)0), ctx)) {
        si->verify_result = 0;
        if (!partial)
          goto err;
        continue;
      }
      si->cert_verified = 1;
    }
  }
  if ((flags & 8) == 0 || cadesVerify) {
    for (i = 0; i < scount; i++) {
      si = ((CMS_SignerInfo *)OPENSSL_sk_value(ossl_check_const_CMS_SignerInfo_sk_type(sinfos), (i)));
      if (!si->verify_result)
        continue;
      if (CMS_signed_get_attr_count(si) < 0) {
        si->attr_verified = 1;
        continue;
      }
      if (CMS_SignerInfo_verify(si) <= 0) {
        si->verify_result = 0;
        if (!partial)
          goto err;
        continue;
      }
      if (cadesVerify) {
        struct stack_st_X509 * si_chain = si_chains ? si_chains[i] : ((void *)0);
        if (ossl_cms_check_signing_certs(si, si_chain) <= 0) {
          si->verify_result = 0;
          if (!partial)
            goto err;
          continue;
        }
      }
      si->attr_verified = 1;
    }
  }
  if (dcont != ((void *)0) && (BIO_method_type(dcont) == (1 | 1024))) {
    char * ptr;
    long len;
    len = BIO_ctrl(dcont, 3, 0, (char *)(&ptr));
    tmpin = (len == 0) ? dcont : BIO_new_mem_buf(ptr, len);
    if (tmpin == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 496, __func__), ERR_set_error)((46), ((32 | (2 << 18L))), ((void *)0));
      goto err;
    }
  } else {
    tmpin = dcont;
  }
  if (!(flags & 128) && dcont) {
    tmpout = cms_get_text_bio(out, flags);
    if (tmpout == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 513, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
      goto err;
    }
    cmsbio = CMS_dataInit(cms, tmpout);
    if (cmsbio == ((void *)0))
      goto err;
    if (!SMIME_crlf_copy(dcont, cmsbio, flags & ~1))
      goto err;
    if (flags & 1) {
      if (!SMIME_text(tmpout, out)) {
        (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 528, __func__), ERR_set_error)((46), (140), ((void *)0));
        goto err;
      }
    }
  } else {
    cmsbio = CMS_dataInit(cms, tmpin);
    if (cmsbio == ((void *)0))
      goto err;
    if (!cms_copy_content(out, cmsbio, flags))
      goto err;
  }
  if (!(flags & 4)) {
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_SignerInfo_sk_type(sinfos)); i++) {
      si = ((CMS_SignerInfo *)OPENSSL_sk_value(ossl_check_const_CMS_SignerInfo_sk_type(sinfos), (i)));
      if (!si->verify_result)
        continue;
      if (CMS_SignerInfo_verify_ex(si, cmsbio, tmpin) <= 0) {
        (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 546, __func__), ERR_set_error)((46), (109), ((void *)0));
        si->verify_result = 0;
        if (!partial)
          goto err;
        continue;
      }
      si->content_verified = 1;
    }
  }
  for (i = 0; i < scount; i++) {
    if (((CMS_SignerInfo *)OPENSSL_sk_value(ossl_check_const_CMS_SignerInfo_sk_type(sinfos), (i)))->verify_result)
      n++;
  }
  if (partial)
    ret = n > 0;
  else
    ret = n == scount;
  err:
  if (!ret) {
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_SignerInfo_sk_type(sinfos)); i++)
      ((CMS_SignerInfo *)OPENSSL_sk_value(ossl_check_const_CMS_SignerInfo_sk_type(sinfos), (i)))->verify_result = 0;
  }
  if (!(flags & 128) && dcont) {
    do_free_upto(cmsbio, tmpout);
    if (tmpin != dcont)
      BIO_free(tmpin);
  } else {
    if (dcont && (tmpin == dcont))
      do_free_upto(cmsbio, dcont);
    else
      if (cmsbio != ((void *)0))
        BIO_free_all(cmsbio);
      else
        BIO_free(tmpin);
  }
  if (out != tmpout)
    BIO_free_all(tmpout);
  if (si_chains != ((void *)0)) {
    for (i = 0; i < scount; ++i)
      OSSL_STACK_OF_X509_free(si_chains[i]);
    CRYPTO_free(si_chains, "crypto/cms/cms_smime.c", 593);
  }
  OPENSSL_sk_pop_free(ossl_check_X509_sk_type(untrusted), ossl_check_X509_freefunc_type(X509_free));
  OPENSSL_sk_pop_free(ossl_check_X509_CRL_sk_type(crls), ossl_check_X509_CRL_freefunc_type(X509_CRL_free));
  if (!ret)
    ERR_clear_last_mark();
  else
    ERR_pop_to_mark();
  return ret;
}

c_fn int CMS_verify_receipt(CMS_ContentInfo * rcms, CMS_ContentInfo * ocms, const struct stack_st_X509 * certs, X509_STORE * store, unsigned int flags) {
  int r;
  flags &= ~(64 | 1);
  r = CMS_verify(rcms, certs, store, ((void *)0), ((void *)0), flags);
  if (r <= 0)
    return r;
  return ossl_cms_Receipt_verify(rcms, ocms);
}

c_fn CMS_ContentInfo * CMS_sign_ex(X509 * signcert, EVP_PKEY * pkey, const struct stack_st_X509 * certs, BIO * data, unsigned int flags, OSSL_LIB_CTX * libctx, const char * propq) {
  CMS_ContentInfo * cms;
  int i;
  cms = CMS_ContentInfo_new_ex(libctx, propq);
  if (cms == ((void *)0) || !CMS_SignedData_init(cms)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 633, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (flags & 524288 && !CMS_set1_eContentType(cms, OBJ_nid2obj(787))) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 639, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (pkey != ((void *)0) && !CMS_add1_signer(cms, signcert, pkey, ((void *)0), flags)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 644, __func__), ERR_set_error)((46), (99), ((void *)0));
    goto err;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)); i++) {
    X509 * x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certs), (i)));
    if (!CMS_add1_cert(cms, x)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 652, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  if (!(flags & 64))
    CMS_set_detached(cms, 0);
  if ((flags & (4096 | 16384)) || CMS_final(cms, data, ((void *)0), flags))
    return cms;
  else
    goto err;
  err:
  CMS_ContentInfo_free(cms);
  return ((void *)0);
}

c_fn CMS_ContentInfo * CMS_sign(X509 * signcert, EVP_PKEY * pkey, const struct stack_st_X509 * certs, BIO * data, unsigned int flags) {
  return CMS_sign_ex(signcert, pkey, certs, data, flags, ((void *)0), ((void *)0));
}

c_fn CMS_ContentInfo * CMS_sign_receipt(CMS_SignerInfo * si, X509 * signcert, EVP_PKEY * pkey, const struct stack_st_X509 * certs, unsigned int flags) {
  CMS_SignerInfo * rct_si;
  CMS_ContentInfo * cms = ((void *)0);
  ASN1_OCTET_STRING * * pos;
  ASN1_OCTET_STRING * os = ((void *)0);
  BIO * rct_cont = ((void *)0);
  int r = 0;
  const CMS_CTX * ctx = si->cms_ctx;
  flags &= ~(4096 | 1);
  flags |= 16384 | 128 | 64;
  if (pkey == ((void *)0) || signcert == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 692, __func__), ERR_set_error)((46), (174), ((void *)0));
    return ((void *)0);
  }
  cms = CMS_sign_ex(((void *)0), ((void *)0), certs, ((void *)0), flags, ossl_cms_ctx_get0_libctx(ctx), ossl_cms_ctx_get0_propq(ctx));
  if (cms == ((void *)0))
    goto err;
  if (!CMS_set1_eContentType(cms, OBJ_nid2obj(204)))
    goto err;
  rct_si = CMS_add1_signer(cms, signcert, pkey, ((void *)0), flags);
  if (!rct_si) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 710, __func__), ERR_set_error)((46), (99), ((void *)0));
    goto err;
  }
  os = ossl_cms_encode_Receipt(si);
  if (os == ((void *)0))
    goto err;
  rct_cont = BIO_new_mem_buf(os->data, os->length);
  if (rct_cont == ((void *)0))
    goto err;
  if (!ossl_cms_msgSigDigest_add1(rct_si, si))
    goto err;
  if (!CMS_final(cms, rct_cont, ((void *)0), flags))
    goto err;
  pos = CMS_get0_content(cms);
  if (pos == ((void *)0))
    goto err;
  *pos = os;
  r = 1;
  err:
  BIO_free(rct_cont);
  if (r)
    return cms;
  CMS_ContentInfo_free(cms);
  ASN1_OCTET_STRING_free(os);
  return ((void *)0);
}

c_fn CMS_ContentInfo * CMS_encrypt_ex(const struct stack_st_X509 * certs, BIO * data, const EVP_CIPHER * cipher, unsigned int flags, OSSL_LIB_CTX * libctx, const char * propq) {
  CMS_ContentInfo * cms;
  int i;
  X509 * recip;
  cms = (EVP_CIPHER_get_flags(cipher) & 2097152) ? CMS_AuthEnvelopedData_create_ex(cipher, libctx, propq) : CMS_EnvelopedData_create_ex(cipher, libctx, propq);
  if (cms == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 761, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
    goto err;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)); i++) {
    recip = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certs), (i)));
    if (!CMS_add1_recipient_cert(cms, recip, flags)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 767, __func__), ERR_set_error)((46), (137), ((void *)0));
      goto err;
    }
  }
  if (!(flags & 64))
    CMS_set_detached(cms, 0);
  if ((flags & (4096 | 16384)) || CMS_final(cms, data, ((void *)0), flags))
    return cms;
  else
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 779, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
  err:
  CMS_ContentInfo_free(cms);
  return ((void *)0);
}

c_fn CMS_ContentInfo * CMS_encrypt(const struct stack_st_X509 * certs, BIO * data, const EVP_CIPHER * cipher, unsigned int flags) {
  return CMS_encrypt_ex(certs, data, cipher, flags, ((void *)0), ((void *)0));
}

c_fn static int cms_kari_set1_pkey_and_peer(CMS_ContentInfo * cms, CMS_RecipientInfo * ri, EVP_PKEY * pk, X509 * cert, X509 * peer) {
  int i;
  struct stack_st_CMS_RecipientEncryptedKey * reks;
  CMS_RecipientEncryptedKey * rek;
  reks = CMS_RecipientInfo_kari_get0_reks(ri);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_RecipientEncryptedKey_sk_type(reks)); i++) {
    int rv;
    rek = ((CMS_RecipientEncryptedKey *)OPENSSL_sk_value(ossl_check_const_CMS_RecipientEncryptedKey_sk_type(reks), (i)));
    if (cert != ((void *)0) && CMS_RecipientEncryptedKey_cert_cmp(rek, cert))
      continue;
    CMS_RecipientInfo_kari_set0_pkey_and_peer(ri, pk, peer);
    rv = CMS_RecipientInfo_kari_decrypt(cms, ri, rek);
    CMS_RecipientInfo_kari_set0_pkey(ri, ((void *)0));
    if (rv > 0)
      return 1;
    return cert == ((void *)0) ? 0 : -1;
  }
  return 0;
}

c_fn int CMS_decrypt_set1_pkey(CMS_ContentInfo * cms, EVP_PKEY * pk, X509 * cert) {
  return CMS_decrypt_set1_pkey_and_peer(cms, pk, cert, ((void *)0));
}

c_fn int CMS_decrypt_set1_pkey_and_peer(CMS_ContentInfo * cms, EVP_PKEY * pk, X509 * cert, X509 * peer) {
  struct stack_st_CMS_RecipientInfo * ris = CMS_get0_RecipientInfos(cms);
  CMS_RecipientInfo * ri;
  int i;
  int r;
  int cms_pkey_ri_type;
  int debug = 0;
  int match_ri = 0;
  CMS_EncryptedContentInfo * ec = ossl_cms_get0_env_enc_content(cms);
  if (ec != ((void *)0)) {
    CRYPTO_clear_free(ec->key, ec->keylen, "crypto/cms/cms_smime.c", 833);
    ec->key = ((void *)0);
    ec->keylen = 0;
    ec->harderr = 0;
    ec->havenocert = cert == ((void *)0);
  }
  if (ris != ((void *)0) && ec != ((void *)0))
    debug = ec->debug;
  cms_pkey_ri_type = ossl_cms_pkey_get_ri_type(pk);
  if (cms_pkey_ri_type == -1) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 846, __func__), ERR_set_error)((46), (125), ((void *)0));
    return 0;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_RecipientInfo_sk_type(ris)); i++) {
    int ri_type;
    ri = ((CMS_RecipientInfo *)OPENSSL_sk_value(ossl_check_const_CMS_RecipientInfo_sk_type(ris), (i)));
    ri_type = CMS_RecipientInfo_type(ri);
    if (!ossl_cms_pkey_is_ri_type_supported(pk, ri_type))
      continue;
    match_ri = 1;
    if (ri_type == 1) {
      r = cms_kari_set1_pkey_and_peer(cms, ri, pk, cert, peer);
      if (r > 0)
        return 1;
      if (r < 0)
        return 0;
    } else
      if (ri_type == 5) {
        if (cert == ((void *)0) || !CMS_RecipientInfo_kemri_cert_cmp(ri, cert)) {
          CMS_RecipientInfo_kemri_set0_pkey(ri, pk);
          r = CMS_RecipientInfo_decrypt(cms, ri);
          CMS_RecipientInfo_kemri_set0_pkey(ri, ((void *)0));
          if (cert != ((void *)0) || r > 0)
            return r;
        }
      } else
        if (cert == ((void *)0) || !CMS_RecipientInfo_ktri_cert_cmp(ri, cert)) {
          if (!EVP_PKEY_up_ref(pk))
            return 0;
          CMS_RecipientInfo_set0_pkey(ri, pk);
          r = CMS_RecipientInfo_decrypt(cms, ri);
          CMS_RecipientInfo_set0_pkey(ri, ((void *)0));
          if (cert != ((void *)0)) {
            if (!debug && (ec == ((void *)0) || !ec->harderr)) {
              ERR_clear_error();
              return 1;
            }
            if (r > 0)
              return 1;
            (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 892, __func__), ERR_set_error)((46), (112), ((void *)0));
            return 0;
          } else
            if (r > 0 && (debug || cms_pkey_ri_type != 0))
              return 1;
        }
  }
  if (cert == ((void *)0) && cms_pkey_ri_type == 0 && match_ri && !debug) {
    ERR_clear_error();
    return 1;
  }
  if (!match_ri)
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 914, __func__), ERR_set_error)((46), (132), ((void *)0));
  return 0;
}

c_fn int CMS_decrypt_set1_key(CMS_ContentInfo * cms, unsigned char * key, size_t keylen, const unsigned char * id, size_t idlen) {
  struct stack_st_CMS_RecipientInfo * ris;
  CMS_RecipientInfo * ri;
  int i;
  int r;
  int match_ri = 0;
  ris = CMS_get0_RecipientInfos(cms);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_RecipientInfo_sk_type(ris)); i++) {
    ri = ((CMS_RecipientInfo *)OPENSSL_sk_value(ossl_check_const_CMS_RecipientInfo_sk_type(ris), (i)));
    if (CMS_RecipientInfo_type(ri) != 2)
      continue;
    if (id == ((void *)0) || (CMS_RecipientInfo_kekri_id_cmp(ri, id, idlen) == 0)) {
      match_ri = 1;
      CMS_RecipientInfo_set0_key(ri, key, keylen);
      r = CMS_RecipientInfo_decrypt(cms, ri);
      CMS_RecipientInfo_set0_key(ri, ((void *)0), 0);
      if (r > 0)
        return 1;
      if (id != ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 942, __func__), ERR_set_error)((46), (112), ((void *)0));
        return 0;
      }
      ERR_clear_error();
    }
  }
  if (!match_ri)
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 950, __func__), ERR_set_error)((46), (132), ((void *)0));
  return 0;
}

c_fn int CMS_decrypt_set1_password(CMS_ContentInfo * cms, unsigned char * pass, ossl_ssize_t passlen) {
  struct stack_st_CMS_RecipientInfo * ris = CMS_get0_RecipientInfos(cms);
  CMS_RecipientInfo * ri;
  int i;
  int r;
  int match_ri = 0;
  CMS_EncryptedContentInfo * ec = ossl_cms_get0_env_enc_content(cms);
  if (ec != ((void *)0)) {
    CRYPTO_clear_free(ec->key, ec->keylen, "crypto/cms/cms_smime.c", 964);
    ec->key = ((void *)0);
    ec->keylen = 0;
    ec->harderr = 0;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_RecipientInfo_sk_type(ris)); i++) {
    ri = ((CMS_RecipientInfo *)OPENSSL_sk_value(ossl_check_const_CMS_RecipientInfo_sk_type(ris), (i)));
    if (CMS_RecipientInfo_type(ri) != 3)
      continue;
    match_ri = 1;
    CMS_RecipientInfo_set0_password(ri, pass, passlen);
    r = CMS_RecipientInfo_decrypt(cms, ri);
    CMS_RecipientInfo_set0_password(ri, ((void *)0), 0);
    if (r > 0)
      return 1;
  }
  if (!match_ri)
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 985, __func__), ERR_set_error)((46), (132), ((void *)0));
  return 0;
}

c_fn int CMS_decrypt(CMS_ContentInfo * cms, EVP_PKEY * pk, X509 * cert, BIO * dcont, BIO * out, unsigned int flags) {
  int r;
  BIO * cont;
  CMS_EncryptedContentInfo * ec;
  int nid = OBJ_obj2nid(CMS_get0_type(cms));
  if (nid != 23 && nid != 1059) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 999, __func__), ERR_set_error)((46), (146), ((void *)0));
    return 0;
  }
  if (dcont == ((void *)0) && !check_content(cms))
    return 0;
  ec = ossl_cms_get0_env_enc_content(cms);
  ec->debug = (flags & 131072) != 0;
  ec->havenocert = cert == ((void *)0);
  if (pk == ((void *)0) && cert == ((void *)0) && dcont == ((void *)0) && out == ((void *)0))
    return 1;
  if (pk != ((void *)0) && !CMS_decrypt_set1_pkey(cms, pk, cert))
    return 0;
  cont = CMS_dataInit(cms, dcont);
  if (cont == ((void *)0))
    return 0;
  r = cms_copy_content(out, cont, flags);
  do_free_upto(cont, dcont);
  return r;
}

c_fn int CMS_final(CMS_ContentInfo * cms, BIO * data, BIO * dcont, unsigned int flags) {
  BIO * cmsbio;
  int ret = 0;
  if ((cmsbio = CMS_dataInit(cms, dcont)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 1025, __func__), ERR_set_error)((46), (104), ((void *)0));
    return 0;
  }
  if (!SMIME_crlf_copy(data, cmsbio, flags)) {
    goto err;
  }
  (void)(int)BIO_ctrl(cmsbio, 11, 0, ((void *)0));
  if (!CMS_dataFinal_ex(cms, cmsbio, data)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 1036, __func__), ERR_set_error)((46), (103), ((void *)0));
    goto err;
  }
  ret = 1;
  err:
  do_free_upto(cmsbio, dcont);
  return ret;
}

c_fn int CMS_final_digest(CMS_ContentInfo * cms, const unsigned char * md, unsigned int mdlen, BIO * dcont, unsigned int flags) {
  BIO * cmsbio;
  int ret = 0;
  if ((cmsbio = CMS_dataInit(cms, dcont)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 1056, __func__), ERR_set_error)((46), (104), ((void *)0));
    return 0;
  }
  (void)(int)BIO_ctrl(cmsbio, 11, 0, ((void *)0));
  if (!ossl_cms_DataFinal(cms, cmsbio, ((void *)0), md, mdlen)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 1063, __func__), ERR_set_error)((46), (103), ((void *)0));
    goto err;
  }
  ret = 1;
  err:
  do_free_upto(cmsbio, dcont);
  return ret;
}

c_fn int CMS_uncompress(CMS_ContentInfo * cms, BIO * dcont, BIO * out, unsigned int flags) {
  (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 1122, __func__), ERR_set_error)((46), (151), ((void *)0));
  return 0;
}

c_fn CMS_ContentInfo * CMS_compress(BIO * in, int comp_nid, unsigned int flags) {
  (ERR_new(), ERR_set_debug("crypto/cms/cms_smime.c", 1128, __func__), ERR_set_error)((46), (151), ((void *)0));
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoCms.CmsSmime
