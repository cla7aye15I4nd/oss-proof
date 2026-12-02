import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs7.Pk7Smime

open C99

c_tu_begin sourceTU "crypto/pkcs7/pk7_smime.c"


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

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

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

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_proto BIO * BIO_push(BIO * b, BIO * append);

c_proto BIO * BIO_pop(BIO * b);

c_proto void BIO_free_all(BIO * a);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_proto const BIO_METHOD * BIO_f_buffer(void);

c_fwd struct stack_st_X509_ALGOR;

c_typedef void (*sk_X509_ALGOR_freefunc)(X509_ALGOR *);

c_typedef X509_ALGOR * (*sk_X509_ALGOR_copyfunc)(const X509_ALGOR *);

c_fn static inline void sk_X509_ALGOR_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_ALGOR_freefunc freefunc = (sk_X509_ALGOR_freefunc)freefunc_arg;
  freefunc((X509_ALGOR *)ptr);
}

c_fn static inline void * sk_X509_ALGOR_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_ALGOR_copyfunc copyfunc = (sk_X509_ALGOR_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_ALGOR *)ptr);
}

c_fn static inline int sk_X509_ALGOR_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_ALGOR *const *, const X509_ALGOR *const *) = (int (*)(const X509_ALGOR *const *, const X509_ALGOR *const *))(cmp);
  const X509_ALGOR *const * at = (const X509_ALGOR *const *)a;
  const X509_ALGOR *const * bt = (const X509_ALGOR *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_ALGOR_sk_type(struct stack_st_X509_ALGOR * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_ALGOR_freefunc_type(sk_X509_ALGOR_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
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

c_fwd struct stack_st_ASN1_OBJECT;

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto int SMIME_crlf_copy(BIO * in, BIO * out, int flags);

c_proto int SMIME_text(BIO * in, BIO * out);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_fwd struct stack_st_X509;

c_typedef void (*sk_X509_freefunc)(X509 *);

c_typedef X509 * (*sk_X509_copyfunc)(const X509 *);

c_fn static inline void sk_X509_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_freefunc freefunc = (sk_X509_freefunc)freefunc_arg;
  freefunc((X509 *)ptr);
}

c_fn static inline void * sk_X509_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_copyfunc copyfunc = (sk_X509_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509 *)ptr);
}

c_fn static inline int sk_X509_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509 *const *, const X509 *const *) = (int (*)(const X509 *const *, const X509 *const *))(cmp);
  const X509 *const * at = (const X509 *const *)a;
  const X509 *const * bt = (const X509 *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509 * ossl_check_X509_type(X509 * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_sk_type(struct stack_st_X509 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_X509_REVOKED;

c_fwd struct stack_st_X509_CRL;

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

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_ATTRIBUTE_sk_type(const struct stack_st_X509_ATTRIBUTE * sk) {
  return (const OPENSSL_STACK *)sk;
}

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

c_proto void X509_STORE_CTX_set0_crls(X509_STORE_CTX * ctx, struct stack_st_X509_CRL * sk);

c_proto int X509_STORE_CTX_set_default(X509_STORE_CTX * ctx, const char * name);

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

c_proto extern void PKCS7_free(PKCS7 * a);

c_proto PKCS7 * PKCS7_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto long PKCS7_ctrl(PKCS7 * p7, int cmd, long larg, char * parg);

c_proto int PKCS7_set_type(PKCS7 * p7, int type);

c_proto int PKCS7_SIGNER_INFO_sign(PKCS7_SIGNER_INFO * si);

c_proto int PKCS7_add_certificate(PKCS7 * p7, X509 * cert);

c_proto int PKCS7_content_new(PKCS7 * p7, int nid);

c_proto int PKCS7_signatureVerify(BIO * bio, PKCS7 * p7, PKCS7_SIGNER_INFO * si, const X509 * signer);

c_proto BIO * PKCS7_dataInit(PKCS7 * p7, BIO * bio);

c_proto int PKCS7_dataFinal(PKCS7 * p7, BIO * bio);

c_proto BIO * PKCS7_dataDecode(PKCS7 * p7, EVP_PKEY * pkey, BIO * in_bio, X509 * pcert);

c_proto PKCS7_SIGNER_INFO * PKCS7_add_signature(PKCS7 * p7, X509 * x509, EVP_PKEY * pkey, const EVP_MD * dgst);

c_proto struct stack_st_PKCS7_SIGNER_INFO * PKCS7_get_signer_info(PKCS7 * p7);

c_proto PKCS7_RECIP_INFO * PKCS7_add_recipient(PKCS7 * p7, X509 * x509);

c_proto int PKCS7_set_cipher(PKCS7 * p7, const EVP_CIPHER * cipher);

c_proto const ASN1_OCTET_STRING * PKCS7_digest_from_attributes(struct stack_st_X509_ATTRIBUTE * sk);

c_proto PKCS7 * PKCS7_sign_ex(X509 * signcert, EVP_PKEY * pkey, const struct stack_st_X509 * certs, BIO * data, int flags, OSSL_LIB_CTX * libctx, const char * propq);

c_proto PKCS7_SIGNER_INFO * PKCS7_sign_add_signer(PKCS7 * p7, X509 * signcert, EVP_PKEY * pkey, const EVP_MD * md, int flags);

c_proto int PKCS7_final(PKCS7 * p7, BIO * data, int flags);

c_proto struct stack_st_X509 * PKCS7_get0_signers(PKCS7 * p7, const struct stack_st_X509 * certs, int flags);

c_proto PKCS7 * PKCS7_encrypt_ex(const struct stack_st_X509 * certs, BIO * in, const EVP_CIPHER * cipher, int flags, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int PKCS7_add_attrib_smimecap(PKCS7_SIGNER_INFO * si, struct stack_st_X509_ALGOR * cap);

c_proto int PKCS7_simple_smimecap(struct stack_st_X509_ALGOR * sk, int nid, int arg);

c_proto int PKCS7_add_attrib_content_type(PKCS7_SIGNER_INFO * si, ASN1_OBJECT * coid);

c_proto int PKCS7_add1_attrib_digest(PKCS7_SIGNER_INFO * si, const unsigned char * md, int mdlen);

c_proto const char * X509_verify_cert_error_string(long n);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto int X509_check_private_key(const X509 * cert, const EVP_PKEY * pkey);

c_proto X509 * X509_find_by_issuer_and_serial(const struct stack_st_X509 * sk, const X509_NAME * name, const ASN1_INTEGER * serial);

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

c_proto struct stack_st_X509 * pkcs7_get0_certificates(const PKCS7 * p7);

c_proto const PKCS7_CTX * ossl_pkcs7_get0_ctx(const PKCS7 * p7);

c_proto OSSL_LIB_CTX * ossl_pkcs7_ctx_get0_libctx(const PKCS7_CTX * ctx);

c_proto const char * ossl_pkcs7_ctx_get0_propq(const PKCS7_CTX * ctx);

c_proto static int pkcs7_copy_existing_digest(PKCS7 * p7, PKCS7_SIGNER_INFO * si);

c_fn PKCS7 * PKCS7_sign_ex(X509 * signcert, EVP_PKEY * pkey, const struct stack_st_X509 * certs, BIO * data, int flags, OSSL_LIB_CTX * libctx, const char * propq) {
  PKCS7 * p7;
  int i;
  if ((p7 = PKCS7_new_ex(libctx, propq)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 30, __func__), ERR_set_error)((33), ((33 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (!PKCS7_set_type(p7, 22))
    goto err;
  if (!PKCS7_content_new(p7, 21))
    goto err;
  if (pkey && !PKCS7_sign_add_signer(p7, signcert, pkey, ((void *)0), flags)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 41, __func__), ERR_set_error)((33), (153), ((void *)0));
    goto err;
  }
  if (!(flags & 2)) {
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)); i++) {
      if (!PKCS7_add_certificate(p7, ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certs), (i)))))
        goto err;
    }
  }
  if (flags & 64)
    PKCS7_ctrl(p7, 1, 1, ((void *)0));
  if (flags & (4096 | 16384))
    return p7;
  if (PKCS7_final(p7, data, flags))
    return p7;
  err:
  PKCS7_free(p7);
  return ((void *)0);
}

c_fn PKCS7 * PKCS7_sign(X509 * signcert, EVP_PKEY * pkey, const struct stack_st_X509 * certs, BIO * data, int flags) {
  return PKCS7_sign_ex(signcert, pkey, certs, data, flags, ((void *)0), ((void *)0));
}

c_fn int PKCS7_final(PKCS7 * p7, BIO * data, int flags) {
  BIO * p7bio;
  int ret = 0;
  if ((p7bio = PKCS7_dataInit(p7, ((void *)0))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 78, __func__), ERR_set_error)((33), ((33 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!SMIME_crlf_copy(data, p7bio, flags))
    goto err;
  (void)(int)BIO_ctrl(p7bio, 11, 0, ((void *)0));
  if (!PKCS7_dataFinal(p7, p7bio)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 88, __func__), ERR_set_error)((33), (145), ((void *)0));
    goto err;
  }
  ret = 1;
  err:
  BIO_free_all(p7bio);
  return ret;
}

c_fn static int add_cipher_smcap(struct stack_st_X509_ALGOR * sk, int nid, int arg, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_CIPHER * cipher;
  ERR_set_mark();
  cipher = EVP_CIPHER_fetch(libctx, OBJ_nid2sn(nid), propq);
  ERR_pop_to_mark();
  if (cipher != ((void *)0)) {
    EVP_CIPHER_free(cipher);
    return PKCS7_simple_smimecap(sk, nid, arg);
  }
  return 1;
}

c_fn static int add_digest_smcap(struct stack_st_X509_ALGOR * sk, int nid, int arg, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_MD * md;
  ERR_set_mark();
  md = EVP_MD_fetch(libctx, OBJ_nid2sn(nid), propq);
  ERR_pop_to_mark();
  if (md != ((void *)0)) {
    EVP_MD_free(md);
    return PKCS7_simple_smimecap(sk, nid, arg);
  }
  return 1;
}

c_fn PKCS7_SIGNER_INFO * PKCS7_sign_add_signer(PKCS7 * p7, X509 * signcert, EVP_PKEY * pkey, const EVP_MD * md, int flags) {
  PKCS7_SIGNER_INFO * si = ((void *)0);
  struct stack_st_X509_ALGOR * smcap = ((void *)0);
  OSSL_LIB_CTX * libctx;
  const char * propq;
  if (!X509_check_private_key(signcert, pkey)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 141, __func__), ERR_set_error)((33), (127), ((void *)0));
    return ((void *)0);
  }
  if ((si = PKCS7_add_signature(p7, signcert, pkey, md)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 146, __func__), ERR_set_error)((33), (124), ((void *)0));
    return ((void *)0);
  }
  si->ctx = ossl_pkcs7_get0_ctx(p7);
  if (!(flags & 2)) {
    if (!PKCS7_add_certificate(p7, signcert))
      goto err;
  }
  if (!(flags & 256)) {
    if (!PKCS7_add_attrib_content_type(si, ((void *)0)))
      goto err;
    if (!(flags & 512)) {
      if ((smcap = ((struct stack_st_X509_ALGOR *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_ALGOR_cmpfunc_thunk), sk_X509_ALGOR_copyfunc_thunk), sk_X509_ALGOR_freefunc_thunk))) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 162, __func__), ERR_set_error)((33), ((15 | (2 << 18L))), ((void *)0));
        goto err;
      }
      libctx = ossl_pkcs7_ctx_get0_libctx(si->ctx);
      propq = ossl_pkcs7_ctx_get0_propq(si->ctx);
      if (!add_cipher_smcap(smcap, 427, -1, libctx, propq) || !add_digest_smcap(smcap, 982, -1, libctx, propq) || !add_digest_smcap(smcap, 983, -1, libctx, propq) || !add_digest_smcap(smcap, 809, -1, libctx, propq) || !add_cipher_smcap(smcap, 813, -1, libctx, propq) || !add_cipher_smcap(smcap, 423, -1, libctx, propq) || !add_cipher_smcap(smcap, 419, -1, libctx, propq) || !add_cipher_smcap(smcap, 44, -1, libctx, propq) || !add_cipher_smcap(smcap, 37, 128, libctx, propq) || !PKCS7_add_attrib_smimecap(si, smcap))
        goto err;
      OPENSSL_sk_pop_free(ossl_check_X509_ALGOR_sk_type(smcap), ossl_check_X509_ALGOR_freefunc_type(X509_ALGOR_free));
      smcap = ((void *)0);
    }
    if (flags & 32768) {
      if (!pkcs7_copy_existing_digest(p7, si))
        goto err;
      if (!(flags & 16384) && !PKCS7_SIGNER_INFO_sign(si))
        goto err;
    }
  }
  return si;
  err:
  OPENSSL_sk_pop_free(ossl_check_X509_ALGOR_sk_type(smcap), ossl_check_X509_ALGOR_freefunc_type(X509_ALGOR_free));
  return ((void *)0);
}

c_fn static int pkcs7_copy_existing_digest(PKCS7 * p7, PKCS7_SIGNER_INFO * si) {
  int i;
  struct stack_st_PKCS7_SIGNER_INFO * sinfos;
  PKCS7_SIGNER_INFO * sitmp;
  const ASN1_OCTET_STRING * osdig = ((void *)0);
  sinfos = PKCS7_get_signer_info(p7);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_PKCS7_SIGNER_INFO_sk_type(sinfos)); i++) {
    sitmp = ((PKCS7_SIGNER_INFO *)OPENSSL_sk_value(ossl_check_const_PKCS7_SIGNER_INFO_sk_type(sinfos), (i)));
    if (si == sitmp)
      break;
    if (OPENSSL_sk_num(ossl_check_const_X509_ATTRIBUTE_sk_type(sitmp->auth_attr)) <= 0)
      continue;
    if (!OBJ_cmp(si->digest_alg->algorithm, sitmp->digest_alg->algorithm)) {
      osdig = PKCS7_digest_from_attributes(sitmp->auth_attr);
      break;
    }
  }
  if (osdig != ((void *)0)) {
    size_t len;
    len = ASN1_STRING_get_length(osdig);
    if (len > 2147483647)
      goto err;
    return PKCS7_add1_attrib_digest(si, ASN1_STRING_get0_data(osdig), (int)len);
  }
  err:
  (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 228, __func__), ERR_set_error)((33), (154), ((void *)0));
  return 0;
}

c_fn int PKCS7_verify(PKCS7 * p7, const struct stack_st_X509 * certs, X509_STORE * store, BIO * indata, BIO * out, int flags) {
  struct stack_st_X509 * signers;
  struct stack_st_X509 * included_certs;
  struct stack_st_X509 * untrusted = ((void *)0);
  X509 * signer;
  struct stack_st_PKCS7_SIGNER_INFO * sinfos;
  PKCS7_SIGNER_INFO * si;
  X509_STORE_CTX * cert_ctx = ((void *)0);
  char * buf = ((void *)0);
  int i;
  int j = 0;
  int k;
  int ret = 0;
  BIO * p7bio = ((void *)0);
  BIO * tmpout = ((void *)0);
  BIO * next = ((void *)0);
  const PKCS7_CTX * p7_ctx;
  if (p7 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 251, __func__), ERR_set_error)((33), (143), ((void *)0));
    return 0;
  }
  if (!(OBJ_obj2nid((p7)->type) == 22)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 256, __func__), ERR_set_error)((33), (113), ((void *)0));
    return 0;
  }
  if (PKCS7_ctrl(p7, 2, 0, ((void *)0)) && indata == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 262, __func__), ERR_set_error)((33), (122), ((void *)0));
    return 0;
  }
  if (flags & 65536) {
    if (!PKCS7_ctrl(p7, 2, 0, ((void *)0)) && indata != ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 275, __func__), ERR_set_error)((33), (118), ((void *)0));
      return 0;
    }
  }
  sinfos = PKCS7_get_signer_info(p7);
  if (!sinfos || !OPENSSL_sk_num(ossl_check_const_PKCS7_SIGNER_INFO_sk_type(sinfos))) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 283, __func__), ERR_set_error)((33), (123), ((void *)0));
    return 0;
  }
  signers = PKCS7_get0_signers(p7, certs, flags);
  if (signers == ((void *)0))
    return 0;
  p7_ctx = ossl_pkcs7_get0_ctx(p7);
  cert_ctx = X509_STORE_CTX_new_ex(ossl_pkcs7_ctx_get0_libctx(p7_ctx), ossl_pkcs7_ctx_get0_propq(p7_ctx));
  if (cert_ctx == ((void *)0))
    goto err;
  if ((flags & 32) == 0) {
    if (!ossl_x509_add_certs_new(&untrusted, certs, 4))
      goto err;
    included_certs = pkcs7_get0_certificates(p7);
    if ((flags & 8) == 0 && !ossl_x509_add_certs_new(&untrusted, included_certs, 4))
      goto err;
    for (k = 0; k < OPENSSL_sk_num(ossl_check_const_X509_sk_type(signers)); k++) {
      signer = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(signers), (k)));
      if (!X509_STORE_CTX_init(cert_ctx, store, signer, untrusted)) {
        (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 309, __func__), ERR_set_error)((33), ((11 | (2 << 18L))), ((void *)0));
        goto err;
      }
      if ((flags & 8) == 0 && !X509_STORE_CTX_set_default(cert_ctx, "smime_sign"))
        goto err;
      if (!(flags & 8192))
        X509_STORE_CTX_set0_crls(cert_ctx, p7->d.sign->crl);
      i = X509_verify_cert(cert_ctx);
      if (i <= 0) {
        j = X509_STORE_CTX_get_error(cert_ctx);
        (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 320, __func__), ERR_set_error)(33, 117, "Verify error: %s", X509_verify_cert_error_string(j));
        goto err;
      }
    }
  }
  if ((p7bio = PKCS7_dataInit(p7, indata)) == ((void *)0))
    goto err;
  if (flags & 1) {
    if ((tmpout = BIO_new(BIO_s_mem())) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 334, __func__), ERR_set_error)((33), ((32 | (2 << 18L))), ((void *)0));
      goto err;
    }
    BIO_ctrl(tmpout, 130, 0, ((void *)0));
  } else
    tmpout = out;
  if ((buf = CRYPTO_malloc(4096, "crypto/pkcs7/pk7_smime.c", 342)) == ((void *)0))
    goto err;
  for (; ; ) {
    i = BIO_read(p7bio, buf, 4096);
    if (i <= 0)
      break;
    if (tmpout)
      BIO_write(tmpout, buf, i);
  }
  if (flags & 1) {
    if (!SMIME_text(tmpout, out)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 354, __func__), ERR_set_error)((33), (129), ((void *)0));
      goto err;
    }
  }
  if (!(flags & 4))
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_PKCS7_SIGNER_INFO_sk_type(sinfos)); i++) {
      si = ((PKCS7_SIGNER_INFO *)OPENSSL_sk_value(ossl_check_const_PKCS7_SIGNER_INFO_sk_type(sinfos), (i)));
      signer = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(signers), (i)));
      j = PKCS7_signatureVerify(p7bio, p7, si, signer);
      if (j <= 0) {
        (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 366, __func__), ERR_set_error)((33), (105), ((void *)0));
        goto err;
      }
    }
  ret = 1;
  err:
  if (flags & 1)
    BIO_free(tmpout);
  X509_STORE_CTX_free(cert_ctx);
  CRYPTO_free(buf, "crypto/pkcs7/pk7_smime.c", 377);
  while (p7bio != ((void *)0) && p7bio != indata) {
    next = BIO_pop(p7bio);
    BIO_free(p7bio);
    p7bio = next;
  }
  OPENSSL_sk_free(ossl_check_X509_sk_type(signers));
  OPENSSL_sk_free(ossl_check_X509_sk_type(untrusted));
  return ret;
}

c_fn struct stack_st_X509 * PKCS7_get0_signers(PKCS7 * p7, const struct stack_st_X509 * certs, int flags) {
  struct stack_st_X509 * signers;
  struct stack_st_X509 * included_certs;
  struct stack_st_PKCS7_SIGNER_INFO * sinfos;
  PKCS7_SIGNER_INFO * si;
  PKCS7_ISSUER_AND_SERIAL * ias;
  X509 * signer;
  int i;
  if (p7 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 398, __func__), ERR_set_error)((33), (143), ((void *)0));
    return ((void *)0);
  }
  if (!(OBJ_obj2nid((p7)->type) == 22)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 403, __func__), ERR_set_error)((33), (113), ((void *)0));
    return ((void *)0);
  }
  included_certs = pkcs7_get0_certificates(p7);
  sinfos = PKCS7_get_signer_info(p7);
  if (OPENSSL_sk_num(ossl_check_const_PKCS7_SIGNER_INFO_sk_type(sinfos)) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 413, __func__), ERR_set_error)((33), (142), ((void *)0));
    return 0;
  }
  if ((signers = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 418, __func__), ERR_set_error)((33), ((15 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_PKCS7_SIGNER_INFO_sk_type(sinfos)); i++) {
    si = ((PKCS7_SIGNER_INFO *)OPENSSL_sk_value(ossl_check_const_PKCS7_SIGNER_INFO_sk_type(sinfos), (i)));
    ias = si->issuer_and_serial;
    signer = ((void *)0);
    signer = X509_find_by_issuer_and_serial(certs, ias->issuer, ias->serial);
    if (signer == ((void *)0) && (flags & 16) == 0)
      signer = X509_find_by_issuer_and_serial(included_certs, ias->issuer, ias->serial);
    if (signer == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 433, __func__), ERR_set_error)((33), (128), ((void *)0));
      OPENSSL_sk_free(ossl_check_X509_sk_type(signers));
      return 0;
    }
    if (!OPENSSL_sk_push(ossl_check_X509_sk_type(signers), ossl_check_X509_type(signer))) {
      OPENSSL_sk_free(ossl_check_X509_sk_type(signers));
      return ((void *)0);
    }
  }
  return signers;
}

c_fn PKCS7 * PKCS7_encrypt_ex(const struct stack_st_X509 * certs, BIO * in, const EVP_CIPHER * cipher, int flags, OSSL_LIB_CTX * libctx, const char * propq) {
  PKCS7 * p7;
  BIO * p7bio = ((void *)0);
  int i;
  X509 * x509;
  if ((p7 = PKCS7_new_ex(libctx, propq)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 458, __func__), ERR_set_error)((33), ((33 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (!PKCS7_set_type(p7, 23))
    goto err;
  if (!PKCS7_set_cipher(p7, cipher)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 465, __func__), ERR_set_error)((33), (121), ((void *)0));
    goto err;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)); i++) {
    x509 = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certs), (i)));
    if (!PKCS7_add_recipient(p7, x509)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 472, __func__), ERR_set_error)((33), (120), ((void *)0));
      goto err;
    }
  }
  if (flags & 4096)
    return p7;
  if (PKCS7_final(p7, in, flags))
    return p7;
  err:
  BIO_free_all(p7bio);
  PKCS7_free(p7);
  return ((void *)0);
}

c_fn PKCS7 * PKCS7_encrypt(const struct stack_st_X509 * certs, BIO * in, const EVP_CIPHER * cipher, int flags) {
  return PKCS7_encrypt_ex(certs, in, cipher, flags, ((void *)0), ((void *)0));
}

c_fn int PKCS7_decrypt(PKCS7 * p7, EVP_PKEY * pkey, X509 * cert, BIO * data, int flags) {
  BIO * tmpmem;
  int ret = 0;
  int i;
  char * buf = ((void *)0);
  if (p7 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 502, __func__), ERR_set_error)((33), (143), ((void *)0));
    return 0;
  }
  if (!(OBJ_obj2nid((p7)->type) == 23) && !(OBJ_obj2nid((p7)->type) == 24)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 508, __func__), ERR_set_error)((33), (113), ((void *)0));
    return 0;
  }
  if (cert && !X509_check_private_key(cert, pkey)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 514, __func__), ERR_set_error)((33), (127), ((void *)0));
    return 0;
  }
  if ((tmpmem = PKCS7_dataDecode(p7, pkey, ((void *)0), cert)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 519, __func__), ERR_set_error)((33), (119), ((void *)0));
    return 0;
  }
  if (flags & 1) {
    BIO * tmpbuf;
    BIO * bread;
    if ((tmpbuf = BIO_new(BIO_f_buffer())) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 527, __func__), ERR_set_error)((33), ((32 | (2 << 18L))), ((void *)0));
      BIO_free_all(tmpmem);
      return 0;
    }
    if ((bread = BIO_push(tmpbuf, tmpmem)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs7/pk7_smime.c", 532, __func__), ERR_set_error)((33), ((32 | (2 << 18L))), ((void *)0));
      BIO_free_all(tmpbuf);
      BIO_free_all(tmpmem);
      return 0;
    }
    ret = SMIME_text(bread, data);
    if (ret > 0 && BIO_method_type(tmpmem) == (10 | 512)) {
      if (BIO_ctrl(tmpmem, 113, 0, ((void *)0)) <= 0)
        ret = 0;
    }
    BIO_free_all(bread);
    return ret;
  }
  if ((buf = CRYPTO_malloc(4096, "crypto/pkcs7/pk7_smime.c", 545)) == ((void *)0))
    goto err;
  for (; ; ) {
    i = BIO_read(tmpmem, buf, 4096);
    if (i <= 0) {
      ret = 1;
      if (BIO_method_type(tmpmem) == (10 | 512)) {
        if (BIO_ctrl(tmpmem, 113, 0, ((void *)0)) <= 0)
          ret = 0;
      }
      break;
    }
    if (BIO_write(data, buf, i) != i) {
      break;
    }
  }
  err:
  CRYPTO_free(buf, "crypto/pkcs7/pk7_smime.c", 563);
  BIO_free_all(tmpmem);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs7.Pk7Smime
