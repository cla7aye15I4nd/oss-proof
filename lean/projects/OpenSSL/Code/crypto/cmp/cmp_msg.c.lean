import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCmp.CmpMsg

open C99

c_tu_begin sourceTU "crypto/cmp/cmp_msg.c"


c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef __int64_t int64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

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

c_fwd struct ossl_http_req_ctx_st;

c_typedef struct ossl_http_req_ctx_st OSSL_HTTP_REQ_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto BIO * BIO_new_file(const char * filename, const char * mode);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct stack_st_X509_ALGOR;

c_struct ASN1_ENCODING_st {
  unsigned char * enc;
  long len;
  int modified;
};

c_typedef struct ASN1_ENCODING_st ASN1_ENCODING;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn int i2d_of_void(const void *, unsigned char * *);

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

c_proto void ASN1_TYPE_set(ASN1_TYPE * a, int type, void * value);

c_fwd struct stack_st_ASN1_OBJECT;

c_fwd struct stack_st_ASN1_INTEGER;

c_proto extern ASN1_INTEGER * ASN1_INTEGER_new(void);

c_proto extern ASN1_ENUMERATED * ASN1_ENUMERATED_new(void);

c_proto extern void ASN1_ENUMERATED_free(ASN1_ENUMERATED * a);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_fwd struct stack_st_ASN1_UTF8STRING;

c_typedef void (*sk_ASN1_UTF8STRING_freefunc)(ASN1_UTF8STRING *);

c_typedef ASN1_UTF8STRING * (*sk_ASN1_UTF8STRING_copyfunc)(const ASN1_UTF8STRING *);

c_fn static inline void sk_ASN1_UTF8STRING_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_ASN1_UTF8STRING_freefunc freefunc = (sk_ASN1_UTF8STRING_freefunc)freefunc_arg;
  freefunc((ASN1_UTF8STRING *)ptr);
}

c_fn static inline void * sk_ASN1_UTF8STRING_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_ASN1_UTF8STRING_copyfunc copyfunc = (sk_ASN1_UTF8STRING_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const ASN1_UTF8STRING *)ptr);
}

c_fn static inline int sk_ASN1_UTF8STRING_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const ASN1_UTF8STRING *const *, const ASN1_UTF8STRING *const *) = (int (*)(const ASN1_UTF8STRING *const *, const ASN1_UTF8STRING *const *))(cmp);
  const ASN1_UTF8STRING *const * at = (const ASN1_UTF8STRING *const *)a;
  const ASN1_UTF8STRING *const * bt = (const ASN1_UTF8STRING *const *)b;
  return realcmp(at, bt);
}

c_proto extern void ASN1_TIME_free(ASN1_TIME * a);

c_proto ASN1_TIME * ASN1_TIME_adj(ASN1_TIME * s, time_t t, int offset_day, long offset_sec);

c_proto int ASN1_INTEGER_set_int64(ASN1_INTEGER * a, int64_t r);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto int ASN1_ENUMERATED_set(ASN1_ENUMERATED * a, long v);

c_proto void * ASN1_item_d2i_bio_ex(const ASN1_ITEM * it, BIO * in, void * pval, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ASN1_i2d_bio(i2d_of_void * i2d, BIO * out, const void * x);

c_proto ASN1_VALUE * ASN1_item_new_ex(const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i_ex(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto void EVP_MD_free(EVP_MD * md);

c_fwd struct stack_st_X509;

c_typedef int (*sk_X509_compfunc)(const X509 *const *, const X509 *const *);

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
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_sk_type(struct stack_st_X509 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_X509_compfunc_type(sk_X509_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_freefunc_type(sk_X509_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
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

c_fwd struct X509_name_entry_st;

c_typedef struct X509_name_entry_st X509_NAME_ENTRY;

c_fwd struct stack_st_X509_NAME_ENTRY;

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef void (*sk_X509_EXTENSION_freefunc)(X509_EXTENSION *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_EXTENSION_sk_type(const struct stack_st_X509_EXTENSION * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_EXTENSION_sk_type(struct stack_st_X509_EXTENSION * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_EXTENSION_freefunc_type(sk_X509_EXTENSION_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_fwd struct X509_req_info_st;

c_typedef struct X509_req_info_st X509_REQ_INFO;

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_fwd struct X509_crl_info_st;

c_typedef struct X509_crl_info_st X509_CRL_INFO;

c_typedef BIO * (*OSSL_HTTP_bio_cb_t)(BIO *, void *, int, int);

c_proto int i2d_PrivateKey_bio(BIO * bp, const EVP_PKEY * pkey);

c_proto extern X509 * X509_dup(const X509 * a);

c_proto extern X509_REQ * X509_REQ_dup(const X509_REQ * a);

c_proto int X509_ALGOR_set_md(X509_ALGOR * alg, const EVP_MD * md);

c_proto extern X509_ALGOR * X509_ALGOR_new(void);

c_proto extern void X509_EXTENSION_free(X509_EXTENSION * a);

c_proto extern void X509_free(X509 * a);

c_proto const ASN1_INTEGER * X509_get0_serialNumber(const X509 * x);

c_proto const X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto int X509_up_ref(X509 * x);

c_proto const struct stack_st_X509_EXTENSION * X509_get0_extensions(const X509 * x);

c_proto const X509_NAME * X509_REQ_get_subject_name(const X509_REQ * req);

c_proto EVP_PKEY * X509_REQ_get0_pubkey(const X509_REQ * req);

c_proto struct stack_st_X509_EXTENSION * X509_REQ_get_extensions(const X509_REQ * req);

c_proto struct stack_st_X509 * X509_chain_up_ref(struct stack_st_X509 * chain);

c_proto int X509_add_cert(struct stack_st_X509 * sk, const X509 * cert, int flags);

c_proto const X509_NAME_ENTRY * X509_NAME_get_entry(const X509_NAME * name, int loc);

c_proto struct stack_st_X509_EXTENSION * X509v3_add_ext(struct stack_st_X509_EXTENSION * * x, const X509_EXTENSION * ex, int loc);

c_proto struct stack_st_X509_EXTENSION * X509v3_add_extensions(struct stack_st_X509_EXTENSION * * target, const struct stack_st_X509_EXTENSION * exts);

c_proto void X509_PUBKEY_set0_public_key(X509_PUBKEY * pub, unsigned char * penc, int penclen);

c_struct otherName_st {
  ASN1_OBJECT * type_id;
  ASN1_TYPE * value;
};

c_typedef struct otherName_st OTHERNAME;

c_struct EDIPartyName_st {
  ASN1_STRING * nameAssigner;
  ASN1_STRING * partyName;
};

c_typedef struct EDIPartyName_st EDIPARTYNAME;

c_struct GENERAL_NAME_st {
  int type;
  union {
    char * ptr;
    OTHERNAME * otherName;
    ASN1_IA5STRING * rfc822Name;
    ASN1_IA5STRING * dNSName;
    ASN1_STRING * x400Address;
    X509_NAME * directoryName;
    EDIPARTYNAME * ediPartyName;
    ASN1_IA5STRING * uniformResourceIdentifier;
    ASN1_OCTET_STRING * iPAddress;
    ASN1_OBJECT * registeredID;
    ASN1_OCTET_STRING * ip;
    X509_NAME * dirn;
    ASN1_IA5STRING * ia5;
    ASN1_OBJECT * rid;
    ASN1_TYPE * other;
  } d;
};

c_typedef struct GENERAL_NAME_st GENERAL_NAME;

c_fwd struct stack_st_GENERAL_NAME;

c_typedef void (*sk_GENERAL_NAME_freefunc)(GENERAL_NAME *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_GENERAL_NAME_sk_type(const struct stack_st_GENERAL_NAME * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_GENERAL_NAME_sk_type(struct stack_st_GENERAL_NAME * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_GENERAL_NAME_freefunc_type(sk_GENERAL_NAME_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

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

c_fwd struct stack_st_POLICYINFO;

c_typedef struct stack_st_POLICYINFO CERTIFICATEPOLICIES;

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

c_proto extern void GENERAL_NAME_free(GENERAL_NAME * a);

c_proto void * X509V3_get_d2i(const struct stack_st_X509_EXTENSION * x, int nid, int * crit, int * idx);

c_proto X509_EXTENSION * X509V3_EXT_i2d(int ext_nid, int crit, void * ext_struc);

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

c_proto extern const ASN1_ITEM * CMS_EnvelopedData_it(void);

c_fwd struct ossl_crmf_encryptedvalue_st;

c_typedef struct ossl_crmf_encryptedvalue_st OSSL_CRMF_ENCRYPTEDVALUE;

c_fwd struct ossl_crmf_encryptedkey_st;

c_typedef struct ossl_crmf_encryptedkey_st OSSL_CRMF_ENCRYPTEDKEY;

c_fwd struct ossl_crmf_msg_st;

c_typedef struct ossl_crmf_msg_st OSSL_CRMF_MSG;

c_proto extern OSSL_CRMF_MSG * OSSL_CRMF_MSG_new(void);

c_proto extern void OSSL_CRMF_MSG_free(OSSL_CRMF_MSG * a);

c_proto extern OSSL_CRMF_MSG * OSSL_CRMF_MSG_dup(const OSSL_CRMF_MSG * a);

c_fwd struct stack_st_OSSL_CRMF_MSG;

c_pp "__attribute__((unused))"
c_fn static inline OSSL_CRMF_MSG * ossl_check_OSSL_CRMF_MSG_type(OSSL_CRMF_MSG * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_CRMF_MSG_sk_type(const struct stack_st_OSSL_CRMF_MSG * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OSSL_CRMF_MSG_sk_type(struct stack_st_OSSL_CRMF_MSG * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE;

c_fwd struct ossl_crmf_certid_st;

c_typedef struct ossl_crmf_certid_st OSSL_CRMF_CERTID;

c_proto extern void OSSL_CRMF_CERTID_free(OSSL_CRMF_CERTID * a);

c_proto extern OSSL_CRMF_CERTID * OSSL_CRMF_CERTID_dup(const OSSL_CRMF_CERTID * a);

c_fwd struct stack_st_OSSL_CRMF_CERTID;

c_typedef void (*sk_OSSL_CRMF_CERTID_freefunc)(OSSL_CRMF_CERTID *);

c_typedef OSSL_CRMF_CERTID * (*sk_OSSL_CRMF_CERTID_copyfunc)(const OSSL_CRMF_CERTID *);

c_fn static inline void sk_OSSL_CRMF_CERTID_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_CRMF_CERTID_freefunc freefunc = (sk_OSSL_CRMF_CERTID_freefunc)freefunc_arg;
  freefunc((OSSL_CRMF_CERTID *)ptr);
}

c_fn static inline void * sk_OSSL_CRMF_CERTID_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_CRMF_CERTID_copyfunc copyfunc = (sk_OSSL_CRMF_CERTID_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_CRMF_CERTID *)ptr);
}

c_fn static inline int sk_OSSL_CRMF_CERTID_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_CRMF_CERTID *const *, const OSSL_CRMF_CERTID *const *) = (int (*)(const OSSL_CRMF_CERTID *const *, const OSSL_CRMF_CERTID *const *))(cmp);
  const OSSL_CRMF_CERTID *const * at = (const OSSL_CRMF_CERTID *const *)a;
  const OSSL_CRMF_CERTID *const * bt = (const OSSL_CRMF_CERTID *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_CRMF_CERTID * ossl_check_OSSL_CRMF_CERTID_type(OSSL_CRMF_CERTID * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_CRMF_CERTID_sk_type(const struct stack_st_OSSL_CRMF_CERTID * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OSSL_CRMF_CERTID_sk_type(struct stack_st_OSSL_CRMF_CERTID * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct ossl_crmf_pkipublicationinfo_st;

c_typedef struct ossl_crmf_pkipublicationinfo_st OSSL_CRMF_PKIPUBLICATIONINFO;

c_fwd struct ossl_crmf_certtemplate_st;

c_typedef struct ossl_crmf_certtemplate_st OSSL_CRMF_CERTTEMPLATE;

c_typedef struct stack_st_OSSL_CRMF_MSG OSSL_CRMF_MSGS;

c_proto extern OSSL_CRMF_MSGS * OSSL_CRMF_MSGS_new(void);

c_proto int OSSL_CRMF_MSG_set1_regCtrl_oldCertID(OSSL_CRMF_MSG * msg, const OSSL_CRMF_CERTID * cid);

c_proto OSSL_CRMF_CERTID * OSSL_CRMF_CERTID_gen(const X509_NAME * issuer, const ASN1_INTEGER * serial);

c_proto int OSSL_CRMF_MSG_set0_validity(OSSL_CRMF_MSG * crm, ASN1_TIME * notBefore, ASN1_TIME * notAfter);

c_proto int OSSL_CRMF_MSG_set_certReqId(OSSL_CRMF_MSG * crm, int rid);

c_proto int OSSL_CRMF_MSG_set0_extensions(OSSL_CRMF_MSG * crm, X509_EXTENSIONS * exts);

c_proto int OSSL_CRMF_MSG_create_popo(int meth, OSSL_CRMF_MSG * crm, EVP_PKEY * pkey, const EVP_MD * digest, OSSL_LIB_CTX * libctx, const char * propq);

c_proto OSSL_CRMF_CERTTEMPLATE * OSSL_CRMF_MSG_get0_tmpl(const OSSL_CRMF_MSG * crm);

c_proto X509_PUBKEY * OSSL_CRMF_CERTTEMPLATE_get0_publicKey(const OSSL_CRMF_CERTTEMPLATE * tmpl);

c_proto int OSSL_CRMF_CERTTEMPLATE_fill(OSSL_CRMF_CERTTEMPLATE * tmpl, EVP_PKEY * pubkey, const X509_NAME * subject, const X509_NAME * issuer, const ASN1_INTEGER * serial);

c_proto X509 * OSSL_CRMF_ENCRYPTEDKEY_get1_encCert(const OSSL_CRMF_ENCRYPTEDKEY * ecert, OSSL_LIB_CTX * libctx, const char * propq, EVP_PKEY * pkey, unsigned int flags);

c_proto EVP_PKEY * OSSL_CRMF_ENCRYPTEDKEY_get1_pkey(const OSSL_CRMF_ENCRYPTEDKEY * encryptedKey, X509_STORE * ts, struct stack_st_X509 * extra, EVP_PKEY * pkey, X509 * cert, ASN1_OCTET_STRING * secret, OSSL_LIB_CTX * libctx, const char * propq);

c_proto OSSL_CRMF_ENCRYPTEDKEY * OSSL_CRMF_ENCRYPTEDKEY_init_envdata(CMS_EnvelopedData * envdata);

c_typedef int OSSL_CMP_severity;

c_typedef int (*OSSL_CMP_log_cb_t)(const char *, const char *, int, OSSL_CMP_severity, const char *);

c_typedef ASN1_BIT_STRING OSSL_CMP_PKIFAILUREINFO;

c_typedef ASN1_INTEGER OSSL_CMP_PKISTATUS;

c_fwd struct ossl_cmp_ctx_st;

c_typedef struct ossl_cmp_ctx_st OSSL_CMP_CTX;

c_fwd struct ossl_cmp_pkiheader_st;

c_typedef struct ossl_cmp_pkiheader_st OSSL_CMP_PKIHEADER;

c_fwd struct ossl_cmp_msg_st;

c_typedef struct ossl_cmp_msg_st OSSL_CMP_MSG;

c_proto extern int i2d_OSSL_CMP_MSG(const OSSL_CMP_MSG * a, unsigned char * * out);

c_proto extern const ASN1_ITEM * OSSL_CMP_MSG_it(void);

c_fwd struct ossl_cmp_certstatus_st;

c_typedef struct ossl_cmp_certstatus_st OSSL_CMP_CERTSTATUS;

c_fwd struct stack_st_OSSL_CMP_CERTSTATUS;

c_typedef void (*sk_OSSL_CMP_CERTSTATUS_freefunc)(OSSL_CMP_CERTSTATUS *);

c_typedef OSSL_CMP_CERTSTATUS * (*sk_OSSL_CMP_CERTSTATUS_copyfunc)(const OSSL_CMP_CERTSTATUS *);

c_fn static inline void sk_OSSL_CMP_CERTSTATUS_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_CMP_CERTSTATUS_freefunc freefunc = (sk_OSSL_CMP_CERTSTATUS_freefunc)freefunc_arg;
  freefunc((OSSL_CMP_CERTSTATUS *)ptr);
}

c_fn static inline void * sk_OSSL_CMP_CERTSTATUS_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_CMP_CERTSTATUS_copyfunc copyfunc = (sk_OSSL_CMP_CERTSTATUS_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_CMP_CERTSTATUS *)ptr);
}

c_fn static inline int sk_OSSL_CMP_CERTSTATUS_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_CMP_CERTSTATUS *const *, const OSSL_CMP_CERTSTATUS *const *) = (int (*)(const OSSL_CMP_CERTSTATUS *const *, const OSSL_CMP_CERTSTATUS *const *))(cmp);
  const OSSL_CMP_CERTSTATUS *const * at = (const OSSL_CMP_CERTSTATUS *const *)a;
  const OSSL_CMP_CERTSTATUS *const * bt = (const OSSL_CMP_CERTSTATUS *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_CMP_CERTSTATUS * ossl_check_OSSL_CMP_CERTSTATUS_type(OSSL_CMP_CERTSTATUS * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OSSL_CMP_CERTSTATUS_sk_type(struct stack_st_OSSL_CMP_CERTSTATUS * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct ossl_cmp_itav_st;

c_typedef struct ossl_cmp_itav_st OSSL_CMP_ITAV;

c_proto extern OSSL_CMP_ITAV * OSSL_CMP_ITAV_dup(const OSSL_CMP_ITAV * a);

c_fwd struct stack_st_OSSL_CMP_ITAV;

c_typedef void (*sk_OSSL_CMP_ITAV_freefunc)(OSSL_CMP_ITAV *);

c_typedef OSSL_CMP_ITAV * (*sk_OSSL_CMP_ITAV_copyfunc)(const OSSL_CMP_ITAV *);

c_fn static inline void sk_OSSL_CMP_ITAV_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_CMP_ITAV_freefunc freefunc = (sk_OSSL_CMP_ITAV_freefunc)freefunc_arg;
  freefunc((OSSL_CMP_ITAV *)ptr);
}

c_fn static inline void * sk_OSSL_CMP_ITAV_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_CMP_ITAV_copyfunc copyfunc = (sk_OSSL_CMP_ITAV_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_CMP_ITAV *)ptr);
}

c_fn static inline int sk_OSSL_CMP_ITAV_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_CMP_ITAV *const *, const OSSL_CMP_ITAV *const *) = (int (*)(const OSSL_CMP_ITAV *const *, const OSSL_CMP_ITAV *const *))(cmp);
  const OSSL_CMP_ITAV *const * at = (const OSSL_CMP_ITAV *const *)a;
  const OSSL_CMP_ITAV *const * bt = (const OSSL_CMP_ITAV *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_CMP_ITAV_sk_type(const struct stack_st_OSSL_CMP_ITAV * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_OSSL_CMP_CRLSTATUS;

c_typedef struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE OSSL_CMP_ATAVS;

c_fwd struct ossl_cmp_revrepcontent_st;

c_typedef struct ossl_cmp_revrepcontent_st OSSL_CMP_REVREPCONTENT;

c_fwd struct ossl_cmp_pkisi_st;

c_typedef struct ossl_cmp_pkisi_st OSSL_CMP_PKISI;

c_proto extern void OSSL_CMP_PKISI_free(OSSL_CMP_PKISI * a);

c_proto extern OSSL_CMP_PKISI * OSSL_CMP_PKISI_dup(const OSSL_CMP_PKISI * a);

c_fwd struct stack_st_OSSL_CMP_PKISI;

c_pp "__attribute__((unused))"
c_fn static inline OSSL_CMP_PKISI * ossl_check_OSSL_CMP_PKISI_type(OSSL_CMP_PKISI * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_CMP_PKISI_sk_type(const struct stack_st_OSSL_CMP_PKISI * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OSSL_CMP_PKISI_sk_type(struct stack_st_OSSL_CMP_PKISI * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct ossl_cmp_certrepmessage_st;

c_typedef struct ossl_cmp_certrepmessage_st OSSL_CMP_CERTREPMESSAGE;

c_fwd struct ossl_cmp_pollrep_st;

c_typedef struct ossl_cmp_pollrep_st OSSL_CMP_POLLREP;

c_fwd struct stack_st_OSSL_CMP_POLLREP;

c_typedef struct stack_st_OSSL_CMP_POLLREP OSSL_CMP_POLLREPCONTENT;

c_fwd struct ossl_cmp_certresponse_st;

c_typedef struct ossl_cmp_certresponse_st OSSL_CMP_CERTRESPONSE;

c_fwd struct stack_st_OSSL_CMP_CERTRESPONSE;

c_pp "__attribute__((unused))"
c_fn static inline OSSL_CMP_CERTRESPONSE * ossl_check_OSSL_CMP_CERTRESPONSE_type(OSSL_CMP_CERTRESPONSE * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_CMP_CERTRESPONSE_sk_type(const struct stack_st_OSSL_CMP_CERTRESPONSE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OSSL_CMP_CERTRESPONSE_sk_type(struct stack_st_OSSL_CMP_CERTRESPONSE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_typedef struct stack_st_ASN1_UTF8STRING OSSL_CMP_PKIFREETEXT;

c_proto int OSSL_CMP_ITAV_push0_stack_item(struct stack_st_OSSL_CMP_ITAV * * sk_p, OSSL_CMP_ITAV * itav);

c_proto void OSSL_CMP_ITAV_free(OSSL_CMP_ITAV * itav);

c_proto void OSSL_CMP_MSG_free(OSSL_CMP_MSG * msg);

c_proto int OSSL_CMP_CTX_get_option(const OSSL_CMP_CTX * ctx, int opt);

c_typedef OSSL_CMP_MSG * (*OSSL_CMP_transfer_cb_t)(OSSL_CMP_CTX *, const OSSL_CMP_MSG *);

c_proto int OSSL_CMP_CTX_set0_newPkey(OSSL_CMP_CTX * ctx, int priv, EVP_PKEY * pkey);

c_proto EVP_PKEY * OSSL_CMP_CTX_get0_newPkey(const OSSL_CMP_CTX * ctx, int priv);

c_proto int OSSL_CMP_CTX_reqExtensions_have_SAN(OSSL_CMP_CTX * ctx);

c_typedef int (*OSSL_CMP_certConf_cb_t)(OSSL_CMP_CTX *, X509 *, int, const char * *);

c_proto OSSL_CMP_PKISI * OSSL_CMP_STATUSINFO_new(int status, int fail_info, const char * text);

c_proto int OSSL_CMP_MSG_get_bodytype(const OSSL_CMP_MSG * msg);

c_proto OSSL_CRMF_MSG * OSSL_CMP_CTX_setup_CRM(OSSL_CMP_CTX * ctx, int for_KUR, int rid);

c_proto OSSL_CMP_MSG * d2i_OSSL_CMP_MSG_bio(BIO * bio, OSSL_CMP_MSG * * msg);

c_proto int i2d_OSSL_CMP_MSG_bio(BIO * bio, const OSSL_CMP_MSG * msg);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto const char * ERR_lib_error_string(unsigned long e);

c_proto const char * ERR_reason_error_string(unsigned long e);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_struct X509_name_entry_st {
  ASN1_OBJECT * object;
  ASN1_STRING * value;
  int set;
  int size;
};

c_struct X509_name_st {
  struct stack_st_X509_NAME_ENTRY * entries;
  int modified;
  BUF_MEM * bytes;
  unsigned char * canon_enc;
  int canon_enclen;
  uint64_t canon_hash;
};

c_struct X509_req_info_st {
  ASN1_ENCODING enc;
  ASN1_INTEGER * version;
  X509_NAME * subject;
  X509_PUBKEY * pubkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
};

c_struct X509_req_st {
  X509_REQ_INFO req_info;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING * signature;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  ASN1_OCTET_STRING * distinguishing_id;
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

c_proto ASN1_OCTET_STRING * ossl_x509_digest_sig_ex(const X509 * cert, EVP_MD * * md_used, int * md_is_fallback, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_x509_add_certs_new(struct stack_st_X509 * * p_sk, const struct stack_st_X509 * certs, int flags);

c_struct ossl_cmp_ctx_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  OSSL_CMP_log_cb_t log_cb;
  OSSL_CMP_severity log_verbosity;
  OSSL_CMP_transfer_cb_t transfer_cb;
  void * transfer_cb_arg;
  OSSL_HTTP_REQ_CTX * http_ctx;
  char * serverPath;
  char * server;
  int serverPort;
  char * proxy;
  char * no_proxy;
  int keep_alive;
  int msg_timeout;
  int total_timeout;
  int tls_used;
  time_t end_time;
  OSSL_HTTP_bio_cb_t http_cb;
  void * http_cb_arg;
  int unprotectedErrors;
  int nonmatchedErrorNonces;
  int noCacheExtraCerts;
  X509 * srvCert;
  X509 * validatedPeerCert;
  X509_NAME * expected_sender;
  X509_STORE * trusted;
  struct stack_st_X509 * untrusted;
  int ignore_keyusage;
  int permitTAInExtraCertsForIR;
  int unprotectedSend;
  X509 * cert;
  struct stack_st_X509 * chain;
  EVP_PKEY * pkey;
  ASN1_OCTET_STRING * referenceValue;
  ASN1_OCTET_STRING * secretValue;
  size_t pbm_slen;
  EVP_MD * pbm_owf;
  int pbm_itercnt;
  int pbm_mac;
  X509_NAME * recipient;
  EVP_MD * digest;
  ASN1_OCTET_STRING * transactionID;
  ASN1_OCTET_STRING * senderNonce;
  ASN1_OCTET_STRING * recipNonce;
  ASN1_OCTET_STRING * first_senderNonce;
  ASN1_UTF8STRING * freeText;
  struct stack_st_OSSL_CMP_ITAV * geninfo_ITAVs;
  int implicitConfirm;
  int disableConfirm;
  struct stack_st_X509 * extraCertsOut;
  EVP_PKEY * newPkey;
  int newPkey_priv;
  X509_NAME * issuer;
  ASN1_INTEGER * serialNumber;
  int days;
  X509_NAME * subjectName;
  struct stack_st_GENERAL_NAME * subjectAltNames;
  int SubjectAltName_nodefault;
  int setSubjectAltNameCritical;
  X509_EXTENSIONS * reqExtensions;
  CERTIFICATEPOLICIES * policies;
  int setPoliciesCritical;
  int popoMethod;
  X509 * oldCert;
  X509_REQ * p10CSR;
  int revocationReason;
  struct stack_st_OSSL_CMP_ITAV * genm_ITAVs;
  int status;
  OSSL_CMP_PKIFREETEXT * statusString;
  int failInfoCode;
  X509 * newCert;
  struct stack_st_X509 * newChain;
  struct stack_st_X509 * caPubs;
  struct stack_st_X509 * extraCertsIn;
  OSSL_CMP_certConf_cb_t certConf_cb;
  void * certConf_cb_arg;
};

c_struct ossl_cmp_revanncontent_st {
  ASN1_INTEGER * status;
  OSSL_CRMF_CERTID * certId;
  ASN1_GENERALIZEDTIME * willBeRevokedAt;
  ASN1_GENERALIZEDTIME * badSinceDate;
  X509_EXTENSIONS * crlDetails;
};

c_typedef struct ossl_cmp_revanncontent_st OSSL_CMP_REVANNCONTENT;

c_struct ossl_cmp_cakeyupdanncontent_st {
  X509 * oldWithNew;
  X509 * newWithOld;
  X509 * newWithNew;
};

c_typedef struct ossl_cmp_cakeyupdanncontent_st OSSL_CMP_CAKEYUPDANNCONTENT;

c_fwd struct ossl_cmp_rootcakeyupdate_st;

c_typedef struct ossl_cmp_rootcakeyupdate_st OSSL_CMP_ROOTCAKEYUPDATE;

c_fwd struct ossl_cmp_certreqtemplate_st;

c_typedef struct ossl_cmp_certreqtemplate_st OSSL_CMP_CERTREQTEMPLATE;

c_fwd struct stack_st_OSSL_CMP_MSG;

c_typedef struct stack_st_OSSL_CMP_MSG OSSL_CMP_MSGS;

c_struct ossl_cmp_itav_st {
  ASN1_OBJECT * infoType;
  union {
    char * ptr;
    X509 * caProtEncCert;
    struct stack_st_X509_ALGOR * signKeyPairTypes;
    struct stack_st_X509_ALGOR * encKeyPairTypes;
    X509_ALGOR * preferredSymmAlg;
    OSSL_CMP_CAKEYUPDANNCONTENT * caKeyUpdateInfo;
    X509_CRL * currentCRL;
    struct stack_st_ASN1_OBJECT * unsupportedOIDs;
    ASN1_OBJECT * keyPairParamReq;
    X509_ALGOR * keyPairParamRep;
    OSSL_CRMF_ENCRYPTEDVALUE * revPassphrase;
    ASN1_NULL * implicitConfirm;
    ASN1_GENERALIZEDTIME * confirmWaitTime;
    OSSL_CMP_MSGS * origPKIMessage;
    struct stack_st_ASN1_UTF8STRING * suppLangTagsValue;
    struct stack_st_ASN1_UTF8STRING * certProfile;
    struct stack_st_X509 * caCerts;
    X509 * rootCaCert;
    OSSL_CMP_ROOTCAKEYUPDATE * rootCaKeyUpdate;
    OSSL_CMP_CERTREQTEMPLATE * certReqTemplate;
    struct stack_st_OSSL_CMP_CRLSTATUS * crlStatusList;
    struct stack_st_X509_CRL * crls;
    ASN1_TYPE * other;
  } infoValue;
};

c_struct ossl_cmp_certorenccert_st {
  int type;
  union {
    X509 * certificate;
    OSSL_CRMF_ENCRYPTEDKEY * encryptedCert;
  } value;
};

c_typedef struct ossl_cmp_certorenccert_st OSSL_CMP_CERTORENCCERT;

c_struct ossl_cmp_certifiedkeypair_st {
  OSSL_CMP_CERTORENCCERT * certOrEncCert;
  OSSL_CRMF_ENCRYPTEDKEY * privateKey;
  OSSL_CRMF_PKIPUBLICATIONINFO * publicationInfo;
};

c_typedef struct ossl_cmp_certifiedkeypair_st OSSL_CMP_CERTIFIEDKEYPAIR;

c_proto extern OSSL_CMP_CERTIFIEDKEYPAIR * OSSL_CMP_CERTIFIEDKEYPAIR_new(void);

c_struct ossl_cmp_pkisi_st {
  OSSL_CMP_PKISTATUS * status;
  OSSL_CMP_PKIFREETEXT * statusString;
  OSSL_CMP_PKIFAILUREINFO * failInfo;
};

c_struct ossl_cmp_revdetails_st {
  OSSL_CRMF_CERTTEMPLATE * certDetails;
  X509_EXTENSIONS * crlEntryDetails;
};

c_typedef struct ossl_cmp_revdetails_st OSSL_CMP_REVDETAILS;

c_proto extern OSSL_CMP_REVDETAILS * OSSL_CMP_REVDETAILS_new(void);

c_proto extern void OSSL_CMP_REVDETAILS_free(OSSL_CMP_REVDETAILS * a);

c_fwd struct stack_st_OSSL_CMP_REVDETAILS;

c_typedef void (*sk_OSSL_CMP_REVDETAILS_freefunc)(OSSL_CMP_REVDETAILS *);

c_typedef OSSL_CMP_REVDETAILS * (*sk_OSSL_CMP_REVDETAILS_copyfunc)(const OSSL_CMP_REVDETAILS *);

c_fn static inline void sk_OSSL_CMP_REVDETAILS_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_CMP_REVDETAILS_freefunc freefunc = (sk_OSSL_CMP_REVDETAILS_freefunc)freefunc_arg;
  freefunc((OSSL_CMP_REVDETAILS *)ptr);
}

c_fn static inline void * sk_OSSL_CMP_REVDETAILS_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_CMP_REVDETAILS_copyfunc copyfunc = (sk_OSSL_CMP_REVDETAILS_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_CMP_REVDETAILS *)ptr);
}

c_fn static inline int sk_OSSL_CMP_REVDETAILS_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_CMP_REVDETAILS *const *, const OSSL_CMP_REVDETAILS *const *) = (int (*)(const OSSL_CMP_REVDETAILS *const *, const OSSL_CMP_REVDETAILS *const *))(cmp);
  const OSSL_CMP_REVDETAILS *const * at = (const OSSL_CMP_REVDETAILS *const *)a;
  const OSSL_CMP_REVDETAILS *const * bt = (const OSSL_CMP_REVDETAILS *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_CMP_REVDETAILS * sk_OSSL_CMP_REVDETAILS_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_CMP_REVDETAILS_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_CMP_REVDETAILS_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_CMP_REVDETAILS_copyfunc_thunk);
  return (struct stack_st_OSSL_CMP_REVDETAILS *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_CMP_REVDETAILS_push(struct stack_st_OSSL_CMP_REVDETAILS * sk, OSSL_CMP_REVDETAILS * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_struct ossl_cmp_revrepcontent_st {
  struct stack_st_OSSL_CMP_PKISI * status;
  struct stack_st_OSSL_CRMF_CERTID * revCerts;
  struct stack_st_X509_CRL * crls;
};

c_proto extern OSSL_CMP_REVREPCONTENT * OSSL_CMP_REVREPCONTENT_new(void);

c_fwd struct stack_st_OSSL_CMP_CERTIFIEDKEYPAIR;

c_struct ossl_cmp_keyrecrepcontent_st {
  OSSL_CMP_PKISI * status;
  X509 * newSigCert;
  struct stack_st_X509 * caCerts;
  struct stack_st_OSSL_CMP_CERTIFIEDKEYPAIR * keyPairHist;
};

c_typedef struct ossl_cmp_keyrecrepcontent_st OSSL_CMP_KEYRECREPCONTENT;

c_struct ossl_cmp_errormsgcontent_st {
  OSSL_CMP_PKISI * pKIStatusInfo;
  ASN1_INTEGER * errorCode;
  OSSL_CMP_PKIFREETEXT * errorDetails;
};

c_typedef struct ossl_cmp_errormsgcontent_st OSSL_CMP_ERRORMSGCONTENT;

c_proto extern OSSL_CMP_ERRORMSGCONTENT * OSSL_CMP_ERRORMSGCONTENT_new(void);

c_struct ossl_cmp_certstatus_st {
  ASN1_OCTET_STRING * certHash;
  ASN1_INTEGER * certReqId;
  OSSL_CMP_PKISI * statusInfo;
  X509_ALGOR * hashAlg;
};

c_proto extern OSSL_CMP_CERTSTATUS * OSSL_CMP_CERTSTATUS_new(void);

c_proto extern void OSSL_CMP_CERTSTATUS_free(OSSL_CMP_CERTSTATUS * a);

c_typedef struct stack_st_OSSL_CMP_CERTSTATUS OSSL_CMP_CERTCONFIRMCONTENT;

c_struct ossl_cmp_certresponse_st {
  ASN1_INTEGER * certReqId;
  OSSL_CMP_PKISI * status;
  OSSL_CMP_CERTIFIEDKEYPAIR * certifiedKeyPair;
  ASN1_OCTET_STRING * rspInfo;
};

c_proto extern OSSL_CMP_CERTRESPONSE * OSSL_CMP_CERTRESPONSE_new(void);

c_proto extern void OSSL_CMP_CERTRESPONSE_free(OSSL_CMP_CERTRESPONSE * a);

c_struct ossl_cmp_certrepmessage_st {
  struct stack_st_X509 * caPubs;
  struct stack_st_OSSL_CMP_CERTRESPONSE * response;
};

c_proto extern OSSL_CMP_CERTREPMESSAGE * OSSL_CMP_CERTREPMESSAGE_new(void);

c_struct ossl_cmp_pollreq_st {
  ASN1_INTEGER * certReqId;
};

c_typedef struct ossl_cmp_pollreq_st OSSL_CMP_POLLREQ;

c_proto extern OSSL_CMP_POLLREQ * OSSL_CMP_POLLREQ_new(void);

c_proto extern void OSSL_CMP_POLLREQ_free(OSSL_CMP_POLLREQ * a);

c_fwd struct stack_st_OSSL_CMP_POLLREQ;

c_typedef void (*sk_OSSL_CMP_POLLREQ_freefunc)(OSSL_CMP_POLLREQ *);

c_typedef OSSL_CMP_POLLREQ * (*sk_OSSL_CMP_POLLREQ_copyfunc)(const OSSL_CMP_POLLREQ *);

c_fn static inline void sk_OSSL_CMP_POLLREQ_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_CMP_POLLREQ_freefunc freefunc = (sk_OSSL_CMP_POLLREQ_freefunc)freefunc_arg;
  freefunc((OSSL_CMP_POLLREQ *)ptr);
}

c_fn static inline void * sk_OSSL_CMP_POLLREQ_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_CMP_POLLREQ_copyfunc copyfunc = (sk_OSSL_CMP_POLLREQ_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_CMP_POLLREQ *)ptr);
}

c_fn static inline int sk_OSSL_CMP_POLLREQ_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_CMP_POLLREQ *const *, const OSSL_CMP_POLLREQ *const *) = (int (*)(const OSSL_CMP_POLLREQ *const *, const OSSL_CMP_POLLREQ *const *))(cmp);
  const OSSL_CMP_POLLREQ *const * at = (const OSSL_CMP_POLLREQ *const *)a;
  const OSSL_CMP_POLLREQ *const * bt = (const OSSL_CMP_POLLREQ *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_CMP_POLLREQ * sk_OSSL_CMP_POLLREQ_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_CMP_POLLREQ_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_CMP_POLLREQ_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_CMP_POLLREQ_copyfunc_thunk);
  return (struct stack_st_OSSL_CMP_POLLREQ *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_CMP_POLLREQ_push(struct stack_st_OSSL_CMP_POLLREQ * sk, OSSL_CMP_POLLREQ * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_typedef struct stack_st_OSSL_CMP_POLLREQ OSSL_CMP_POLLREQCONTENT;

c_struct ossl_cmp_pollrep_st {
  ASN1_INTEGER * certReqId;
  ASN1_INTEGER * checkAfter;
  OSSL_CMP_PKIFREETEXT * reason;
};

c_proto extern OSSL_CMP_POLLREP * OSSL_CMP_POLLREP_new(void);

c_typedef void (*sk_OSSL_CMP_POLLREP_freefunc)(OSSL_CMP_POLLREP *);

c_typedef OSSL_CMP_POLLREP * (*sk_OSSL_CMP_POLLREP_copyfunc)(const OSSL_CMP_POLLREP *);

c_fn static inline void sk_OSSL_CMP_POLLREP_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_CMP_POLLREP_freefunc freefunc = (sk_OSSL_CMP_POLLREP_freefunc)freefunc_arg;
  freefunc((OSSL_CMP_POLLREP *)ptr);
}

c_fn static inline void * sk_OSSL_CMP_POLLREP_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_CMP_POLLREP_copyfunc copyfunc = (sk_OSSL_CMP_POLLREP_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_CMP_POLLREP *)ptr);
}

c_fn static inline int sk_OSSL_CMP_POLLREP_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_CMP_POLLREP *const *, const OSSL_CMP_POLLREP *const *) = (int (*)(const OSSL_CMP_POLLREP *const *, const OSSL_CMP_POLLREP *const *))(cmp);
  const OSSL_CMP_POLLREP *const * at = (const OSSL_CMP_POLLREP *const *)a;
  const OSSL_CMP_POLLREP *const * bt = (const OSSL_CMP_POLLREP *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_CMP_POLLREP_num(const struct stack_st_OSSL_CMP_POLLREP * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_CMP_POLLREP * sk_OSSL_CMP_POLLREP_value(const struct stack_st_OSSL_CMP_POLLREP * sk, int idx) {
  return (OSSL_CMP_POLLREP *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_CMP_POLLREP * sk_OSSL_CMP_POLLREP_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_CMP_POLLREP_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_CMP_POLLREP_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_CMP_POLLREP_copyfunc_thunk);
  return (struct stack_st_OSSL_CMP_POLLREP *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_CMP_POLLREP_push(struct stack_st_OSSL_CMP_POLLREP * sk, OSSL_CMP_POLLREP * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_struct ossl_cmp_pkiheader_st {
  ASN1_INTEGER * pvno;
  GENERAL_NAME * sender;
  GENERAL_NAME * recipient;
  ASN1_GENERALIZEDTIME * messageTime;
  X509_ALGOR * protectionAlg;
  ASN1_OCTET_STRING * senderKID;
  ASN1_OCTET_STRING * recipKID;
  ASN1_OCTET_STRING * transactionID;
  ASN1_OCTET_STRING * senderNonce;
  ASN1_OCTET_STRING * recipNonce;
  OSSL_CMP_PKIFREETEXT * freeText;
  struct stack_st_OSSL_CMP_ITAV * generalInfo;
};

c_fwd struct stack_st_OSSL_CMP_CHALLENGE;

c_typedef struct stack_st_OSSL_CMP_CHALLENGE OSSL_CMP_POPODECKEYCHALLCONTENT;

c_typedef struct stack_st_ASN1_INTEGER OSSL_CMP_POPODECKEYRESPCONTENT;

c_typedef struct stack_st_OSSL_CMP_REVDETAILS OSSL_CMP_REVREQCONTENT;

c_typedef struct stack_st_X509_CRL OSSL_CMP_CRLANNCONTENT;

c_typedef struct stack_st_OSSL_CMP_ITAV OSSL_CMP_GENMSGCONTENT;

c_typedef struct stack_st_OSSL_CMP_ITAV OSSL_CMP_GENREPCONTENT;

c_struct ossl_cmp_pkibody_st {
  int type;
  union {
    OSSL_CRMF_MSGS * ir;
    OSSL_CMP_CERTREPMESSAGE * ip;
    OSSL_CRMF_MSGS * cr;
    OSSL_CMP_CERTREPMESSAGE * cp;
    X509_REQ * p10cr;
    OSSL_CMP_POPODECKEYCHALLCONTENT * popdecc;
    OSSL_CMP_POPODECKEYRESPCONTENT * popdecr;
    OSSL_CRMF_MSGS * kur;
    OSSL_CMP_CERTREPMESSAGE * kup;
    OSSL_CRMF_MSGS * krr;
    OSSL_CMP_KEYRECREPCONTENT * krp;
    OSSL_CMP_REVREQCONTENT * rr;
    OSSL_CMP_REVREPCONTENT * rp;
    OSSL_CRMF_MSGS * ccr;
    OSSL_CMP_CERTREPMESSAGE * ccp;
    OSSL_CMP_CAKEYUPDANNCONTENT * ckuann;
    X509 * cann;
    OSSL_CMP_REVANNCONTENT * rann;
    OSSL_CMP_CRLANNCONTENT * crlann;
    ASN1_TYPE * pkiconf;
    OSSL_CMP_MSGS * nested;
    OSSL_CMP_GENMSGCONTENT * genm;
    OSSL_CMP_GENREPCONTENT * genp;
    OSSL_CMP_ERRORMSGCONTENT * error;
    OSSL_CMP_CERTCONFIRMCONTENT * certConf;
    OSSL_CMP_POLLREQCONTENT * pollReq;
    OSSL_CMP_POLLREPCONTENT * pollRep;
  } value;
};

c_typedef struct ossl_cmp_pkibody_st OSSL_CMP_PKIBODY;

c_struct ossl_cmp_msg_st {
  OSSL_CMP_PKIHEADER * header;
  OSSL_CMP_PKIBODY * body;
  ASN1_BIT_STRING * protection;
  struct stack_st_X509 * extraCerts;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_proto OSSL_CMP_MSG * OSSL_CMP_MSG_new(OSSL_LIB_CTX * libctx, const char * propq);

c_struct ossl_cmp_rootcakeyupdate_st {
  X509 * newWithNew;
  X509 * newWithOld;
  X509 * oldWithNew;
};

c_struct ossl_cmp_certreqtemplate_st {
  OSSL_CRMF_CERTTEMPLATE * certTemplate;
  OSSL_CMP_ATAVS * keySpec;
};

c_proto int ossl_cmp_asn1_get_int(const ASN1_INTEGER * a);

c_proto int ossl_cmp_sk_ASN1_UTF8STRING_push_str(struct stack_st_ASN1_UTF8STRING * sk, const char * text, size_t len);

c_proto int ossl_cmp_asn1_octet_string_set1(ASN1_OCTET_STRING * * tgt, const ASN1_OCTET_STRING * src);

c_proto EVP_PKEY * ossl_cmp_ctx_get0_newPubkey(const OSSL_CMP_CTX * ctx);

c_proto int ossl_cmp_pkisi_get_status(const OSSL_CMP_PKISI * si);

c_proto int ossl_cmp_hdr_set_pvno(OSSL_CMP_PKIHEADER * hdr, int pvno);

c_proto int ossl_cmp_hdr_generalInfo_push1_items(OSSL_CMP_PKIHEADER * hdr, const struct stack_st_OSSL_CMP_ITAV * itavs);

c_proto int ossl_cmp_hdr_set_implicitConfirm(OSSL_CMP_PKIHEADER * hdr);

c_proto int ossl_cmp_hdr_set_transactionID(OSSL_CMP_CTX * ctx, OSSL_CMP_PKIHEADER * hdr);

c_proto int ossl_cmp_hdr_init(OSSL_CMP_CTX * ctx, OSSL_CMP_PKIHEADER * hdr);

c_proto int ossl_cmp_msg_set0_libctx(OSSL_CMP_MSG * msg, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_cmp_msg_set_bodytype(OSSL_CMP_MSG * msg, int type);

c_proto OSSL_CMP_MSG * ossl_cmp_msg_create(OSSL_CMP_CTX * ctx, int bodytype);

c_proto int ossl_cmp_msg_gen_push0_ITAV(OSSL_CMP_MSG * msg, OSSL_CMP_ITAV * itav);

c_proto int ossl_cmp_msg_gen_push1_ITAVs(OSSL_CMP_MSG * msg, const struct stack_st_OSSL_CMP_ITAV * itavs);

c_proto int ossl_cmp_certstatus_set0_certHash(OSSL_CMP_CERTSTATUS * certStatus, ASN1_OCTET_STRING * hash);

c_proto void ossl_cmp_set_own_chain(OSSL_CMP_CTX * ctx);

c_proto int ossl_cmp_msg_protect(OSSL_CMP_CTX * ctx, OSSL_CMP_MSG * msg);

c_proto CMS_EnvelopedData * ossl_cms_sign_encrypt(BIO * data, X509 * sign_cert, struct stack_st_X509 * certs, EVP_PKEY * sign_key, unsigned int sign_flags, struct stack_st_X509 * enc_recip, const EVP_CIPHER * cipher, unsigned int enc_flags, OSSL_LIB_CTX * libctx, const char * propq);

c_fn OSSL_CMP_MSG * OSSL_CMP_MSG_new(OSSL_LIB_CTX * libctx, const char * propq) {
  OSSL_CMP_MSG * msg = ((void *)0);
  msg = (OSSL_CMP_MSG *)ASN1_item_new_ex((OSSL_CMP_MSG_it()), libctx, propq);
  if (!ossl_cmp_msg_set0_libctx(msg, libctx, propq)) {
    OSSL_CMP_MSG_free(msg);
    msg = ((void *)0);
  }
  return msg;
}

c_fn void OSSL_CMP_MSG_free(OSSL_CMP_MSG * msg) {
  ASN1_item_free((ASN1_VALUE *)msg, (OSSL_CMP_MSG_it()));
}

c_fn int ossl_cmp_msg_set0_libctx(OSSL_CMP_MSG * msg, OSSL_LIB_CTX * libctx, const char * propq) {
  if (msg != ((void *)0)) {
    msg->libctx = libctx;
    CRYPTO_free(msg->propq, "crypto/cmp/cmp_msg.c", 46);
    msg->propq = ((void *)0);
    if (propq != ((void *)0)) {
      msg->propq = CRYPTO_strdup(propq, "crypto/cmp/cmp_msg.c", 49);
      if (msg->propq == ((void *)0))
        return 0;
    }
  }
  return 1;
}

c_fn OSSL_CMP_PKIHEADER * OSSL_CMP_MSG_get0_header(const OSSL_CMP_MSG * msg) {
  if (msg == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 60, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return msg->header;
}

c_fn const char * ossl_cmp_bodytype_to_string(int type) {
  static const char *const type_names[27] = {
    "IR", "IP", "CR", "CP", "P10CR", "POPDECC", "POPDECR", "KUR",
    "KUP", "KRR", "KRP", "RR", "RP", "CCR", "CCP", "CKUANN",
    "CANN", "RANN", "CRLANN", "PKICONF", "NESTED", "GENM", "GENP", "ERROR",
    "CERTCONF", "POLLREQ", "POLLREP"
  };
  if (type < 0 || type > 26)
    return "illegal body type";
  return type_names[type];
}

c_fn int ossl_cmp_msg_set_bodytype(OSSL_CMP_MSG * msg, int type) {
  if (!__builtin_expect(!!((msg != ((void *)0) && msg->body != ((void *)0)) != 0), 1))
    return 0;
  msg->body->type = type;
  return 1;
}

c_fn int OSSL_CMP_MSG_get_bodytype(const OSSL_CMP_MSG * msg) {
  if (!__builtin_expect(!!((msg != ((void *)0) && msg->body != ((void *)0)) != 0), 1))
    return -1;
  return msg->body->type;
}

c_fn X509_PUBKEY * OSSL_CMP_MSG_get0_certreq_publickey(const OSSL_CMP_MSG * msg) {
  const OSSL_CRMF_MSGS * reqs;
  const OSSL_CRMF_MSG * crm;
  const OSSL_CRMF_CERTTEMPLATE * tmpl;
  X509_PUBKEY * pubkey;
  switch (OSSL_CMP_MSG_get_bodytype(msg)) {
  case 0:
  case 2:
  case 7:
    reqs = msg->body->value.ir;
  if ((crm = ((OSSL_CRMF_MSG *)OPENSSL_sk_value(ossl_check_const_OSSL_CRMF_MSG_sk_type(reqs), (0)))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 133, __func__), ERR_set_error)((58), (157), ((void *)0));
    return ((void *)0);
  }
  if ((tmpl = OSSL_CRMF_MSG_get0_tmpl(crm)) == ((void *)0) || (pubkey = OSSL_CRMF_CERTTEMPLATE_get0_publicKey(tmpl)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 138, __func__), ERR_set_error)((58), (118), ((void *)0));
    return ((void *)0);
  }
  return pubkey;
  default:
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 143, __func__), ERR_set_error)((58), (133), ((void *)0));
  return ((void *)0);
  }
}

c_fn static int add1_extension(X509_EXTENSIONS * * pexts, int nid, int crit, void * ex) {
  X509_EXTENSION * ext;
  int res;
  if (!__builtin_expect(!!((pexts != ((void *)0)) != 0), 1))
    return 0;
  if ((ext = X509V3_EXT_i2d(nid, crit, ex)) == ((void *)0))
    return 0;
  res = X509v3_add_ext(pexts, ext, 0) != ((void *)0);
  X509_EXTENSION_free(ext);
  return res;
}

c_fn static int add_crl_reason_extension(X509_EXTENSIONS * * pexts, int reason_code) {
  ASN1_ENUMERATED * val = ASN1_ENUMERATED_new();
  int res = 0;
  if (val != ((void *)0) && ASN1_ENUMERATED_set(val, reason_code))
    res = add1_extension(pexts, 141, 0, val);
  ASN1_ENUMERATED_free(val);
  return res;
}

c_fn OSSL_CMP_MSG * ossl_cmp_msg_create(OSSL_CMP_CTX * ctx, int bodytype) {
  OSSL_CMP_MSG * msg = ((void *)0);
  if (!__builtin_expect(!!((ctx != ((void *)0)) != 0), 1))
    return ((void *)0);
  if ((msg = OSSL_CMP_MSG_new(ctx->libctx, ctx->propq)) == ((void *)0))
    return ((void *)0);
  if (!ossl_cmp_hdr_init(ctx, msg->header) || !ossl_cmp_msg_set_bodytype(msg, bodytype))
    goto err;
  if (ctx->geninfo_ITAVs != ((void *)0) && !ossl_cmp_hdr_generalInfo_push1_items(msg->header, ctx->geninfo_ITAVs))
    goto err;
  switch (bodytype) {
  case 0:
  case 2:
  case 7:
    if ((msg->body->value.ir = OSSL_CRMF_MSGS_new()) == ((void *)0))
      goto err;
  return msg;
  case 4:
    if (ctx->p10CSR == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 204, __func__), ERR_set_error)((58), (121), ((void *)0));
      goto err;
    }
  if ((msg->body->value.p10cr = X509_REQ_dup(ctx->p10CSR)) == ((void *)0))
    goto err;
  return msg;
  case 1:
  case 3:
  case 8:
    if ((msg->body->value.ip = OSSL_CMP_CERTREPMESSAGE_new()) == ((void *)0))
      goto err;
  return msg;
  case 11:
    if ((msg->body->value.rr = sk_OSSL_CMP_REVDETAILS_new_null()) == ((void *)0))
      goto err;
  return msg;
  case 12:
    if ((msg->body->value.rp = OSSL_CMP_REVREPCONTENT_new()) == ((void *)0))
      goto err;
  return msg;
  case 24:
    if ((msg->body->value.certConf = ((struct stack_st_OSSL_CMP_CERTSTATUS *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_OSSL_CMP_CERTSTATUS_cmpfunc_thunk), sk_OSSL_CMP_CERTSTATUS_copyfunc_thunk), sk_OSSL_CMP_CERTSTATUS_freefunc_thunk))) == ((void *)0))
      goto err;
  return msg;
  case 19:
    if ((msg->body->value.pkiconf = ASN1_TYPE_new()) == ((void *)0))
      goto err;
  ASN1_TYPE_set(msg->body->value.pkiconf, 5, ((void *)0));
  return msg;
  case 25:
    if ((msg->body->value.pollReq = sk_OSSL_CMP_POLLREQ_new_null()) == ((void *)0))
      goto err;
  return msg;
  case 26:
    if ((msg->body->value.pollRep = sk_OSSL_CMP_POLLREP_new_null()) == ((void *)0))
      goto err;
  return msg;
  case 21:
  case 22:
    if ((msg->body->value.genm = ((struct stack_st_OSSL_CMP_ITAV *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_OSSL_CMP_ITAV_cmpfunc_thunk), sk_OSSL_CMP_ITAV_copyfunc_thunk), sk_OSSL_CMP_ITAV_freefunc_thunk))) == ((void *)0))
      goto err;
  return msg;
  case 23:
    if ((msg->body->value.error = OSSL_CMP_ERRORMSGCONTENT_new()) == ((void *)0))
      goto err;
  return msg;
  default:
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 258, __func__), ERR_set_error)((58), (133), ((void *)0));
  goto err;
  }
  err:
  OSSL_CMP_MSG_free(msg);
  return ((void *)0);
}

c_fn static const X509_NAME * determine_subj(OSSL_CMP_CTX * ctx, int for_KUR, const X509_NAME * ref_subj) {
  if (ctx->subjectName != ((void *)0))
    return (X509_NAME_get_entry(ctx->subjectName, 0) == ((void *)0)) ? ((void *)0) : ctx->subjectName;
  if (ctx->p10CSR != ((void *)0))
    return X509_REQ_get_subject_name(ctx->p10CSR);
  if (for_KUR || !(OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type((ctx)->subjectAltNames)) > 0 || OSSL_CMP_CTX_reqExtensions_have_SAN(ctx) == 1))
    return ref_subj;
  return ((void *)0);
}

c_fn OSSL_CRMF_MSG * OSSL_CMP_CTX_setup_CRM(OSSL_CMP_CTX * ctx, int for_KUR, int rid) {
  OSSL_CRMF_MSG * crm = ((void *)0);
  int central_keygen = OSSL_CMP_CTX_get_option(ctx, 24) == -1;
  X509 * refcert = ctx->oldCert != ((void *)0) ? ctx->oldCert : ctx->cert;
  EVP_PKEY * rkey = ossl_cmp_ctx_get0_newPubkey(ctx);
  struct stack_st_GENERAL_NAME * default_sans = ((void *)0);
  const X509_NAME * ref_subj = refcert != ((void *)0) ? X509_get_subject_name(refcert) : ((void *)0);
  const X509_NAME * subject = determine_subj(ctx, for_KUR, ref_subj);
  const X509_NAME * issuer = ctx->issuer != ((void *)0) || refcert == ((void *)0) ? ((X509_NAME_get_entry(ctx->issuer, 0) == ((void *)0)) ? ((void *)0) : ctx->issuer) : X509_get_issuer_name(refcert);
  int crit = ctx->setSubjectAltNameCritical || subject == ((void *)0);
  OSSL_CRMF_CERTTEMPLATE * tmpl;
  X509_EXTENSIONS * exts = ((void *)0);
  if (rkey == ((void *)0) && !central_keygen) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 308, __func__), ERR_set_error)((58), (183), ((void *)0));
    return ((void *)0);
  }
  if (for_KUR && refcert == ((void *)0) && ctx->p10CSR == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 313, __func__), ERR_set_error)((58), (168), ((void *)0));
    return ((void *)0);
  }
  if ((crm = OSSL_CRMF_MSG_new()) == ((void *)0))
    return ((void *)0);
  tmpl = OSSL_CRMF_MSG_get0_tmpl(crm);
  if (!OSSL_CRMF_MSG_set_certReqId(crm, rid) || !OSSL_CRMF_CERTTEMPLATE_fill(OSSL_CRMF_MSG_get0_tmpl(crm), rkey, subject, issuer, ((void *)0)))
    goto err;
  if (rkey != ((void *)0) && central_keygen)
    X509_PUBKEY_set0_public_key(OSSL_CRMF_CERTTEMPLATE_get0_publicKey(tmpl), ((void *)0), 0);
  if (ctx->days != 0) {
    time_t now = time(((void *)0));
    ASN1_TIME * notBefore = ASN1_TIME_adj(((void *)0), now, 0, 0);
    ASN1_TIME * notAfter = ASN1_TIME_adj(((void *)0), now, ctx->days, 0);
    if (notBefore == ((void *)0) || notAfter == ((void *)0) || !OSSL_CRMF_MSG_set0_validity(crm, notBefore, notAfter)) {
      ASN1_TIME_free(notBefore);
      ASN1_TIME_free(notAfter);
      goto err;
    }
  }
  if (ctx->p10CSR != ((void *)0) && (exts = X509_REQ_get_extensions(ctx->p10CSR)) == ((void *)0))
    goto err;
  if (!ctx->SubjectAltName_nodefault && !(OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type((ctx)->subjectAltNames)) > 0 || OSSL_CMP_CTX_reqExtensions_have_SAN(ctx) == 1) && refcert != ((void *)0) && (default_sans = X509V3_get_d2i(X509_get0_extensions(refcert), 85, ((void *)0), ((void *)0))) != ((void *)0) && !add1_extension(&exts, 85, crit, default_sans))
    goto err;
  if (OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(ctx->reqExtensions)) > 0 && X509v3_add_extensions(&exts, ctx->reqExtensions) == ((void *)0))
    goto err;
  if (OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(ctx->subjectAltNames)) > 0 && !add1_extension(&exts, 85, crit, ctx->subjectAltNames))
    goto err;
  if (ctx->policies != ((void *)0) && !add1_extension(&exts, 89, ctx->setPoliciesCritical, ctx->policies))
    goto err;
  if (!OSSL_CRMF_MSG_set0_extensions(crm, exts))
    goto err;
  exts = ((void *)0);
  if (for_KUR && refcert != ((void *)0)) {
    OSSL_CRMF_CERTID * cid = OSSL_CRMF_CERTID_gen(X509_get_issuer_name(refcert), X509_get0_serialNumber(refcert));
    int ret;
    if (cid == ((void *)0))
      goto err;
    ret = OSSL_CRMF_MSG_set1_regCtrl_oldCertID(crm, cid);
    OSSL_CRMF_CERTID_free(cid);
    if (ret == 0)
      goto err;
  }
  goto end;
  err:
  OSSL_CRMF_MSG_free(crm);
  crm = ((void *)0);
  end:
  OPENSSL_sk_pop_free(ossl_check_X509_EXTENSION_sk_type(exts), ossl_check_X509_EXTENSION_freefunc_type(X509_EXTENSION_free));
  OPENSSL_sk_pop_free(ossl_check_GENERAL_NAME_sk_type(default_sans), ossl_check_GENERAL_NAME_freefunc_type(GENERAL_NAME_free));
  return crm;
}

c_fn OSSL_CMP_MSG * ossl_cmp_certreq_new(OSSL_CMP_CTX * ctx, int type, const OSSL_CRMF_MSG * crm) {
  OSSL_CMP_MSG * msg;
  OSSL_CRMF_MSG * local_crm = ((void *)0);
  if (!__builtin_expect(!!((ctx != ((void *)0)) != 0), 1))
    return ((void *)0);
  if (type != 0 && type != 2 && type != 7 && type != 4) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 409, __func__), ERR_set_error)((58), (100), ((void *)0));
    return ((void *)0);
  }
  if (type == 4 && crm != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 413, __func__), ERR_set_error)((58), (100), ((void *)0));
    return ((void *)0);
  }
  if ((msg = ossl_cmp_msg_create(ctx, type)) == ((void *)0))
    goto err;
  if (ctx->implicitConfirm && !ossl_cmp_hdr_set_implicitConfirm(msg->header))
    goto err;
  if (type != 4) {
    EVP_PKEY * privkey = OSSL_CMP_CTX_get0_newPkey(ctx, 1);
    if (ctx->popoMethod >= 1 && privkey == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 431, __func__), ERR_set_error)((58), (190), ((void *)0));
      goto err;
    }
    if (crm == ((void *)0)) {
      local_crm = OSSL_CMP_CTX_setup_CRM(ctx, type == 7, 0);
      if (local_crm == ((void *)0) || !OSSL_CRMF_MSG_create_popo(ctx->popoMethod, local_crm, privkey, ctx->digest, ctx->libctx, ctx->propq))
        goto err;
    } else {
      if ((local_crm = OSSL_CRMF_MSG_dup(crm)) == ((void *)0))
        goto err;
    }
    if (!OPENSSL_sk_push(ossl_check_OSSL_CRMF_MSG_sk_type(msg->body->value.ir), ossl_check_OSSL_CRMF_MSG_type(local_crm)))
      goto err;
    local_crm = ((void *)0);
  }
  if (!ossl_cmp_msg_protect(ctx, msg))
    goto err;
  return msg;
  err:
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 460, __func__), ERR_set_error)((58), (163), ((void *)0));
  OSSL_CRMF_MSG_free(local_crm);
  OSSL_CMP_MSG_free(msg);
  return ((void *)0);
}

c_fn static OSSL_CRMF_ENCRYPTEDKEY * enc_privkey(OSSL_CMP_CTX * ctx, const EVP_PKEY * pkey) {
  OSSL_CRMF_ENCRYPTEDKEY * ek = ((void *)0);
  CMS_EnvelopedData * envData = ((void *)0);
  BIO * privbio = ((void *)0);
  EVP_CIPHER * cipher = ((void *)0);
  X509 * recip = ctx->validatedPeerCert;
  struct stack_st_X509 * encryption_recips = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_X509_compfunc_type(((void *)0)), (1)), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk));
  if (encryption_recips == ((void *)0) || !X509_add_cert(encryption_recips, recip, 1))
    goto err;
  privbio = BIO_new(BIO_s_mem());
  if (privbio == ((void *)0) || i2d_PrivateKey_bio(privbio, pkey) <= 0)
    goto err;
  ossl_cmp_set_own_chain(ctx);
  cipher = EVP_CIPHER_fetch(ctx->libctx, "AES-256-CBC", ctx->propq);
  envData = ossl_cms_sign_encrypt(privbio, ctx->cert, ctx->chain, ctx->pkey, 128, encryption_recips, cipher, 128, ctx->libctx, ctx->propq);
  EVP_CIPHER_free(cipher);
  if (envData == ((void *)0))
    goto err;
  ek = OSSL_CRMF_ENCRYPTEDKEY_init_envdata(envData);
  err:
  OPENSSL_sk_pop_free(ossl_check_X509_sk_type(encryption_recips), ossl_check_X509_freefunc_type(X509_free));
  BIO_free(privbio);
  if (ek == ((void *)0))
    ASN1_item_free(((void *)(1 ? envData : (CMS_EnvelopedData *)0)), (CMS_EnvelopedData_it()));
  return ek;
}

c_fn OSSL_CMP_MSG * ossl_cmp_certrep_new(OSSL_CMP_CTX * ctx, int bodytype, int certReqId, const OSSL_CMP_PKISI * si, X509 * cert, const EVP_PKEY * pkey, const X509 * encryption_recip, const struct stack_st_X509 * chain, struct stack_st_X509 * caPubs, int unprotectedErrors) {
  OSSL_CMP_MSG * msg = ((void *)0);
  OSSL_CMP_CERTREPMESSAGE * repMsg = ((void *)0);
  OSSL_CMP_CERTRESPONSE * resp = ((void *)0);
  int status = -1;
  if (!__builtin_expect(!!((ctx != ((void *)0) && si != ((void *)0)) != 0), 1))
    return ((void *)0);
  if ((msg = ossl_cmp_msg_create(ctx, bodytype)) == ((void *)0))
    goto err;
  repMsg = msg->body->value.ip;
  if (ctx->implicitConfirm && !ossl_cmp_hdr_set_implicitConfirm(msg->header))
    goto err;
  if ((resp = OSSL_CMP_CERTRESPONSE_new()) == ((void *)0))
    goto err;
  OSSL_CMP_PKISI_free(resp->status);
  if ((resp->status = OSSL_CMP_PKISI_dup(si)) == ((void *)0) || !ASN1_INTEGER_set(resp->certReqId, certReqId))
    goto err;
  status = ossl_cmp_pkisi_get_status(resp->status);
  if (status != 2 && status != 3 && cert != ((void *)0)) {
    if (encryption_recip != ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 538, __func__), ERR_set_error)((58), ((268 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if ((resp->certifiedKeyPair = OSSL_CMP_CERTIFIEDKEYPAIR_new()) == ((void *)0))
      goto err;
    resp->certifiedKeyPair->certOrEncCert->type = 0;
    if (!X509_up_ref(cert))
      goto err;
    resp->certifiedKeyPair->certOrEncCert->value.certificate = cert;
    if (pkey != ((void *)0)) {
      if ((resp->certifiedKeyPair->privateKey = enc_privkey(ctx, pkey)) == ((void *)0))
        goto err;
    }
  }
  if (!OPENSSL_sk_push(ossl_check_OSSL_CMP_CERTRESPONSE_sk_type(repMsg->response), ossl_check_OSSL_CMP_CERTRESPONSE_type(resp)))
    goto err;
  resp = ((void *)0);
  if (bodytype == 1 && caPubs != ((void *)0) && (repMsg->caPubs = X509_chain_up_ref(caPubs)) == ((void *)0))
    goto err;
  if (OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)) > 0 && !ossl_x509_add_certs_new(&msg->extraCerts, chain, 1 | 4))
    goto err;
  if (!unprotectedErrors || ossl_cmp_pkisi_get_status(si) != 2)
    if (!ossl_cmp_msg_protect(ctx, msg))
      goto err;
  return msg;
  err:
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 581, __func__), ERR_set_error)((58), (117), ((void *)0));
  OSSL_CMP_CERTRESPONSE_free(resp);
  OSSL_CMP_MSG_free(msg);
  return ((void *)0);
}

c_fn OSSL_CMP_MSG * ossl_cmp_rr_new(OSSL_CMP_CTX * ctx) {
  OSSL_CMP_MSG * msg = ((void *)0);
  const X509_NAME * issuer = ((void *)0);
  const X509_NAME * subject = ((void *)0);
  const ASN1_INTEGER * serialNumber = ((void *)0);
  EVP_PKEY * pubkey = ((void *)0);
  OSSL_CMP_REVDETAILS * rd;
  int ret;
  if (!__builtin_expect(!!((ctx != ((void *)0) && (ctx->oldCert != ((void *)0) || ctx->p10CSR != ((void *)0) || (ctx->serialNumber != ((void *)0) && ctx->issuer != ((void *)0)))) != 0), 1))
    return ((void *)0);
  if ((rd = OSSL_CMP_REVDETAILS_new()) == ((void *)0))
    goto err;
  if (ctx->serialNumber != ((void *)0) && ctx->issuer != ((void *)0)) {
    issuer = ctx->issuer;
    serialNumber = ctx->serialNumber;
  } else
    if (ctx->oldCert != ((void *)0)) {
      issuer = X509_get_issuer_name(ctx->oldCert);
      serialNumber = X509_get0_serialNumber(ctx->oldCert);
    } else
      if (ctx->p10CSR != ((void *)0)) {
        pubkey = X509_REQ_get0_pubkey(ctx->p10CSR);
        subject = X509_REQ_get_subject_name(ctx->p10CSR);
      } else {
        goto err;
      }
  ret = OSSL_CRMF_CERTTEMPLATE_fill(rd->certDetails, pubkey, subject, issuer, serialNumber);
  if (!ret)
    goto err;
  if (ctx->revocationReason != -1 && !add_crl_reason_extension(&rd->crlEntryDetails, ctx->revocationReason))
    goto err;
  if ((msg = ossl_cmp_msg_create(ctx, 11)) == ((void *)0))
    goto err;
  if (!sk_OSSL_CMP_REVDETAILS_push(msg->body->value.rr, rd))
    goto err;
  rd = ((void *)0);
  if (!ossl_cmp_msg_protect(ctx, msg))
    goto err;
  return msg;
  err:
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 644, __func__), ERR_set_error)((58), (126), ((void *)0));
  OSSL_CMP_MSG_free(msg);
  OSSL_CMP_REVDETAILS_free(rd);
  return ((void *)0);
}

c_fn OSSL_CMP_MSG * ossl_cmp_rp_new(OSSL_CMP_CTX * ctx, const OSSL_CMP_PKISI * si, const OSSL_CRMF_CERTID * cid, int unprotectedErrors) {
  OSSL_CMP_REVREPCONTENT * rep = ((void *)0);
  OSSL_CMP_PKISI * si1 = ((void *)0);
  OSSL_CRMF_CERTID * cid_copy = ((void *)0);
  OSSL_CMP_MSG * msg = ((void *)0);
  if (!__builtin_expect(!!((ctx != ((void *)0) && si != ((void *)0)) != 0), 1))
    return ((void *)0);
  if ((msg = ossl_cmp_msg_create(ctx, 12)) == ((void *)0))
    goto err;
  rep = msg->body->value.rp;
  if ((si1 = OSSL_CMP_PKISI_dup(si)) == ((void *)0) || !OPENSSL_sk_push(ossl_check_OSSL_CMP_PKISI_sk_type(rep->status), ossl_check_OSSL_CMP_PKISI_type(si1)))
    goto err;
  si1 = ((void *)0);
  if ((rep->revCerts = ((struct stack_st_OSSL_CRMF_CERTID *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_OSSL_CRMF_CERTID_cmpfunc_thunk), sk_OSSL_CRMF_CERTID_copyfunc_thunk), sk_OSSL_CRMF_CERTID_freefunc_thunk))) == ((void *)0))
    goto err;
  if (cid != ((void *)0)) {
    if ((cid_copy = OSSL_CRMF_CERTID_dup(cid)) == ((void *)0) || !OPENSSL_sk_push(ossl_check_OSSL_CRMF_CERTID_sk_type(rep->revCerts), ossl_check_OSSL_CRMF_CERTID_type(cid_copy)))
      goto err;
    cid_copy = ((void *)0);
  }
  if (!unprotectedErrors || ossl_cmp_pkisi_get_status(si) != 2)
    if (!ossl_cmp_msg_protect(ctx, msg))
      goto err;
  return msg;
  err:
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 689, __func__), ERR_set_error)((58), (125), ((void *)0));
  OSSL_CMP_PKISI_free(si1);
  OSSL_CRMF_CERTID_free(cid_copy);
  OSSL_CMP_MSG_free(msg);
  return ((void *)0);
}

c_fn OSSL_CMP_MSG * ossl_cmp_pkiconf_new(OSSL_CMP_CTX * ctx) {
  OSSL_CMP_MSG * msg;
  if (!__builtin_expect(!!((ctx != ((void *)0)) != 0), 1))
    return ((void *)0);
  if ((msg = ossl_cmp_msg_create(ctx, 19)) == ((void *)0))
    goto err;
  if (ossl_cmp_msg_protect(ctx, msg))
    return msg;
  err:
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 709, __func__), ERR_set_error)((58), (122), ((void *)0));
  OSSL_CMP_MSG_free(msg);
  return ((void *)0);
}

c_fn int ossl_cmp_msg_gen_push0_ITAV(OSSL_CMP_MSG * msg, OSSL_CMP_ITAV * itav) {
  int bodytype;
  if (!__builtin_expect(!!((msg != ((void *)0) && itav != ((void *)0)) != 0), 1))
    return 0;
  bodytype = OSSL_CMP_MSG_get_bodytype(msg);
  if (bodytype != 21 && bodytype != 22) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 724, __func__), ERR_set_error)((58), (100), ((void *)0));
    return 0;
  }
  return OSSL_CMP_ITAV_push0_stack_item(&msg->body->value.genm, itav);
}

c_fn int ossl_cmp_msg_gen_push1_ITAVs(OSSL_CMP_MSG * msg, const struct stack_st_OSSL_CMP_ITAV * itavs) {
  int i;
  OSSL_CMP_ITAV * itav = ((void *)0);
  if (!__builtin_expect(!!((msg != ((void *)0)) != 0), 1))
    return 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OSSL_CMP_ITAV_sk_type(itavs)); i++) {
    itav = OSSL_CMP_ITAV_dup(((OSSL_CMP_ITAV *)OPENSSL_sk_value(ossl_check_const_OSSL_CMP_ITAV_sk_type(itavs), (i))));
    if (itav == ((void *)0) || !ossl_cmp_msg_gen_push0_ITAV(msg, itav)) {
      OSSL_CMP_ITAV_free(itav);
      return 0;
    }
  }
  return 1;
}

c_fn static OSSL_CMP_MSG * gen_new(OSSL_CMP_CTX * ctx, const struct stack_st_OSSL_CMP_ITAV * itavs, int body_type, int err_code) {
  OSSL_CMP_MSG * msg = ((void *)0);
  if (!__builtin_expect(!!((ctx != ((void *)0)) != 0), 1))
    return ((void *)0);
  if ((msg = ossl_cmp_msg_create(ctx, body_type)) == ((void *)0))
    return ((void *)0);
  if (itavs != ((void *)0) && !ossl_cmp_msg_gen_push1_ITAVs(msg, itavs))
    goto err;
  if (!ossl_cmp_msg_protect(ctx, msg))
    goto err;
  return msg;
  err:
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 777, __func__), ERR_set_error)((58), (err_code), ((void *)0));
  OSSL_CMP_MSG_free(msg);
  return ((void *)0);
}

c_fn OSSL_CMP_MSG * ossl_cmp_genm_new(OSSL_CMP_CTX * ctx) {
  return gen_new(ctx, ctx->genm_ITAVs, 21, 119);
}

c_fn OSSL_CMP_MSG * ossl_cmp_genp_new(OSSL_CMP_CTX * ctx, const struct stack_st_OSSL_CMP_ITAV * itavs) {
  return gen_new(ctx, itavs, 22, 120);
}

c_fn OSSL_CMP_MSG * ossl_cmp_error_new(OSSL_CMP_CTX * ctx, const OSSL_CMP_PKISI * si, int64_t errorCode, const char * details, int unprotected) {
  OSSL_CMP_MSG * msg = ((void *)0);
  const char * lib = ((void *)0);
  const char * reason = ((void *)0);
  OSSL_CMP_PKIFREETEXT * ft;
  if (!__builtin_expect(!!((ctx != ((void *)0) && si != ((void *)0)) != 0), 1))
    return ((void *)0);
  if ((msg = ossl_cmp_msg_create(ctx, 23)) == ((void *)0))
    goto err;
  OSSL_CMP_PKISI_free(msg->body->value.error->pKIStatusInfo);
  if ((msg->body->value.error->pKIStatusInfo = OSSL_CMP_PKISI_dup(si)) == ((void *)0))
    goto err;
  if ((msg->body->value.error->errorCode = ASN1_INTEGER_new()) == ((void *)0))
    goto err;
  if (!ASN1_INTEGER_set_int64(msg->body->value.error->errorCode, errorCode))
    goto err;
  if (errorCode > 0 && (uint64_t)errorCode < ((uint64_t)((unsigned int)2147483647 + 1) << 1)) {
    lib = ERR_lib_error_string((unsigned long)errorCode);
    reason = ERR_reason_error_string((unsigned long)errorCode);
  }
  if (lib != ((void *)0) || reason != ((void *)0) || details != ((void *)0)) {
    if ((ft = ((struct stack_st_ASN1_UTF8STRING *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ASN1_UTF8STRING_cmpfunc_thunk), sk_ASN1_UTF8STRING_copyfunc_thunk), sk_ASN1_UTF8STRING_freefunc_thunk))) == ((void *)0))
      goto err;
    msg->body->value.error->errorDetails = ft;
    if (lib != ((void *)0) && *lib != '\x00' && !ossl_cmp_sk_ASN1_UTF8STRING_push_str(ft, lib, strlen(lib)))
      goto err;
    if (reason != ((void *)0) && *reason != '\x00' && !ossl_cmp_sk_ASN1_UTF8STRING_push_str(ft, reason, strlen(reason)))
      goto err;
    if (details != ((void *)0) && !ossl_cmp_sk_ASN1_UTF8STRING_push_str(ft, details, strlen(details)))
      goto err;
  }
  if (!unprotected && !ossl_cmp_msg_protect(ctx, msg))
    goto err;
  return msg;
  err:
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 842, __func__), ERR_set_error)((58), (118), ((void *)0));
  OSSL_CMP_MSG_free(msg);
  return ((void *)0);
}

c_fn int ossl_cmp_certstatus_set0_certHash(OSSL_CMP_CERTSTATUS * certStatus, ASN1_OCTET_STRING * hash) {
  if (!__builtin_expect(!!((certStatus != ((void *)0)) != 0), 1))
    return 0;
  ASN1_OCTET_STRING_free(certStatus->certHash);
  certStatus->certHash = hash;
  return 1;
}

c_fn OSSL_CMP_MSG * ossl_cmp_certConf_new(OSSL_CMP_CTX * ctx, int certReqId, int fail_info, const char * text) {
  OSSL_CMP_MSG * msg = ((void *)0);
  OSSL_CMP_CERTSTATUS * certStatus = ((void *)0);
  EVP_MD * md;
  int is_fallback;
  ASN1_OCTET_STRING * certHash = ((void *)0);
  OSSL_CMP_PKISI * sinfo;
  if (!__builtin_expect(!!((ctx != ((void *)0) && ctx->newCert != ((void *)0) && (certReqId == 0 || certReqId == -1)) != 0), 1))
    return ((void *)0);
  if ((unsigned int)fail_info > ((1 << (26 + 1)) - 1)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 878, __func__), ERR_set_error)((58), (129), ((void *)0));
    return ((void *)0);
  }
  if ((msg = ossl_cmp_msg_create(ctx, 24)) == ((void *)0))
    goto err;
  if ((certStatus = OSSL_CMP_CERTSTATUS_new()) == ((void *)0))
    goto err;
  if (OPENSSL_sk_push(ossl_check_OSSL_CMP_CERTSTATUS_sk_type(msg->body->value.certConf), ossl_check_OSSL_CMP_CERTSTATUS_type(certStatus)) < 1) {
    OSSL_CMP_CERTSTATUS_free(certStatus);
    goto err;
  }
  if (!ASN1_INTEGER_set(certStatus->certReqId, certReqId))
    goto err;
  certStatus->hashAlg = ((void *)0);
  if ((certHash = ossl_x509_digest_sig_ex(ctx->newCert, &md, &is_fallback, ctx->libctx, ctx->propq)) == ((void *)0))
    goto err;
  if (is_fallback) {
    if (!ossl_cmp_hdr_set_pvno(msg->header, 3))
      goto err;
    if ((certStatus->hashAlg = X509_ALGOR_new()) == ((void *)0))
      goto err;
    X509_ALGOR_set_md(certStatus->hashAlg, md);
  }
  EVP_MD_free(md);
  if (!ossl_cmp_certstatus_set0_certHash(certStatus, certHash))
    goto err;
  certHash = ((void *)0);
  sinfo = fail_info != 0 ? OSSL_CMP_STATUSINFO_new(2, fail_info, text) : OSSL_CMP_STATUSINFO_new(0, 0, text);
  if (sinfo == ((void *)0))
    goto err;
  certStatus->statusInfo = sinfo;
  if (!ossl_cmp_msg_protect(ctx, msg))
    goto err;
  return msg;
  err:
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 937, __func__), ERR_set_error)((58), (116), ((void *)0));
  OSSL_CMP_MSG_free(msg);
  ASN1_OCTET_STRING_free(certHash);
  return ((void *)0);
}

c_fn OSSL_CMP_MSG * ossl_cmp_pollReq_new(OSSL_CMP_CTX * ctx, int crid) {
  OSSL_CMP_MSG * msg = ((void *)0);
  OSSL_CMP_POLLREQ * preq = ((void *)0);
  if (!__builtin_expect(!!((ctx != ((void *)0)) != 0), 1))
    return ((void *)0);
  if ((msg = ossl_cmp_msg_create(ctx, 25)) == ((void *)0))
    goto err;
  if ((preq = OSSL_CMP_POLLREQ_new()) == ((void *)0) || !ASN1_INTEGER_set(preq->certReqId, crid) || !sk_OSSL_CMP_POLLREQ_push(msg->body->value.pollReq, preq))
    goto err;
  preq = ((void *)0);
  if (!ossl_cmp_msg_protect(ctx, msg))
    goto err;
  return msg;
  err:
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 966, __func__), ERR_set_error)((58), (124), ((void *)0));
  OSSL_CMP_POLLREQ_free(preq);
  OSSL_CMP_MSG_free(msg);
  return ((void *)0);
}

c_fn OSSL_CMP_MSG * ossl_cmp_pollRep_new(OSSL_CMP_CTX * ctx, int crid, int64_t poll_after) {
  OSSL_CMP_MSG * msg;
  OSSL_CMP_POLLREP * prep;
  if (!__builtin_expect(!!((ctx != ((void *)0)) != 0), 1))
    return ((void *)0);
  if ((msg = ossl_cmp_msg_create(ctx, 26)) == ((void *)0))
    goto err;
  if ((prep = OSSL_CMP_POLLREP_new()) == ((void *)0))
    goto err;
  if (!sk_OSSL_CMP_POLLREP_push(msg->body->value.pollRep, prep))
    goto err;
  if (!ASN1_INTEGER_set(prep->certReqId, crid))
    goto err;
  if (!ASN1_INTEGER_set_int64(prep->checkAfter, poll_after))
    goto err;
  if (!ossl_cmp_msg_protect(ctx, msg))
    goto err;
  return msg;
  err:
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 997, __func__), ERR_set_error)((58), (123), ((void *)0));
  OSSL_CMP_MSG_free(msg);
  return ((void *)0);
}

c_fn OSSL_CMP_PKISI * ossl_cmp_revrepcontent_get_pkisi(OSSL_CMP_REVREPCONTENT * rrep, int rsid) {
  OSSL_CMP_PKISI * status;
  if (!__builtin_expect(!!((rrep != ((void *)0)) != 0), 1))
    return ((void *)0);
  if ((status = ((OSSL_CMP_PKISI *)OPENSSL_sk_value(ossl_check_const_OSSL_CMP_PKISI_sk_type(rrep->status), (rsid)))) != ((void *)0))
    return status;
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 1020, __func__), ERR_set_error)((58), (132), ((void *)0));
  return ((void *)0);
}

c_fn OSSL_CRMF_CERTID * ossl_cmp_revrepcontent_get_CertId(OSSL_CMP_REVREPCONTENT * rrep, int rsid) {
  OSSL_CRMF_CERTID * cid = ((void *)0);
  if (!__builtin_expect(!!((rrep != ((void *)0)) != 0), 1))
    return ((void *)0);
  if ((cid = ((OSSL_CRMF_CERTID *)OPENSSL_sk_value(ossl_check_const_OSSL_CRMF_CERTID_sk_type(rrep->revCerts), (rsid)))) != ((void *)0))
    return cid;
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 1042, __func__), ERR_set_error)((58), (109), ((void *)0));
  return ((void *)0);
}

c_fn static int suitable_rid(const ASN1_INTEGER * certReqId, int rid) {
  int trid;
  if (rid == -1)
    return 1;
  trid = ossl_cmp_asn1_get_int(certReqId);
  if (trid <= -2) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 1055, __func__), ERR_set_error)((58), (108), ((void *)0));
    return 0;
  }
  return rid == trid;
}

c_fn OSSL_CMP_POLLREP * ossl_cmp_pollrepcontent_get0_pollrep(const OSSL_CMP_POLLREPCONTENT * prc, int rid) {
  OSSL_CMP_POLLREP * pollRep = ((void *)0);
  int i;
  if (!__builtin_expect(!!((prc != ((void *)0)) != 0), 1))
    return ((void *)0);
  for (i = 0; i < sk_OSSL_CMP_POLLREP_num(prc); i++) {
    pollRep = sk_OSSL_CMP_POLLREP_value(prc, i);
    if (suitable_rid(pollRep->certReqId, rid))
      return pollRep;
  }
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 1082, __func__), ERR_set_error)(58, 113, "expected certReqId = %d", rid);
  return ((void *)0);
}

c_fn OSSL_CMP_CERTRESPONSE * ossl_cmp_certrepmessage_get0_certresponse(const OSSL_CMP_CERTREPMESSAGE * crm, int rid) {
  OSSL_CMP_CERTRESPONSE * crep = ((void *)0);
  int i;
  if (!__builtin_expect(!!((crm != ((void *)0) && crm->response != ((void *)0)) != 0), 1))
    return ((void *)0);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OSSL_CMP_CERTRESPONSE_sk_type(crm->response)); i++) {
    crep = ((OSSL_CMP_CERTRESPONSE *)OPENSSL_sk_value(ossl_check_const_OSSL_CMP_CERTRESPONSE_sk_type(crm->response), (i)));
    if (suitable_rid(crep->certReqId, rid))
      return crep;
  }
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 1108, __func__), ERR_set_error)(58, 113, "expected certReqId = %d", rid);
  return ((void *)0);
}

c_fn X509 * ossl_cmp_certresponse_get1_cert(const OSSL_CMP_CTX * ctx, const OSSL_CMP_CERTRESPONSE * crep) {
  OSSL_CMP_CERTORENCCERT * coec;
  X509 * crt = ((void *)0);
  OSSL_CRMF_ENCRYPTEDKEY * encr_key;
  EVP_PKEY * pkey = ((void *)0);
  int central_keygen = OSSL_CMP_CTX_get_option(ctx, 24) == -1;
  if (crep->certifiedKeyPair == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 1129, __func__), ERR_set_error)((58), (112), ((void *)0));
    return ((void *)0);
  }
  encr_key = crep->certifiedKeyPair->privateKey;
  if (encr_key == ((void *)0) && central_keygen) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 1134, __func__), ERR_set_error)((58), (204), ((void *)0));
    return ((void *)0);
  }
  if (encr_key != ((void *)0)) {
    if (!central_keygen) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 1139, __func__), ERR_set_error)((58), (205), ((void *)0));
      return ((void *)0);
    }
    pkey = OSSL_CRMF_ENCRYPTEDKEY_get1_pkey(encr_key, ctx->trusted, ctx->untrusted, ctx->pkey, ctx->cert, ctx->secretValue, ctx->libctx, ctx->propq);
    if (pkey == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 1149, __func__), ERR_set_error)((58), (203), ((void *)0));
      return ((void *)0);
    }
    OSSL_CMP_CTX_set0_newPkey((OSSL_CMP_CTX *)ctx, 1, pkey);
  }
  if (!__builtin_expect(!!((crep != ((void *)0) && ctx != ((void *)0)) != 0), 1))
    return ((void *)0);
  if ((coec = crep->certifiedKeyPair->certOrEncCert) != ((void *)0)) {
    switch (coec->type) {
    case 0:
      crt = X509_dup(coec->value.certificate);
    break;
    case 1:
      pkey = OSSL_CMP_CTX_get0_newPkey(ctx, 1);
    if (pkey == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 1168, __func__), ERR_set_error)((58), (131), ((void *)0));
      return ((void *)0);
    }
    crt = OSSL_CRMF_ENCRYPTEDKEY_get1_encCert(coec->value.encryptedCert, ctx->libctx, ctx->propq, pkey, 0);
    break;
    default:
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 1175, __func__), ERR_set_error)((58), (135), ((void *)0));
    return ((void *)0);
    }
  }
  if (crt == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 1180, __func__), ERR_set_error)((58), (112), ((void *)0));
  return crt;
}

c_fn int OSSL_CMP_MSG_update_transactionID(OSSL_CMP_CTX * ctx, OSSL_CMP_MSG * msg) {
  if (ctx == ((void *)0) || msg == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 1187, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (!ossl_cmp_hdr_set_transactionID(ctx, msg->header))
    return 0;
  return msg->header->protectionAlg == ((void *)0) || ossl_cmp_msg_protect(ctx, msg);
}

c_fn int OSSL_CMP_MSG_update_recipNonce(OSSL_CMP_CTX * ctx, OSSL_CMP_MSG * msg) {
  if (ctx == ((void *)0) || msg == ((void *)0) || msg->header == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 1199, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (ctx->recipNonce == ((void *)0))
    return 1;
  if (!ossl_cmp_asn1_octet_string_set1(&msg->header->recipNonce, ctx->recipNonce))
    return 0;
  return msg->header->protectionAlg == ((void *)0) || ossl_cmp_msg_protect(ctx, msg);
}

c_fn OSSL_CMP_MSG * OSSL_CMP_MSG_read(const char * file, OSSL_LIB_CTX * libctx, const char * propq) {
  OSSL_CMP_MSG * msg;
  BIO * bio = ((void *)0);
  if (file == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 1217, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  msg = OSSL_CMP_MSG_new(libctx, propq);
  if (msg == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 1223, __func__), ERR_set_error)((58), ((58 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if ((bio = BIO_new_file(file, "rb")) == ((void *)0) || d2i_OSSL_CMP_MSG_bio(bio, &msg) == ((void *)0)) {
    OSSL_CMP_MSG_free(msg);
    msg = ((void *)0);
  }
  BIO_free(bio);
  return msg;
}

c_fn int OSSL_CMP_MSG_write(const char * file, const OSSL_CMP_MSG * msg) {
  BIO * bio;
  int res;
  if (file == ((void *)0) || msg == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_msg.c", 1242, __func__), ERR_set_error)((58), (103), ((void *)0));
    return -1;
  }
  bio = BIO_new_file(file, "wb");
  if (bio == ((void *)0))
    return -2;
  res = i2d_OSSL_CMP_MSG_bio(bio, msg);
  BIO_free(bio);
  return res;
}

c_fn OSSL_CMP_MSG * d2i_OSSL_CMP_MSG(OSSL_CMP_MSG * * msg, const unsigned char * * in, long len) {
  OSSL_LIB_CTX * libctx = ((void *)0);
  const char * propq = ((void *)0);
  if (msg != ((void *)0) && *msg != ((void *)0)) {
    libctx = (*msg)->libctx;
    propq = (*msg)->propq;
  }
  return (OSSL_CMP_MSG *)ASN1_item_d2i_ex((ASN1_VALUE * *)msg, in, len, (OSSL_CMP_MSG_it()), libctx, propq);
}

c_fn int i2d_OSSL_CMP_MSG(const OSSL_CMP_MSG * msg, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)msg, out, (OSSL_CMP_MSG_it()));
}

c_fn OSSL_CMP_MSG * d2i_OSSL_CMP_MSG_bio(BIO * bio, OSSL_CMP_MSG * * msg) {
  OSSL_LIB_CTX * libctx = ((void *)0);
  const char * propq = ((void *)0);
  if (msg != ((void *)0) && *msg != ((void *)0)) {
    libctx = (*msg)->libctx;
    propq = (*msg)->propq;
  }
  return ASN1_item_d2i_bio_ex((OSSL_CMP_MSG_it()), bio, msg, libctx, propq);
}

c_fn int i2d_OSSL_CMP_MSG_bio(BIO * bio, const OSSL_CMP_MSG * msg) {
  return (ASN1_i2d_bio(((i2d_of_void *)(1 ? i2d_OSSL_CMP_MSG : ((int (*)(const OSSL_CMP_MSG *, unsigned char **))0))), bio, ((void *)(1 ? msg : (const OSSL_CMP_MSG *)0))));
}

c_fn int ossl_cmp_is_error_with_waiting(const OSSL_CMP_MSG * msg) {
  if (!__builtin_expect(!!((msg != ((void *)0)) != 0), 1))
    return 0;
  return (OSSL_CMP_MSG_get_bodytype(msg) == 23 && ossl_cmp_pkisi_get_status(msg->body->value.error->pKIStatusInfo) == 3);
}

c_tu_end sourceTU

end OpenSSL.CryptoCmp.CmpMsg
