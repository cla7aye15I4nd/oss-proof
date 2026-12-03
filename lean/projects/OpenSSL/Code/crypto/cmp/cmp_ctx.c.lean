import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCmp.CmpCtx

open C99

c_tu_begin sourceTU "crypto/cmp/cmp_ctx.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_fwd struct __va_list_tag;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_pp "extern int vsnprintf(char *restrict, size_t, const char *restrict, __builtin_va_list ) __attribute__((nothrow));"
c_proto extern int vsnprintf(char * __s, size_t __maxlen, const char * __format, va_list __arg);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __time_t time_t;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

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

c_fwd struct stack_st_ASN1_INTEGER;

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_dup(const ASN1_INTEGER * a);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_fwd struct stack_st_ASN1_UTF8STRING;

c_typedef void (*sk_ASN1_UTF8STRING_freefunc)(ASN1_UTF8STRING *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_UTF8STRING_sk_type(struct stack_st_ASN1_UTF8STRING * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_ASN1_UTF8STRING_freefunc_type(sk_ASN1_UTF8STRING_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto extern void ASN1_UTF8STRING_free(ASN1_UTF8STRING * a);

c_proto const char * OBJ_nid2sn(int n);

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_PKEY_up_ref(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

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

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef void (*sk_X509_EXTENSION_freefunc)(X509_EXTENSION *);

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

c_proto struct stack_st_X509 * X509_build_chain(const X509 * target, struct stack_st_X509 * certs, X509_STORE * store, int with_self_signed, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void X509_STORE_free(X509_STORE * xs);

c_fwd struct stack_st_POLICYQUALINFO;

c_typedef BIO * (*OSSL_HTTP_bio_cb_t)(BIO *, void *, int, int);

c_proto int OSSL_HTTP_close(OSSL_HTTP_REQ_CTX * rctx, int ok);

c_proto extern X509_REQ * X509_REQ_dup(const X509_REQ * a);

c_proto extern X509_NAME * X509_NAME_dup(const X509_NAME * a);

c_proto extern void X509_REQ_free(X509_REQ * a);

c_proto extern void X509_EXTENSION_free(X509_EXTENSION * a);

c_proto extern void X509_NAME_free(X509_NAME * a);

c_proto extern void X509_free(X509 * a);

c_proto int X509_up_ref(X509 * x);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_proto EVP_PKEY * X509_REQ_get0_pubkey(const X509_REQ * req);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

c_proto struct stack_st_X509 * X509_chain_up_ref(struct stack_st_X509 * chain);

c_proto int X509v3_get_ext_by_NID(const struct stack_st_X509_EXTENSION * x, int nid, int lastpos);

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

c_typedef GENERAL_NAME * (*sk_GENERAL_NAME_copyfunc)(const GENERAL_NAME *);

c_fn static inline void sk_GENERAL_NAME_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_GENERAL_NAME_freefunc freefunc = (sk_GENERAL_NAME_freefunc)freefunc_arg;
  freefunc((GENERAL_NAME *)ptr);
}

c_fn static inline void * sk_GENERAL_NAME_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_GENERAL_NAME_copyfunc copyfunc = (sk_GENERAL_NAME_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const GENERAL_NAME *)ptr);
}

c_fn static inline int sk_GENERAL_NAME_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const GENERAL_NAME *const *, const GENERAL_NAME *const *) = (int (*)(const GENERAL_NAME *const *, const GENERAL_NAME *const *))(cmp);
  const GENERAL_NAME *const * at = (const GENERAL_NAME *const *)a;
  const GENERAL_NAME *const * bt = (const GENERAL_NAME *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline GENERAL_NAME * ossl_check_GENERAL_NAME_type(GENERAL_NAME * ptr) {
  return ptr;
}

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

c_struct POLICYINFO_st {
  ASN1_OBJECT * policyid;
  struct stack_st_POLICYQUALINFO * qualifiers;
};

c_typedef struct POLICYINFO_st POLICYINFO;

c_fwd struct stack_st_POLICYINFO;

c_typedef void (*sk_POLICYINFO_freefunc)(POLICYINFO *);

c_pp "__attribute__((unused))"
c_fn static inline POLICYINFO * ossl_check_POLICYINFO_type(POLICYINFO * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_POLICYINFO_sk_type(struct stack_st_POLICYINFO * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_POLICYINFO_freefunc_type(sk_POLICYINFO_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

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

c_proto extern GENERAL_NAME * GENERAL_NAME_dup(const GENERAL_NAME * a);

c_proto extern CERTIFICATEPOLICIES * CERTIFICATEPOLICIES_new(void);

c_proto extern void POLICYINFO_free(POLICYINFO * a);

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

c_fwd struct ossl_crmf_encryptedvalue_st;

c_typedef struct ossl_crmf_encryptedvalue_st OSSL_CRMF_ENCRYPTEDVALUE;

c_fwd struct stack_st_OSSL_CRMF_MSG;

c_fwd struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE;

c_fwd struct ossl_crmf_certid_st;

c_typedef struct ossl_crmf_certid_st OSSL_CRMF_CERTID;

c_fwd struct stack_st_OSSL_CRMF_CERTID;

c_fwd struct ossl_crmf_certtemplate_st;

c_typedef struct ossl_crmf_certtemplate_st OSSL_CRMF_CERTTEMPLATE;

c_typedef struct stack_st_OSSL_CRMF_MSG OSSL_CRMF_MSGS;

c_typedef int OSSL_CMP_severity;

c_typedef int (*OSSL_CMP_log_cb_t)(const char *, const char *, int, OSSL_CMP_severity, const char *);

c_proto void OSSL_CMP_print_errors_cb(OSSL_CMP_log_cb_t log_fn);

c_typedef ASN1_BIT_STRING OSSL_CMP_PKIFAILUREINFO;

c_typedef ASN1_INTEGER OSSL_CMP_PKISTATUS;

c_fwd struct ossl_cmp_ctx_st;

c_typedef struct ossl_cmp_ctx_st OSSL_CMP_CTX;

c_fwd struct ossl_cmp_pkiheader_st;

c_typedef struct ossl_cmp_pkiheader_st OSSL_CMP_PKIHEADER;

c_fwd struct ossl_cmp_msg_st;

c_typedef struct ossl_cmp_msg_st OSSL_CMP_MSG;

c_fwd struct stack_st_OSSL_CMP_CERTSTATUS;

c_fwd struct ossl_cmp_itav_st;

c_typedef struct ossl_cmp_itav_st OSSL_CMP_ITAV;

c_fwd struct stack_st_OSSL_CMP_ITAV;

c_typedef void (*sk_OSSL_CMP_ITAV_freefunc)(OSSL_CMP_ITAV *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OSSL_CMP_ITAV_sk_type(struct stack_st_OSSL_CMP_ITAV * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_OSSL_CMP_ITAV_freefunc_type(sk_OSSL_CMP_ITAV_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_fwd struct stack_st_OSSL_CMP_CRLSTATUS;

c_typedef struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE OSSL_CMP_ATAVS;

c_fwd struct ossl_cmp_revrepcontent_st;

c_typedef struct ossl_cmp_revrepcontent_st OSSL_CMP_REVREPCONTENT;

c_fwd struct ossl_cmp_pkisi_st;

c_typedef struct ossl_cmp_pkisi_st OSSL_CMP_PKISI;

c_fwd struct stack_st_OSSL_CMP_PKISI;

c_fwd struct ossl_cmp_certrepmessage_st;

c_typedef struct ossl_cmp_certrepmessage_st OSSL_CMP_CERTREPMESSAGE;

c_fwd struct stack_st_OSSL_CMP_POLLREP;

c_typedef struct stack_st_OSSL_CMP_POLLREP OSSL_CMP_POLLREPCONTENT;

c_fwd struct stack_st_OSSL_CMP_CERTRESPONSE;

c_typedef struct stack_st_ASN1_UTF8STRING OSSL_CMP_PKIFREETEXT;

c_proto int OSSL_CMP_ITAV_push0_stack_item(struct stack_st_OSSL_CMP_ITAV * * sk_p, OSSL_CMP_ITAV * itav);

c_proto void OSSL_CMP_ITAV_free(OSSL_CMP_ITAV * itav);

c_proto void OSSL_CMP_CTX_free(OSSL_CMP_CTX * ctx);

c_typedef OSSL_CMP_MSG * (*OSSL_CMP_transfer_cb_t)(OSSL_CMP_CTX *, const OSSL_CMP_MSG *);

c_proto int OSSL_CMP_CTX_reqExtensions_have_SAN(OSSL_CMP_CTX * ctx);

c_typedef int (*OSSL_CMP_certConf_cb_t)(OSSL_CMP_CTX *, X509 *, int, const char * *);

c_proto int OSSL_CMP_CTX_set1_transactionID(OSSL_CMP_CTX * ctx, const ASN1_OCTET_STRING * id);

c_proto int OSSL_CMP_CTX_set1_senderNonce(OSSL_CMP_CTX * ctx, const ASN1_OCTET_STRING * nonce);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_proto int ossl_x509v3_cache_extensions(const X509 * x);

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

c_struct ossl_cmp_pkisi_st {
  OSSL_CMP_PKISTATUS * status;
  OSSL_CMP_PKIFREETEXT * statusString;
  OSSL_CMP_PKIFAILUREINFO * failInfo;
};

c_fwd struct stack_st_OSSL_CMP_REVDETAILS;

c_struct ossl_cmp_revrepcontent_st {
  struct stack_st_OSSL_CMP_PKISI * status;
  struct stack_st_OSSL_CRMF_CERTID * revCerts;
  struct stack_st_X509_CRL * crls;
};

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

c_typedef struct stack_st_OSSL_CMP_CERTSTATUS OSSL_CMP_CERTCONFIRMCONTENT;

c_struct ossl_cmp_certrepmessage_st {
  struct stack_st_X509 * caPubs;
  struct stack_st_OSSL_CMP_CERTRESPONSE * response;
};

c_fwd struct stack_st_OSSL_CMP_POLLREQ;

c_typedef struct stack_st_OSSL_CMP_POLLREQ OSSL_CMP_POLLREQCONTENT;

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

c_struct ossl_cmp_rootcakeyupdate_st {
  X509 * newWithNew;
  X509 * newWithOld;
  X509 * oldWithNew;
};

c_struct ossl_cmp_certreqtemplate_st {
  OSSL_CRMF_CERTTEMPLATE * certTemplate;
  OSSL_CMP_ATAVS * keySpec;
};

c_proto int ossl_cmp_asn1_octet_string_set1(ASN1_OCTET_STRING * * tgt, const ASN1_OCTET_STRING * src);

c_proto int ossl_cmp_asn1_octet_string_set1_bytes(ASN1_OCTET_STRING * * tgt, const unsigned char * bytes, int len);

c_proto int ossl_cmp_print_log(OSSL_CMP_severity level, const OSSL_CMP_CTX * ctx, const char * func, const char * file, int line, const char * level_str, const char * format, ...);

c_proto int ossl_cmp_ctx_set1_validatedPeerCert(OSSL_CMP_CTX * ctx, X509 * cert);

c_proto int ossl_cmp_ctx_set0_statusString(OSSL_CMP_CTX * ctx, OSSL_CMP_PKIFREETEXT * text);

c_proto int ossl_cmp_ctx_set0_newCert(OSSL_CMP_CTX * ctx, X509 * cert);

c_proto int ossl_cmp_ctx_set1_newChain(OSSL_CMP_CTX * ctx, struct stack_st_X509 * newChain);

c_proto int ossl_cmp_ctx_set1_caPubs(OSSL_CMP_CTX * ctx, struct stack_st_X509 * caPubs);

c_proto int ossl_cmp_ctx_set1_extraCertsIn(OSSL_CMP_CTX * ctx, struct stack_st_X509 * extraCertsIn);

c_proto int ossl_cmp_ctx_set1_recipNonce(OSSL_CMP_CTX * ctx, const ASN1_OCTET_STRING * nonce);

c_proto int ossl_cmp_ctx_set1_first_senderNonce(OSSL_CMP_CTX * ctx, const ASN1_OCTET_STRING * nonce);

c_fn X509_STORE * OSSL_CMP_CTX_get0_trustedStore(const OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 32, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return ctx->trusted;
}

c_fn int OSSL_CMP_CTX_set0_trustedStore(OSSL_CMP_CTX * ctx, X509_STORE * val) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 53, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  X509_STORE_free(ctx->trusted);
  ctx->trusted = val;
  return 1;
}

c_fn OSSL_LIB_CTX * OSSL_CMP_CTX_get0_libctx(const OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 55, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return ctx->libctx;
}

c_fn const char * OSSL_CMP_CTX_get0_propq(const OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 56, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return ctx->propq;
}

c_fn struct stack_st_X509 * OSSL_CMP_CTX_get0_untrusted(const OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 59, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return ctx->untrusted;
}

c_fn int OSSL_CMP_CTX_set1_untrusted(OSSL_CMP_CTX * ctx, struct stack_st_X509 * certs) {
  struct stack_st_X509 * untrusted = ((void *)0);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 70, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (!ossl_x509_add_certs_new(&untrusted, certs, 1 | 4))
    goto err;
  OSSL_STACK_OF_X509_free(ctx->untrusted);
  ctx->untrusted = untrusted;
  return 1;
  err:
  OSSL_STACK_OF_X509_free(untrusted);
  return 0;
}

c_fn static int cmp_ctx_set_md(OSSL_CMP_CTX * ctx, EVP_MD * * pmd, int nid) {
  const char * name = OBJ_nid2sn(nid);
  EVP_MD * md;
  if (name == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 90, __func__), ERR_set_error)(58, 134, "nid=%d", nid);
    return 0;
  }
  md = EVP_MD_fetch(ctx->libctx, name, ctx->propq);
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 97, __func__), ERR_set_error)(58, 136, "name=%s,nid=%d", name, nid);
    return 0;
  }
  EVP_MD_free(*pmd);
  *pmd = md;
  return 1;
}

c_fn OSSL_CMP_CTX * OSSL_CMP_CTX_new(OSSL_LIB_CTX * libctx, const char * propq) {
  OSSL_CMP_CTX * ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/cmp/cmp_ctx.c", 111);
  if (ctx == ((void *)0))
    goto err;
  ctx->libctx = libctx;
  if (propq != ((void *)0) && (ctx->propq = CRYPTO_strdup(propq, "crypto/cmp/cmp_ctx.c", 117)) == ((void *)0))
    goto err;
  ctx->log_verbosity = 6;
  ctx->status = -1;
  ctx->failInfoCode = -1;
  ctx->keep_alive = 1;
  ctx->msg_timeout = -1;
  ctx->tls_used = -1;
  if ((ctx->untrusted = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 130, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ctx->pbm_slen = 16;
  if (!cmp_ctx_set_md(ctx, &ctx->pbm_owf, 672))
    goto err;
  ctx->pbm_itercnt = 1024;
  ctx->pbm_mac = 781;
  if (!cmp_ctx_set_md(ctx, &ctx->digest, 672))
    goto err;
  ctx->popoMethod = 1;
  ctx->revocationReason = -1;
  return ctx;
  err:
  OSSL_CMP_CTX_free(ctx);
  return ((void *)0);
}

c_fn int OSSL_CMP_CTX_reinit(OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 173, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (ctx->http_ctx != ((void *)0)) {
    (void)OSSL_HTTP_close(ctx->http_ctx, 1);
    ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_ctx.c", 180, "DEBUG", "%s", "disconnected from CMP server");
    ctx->http_ctx = ((void *)0);
  }
  ctx->status = -1;
  ctx->failInfoCode = -1;
  OPENSSL_sk_pop_free(ossl_check_OSSL_CMP_ITAV_sk_type(ctx->genm_ITAVs), ossl_check_OSSL_CMP_ITAV_freefunc_type(OSSL_CMP_ITAV_free));
  ;
  ctx->genm_ITAVs = ((void *)0);
  return ossl_cmp_ctx_set0_statusString(ctx, ((void *)0)) && ossl_cmp_ctx_set0_newCert(ctx, ((void *)0)) && ossl_cmp_ctx_set1_newChain(ctx, ((void *)0)) && ossl_cmp_ctx_set1_caPubs(ctx, ((void *)0)) && ossl_cmp_ctx_set1_extraCertsIn(ctx, ((void *)0)) && ossl_cmp_ctx_set1_validatedPeerCert(ctx, ((void *)0)) && ossl_cmp_ctx_set1_first_senderNonce(ctx, ((void *)0)) && OSSL_CMP_CTX_set1_transactionID(ctx, ((void *)0)) && OSSL_CMP_CTX_set1_senderNonce(ctx, ((void *)0)) && ossl_cmp_ctx_set1_recipNonce(ctx, ((void *)0));
}

c_fn void OSSL_CMP_CTX_free(OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0))
    return;
  if (ctx->http_ctx != ((void *)0)) {
    (void)OSSL_HTTP_close(ctx->http_ctx, 1);
    ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_ctx.c", 211, "DEBUG", "%s", "disconnected from CMP server");
  }
  CRYPTO_free(ctx->propq, "crypto/cmp/cmp_ctx.c", 214);
  CRYPTO_free(ctx->serverPath, "crypto/cmp/cmp_ctx.c", 215);
  CRYPTO_free(ctx->server, "crypto/cmp/cmp_ctx.c", 216);
  CRYPTO_free(ctx->proxy, "crypto/cmp/cmp_ctx.c", 217);
  CRYPTO_free(ctx->no_proxy, "crypto/cmp/cmp_ctx.c", 218);
  X509_free(ctx->srvCert);
  X509_free(ctx->validatedPeerCert);
  X509_NAME_free(ctx->expected_sender);
  X509_STORE_free(ctx->trusted);
  OSSL_STACK_OF_X509_free(ctx->untrusted);
  X509_free(ctx->cert);
  OSSL_STACK_OF_X509_free(ctx->chain);
  EVP_PKEY_free(ctx->pkey);
  ASN1_OCTET_STRING_free(ctx->referenceValue);
  if (ctx->secretValue != ((void *)0))
    OPENSSL_cleanse(ctx->secretValue->data, ctx->secretValue->length);
  ASN1_OCTET_STRING_free(ctx->secretValue);
  EVP_MD_free(ctx->pbm_owf);
  X509_NAME_free(ctx->recipient);
  EVP_MD_free(ctx->digest);
  ASN1_OCTET_STRING_free(ctx->transactionID);
  ASN1_OCTET_STRING_free(ctx->senderNonce);
  ASN1_OCTET_STRING_free(ctx->recipNonce);
  ASN1_OCTET_STRING_free(ctx->first_senderNonce);
  OPENSSL_sk_pop_free(ossl_check_OSSL_CMP_ITAV_sk_type(ctx->geninfo_ITAVs), ossl_check_OSSL_CMP_ITAV_freefunc_type(OSSL_CMP_ITAV_free));
  ;
  OSSL_STACK_OF_X509_free(ctx->extraCertsOut);
  EVP_PKEY_free(ctx->newPkey);
  X509_NAME_free(ctx->issuer);
  ASN1_INTEGER_free(ctx->serialNumber);
  X509_NAME_free(ctx->subjectName);
  OPENSSL_sk_pop_free(ossl_check_GENERAL_NAME_sk_type(ctx->subjectAltNames), ossl_check_GENERAL_NAME_freefunc_type(GENERAL_NAME_free));
  OPENSSL_sk_pop_free(ossl_check_X509_EXTENSION_sk_type(ctx->reqExtensions), ossl_check_X509_EXTENSION_freefunc_type(X509_EXTENSION_free));
  OPENSSL_sk_pop_free(ossl_check_POLICYINFO_sk_type(ctx->policies), ossl_check_POLICYINFO_freefunc_type(POLICYINFO_free));
  X509_free(ctx->oldCert);
  X509_REQ_free(ctx->p10CSR);
  OPENSSL_sk_pop_free(ossl_check_OSSL_CMP_ITAV_sk_type(ctx->genm_ITAVs), ossl_check_OSSL_CMP_ITAV_freefunc_type(OSSL_CMP_ITAV_free));
  ;
  OPENSSL_sk_pop_free(ossl_check_ASN1_UTF8STRING_sk_type(ctx->statusString), ossl_check_ASN1_UTF8STRING_freefunc_type(ASN1_UTF8STRING_free));
  X509_free(ctx->newCert);
  OSSL_STACK_OF_X509_free(ctx->newChain);
  OSSL_STACK_OF_X509_free(ctx->caPubs);
  OSSL_STACK_OF_X509_free(ctx->extraCertsIn);
  CRYPTO_free(ctx, "crypto/cmp/cmp_ctx.c", 262);
}

c_fn int ossl_cmp_ctx_set_status(OSSL_CMP_CTX * ctx, int val) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 276, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  ctx->status = val;
  return 1;
}

c_fn int OSSL_CMP_CTX_get_status(const OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 292, __func__), ERR_set_error)((58), (103), ((void *)0));
    return -1;
  }
  return ctx->status;
}

c_fn OSSL_CMP_PKIFREETEXT * OSSL_CMP_CTX_get0_statusString(const OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 298, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return ctx->statusString;
}

c_fn int ossl_cmp_ctx_set0_statusString(OSSL_CMP_CTX * ctx, OSSL_CMP_PKIFREETEXT * val) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 300, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  OPENSSL_sk_pop_free(ossl_check_ASN1_UTF8STRING_sk_type(ctx->statusString), ossl_check_ASN1_UTF8STRING_freefunc_type(ASN1_UTF8STRING_free));
  ctx->statusString = val;
  return 1;
}

c_fn int OSSL_CMP_CTX_set_certConf_cb(OSSL_CMP_CTX * ctx, OSSL_CMP_certConf_cb_t val) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 303, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  ctx->certConf_cb = val;
  return 1;
}

c_fn int OSSL_CMP_CTX_set_certConf_cb_arg(OSSL_CMP_CTX * ctx, void * val) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 309, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  ctx->certConf_cb_arg = val;
  return 1;
}

c_fn void * OSSL_CMP_CTX_get_certConf_cb_arg(const OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 316, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return ctx->certConf_cb_arg;
}

c_fn int ossl_cmp_print_log(OSSL_CMP_severity level, const OSSL_CMP_CTX * ctx, const char * func, const char * file, int line, const char * level_str, const char * format, ...) {
  va_list args;
  char hugebuf[2048];
  int res = 0;
  if (ctx == ((void *)0) || ctx->log_cb == ((void *)0))
    return 1;
  if (level > ctx->log_verbosity)
    return 1;
  if (format == ((void *)0))
    return 0;
  __builtin_va_start(args, format);
  if (func == ((void *)0))
    func = "(unset function name)";
  if (file == ((void *)0))
    file = "(unset file name)";
  if (level_str == ((void *)0))
    level_str = "(unset level string)";
  {
    if (vsnprintf(hugebuf, (sizeof((hugebuf))), format, args) > 0)
      res = ctx->log_cb(func, file, line, level, hugebuf);
  }
  __builtin_va_end(args);
  return res;
}

c_fn int OSSL_CMP_CTX_set_log_cb(OSSL_CMP_CTX * ctx, OSSL_CMP_log_cb_t cb) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 408, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  ctx->log_cb = cb;
  return 1;
}

c_fn void OSSL_CMP_CTX_print_errors(const OSSL_CMP_CTX * ctx) {
  if (ctx != ((void *)0) && 3 > ctx->log_verbosity)
    return;
  OSSL_CMP_print_errors_cb(ctx == ((void *)0) ? ((void *)0) : ctx->log_cb);
}

c_fn int OSSL_CMP_CTX_set1_referenceValue(OSSL_CMP_CTX * ctx, const unsigned char * ref, int len) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 439, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  return ossl_cmp_asn1_octet_string_set1_bytes(&ctx->referenceValue, ref, len);
}

c_fn int OSSL_CMP_CTX_set1_secretValue(OSSL_CMP_CTX * ctx, const unsigned char * sec, int len) {
  ASN1_OCTET_STRING * secretValue = ((void *)0);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 452, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (ossl_cmp_asn1_octet_string_set1_bytes(&secretValue, sec, len) != 1)
    return 0;
  if (ctx->secretValue != ((void *)0)) {
    OPENSSL_cleanse(ctx->secretValue->data, ctx->secretValue->length);
    ASN1_OCTET_STRING_free(ctx->secretValue);
  }
  ctx->secretValue = secretValue;
  return 1;
}

c_fn struct stack_st_X509 * OSSL_CMP_CTX_get1_newChain(const OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 476, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return X509_chain_up_ref(ctx->newChain);
}

c_fn int ossl_cmp_ctx_set1_newChain(OSSL_CMP_CTX * ctx, struct stack_st_X509 * certs) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 494, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  OSSL_STACK_OF_X509_free(ctx->newChain);
  ctx->newChain = ((void *)0);
  return certs == ((void *)0) || (ctx->newChain = X509_chain_up_ref(certs)) != ((void *)0);
}

c_fn struct stack_st_X509 * OSSL_CMP_CTX_get1_extraCertsIn(const OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 497, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return X509_chain_up_ref(ctx->extraCertsIn);
}

c_fn int ossl_cmp_ctx_set1_extraCertsIn(OSSL_CMP_CTX * ctx, struct stack_st_X509 * certs) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 503, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  OSSL_STACK_OF_X509_free(ctx->extraCertsIn);
  ctx->extraCertsIn = ((void *)0);
  return certs == ((void *)0) || (ctx->extraCertsIn = X509_chain_up_ref(certs)) != ((void *)0);
}

c_fn int OSSL_CMP_CTX_set1_extraCertsOut(OSSL_CMP_CTX * ctx, struct stack_st_X509 * certs) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 509, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  OSSL_STACK_OF_X509_free(ctx->extraCertsOut);
  ctx->extraCertsOut = ((void *)0);
  return certs == ((void *)0) || (ctx->extraCertsOut = X509_chain_up_ref(certs)) != ((void *)0);
}

c_fn int OSSL_CMP_CTX_push0_policy(OSSL_CMP_CTX * ctx, POLICYINFO * pinfo) {
  if (ctx == ((void *)0) || pinfo == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 518, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (ctx->policies == ((void *)0) && (ctx->policies = CERTIFICATEPOLICIES_new()) == ((void *)0))
    return 0;
  return OPENSSL_sk_push(ossl_check_POLICYINFO_sk_type(ctx->policies), ossl_check_POLICYINFO_type(pinfo));
}

c_fn int OSSL_CMP_CTX_push0_geninfo_ITAV(OSSL_CMP_CTX * ctx, OSSL_CMP_ITAV * itav) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 533, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  return OSSL_CMP_ITAV_push0_stack_item(&ctx->geninfo_ITAVs, itav);
}

c_fn int OSSL_CMP_CTX_reset_geninfo_ITAVs(OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 542, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  OPENSSL_sk_pop_free(ossl_check_OSSL_CMP_ITAV_sk_type(ctx->geninfo_ITAVs), ossl_check_OSSL_CMP_ITAV_freefunc_type(OSSL_CMP_ITAV_free));
  ;
  ctx->geninfo_ITAVs = ((void *)0);
  return 1;
}

c_fn struct stack_st_OSSL_CMP_ITAV * OSSL_CMP_CTX_get0_geninfo_ITAVs(const OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 550, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return ctx->geninfo_ITAVs;
}

c_fn int OSSL_CMP_CTX_push0_genm_ITAV(OSSL_CMP_CTX * ctx, OSSL_CMP_ITAV * itav) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 556, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  return OSSL_CMP_ITAV_push0_stack_item(&ctx->genm_ITAVs, itav);
}

c_fn struct stack_st_X509 * OSSL_CMP_CTX_get1_caPubs(const OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 567, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return X509_chain_up_ref(ctx->caPubs);
}

c_fn int ossl_cmp_ctx_set1_caPubs(OSSL_CMP_CTX * ctx, struct stack_st_X509 * certs) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 573, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  OSSL_STACK_OF_X509_free(ctx->caPubs);
  ctx->caPubs = ((void *)0);
  return certs == ((void *)0) || (ctx->caPubs = X509_chain_up_ref(certs)) != ((void *)0);
}

c_fn int ossl_cmp_ctx_set1_validatedPeerCert(OSSL_CMP_CTX * ctx, X509 * val) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 617, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && (!ossl_x509v3_cache_extensions(val))) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 617, __func__), ERR_set_error)((58), (147), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && !X509_up_ref(val))
    return 0;
  X509_free(ctx->validatedPeerCert);
  ctx->validatedPeerCert = val;
  return 1;
}

c_fn int OSSL_CMP_CTX_set1_srvCert(OSSL_CMP_CTX * ctx, X509 * val) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 624, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && (!ossl_x509v3_cache_extensions(val))) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 624, __func__), ERR_set_error)((58), (147), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && !X509_up_ref(val))
    return 0;
  X509_free(ctx->srvCert);
  ctx->srvCert = val;
  return 1;
}

c_fn int OSSL_CMP_CTX_set1_recipient(OSSL_CMP_CTX * ctx, const X509_NAME * val) {
  X509_NAME * val_dup = ((void *)0);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 627, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && (val_dup = X509_NAME_dup(val)) == ((void *)0))
    return 0;
  X509_NAME_free(ctx->recipient);
  ctx->recipient = val_dup;
  return 1;
}

c_fn int OSSL_CMP_CTX_set1_expected_sender(OSSL_CMP_CTX * ctx, const X509_NAME * val) {
  X509_NAME * val_dup = ((void *)0);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 630, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && (val_dup = X509_NAME_dup(val)) == ((void *)0))
    return 0;
  X509_NAME_free(ctx->expected_sender);
  ctx->expected_sender = val_dup;
  return 1;
}

c_fn int OSSL_CMP_CTX_set1_issuer(OSSL_CMP_CTX * ctx, const X509_NAME * val) {
  X509_NAME * val_dup = ((void *)0);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 633, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && (val_dup = X509_NAME_dup(val)) == ((void *)0))
    return 0;
  X509_NAME_free(ctx->issuer);
  ctx->issuer = val_dup;
  return 1;
}

c_fn int OSSL_CMP_CTX_set1_serialNumber(OSSL_CMP_CTX * ctx, const ASN1_INTEGER * val) {
  ASN1_INTEGER * val_dup = ((void *)0);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 636, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && (val_dup = ASN1_INTEGER_dup(val)) == ((void *)0))
    return 0;
  ASN1_INTEGER_free(ctx->serialNumber);
  ctx->serialNumber = val_dup;
  return 1;
}

c_fn int OSSL_CMP_CTX_set1_subjectName(OSSL_CMP_CTX * ctx, const X509_NAME * val) {
  X509_NAME * val_dup = ((void *)0);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 641, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && (val_dup = X509_NAME_dup(val)) == ((void *)0))
    return 0;
  X509_NAME_free(ctx->subjectName);
  ctx->subjectName = val_dup;
  return 1;
}

c_fn int OSSL_CMP_CTX_set0_reqExtensions(OSSL_CMP_CTX * ctx, X509_EXTENSIONS * exts) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 647, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(ctx->subjectAltNames)) > 0 && exts != ((void *)0) && X509v3_get_ext_by_NID(exts, 85, -1) >= 0) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 653, __func__), ERR_set_error)((58), (102), ((void *)0));
    return 0;
  }
  OPENSSL_sk_pop_free(ossl_check_X509_EXTENSION_sk_type(ctx->reqExtensions), ossl_check_X509_EXTENSION_freefunc_type(X509_EXTENSION_free));
  ctx->reqExtensions = exts;
  return 1;
}

c_fn int OSSL_CMP_CTX_reqExtensions_have_SAN(OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 665, __func__), ERR_set_error)((58), (103), ((void *)0));
    return -1;
  }
  return ctx->reqExtensions != ((void *)0) && X509v3_get_ext_by_NID(ctx->reqExtensions, 85, -1) >= 0;
}

c_fn int OSSL_CMP_CTX_push1_subjectAltName(OSSL_CMP_CTX * ctx, const GENERAL_NAME * name) {
  GENERAL_NAME * name_dup;
  if (ctx == ((void *)0) || name == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 685, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (OSSL_CMP_CTX_reqExtensions_have_SAN(ctx) == 1) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 690, __func__), ERR_set_error)((58), (102), ((void *)0));
    return 0;
  }
  if (ctx->subjectAltNames == ((void *)0) && (ctx->subjectAltNames = ((struct stack_st_GENERAL_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_GENERAL_NAME_cmpfunc_thunk), sk_GENERAL_NAME_copyfunc_thunk), sk_GENERAL_NAME_freefunc_thunk))) == ((void *)0))
    return 0;
  if ((name_dup = GENERAL_NAME_dup(name)) == ((void *)0))
    return 0;
  if (!OPENSSL_sk_push(ossl_check_GENERAL_NAME_sk_type(ctx->subjectAltNames), ossl_check_GENERAL_NAME_type(name_dup))) {
    GENERAL_NAME_free(name_dup);
    return 0;
  }
  return 1;
}

c_fn int OSSL_CMP_CTX_set1_cert(OSSL_CMP_CTX * ctx, X509 * val) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 710, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && (!ossl_x509v3_cache_extensions(val))) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 710, __func__), ERR_set_error)((58), (147), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && !X509_up_ref(val))
    return 0;
  X509_free(ctx->cert);
  ctx->cert = val;
  return 1;
}

c_fn int OSSL_CMP_CTX_build_cert_chain(OSSL_CMP_CTX * ctx, X509_STORE * own_trusted, struct stack_st_X509 * candidates) {
  struct stack_st_X509 * chain;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 718, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (!ossl_x509_add_certs_new(&ctx->untrusted, candidates, 1 | 4))
    return 0;
  ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_ctx.c", 726, "DEBUG", "%s", "trying to build chain for own CMP signer cert");
  chain = X509_build_chain(ctx->cert, ctx->untrusted, own_trusted, 0, ctx->libctx, ctx->propq);
  if (chain == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 730, __func__), ERR_set_error)((58), (164), ((void *)0));
    return 0;
  }
  ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_ctx.c", 733, "DEBUG", "%s", "success building chain for own CMP signer cert");
  OSSL_STACK_OF_X509_free(ctx->chain);
  ctx->chain = chain;
  return 1;
}

c_fn int OSSL_CMP_CTX_set1_oldCert(OSSL_CMP_CTX * ctx, X509 * val) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 745, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && (!ossl_x509v3_cache_extensions(val))) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 745, __func__), ERR_set_error)((58), (147), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && !X509_up_ref(val))
    return 0;
  X509_free(ctx->oldCert);
  ctx->oldCert = val;
  return 1;
}

c_fn int OSSL_CMP_CTX_set1_p10CSR(OSSL_CMP_CTX * ctx, const X509_REQ * val) {
  X509_REQ * val_dup = ((void *)0);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 748, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && (val_dup = X509_REQ_dup(val)) == ((void *)0))
    return 0;
  X509_REQ_free(ctx->p10CSR);
  ctx->p10CSR = val_dup;
  return 1;
}

c_fn int ossl_cmp_ctx_set0_newCert(OSSL_CMP_CTX * ctx, X509 * val) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 754, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  X509_free(ctx->newCert);
  ctx->newCert = val;
  return 1;
}

c_fn X509 * OSSL_CMP_CTX_get0_validatedSrvCert(const OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 757, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return ctx->validatedPeerCert;
}

c_fn X509 * OSSL_CMP_CTX_get0_newCert(const OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 763, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return ctx->newCert;
}

c_fn int OSSL_CMP_CTX_set1_pkey(OSSL_CMP_CTX * ctx, EVP_PKEY * val) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 766, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && 0) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 766, __func__), ERR_set_error)((58), (147), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && !EVP_PKEY_up_ref(val))
    return 0;
  EVP_PKEY_free(ctx->pkey);
  ctx->pkey = val;
  return 1;
}

c_fn int OSSL_CMP_CTX_set0_newPkey(OSSL_CMP_CTX * ctx, int priv, EVP_PKEY * pkey) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 772, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  EVP_PKEY_free(ctx->newPkey);
  ctx->newPkey = pkey;
  ctx->newPkey_priv = priv;
  return 1;
}

c_fn EVP_PKEY * OSSL_CMP_CTX_get0_newPkey(const OSSL_CMP_CTX * ctx, int priv) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 787, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  if (ctx->newPkey != ((void *)0))
    return priv && !ctx->newPkey_priv ? ((void *)0) : ctx->newPkey;
  if (ctx->p10CSR != ((void *)0))
    return priv ? ((void *)0) : X509_REQ_get0_pubkey(ctx->p10CSR);
  return ctx->pkey;
}

c_fn EVP_PKEY * ossl_cmp_ctx_get0_newPubkey(const OSSL_CMP_CTX * ctx) {
  if (!__builtin_expect(!!((ctx != ((void *)0)) != 0), 1))
    return ((void *)0);
  if (ctx->newPkey != ((void *)0))
    return ctx->newPkey;
  if (ctx->p10CSR != ((void *)0))
    return X509_REQ_get0_pubkey(ctx->p10CSR);
  if (ctx->oldCert != ((void *)0))
    return X509_get0_pubkey(ctx->oldCert);
  if (ctx->cert != ((void *)0))
    return X509_get0_pubkey(ctx->cert);
  return ctx->pkey;
}

c_fn int OSSL_CMP_CTX_set1_transactionID(OSSL_CMP_CTX * ctx, const ASN1_OCTET_STRING * id) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 824, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  return ossl_cmp_asn1_octet_string_set1(&ctx->transactionID, id);
}

c_fn int ossl_cmp_ctx_set1_recipNonce(OSSL_CMP_CTX * ctx, const ASN1_OCTET_STRING * id) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 827, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  return ossl_cmp_asn1_octet_string_set1(&ctx->recipNonce, id);
}

c_fn int OSSL_CMP_CTX_set1_senderNonce(OSSL_CMP_CTX * ctx, const ASN1_OCTET_STRING * id) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 830, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  return ossl_cmp_asn1_octet_string_set1(&ctx->senderNonce, id);
}

c_fn int ossl_cmp_ctx_set1_first_senderNonce(OSSL_CMP_CTX * ctx, const ASN1_OCTET_STRING * id) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 833, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  return ossl_cmp_asn1_octet_string_set1(&ctx->first_senderNonce, id);
}

c_fn int OSSL_CMP_CTX_set1_proxy(OSSL_CMP_CTX * ctx, const char * val) {
  char * val_dup = ((void *)0);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 836, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && (val_dup = CRYPTO_strdup(val, "crypto/cmp/cmp_ctx.c", 836)) == ((void *)0))
    return 0;
  CRYPTO_free(ctx->proxy, "crypto/cmp/cmp_ctx.c", 836);
  ctx->proxy = val_dup;
  return 1;
}

c_fn int OSSL_CMP_CTX_set1_server(OSSL_CMP_CTX * ctx, const char * val) {
  char * val_dup = ((void *)0);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 839, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && (val_dup = CRYPTO_strdup(val, "crypto/cmp/cmp_ctx.c", 839)) == ((void *)0))
    return 0;
  CRYPTO_free(ctx->server, "crypto/cmp/cmp_ctx.c", 839);
  ctx->server = val_dup;
  return 1;
}

c_fn int OSSL_CMP_CTX_set1_no_proxy(OSSL_CMP_CTX * ctx, const char * val) {
  char * val_dup = ((void *)0);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 842, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && (val_dup = CRYPTO_strdup(val, "crypto/cmp/cmp_ctx.c", 842)) == ((void *)0))
    return 0;
  CRYPTO_free(ctx->no_proxy, "crypto/cmp/cmp_ctx.c", 842);
  ctx->no_proxy = val_dup;
  return 1;
}

c_fn int OSSL_CMP_CTX_set_http_cb(OSSL_CMP_CTX * ctx, OSSL_HTTP_bio_cb_t val) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 846, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  ctx->http_cb = val;
  return 1;
}

c_fn int OSSL_CMP_CTX_set_http_cb_arg(OSSL_CMP_CTX * ctx, void * val) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 849, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  ctx->http_cb_arg = val;
  return 1;
}

c_fn void * OSSL_CMP_CTX_get_http_cb_arg(const OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 855, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return ctx->http_cb_arg;
}

c_fn int OSSL_CMP_CTX_set_transfer_cb(OSSL_CMP_CTX * ctx, OSSL_CMP_transfer_cb_t val) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 859, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  ctx->transfer_cb = val;
  return 1;
}

c_fn int OSSL_CMP_CTX_set_transfer_cb_arg(OSSL_CMP_CTX * ctx, void * val) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 862, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  ctx->transfer_cb_arg = val;
  return 1;
}

c_fn void * OSSL_CMP_CTX_get_transfer_cb_arg(const OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 868, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return ctx->transfer_cb_arg;
}

c_fn int OSSL_CMP_CTX_set_serverPort(OSSL_CMP_CTX * ctx, int val) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 871, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  ctx->serverPort = val;
  return 1;
}

c_fn int OSSL_CMP_CTX_set1_serverPath(OSSL_CMP_CTX * ctx, const char * val) {
  char * val_dup = ((void *)0);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 874, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (val != ((void *)0) && (val_dup = CRYPTO_strdup(val, "crypto/cmp/cmp_ctx.c", 874)) == ((void *)0))
    return 0;
  CRYPTO_free(ctx->serverPath, "crypto/cmp/cmp_ctx.c", 874);
  ctx->serverPath = val_dup;
  return 1;
}

c_fn int ossl_cmp_ctx_set_failInfoCode(OSSL_CMP_CTX * ctx, int val) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 877, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  ctx->failInfoCode = val;
  return 1;
}

c_fn int OSSL_CMP_CTX_get_failInfoCode(const OSSL_CMP_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 883, __func__), ERR_set_error)((58), (103), ((void *)0));
    return -1;
  }
  return ctx->failInfoCode;
}

c_fn int OSSL_CMP_CTX_set_option(OSSL_CMP_CTX * ctx, int opt, int val) {
  int min_val;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 891, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  switch (opt) {
  case 27:
    min_val = -1;
  break;
  case 24:
    min_val = -1;
  break;
  default:
    min_val = 0;
  break;
  }
  if (val < min_val) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 907, __func__), ERR_set_error)((58), (177), ((void *)0));
    return 0;
  }
  switch (opt) {
  case 0:
    if (val > 8) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 914, __func__), ERR_set_error)((58), (175), ((void *)0));
      return 0;
    }
  ctx->log_verbosity = val;
  break;
  case 25:
    ctx->implicitConfirm = val;
  break;
  case 26:
    ctx->disableConfirm = val;
  break;
  case 30:
    ctx->unprotectedSend = val;
  break;
  case 31:
    ctx->unprotectedErrors = val;
  break;
  case 38:
    ctx->nonmatchedErrorNonces = val;
  break;
  case 37:
    ctx->noCacheExtraCerts = val;
  break;
  case 20:
    ctx->days = val;
  break;
  case 21:
    ctx->SubjectAltName_nodefault = val;
  break;
  case 22:
    ctx->setSubjectAltNameCritical = val;
  break;
  case 23:
    ctx->setPoliciesCritical = val;
  break;
  case 35:
    ctx->ignore_keyusage = val;
  break;
  case 24:
    if (val > 3) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 954, __func__), ERR_set_error)((58), (175), ((void *)0));
      return 0;
    }
  ctx->popoMethod = val;
  break;
  case 34:
    if (!cmp_ctx_set_md(ctx, &ctx->digest, val))
      return 0;
  break;
  case 32:
    if (!cmp_ctx_set_md(ctx, &ctx->pbm_owf, val))
      return 0;
  break;
  case 33:
    ctx->pbm_mac = val;
  break;
  case 10:
    ctx->keep_alive = val;
  break;
  case 11:
    ctx->msg_timeout = val;
  break;
  case 12:
    ctx->total_timeout = val;
  break;
  case 13:
    ctx->tls_used = val;
  break;
  case 36:
    ctx->permitTAInExtraCertsForIR = val;
  break;
  case 27:
    if (val > 10) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 987, __func__), ERR_set_error)((58), (175), ((void *)0));
      return 0;
    }
  ctx->revocationReason = val;
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 993, __func__), ERR_set_error)(58, 174, "%d", opt);
  return 0;
  }
  return 1;
}

c_fn int OSSL_CMP_CTX_get_option(const OSSL_CMP_CTX * ctx, int opt) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 1007, __func__), ERR_set_error)((58), (103), ((void *)0));
    return -1;
  }
  switch (opt) {
  case 0:
    return ctx->log_verbosity;
  case 25:
    return ctx->implicitConfirm;
  case 26:
    return ctx->disableConfirm;
  case 30:
    return ctx->unprotectedSend;
  case 31:
    return ctx->unprotectedErrors;
  case 38:
    return ctx->nonmatchedErrorNonces;
  case 37:
    return ctx->noCacheExtraCerts;
  case 20:
    return ctx->days;
  case 21:
    return ctx->SubjectAltName_nodefault;
  case 22:
    return ctx->setSubjectAltNameCritical;
  case 23:
    return ctx->setPoliciesCritical;
  case 35:
    return ctx->ignore_keyusage;
  case 24:
    return ctx->popoMethod;
  case 34:
    return EVP_MD_get_type(ctx->digest);
  case 32:
    return EVP_MD_get_type(ctx->pbm_owf);
  case 33:
    return ctx->pbm_mac;
  case 10:
    return ctx->keep_alive;
  case 11:
    return ctx->msg_timeout;
  case 12:
    return ctx->total_timeout;
  case 13:
    return ctx->tls_used;
  case 36:
    return ctx->permitTAInExtraCertsForIR;
  case 27:
    return ctx->revocationReason;
  default:
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_ctx.c", 1057, __func__), ERR_set_error)(58, 174, "%d", opt);
  return -1;
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoCmp.CmpCtx
