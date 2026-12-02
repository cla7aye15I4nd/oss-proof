import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCmp.CmpClient

open C99

c_tu_begin sourceTU "crypto/cmp/cmp_client.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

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

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_shift(OPENSSL_STACK * st);

c_typedef __int64_t int64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __time_t time_t;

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OSSL_sleep(uint64_t millis);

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

c_proto extern ASN1_STRING * ASN1_STRING_dup(const ASN1_STRING * a);

c_fwd struct stack_st_ASN1_INTEGER;

c_proto int ASN1_INTEGER_cmp(const ASN1_INTEGER * x, const ASN1_INTEGER * y);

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

c_pp "__attribute__((unused))"
c_fn static inline ASN1_UTF8STRING * ossl_check_ASN1_UTF8STRING_type(ASN1_UTF8STRING * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_UTF8STRING_sk_type(const struct stack_st_ASN1_UTF8STRING * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_UTF8STRING_sk_type(struct stack_st_ASN1_UTF8STRING * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto extern void ASN1_UTF8STRING_free(ASN1_UTF8STRING * a);

c_proto int ASN1_INTEGER_get_int64(int64_t * pr, const ASN1_INTEGER * a);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_fwd struct stack_st_X509;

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

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_CRL_sk_type(const struct stack_st_X509_CRL * sk) {
  return (const OPENSSL_STACK *)sk;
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

c_fwd struct stack_st_OCSP_RESPONSE;

c_proto int X509_verify_cert(X509_STORE_CTX * ctx);

c_proto struct stack_st_X509 * X509_build_chain(const X509 * target, struct stack_st_X509 * certs, X509_STORE * store, int with_self_signed, OSSL_LIB_CTX * libctx, const char * propq);

c_typedef int (*X509_STORE_CTX_get_issuer_fn)(X509 * *, X509_STORE_CTX *, const X509 *);

c_typedef int (*X509_STORE_CTX_check_issued_fn)(X509_STORE_CTX *, const X509 *, const X509 *);

c_proto X509_STORE_CTX * X509_STORE_CTX_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto void X509_STORE_CTX_free(X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_init(X509_STORE_CTX * ctx, X509_STORE * trust_store, const X509 * target, struct stack_st_X509 * untrusted);

c_proto struct stack_st_X509 * X509_STORE_CTX_get0_chain(const X509_STORE_CTX * ctx);

c_proto X509_VERIFY_PARAM * X509_STORE_CTX_get0_param(const X509_STORE_CTX * ctx);

c_proto int X509_VERIFY_PARAM_clear_flags(X509_VERIFY_PARAM * param, unsigned long flags);

c_typedef BIO * (*OSSL_HTTP_bio_cb_t)(BIO *, void *, int, int);

c_proto extern void X509_free(X509 * a);

c_proto char * X509_NAME_oneline(const X509_NAME * a, char * buf, int size);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto int X509_check_private_key(const X509 * cert, const EVP_PKEY * pkey);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

c_proto int X509_NAME_cmp(const X509_NAME * a, const X509_NAME * b);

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

c_fwd struct ossl_crmf_encryptedkey_st;

c_typedef struct ossl_crmf_encryptedkey_st OSSL_CRMF_ENCRYPTEDKEY;

c_fwd struct ossl_crmf_msg_st;

c_typedef struct ossl_crmf_msg_st OSSL_CRMF_MSG;

c_fwd struct stack_st_OSSL_CRMF_MSG;

c_fwd struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE;

c_fwd struct ossl_crmf_certid_st;

c_typedef struct ossl_crmf_certid_st OSSL_CRMF_CERTID;

c_fwd struct stack_st_OSSL_CRMF_CERTID;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_CRMF_CERTID_sk_type(const struct stack_st_OSSL_CRMF_CERTID * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct ossl_crmf_pkipublicationinfo_st;

c_typedef struct ossl_crmf_pkipublicationinfo_st OSSL_CRMF_PKIPUBLICATIONINFO;

c_fwd struct ossl_crmf_certtemplate_st;

c_typedef struct ossl_crmf_certtemplate_st OSSL_CRMF_CERTTEMPLATE;

c_typedef struct stack_st_OSSL_CRMF_MSG OSSL_CRMF_MSGS;

c_proto const X509_NAME * OSSL_CRMF_CERTTEMPLATE_get0_issuer(const OSSL_CRMF_CERTTEMPLATE * tmpl);

c_proto const ASN1_INTEGER * OSSL_CRMF_CERTTEMPLATE_get0_serialNumber(const OSSL_CRMF_CERTTEMPLATE * tmpl);

c_proto const X509_NAME * OSSL_CRMF_CERTID_get0_issuer(const OSSL_CRMF_CERTID * cid);

c_proto const ASN1_INTEGER * OSSL_CRMF_CERTID_get0_serialNumber(const OSSL_CRMF_CERTID * cid);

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

c_fwd struct stack_st_OSSL_CMP_CERTSTATUS;

c_fwd struct ossl_cmp_itav_st;

c_typedef struct ossl_cmp_itav_st OSSL_CMP_ITAV;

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

c_fwd struct stack_st_OSSL_CMP_CRLSTATUS;

c_typedef struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE OSSL_CMP_ATAVS;

c_fwd struct ossl_cmp_revrepcontent_st;

c_typedef struct ossl_cmp_revrepcontent_st OSSL_CMP_REVREPCONTENT;

c_fwd struct ossl_cmp_pkisi_st;

c_typedef struct ossl_cmp_pkisi_st OSSL_CMP_PKISI;

c_proto extern void OSSL_CMP_PKISI_free(OSSL_CMP_PKISI * a);

c_fwd struct stack_st_OSSL_CMP_PKISI;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_CMP_PKISI_sk_type(const struct stack_st_OSSL_CMP_PKISI * sk) {
  return (const OPENSSL_STACK *)sk;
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
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_CMP_CERTRESPONSE_sk_type(const struct stack_st_OSSL_CMP_CERTRESPONSE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_typedef struct stack_st_ASN1_UTF8STRING OSSL_CMP_PKIFREETEXT;

c_proto void OSSL_CMP_MSG_free(OSSL_CMP_MSG * msg);

c_proto void OSSL_CMP_CTX_print_errors(const OSSL_CMP_CTX * ctx);

c_typedef OSSL_CMP_MSG * (*OSSL_CMP_transfer_cb_t)(OSSL_CMP_CTX *, const OSSL_CMP_MSG *);

c_typedef int (*OSSL_CMP_certConf_cb_t)(OSSL_CMP_CTX *, X509 *, int, const char * *);

c_proto int OSSL_CMP_certConf_cb(OSSL_CMP_CTX * ctx, X509 * cert, int fail_info, const char * * text);

c_proto void * OSSL_CMP_CTX_get_certConf_cb_arg(const OSSL_CMP_CTX * ctx);

c_proto struct stack_st_X509 * OSSL_CMP_CTX_get1_extraCertsIn(const OSSL_CMP_CTX * ctx);

c_proto char * OSSL_CMP_CTX_snprint_PKIStatus(const OSSL_CMP_CTX * ctx, char * buf, size_t bufsize);

c_proto OSSL_CMP_PKISI * OSSL_CMP_STATUSINFO_new(int status, int fail_info, const char * text);

c_proto int OSSL_CMP_MSG_get_bodytype(const OSSL_CMP_MSG * msg);

c_proto OSSL_CMP_MSG * OSSL_CMP_MSG_http_perform(OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * req);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_add_error_data(int num, ...);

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

c_proto char * ossl_sk_ASN1_UTF8STRING2text(struct stack_st_ASN1_UTF8STRING * text, const char * sep, size_t max_len);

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

c_fwd struct stack_st_OSSL_CMP_REVDETAILS;

c_pp "__attribute__((unused))"
c_fn static inline OSSL_CMP_REVDETAILS * sk_OSSL_CMP_REVDETAILS_value(const struct stack_st_OSSL_CMP_REVDETAILS * sk, int idx) {
  return (OSSL_CMP_REVDETAILS *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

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

c_struct ossl_cmp_certresponse_st {
  ASN1_INTEGER * certReqId;
  OSSL_CMP_PKISI * status;
  OSSL_CMP_CERTIFIEDKEYPAIR * certifiedKeyPair;
  ASN1_OCTET_STRING * rspInfo;
};

c_struct ossl_cmp_certrepmessage_st {
  struct stack_st_X509 * caPubs;
  struct stack_st_OSSL_CMP_CERTRESPONSE * response;
};

c_fwd struct stack_st_OSSL_CMP_POLLREQ;

c_typedef struct stack_st_OSSL_CMP_POLLREQ OSSL_CMP_POLLREQCONTENT;

c_struct ossl_cmp_pollrep_st {
  ASN1_INTEGER * certReqId;
  ASN1_INTEGER * checkAfter;
  OSSL_CMP_PKIFREETEXT * reason;
};

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_CMP_POLLREP_num(const struct stack_st_OSSL_CMP_POLLREP * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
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

c_proto int ossl_cmp_print_log(OSSL_CMP_severity level, const OSSL_CMP_CTX * ctx, const char * func, const char * file, int line, const char * level_str, const char * format, ...);

c_proto int ossl_cmp_ctx_set0_statusString(OSSL_CMP_CTX * ctx, OSSL_CMP_PKIFREETEXT * text);

c_proto int ossl_cmp_ctx_set0_newCert(OSSL_CMP_CTX * ctx, X509 * cert);

c_proto int ossl_cmp_ctx_set1_newChain(OSSL_CMP_CTX * ctx, struct stack_st_X509 * newChain);

c_proto int ossl_cmp_ctx_set1_caPubs(OSSL_CMP_CTX * ctx, struct stack_st_X509 * caPubs);

c_proto int ossl_cmp_ctx_set1_extraCertsIn(OSSL_CMP_CTX * ctx, struct stack_st_X509 * extraCertsIn);

c_proto EVP_PKEY * ossl_cmp_ctx_get0_newPubkey(const OSSL_CMP_CTX * ctx);

c_proto int ossl_cmp_ctx_set1_first_senderNonce(OSSL_CMP_CTX * ctx, const ASN1_OCTET_STRING * nonce);

c_proto int ossl_cmp_pkisi_get_status(const OSSL_CMP_PKISI * si);

c_proto int ossl_cmp_pkisi_get_pkifailureinfo(const OSSL_CMP_PKISI * si);

c_proto int ossl_cmp_hdr_has_implicitConfirm(const OSSL_CMP_PKIHEADER * hdr);

c_proto const char * ossl_cmp_bodytype_to_string(int type);

c_proto OSSL_CMP_MSG * ossl_cmp_certreq_new(OSSL_CMP_CTX * ctx, int bodytype, const OSSL_CRMF_MSG * crm);

c_proto OSSL_CMP_MSG * ossl_cmp_rr_new(OSSL_CMP_CTX * ctx);

c_proto OSSL_CMP_MSG * ossl_cmp_genm_new(OSSL_CMP_CTX * ctx);

c_proto OSSL_CMP_MSG * ossl_cmp_error_new(OSSL_CMP_CTX * ctx, const OSSL_CMP_PKISI * si, int64_t errorCode, const char * details, int unprotected);

c_proto OSSL_CMP_MSG * ossl_cmp_certConf_new(OSSL_CMP_CTX * ctx, int certReqId, int fail_info, const char * text);

c_proto OSSL_CMP_MSG * ossl_cmp_pollReq_new(OSSL_CMP_CTX * ctx, int crid);

c_proto OSSL_CMP_PKISI * ossl_cmp_revrepcontent_get_pkisi(OSSL_CMP_REVREPCONTENT * rrep, int rsid);

c_proto OSSL_CRMF_CERTID * ossl_cmp_revrepcontent_get_CertId(OSSL_CMP_REVREPCONTENT * rc, int rsid);

c_proto OSSL_CMP_POLLREP * ossl_cmp_pollrepcontent_get0_pollrep(const OSSL_CMP_POLLREPCONTENT * prc, int rid);

c_proto OSSL_CMP_CERTRESPONSE * ossl_cmp_certrepmessage_get0_certresponse(const OSSL_CMP_CERTREPMESSAGE * crm, int rid);

c_proto X509 * ossl_cmp_certresponse_get1_cert(const OSSL_CMP_CTX * ctx, const OSSL_CMP_CERTRESPONSE * crep);

c_proto int ossl_cmp_is_error_with_waiting(const OSSL_CMP_MSG * msg);

c_typedef int (*ossl_cmp_allow_unprotected_cb_t)(const OSSL_CMP_CTX *, const OSSL_CMP_MSG *, int, int);

c_proto int ossl_cmp_msg_check_update(OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * msg, ossl_cmp_allow_unprotected_cb_t cb, int cb_arg);

c_proto int ossl_cmp_exchange_certConf(OSSL_CMP_CTX * ctx, int certReqId, int fail_info, const char * txt);

c_proto int ossl_cmp_exchange_error(OSSL_CMP_CTX * ctx, int status, int fail_info, const char * txt, int errorCode, const char * detail);

c_fn static int unprotected_exception(const OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * rep, int invalid_protection, int expected_type) {
  int rcvd_type = OSSL_CMP_MSG_get_bodytype(rep);
  const char * msg_type = ((void *)0);
  if (!__builtin_expect(!!((ctx != ((void *)0) && rep != ((void *)0)) != 0), 1))
    return -1;
  if (!ctx->unprotectedErrors)
    return 0;
  switch (rcvd_type) {
  case 23:
    msg_type = "error response";
  break;
  case 12:
    {
      OSSL_CMP_PKISI * si = ossl_cmp_revrepcontent_get_pkisi(rep->body->value.rp, 0);
      if (si == ((void *)0))
        return -1;
      if (ossl_cmp_pkisi_get_status(si) == 2)
        msg_type = "revocation response message with rejection status";
      break;
    }
  case 19:
    msg_type = "PKI Confirmation message";
  break;
  default:
    if (((rcvd_type) == 1 || (rcvd_type) == 3 || (rcvd_type) == 8)) {
      int any_rid = -1;
      OSSL_CMP_CERTREPMESSAGE * crepmsg = rep->body->value.ip;
      OSSL_CMP_CERTRESPONSE * crep = ossl_cmp_certrepmessage_get0_certresponse(crepmsg, any_rid);
      if (OPENSSL_sk_num(ossl_check_const_OSSL_CMP_CERTRESPONSE_sk_type(crepmsg->response)) > 1)
        return -1;
      if (crep == ((void *)0))
        return -1;
      if (ossl_cmp_pkisi_get_status(crep->status) == 2)
        msg_type = "CertRepMessage with rejection status";
    }
  }
  if (msg_type == ((void *)0))
    return 0;
  ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_client.c", 74, "WARN", "ignoring %s protection of %s", invalid_protection ? "invalid" : "missing", msg_type);
  return 1;
}

c_fn static int save_statusInfo(OSSL_CMP_CTX * ctx, OSSL_CMP_PKISI * si) {
  int i;
  OSSL_CMP_PKIFREETEXT * ss;
  if (!__builtin_expect(!!((ctx != ((void *)0) && si != ((void *)0)) != 0), 1))
    return 0;
  ctx->status = ossl_cmp_pkisi_get_status(si);
  if (ctx->status < 0)
    return 0;
  ctx->failInfoCode = ossl_cmp_pkisi_get_pkifailureinfo(si);
  if (!ossl_cmp_ctx_set0_statusString(ctx, ((struct stack_st_ASN1_UTF8STRING *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ASN1_UTF8STRING_cmpfunc_thunk), sk_ASN1_UTF8STRING_copyfunc_thunk), sk_ASN1_UTF8STRING_freefunc_thunk))) || (ctx->statusString == ((void *)0)))
    return 0;
  ss = si->statusString;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_UTF8STRING_sk_type(ss)); i++) {
    ASN1_UTF8STRING * str = ((ASN1_UTF8STRING *)OPENSSL_sk_value(ossl_check_const_ASN1_UTF8STRING_sk_type(ss), (i)));
    ASN1_UTF8STRING * dup = ASN1_STRING_dup(str);
    if (dup == ((void *)0) || !OPENSSL_sk_push(ossl_check_ASN1_UTF8STRING_sk_type(ctx->statusString), ossl_check_ASN1_UTF8STRING_type(dup))) {
      ASN1_UTF8STRING_free(dup);
      return 0;
    }
  }
  return 1;
}

c_fn static int is_crep_with_waiting(const OSSL_CMP_MSG * resp, int rid) {
  OSSL_CMP_CERTREPMESSAGE * crepmsg;
  OSSL_CMP_CERTRESPONSE * crep;
  int bt = OSSL_CMP_MSG_get_bodytype(resp);
  if (!((bt) == 1 || (bt) == 3 || (bt) == 8))
    return 0;
  crepmsg = resp->body->value.ip;
  crep = ossl_cmp_certrepmessage_get0_certresponse(crepmsg, rid);
  return (crep != ((void *)0) && ossl_cmp_pkisi_get_status(crep->status) == 3);
}

c_fn static int send_receive_check(OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * req, OSSL_CMP_MSG * * rep, int expected_type) {
  int begin_transaction = expected_type != 26 && expected_type != 19;
  const char * req_type_str = ossl_cmp_bodytype_to_string(OSSL_CMP_MSG_get_bodytype(req));
  const char * expected_type_str = ossl_cmp_bodytype_to_string(expected_type);
  int bak_msg_timeout = ctx->msg_timeout;
  int bt;
  time_t now = time(((void *)0));
  int time_left;
  OSSL_CMP_transfer_cb_t transfer_cb = ctx->transfer_cb;
  ctx->status = -2;
  if (transfer_cb == ((void *)0))
    transfer_cb = OSSL_CMP_MSG_http_perform;
  *rep = ((void *)0);
  if (ctx->total_timeout != 0) {
    if (begin_transaction)
      ctx->end_time = now + ctx->total_timeout;
    if (now >= ctx->end_time) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 157, __func__), ERR_set_error)((58), (184), ((void *)0));
      return 0;
    }
    if (!__builtin_expect(!!((ctx->end_time - now < 2147483647) != 0), 1)) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 162, __func__), ERR_set_error)((58), (100), ((void *)0));
      return 0;
    }
    time_left = (int)(ctx->end_time - now);
    if (ctx->msg_timeout == 0 || time_left < ctx->msg_timeout)
      ctx->msg_timeout = time_left;
  }
  OSSL_CMP_CTX_print_errors(ctx);
  if (ctx->server != ((void *)0) || ctx->transfer_cb != ((void *)0))
    ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_client.c", 174, "INFO", "sending %s", req_type_str);
  *rep = (*transfer_cb)(ctx, req);
  ctx->msg_timeout = bak_msg_timeout;
  if (*rep == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 180, __func__), ERR_set_error)(58, ctx->total_timeout != 0 && time(((void *)0)) >= ctx->end_time ? 184 : 159, "request sent: %s, expected response: %s", req_type_str, expected_type_str);
    return 0;
  }
  ctx->status = -4;
  bt = OSSL_CMP_MSG_get_bodytype(*rep);
  ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_client.c", 195, "INFO", "received %s%s", ossl_cmp_bodytype_to_string(bt), ossl_cmp_is_error_with_waiting(*rep) ? " (waiting)" : "");
  if (bt != 26 && bt != 19 && !ossl_cmp_ctx_set1_extraCertsIn(ctx, (*rep)->extraCerts))
    return 0;
  if (!ossl_cmp_msg_check_update(ctx, *rep, unprotected_exception, expected_type))
    return 0;
  if (bt == expected_type || (expected_type == 26 ? bt != 23 : ossl_cmp_is_error_with_waiting(*rep)))
    return 1;
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 220, __func__), ERR_set_error)((58), (bt == 23 ? 180 : 133), ((void *)0));
  if (bt != 23) {
    ERR_add_error_data(3, "message type is '", ossl_cmp_bodytype_to_string(bt), "'");
  } else {
    OSSL_CMP_ERRORMSGCONTENT * emc = (*rep)->body->value.error;
    OSSL_CMP_PKISI * si = emc->pKIStatusInfo;
    char buf[1024];
    if (save_statusInfo(ctx, si) && OSSL_CMP_CTX_snprint_PKIStatus(ctx, buf, (sizeof((buf)))) != ((void *)0))
      ERR_add_error_data(1, buf);
    if (emc->errorCode != ((void *)0) && snprintf(buf, (sizeof((buf))), "; errorCode: %08lX", ASN1_INTEGER_get(emc->errorCode)) > 0)
      ERR_add_error_data(1, buf);
    if (emc->errorDetails != ((void *)0)) {
      char * text = ossl_sk_ASN1_UTF8STRING2text(emc->errorDetails, ", ", 1024 - 1);
      if (text != ((void *)0) && *text != '\x00')
        ERR_add_error_data(2, "; errorDetails: ", text);
      CRYPTO_free(text, "crypto/cmp/cmp_client.c", 246);
    }
    if (ctx->status != 2) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 249, __func__), ERR_set_error)((58), (185), ((void *)0));
      if (ctx->status == 3)
        ctx->status = 2;
    }
  }
  return 0;
}

c_fn static int poll_for_response(OSSL_CMP_CTX * ctx, int sleep, int rid, OSSL_CMP_MSG * * rep, int * checkAfter) {
  OSSL_CMP_MSG * preq = ((void *)0);
  OSSL_CMP_MSG * prep = ((void *)0);
  ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_client.c", 280, "INFO", "%s", "received 'waiting' PKIStatus, starting to poll for response");
  *rep = ((void *)0);
  for (; ; ) {
    int bak = ctx->status;
    ctx->status = -3;
    if ((preq = ossl_cmp_pollReq_new(ctx, rid)) == ((void *)0))
      goto err;
    if (!send_receive_check(ctx, preq, &prep, 26))
      goto err;
    ctx->status = bak;
    if (OSSL_CMP_MSG_get_bodytype(prep) == 26) {
      OSSL_CMP_POLLREPCONTENT * prc = prep->body->value.pollRep;
      OSSL_CMP_POLLREP * pollRep = ((void *)0);
      int64_t check_after;
      char str[1024];
      int len;
      if (sk_OSSL_CMP_POLLREP_num(prc) > 1) {
        (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 302, __func__), ERR_set_error)((58), (170), ((void *)0));
        goto err;
      }
      pollRep = ossl_cmp_pollrepcontent_get0_pollrep(prc, rid);
      if (pollRep == ((void *)0))
        goto err;
      if (!ASN1_INTEGER_get_int64(&check_after, pollRep->checkAfter)) {
        (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 310, __func__), ERR_set_error)((58), (167), ((void *)0));
        goto err;
      }
      if (check_after < 0 || (uint64_t)check_after > (sleep ? (9223372036854775807L * 2UL + 1UL) / 1000 : 2147483647)) {
        (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 314, __func__), ERR_set_error)((58), (181), ((void *)0));
        if (snprintf(str, 1024, "value = %ld", check_after) >= 0)
          ERR_add_error_data(1, str);
        goto err;
      }
      if (pollRep->reason == ((void *)0) || (len = snprintf(str, 1024, " with reason = '")) < 0 || (size_t)len >= 1024) {
        *str = '\x00';
      } else {
        char * text = ossl_sk_ASN1_UTF8STRING2text(pollRep->reason, ", ", (sizeof((str))) - len - 2);
        int n;
        if (text == ((void *)0) || (n = snprintf(str + len, (sizeof((str))) - len, "%s'", text)) < 0 || (size_t)n >= (sizeof((str))) - len)
          *str = '\x00';
        CRYPTO_free(text, "crypto/cmp/cmp_client.c", 339);
      }
      ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_client.c", 343, "INFO", "received polling response%s; checkAfter = %ld seconds", str, check_after);
      if (ctx->total_timeout != 0) {
        const int exp = 2;
        int64_t time_left = (int64_t)(ctx->end_time - exp - time(((void *)0)));
        if (time_left <= 0) {
          ctx->status = -2;
          (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 351, __func__), ERR_set_error)((58), (184), ((void *)0));
          goto err;
        }
        if (time_left < check_after)
          check_after = time_left;
      }
      OSSL_CMP_MSG_free(preq);
      preq = ((void *)0);
      OSSL_CMP_MSG_free(prep);
      prep = ((void *)0);
      if (sleep) {
        OSSL_sleep((unsigned long)(1000 * check_after));
      } else {
        if (checkAfter != ((void *)0))
          *checkAfter = (int)check_after;
        return -1;
      }
    } else
      if (is_crep_with_waiting(prep, rid) || ossl_cmp_is_error_with_waiting(prep)) {
        (void)ossl_cmp_exchange_error(ctx, 2, (1 << 2), "polling already started", 0, ((void *)0));
        (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 377, __func__), ERR_set_error)((58), (185), ((void *)0));
        goto err;
      } else {
        ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_client.c", 380, "INFO", "%s", "received final response after polling");
        if (!ossl_cmp_ctx_set1_first_senderNonce(ctx, ((void *)0)))
          goto err;
        break;
      }
  }
  if (prep == ((void *)0))
    goto err;
  OSSL_CMP_MSG_free(preq);
  *rep = prep;
  return 1;
  err:
  (void)ossl_cmp_ctx_set1_first_senderNonce(ctx, ((void *)0));
  OSSL_CMP_MSG_free(preq);
  OSSL_CMP_MSG_free(prep);
  return 0;
}

c_fn static int save_senderNonce_if_waiting(OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * rep, int rid) {
  if ((is_crep_with_waiting(rep, rid) || ossl_cmp_is_error_with_waiting(rep)) && !ossl_cmp_ctx_set1_first_senderNonce(ctx, ctx->senderNonce))
    return 0;
  return 1;
}

c_fn static int send_receive_also_delayed(OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * req, OSSL_CMP_MSG * * rep, int expected_type) {
  if (!send_receive_check(ctx, req, rep, expected_type))
    return 0;
  if (ossl_cmp_is_error_with_waiting(*rep)) {
    if (!save_senderNonce_if_waiting(ctx, *rep, -1))
      return 0;
    if (expected_type != 19 && !save_statusInfo(ctx, (*rep)->body->value.error->pKIStatusInfo))
      return 0;
    OSSL_CMP_MSG_free(*rep);
    *rep = ((void *)0);
    if (poll_for_response(ctx, 1, -1, rep, ((void *)0)) <= 0) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 441, __func__), ERR_set_error)((58), (172), ((void *)0));
      return 0;
    }
  }
  if (OSSL_CMP_MSG_get_bodytype(*rep) != expected_type) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 446, __func__), ERR_set_error)((58), (133), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int ossl_cmp_exchange_certConf(OSSL_CMP_CTX * ctx, int certReqId, int fail_info, const char * txt) {
  OSSL_CMP_MSG * certConf;
  OSSL_CMP_MSG * PKIconf = ((void *)0);
  int res = 0;
  int bak = ctx->status;
  ctx->status = -3;
  certConf = ossl_cmp_certConf_new(ctx, certReqId, fail_info, txt);
  if (certConf == ((void *)0))
    goto err;
  res = send_receive_also_delayed(ctx, certConf, &PKIconf, 19);
  if (res)
    ctx->status = bak;
  err:
  OSSL_CMP_MSG_free(certConf);
  OSSL_CMP_MSG_free(PKIconf);
  return res;
}

c_fn int ossl_cmp_exchange_error(OSSL_CMP_CTX * ctx, int status, int fail_info, const char * txt, int errorCode, const char * details) {
  OSSL_CMP_MSG * error = ((void *)0);
  OSSL_CMP_PKISI * si = ((void *)0);
  OSSL_CMP_MSG * PKIconf = ((void *)0);
  int res = 0;
  ctx->status = -3;
  if ((si = OSSL_CMP_STATUSINFO_new(status, fail_info, txt)) == ((void *)0))
    goto err;
  if ((error = ossl_cmp_error_new(ctx, si, errorCode, details, 0)) == ((void *)0))
    goto err;
  res = send_receive_also_delayed(ctx, error, &PKIconf, 19);
  ctx->status = -5;
  err:
  OSSL_CMP_MSG_free(error);
  OSSL_CMP_PKISI_free(si);
  OSSL_CMP_MSG_free(PKIconf);
  return res;
}

c_fn static X509 * get1_cert_status(OSSL_CMP_CTX * ctx, int bodytype, OSSL_CMP_CERTRESPONSE * crep) {
  char buf[1024];
  X509 * crt = ((void *)0);
  if (!__builtin_expect(!!((ctx != ((void *)0) && crep != ((void *)0)) != 0), 1))
    return ((void *)0);
  switch (ossl_cmp_pkisi_get_status(crep->status)) {
  case 3:
    ossl_cmp_print_log(3, ctx, __func__, "crypto/cmp/cmp_client.c", 527, "ERROR", "%s", "received \"waiting\" status for cert when actually aiming to extract cert");
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 528, __func__), ERR_set_error)((58), (162), ((void *)0));
  goto err;
  case 1:
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_client.c", 531, "WARN", "%s", "received \"grantedWithMods\" for certificate");
  break;
  case 0:
    break;
  case 2:
    ossl_cmp_print_log(3, ctx, __func__, "crypto/cmp/cmp_client.c", 537, "ERROR", "%s", "received \"rejection\" status rather than cert");
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 538, __func__), ERR_set_error)((58), (182), ((void *)0));
  goto err;
  case 4:
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_client.c", 542, "WARN", "%s", "received \"revocationWarning\" - a revocation of the cert is imminent");
  break;
  case 5:
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_client.c", 546, "WARN", "%s", "received \"revocationNotification\" - a revocation of the cert has occurred");
  break;
  case 6:
    if (bodytype != 7) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 550, __func__), ERR_set_error)((58), (176), ((void *)0));
      goto err;
    }
  break;
  default:
    ossl_cmp_print_log(3, ctx, __func__, "crypto/cmp/cmp_client.c", 557, "ERROR", "received unsupported PKIStatus %d for certificate", ctx->status);
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 558, __func__), ERR_set_error)((58), (186), ((void *)0));
  goto err;
  }
  crt = ossl_cmp_certresponse_get1_cert(ctx, crep);
  if (crt == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 563, __func__), ERR_set_error)((58), (112), ((void *)0));
  return crt;
  err:
  if (OSSL_CMP_CTX_snprint_PKIStatus(ctx, buf, (sizeof((buf)))) != ((void *)0))
    ERR_add_error_data(1, buf);
  return ((void *)0);
}

c_fn int OSSL_CMP_certConf_cb(OSSL_CMP_CTX * ctx, X509 * cert, int fail_info, const char * * text) {
  X509_STORE * out_trusted = OSSL_CMP_CTX_get_certConf_cb_arg(ctx);
  struct stack_st_X509 * chain = ((void *)0);
  (void)text;
  if (fail_info != 0)
    return fail_info;
  if (out_trusted == ((void *)0)) {
    ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_client.c", 602, "DEBUG", "%s", "trying to build chain for newly enrolled cert");
    chain = X509_build_chain(cert, ctx->untrusted, out_trusted, 0, ctx->libctx, ctx->propq);
  } else {
    X509_STORE_CTX * csc = X509_STORE_CTX_new_ex(ctx->libctx, ctx->propq);
    ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_client.c", 608, "DEBUG", "%s", "validating newly enrolled cert");
    if (csc == ((void *)0))
      goto err;
    if (!X509_STORE_CTX_init(csc, out_trusted, cert, ctx->untrusted))
      goto err;
    X509_VERIFY_PARAM_clear_flags(X509_STORE_CTX_get0_param(csc), ~(2 | 2097152 | 524288 | 128));
    if (X509_verify_cert(csc) <= 0)
      goto err;
    if (!ossl_x509_add_certs_new(&chain, X509_STORE_CTX_get0_chain(csc), 1 | 4 | 8)) {
      OPENSSL_sk_free(ossl_check_X509_sk_type(chain));
      chain = ((void *)0);
    }
    err:
    X509_STORE_CTX_free(csc);
  }
  if (OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)) > 0)
    X509_free(((X509 *)OPENSSL_sk_shift(ossl_check_X509_sk_type(chain))));
  if (out_trusted != ((void *)0)) {
    if (chain == ((void *)0)) {
      ossl_cmp_print_log(3, ctx, __func__, "crypto/cmp/cmp_client.c", 636, "ERROR", "%s", "failed to validate newly enrolled cert");
      fail_info = 1 << 7;
    } else {
      ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_client.c", 640, "DEBUG", "%s", "success validating newly enrolled cert");
    }
  } else
    if (chain == ((void *)0)) {
      ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_client.c", 643, "WARN", "%s", "could not build approximate chain for newly enrolled cert, resorting to received extraCerts");
      chain = OSSL_CMP_CTX_get1_extraCertsIn(ctx);
    } else {
      ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_client.c", 647, "DEBUG", "%s", "success building approximate chain for newly enrolled cert");
    }
  (void)ossl_cmp_ctx_set1_newChain(ctx, chain);
  OSSL_STACK_OF_X509_free(chain);
  return fail_info;
}

c_fn static int cert_response(OSSL_CMP_CTX * ctx, int sleep, int rid, OSSL_CMP_MSG * * resp, int * checkAfter, int req_type, int expected_type) {
  EVP_PKEY * rkey = ((void *)0);
  int fail_info = 0;
  const char * txt = ((void *)0);
  OSSL_CMP_CERTREPMESSAGE * crepmsg = ((void *)0);
  OSSL_CMP_CERTRESPONSE * crep = ((void *)0);
  OSSL_CMP_certConf_cb_t cb;
  X509 * cert;
  char * subj = ((void *)0);
  int ret = 1;
  int rcvd_type;
  OSSL_CMP_PKISI * si;
  if (!__builtin_expect(!!((ctx != ((void *)0)) != 0), 1))
    return 0;
  retry:
  rcvd_type = OSSL_CMP_MSG_get_bodytype(*resp);
  if (((rcvd_type) == 1 || (rcvd_type) == 3 || (rcvd_type) == 8)) {
    crepmsg = (*resp)->body->value.ip;
    if (OPENSSL_sk_num(ossl_check_const_OSSL_CMP_CERTRESPONSE_sk_type(crepmsg->response)) > 1) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 688, __func__), ERR_set_error)((58), (170), ((void *)0));
      return 0;
    }
    crep = ossl_cmp_certrepmessage_get0_certresponse(crepmsg, rid);
    if (crep == ((void *)0))
      return 0;
    si = crep->status;
    if (rid == -1) {
      rid = ossl_cmp_asn1_get_int(crep->certReqId);
      if (rid < -1) {
        (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 700, __func__), ERR_set_error)((58), (108), ((void *)0));
        return 0;
      }
    }
  } else
    if (rcvd_type == 23) {
      si = (*resp)->body->value.error->pKIStatusInfo;
    } else {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 707, __func__), ERR_set_error)((58), (133), ((void *)0));
      return 0;
    }
  if (!save_statusInfo(ctx, si))
    return 0;
  if (ossl_cmp_pkisi_get_status(si) == 3) {
    OSSL_CMP_MSG_free(*resp);
    *resp = ((void *)0);
    if ((ret = poll_for_response(ctx, sleep, rid, resp, checkAfter)) != 0) {
      if (ret == -1)
        return ret;
      goto retry;
    } else {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 727, __func__), ERR_set_error)((58), (172), ((void *)0));
      return 0;
    }
  }
  if (rcvd_type == 23) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 734, __func__), ERR_set_error)((58), (180), ((void *)0));
    return 0;
  }
  if (rcvd_type != expected_type) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 739, __func__), ERR_set_error)((58), (133), ((void *)0));
    return 0;
  }
  cert = get1_cert_status(ctx, (*resp)->body->type, crep);
  if (cert == ((void *)0)) {
    ERR_add_error_data(1, "; cannot extract certificate from response");
    return 0;
  }
  if (!ossl_cmp_ctx_set0_newCert(ctx, cert)) {
    X509_free(cert);
    return 0;
  }
  if (crepmsg != ((void *)0) && crepmsg->caPubs != ((void *)0) && !ossl_cmp_ctx_set1_caPubs(ctx, crepmsg->caPubs))
    return 0;
  subj = X509_NAME_oneline(X509_get_subject_name(cert), ((void *)0), 0);
  rkey = ossl_cmp_ctx_get0_newPubkey(ctx);
  if (rkey != ((void *)0) && !(X509_check_private_key(ctx->newCert, rkey))) {
    fail_info = 1 << 7;
    txt = "public key in new certificate does not match our enrollment key";
  }
  cb = ctx->certConf_cb != ((void *)0) ? ctx->certConf_cb : OSSL_CMP_certConf_cb;
  if ((fail_info = cb(ctx, ctx->newCert, fail_info, &txt)) != 0 && txt == ((void *)0))
    txt = "CMP client did not accept it";
  if (fail_info != 0)
    ossl_cmp_print_log(3, ctx, __func__, "crypto/cmp/cmp_client.c", 788, "ERROR", "rejecting newly enrolled cert with subject: %s", subj);
  if (!ctx->disableConfirm && !ossl_cmp_hdr_has_implicitConfirm((*resp)->header)) {
    if (!ossl_cmp_exchange_certConf(ctx, rid, fail_info, txt))
      ret = 0;
  }
  if (fail_info != 0) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 801, __func__), ERR_set_error)(58, 169, "rejecting newly enrolled cert with subject: %s; %s", subj, txt);
    ctx->status = -5;
    ret = 0;
  }
  CRYPTO_free(subj, "crypto/cmp/cmp_client.c", 807);
  return ret;
}

c_fn static int initial_certreq(OSSL_CMP_CTX * ctx, int req_type, const OSSL_CRMF_MSG * crm, OSSL_CMP_MSG * * p_rep, int rep_type) {
  OSSL_CMP_MSG * req;
  int res;
  ctx->status = -3;
  if (!ossl_cmp_ctx_set0_newCert(ctx, ((void *)0)))
    return 0;
  if ((req = ossl_cmp_certreq_new(ctx, req_type, crm)) == ((void *)0))
    return 0;
  res = send_receive_check(ctx, req, p_rep, rep_type);
  OSSL_CMP_MSG_free(req);
  return res;
}

c_fn int OSSL_CMP_try_certreq(OSSL_CMP_CTX * ctx, int req_type, const OSSL_CRMF_MSG * crm, int * checkAfter) {
  OSSL_CMP_MSG * rep = ((void *)0);
  int is_p10 = req_type == 4;
  int rid = is_p10 ? -1 : 0;
  int rep_type = is_p10 ? 3 : req_type + 1;
  int res = 0;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 841, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (ctx->status != 3) {
    if (!initial_certreq(ctx, req_type, crm, &rep, rep_type))
      goto err;
    if (!save_senderNonce_if_waiting(ctx, rep, rid))
      goto err;
  } else {
    if (req_type < 0)
      return ossl_cmp_exchange_error(ctx, 2, 0, "polling aborted", 0, "by application");
    res = poll_for_response(ctx, 0, rid, &rep, checkAfter);
    if (res <= 0)
      return res;
  }
  res = cert_response(ctx, 0, rid, &rep, checkAfter, req_type, rep_type);
  err:
  OSSL_CMP_MSG_free(rep);
  return res;
}

c_fn X509 * OSSL_CMP_exec_certreq(OSSL_CMP_CTX * ctx, int req_type, const OSSL_CRMF_MSG * crm) {
  OSSL_CMP_MSG * rep = ((void *)0);
  int is_p10 = req_type == 4;
  int rid = is_p10 ? -1 : 0;
  int rep_type = is_p10 ? 3 : req_type + 1;
  X509 * result = ((void *)0);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 885, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  if (!initial_certreq(ctx, req_type, crm, &rep, rep_type))
    goto err;
  if (!save_senderNonce_if_waiting(ctx, rep, rid))
    goto err;
  if (cert_response(ctx, 1, rid, &rep, ((void *)0), req_type, rep_type) <= 0)
    goto err;
  result = ctx->newCert;
  err:
  OSSL_CMP_MSG_free(rep);
  return result;
}

c_fn int OSSL_CMP_exec_RR_ses(OSSL_CMP_CTX * ctx) {
  OSSL_CMP_MSG * rr = ((void *)0);
  OSSL_CMP_MSG * rp = ((void *)0);
  const int num_RevDetails = 1;
  const int rsid = 0;
  OSSL_CMP_REVREPCONTENT * rrep = ((void *)0);
  OSSL_CMP_PKISI * si = ((void *)0);
  char buf[1024];
  int ret = 0;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 917, __func__), ERR_set_error)((58), (100), ((void *)0));
    return 0;
  }
  ctx->status = -3;
  if (ctx->oldCert == ((void *)0) && ctx->p10CSR == ((void *)0) && (ctx->serialNumber == ((void *)0) || ctx->issuer == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 923, __func__), ERR_set_error)((58), (168), ((void *)0));
    return 0;
  }
  if ((rr = ossl_cmp_rr_new(ctx)) == ((void *)0))
    goto end;
  if (!send_receive_also_delayed(ctx, rr, &rp, 12))
    goto end;
  rrep = rp->body->value.rp;
  if (OPENSSL_sk_num(ossl_check_const_OSSL_CMP_PKISI_sk_type(rrep->status)) != num_RevDetails) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 937, __func__), ERR_set_error)((58), (188), ((void *)0));
    goto end;
  }
  si = ossl_cmp_revrepcontent_get_pkisi(rrep, rsid);
  if (!save_statusInfo(ctx, si))
    goto err;
  switch (ossl_cmp_pkisi_get_status(si)) {
  case 0:
    ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_client.c", 953, "INFO", "%s", "revocation accepted (PKIStatus=accepted)");
  ret = 1;
  break;
  case 1:
    ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_client.c", 957, "INFO", "%s", "revocation accepted (PKIStatus=grantedWithMods)");
  ret = 1;
  break;
  case 2:
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 961, __func__), ERR_set_error)((58), (182), ((void *)0));
  goto err;
  case 4:
    ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_client.c", 964, "INFO", "%s", "revocation accepted (PKIStatus=revocationWarning)");
  ret = 1;
  break;
  case 5:
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_client.c", 970, "WARN", "%s", "revocation accepted (PKIStatus=revocationNotification)");
  ret = 1;
  break;
  case 3:
  case 6:
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 975, __func__), ERR_set_error)((58), (185), ((void *)0));
  goto err;
  default:
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 978, __func__), ERR_set_error)((58), (186), ((void *)0));
  goto err;
  }
  if (OPENSSL_sk_num(ossl_check_const_OSSL_CRMF_CERTID_sk_type(rrep->revCerts)) >= 1) {
    OSSL_CRMF_CERTID * cid;
    OSSL_CRMF_CERTTEMPLATE * tmpl = sk_OSSL_CMP_REVDETAILS_value(rr->body->value.rr, rsid)->certDetails;
    const X509_NAME * issuer = OSSL_CRMF_CERTTEMPLATE_get0_issuer(tmpl);
    const ASN1_INTEGER * serial = OSSL_CRMF_CERTTEMPLATE_get0_serialNumber(tmpl);
    if (OPENSSL_sk_num(ossl_check_const_OSSL_CRMF_CERTID_sk_type(rrep->revCerts)) != num_RevDetails) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 990, __func__), ERR_set_error)((58), (188), ((void *)0));
      ret = 0;
      goto err;
    }
    if ((cid = ossl_cmp_revrepcontent_get_CertId(rrep, rsid)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 995, __func__), ERR_set_error)((58), (165), ((void *)0));
      ret = 0;
      goto err;
    }
    if (issuer != ((void *)0) && X509_NAME_cmp(issuer, OSSL_CRMF_CERTID_get0_issuer(cid)) != 0) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 1007, __func__), ERR_set_error)((58), (187), ((void *)0));
      ret = 0;
      goto err;
    }
    if (serial != ((void *)0) && ASN1_INTEGER_cmp(serial, OSSL_CRMF_CERTID_get0_serialNumber(cid)) != 0) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 1017, __func__), ERR_set_error)((58), (173), ((void *)0));
      ret = 0;
      goto err;
    }
  }
  if (rrep->crls != ((void *)0) && OPENSSL_sk_num(ossl_check_const_X509_CRL_sk_type(rrep->crls)) != num_RevDetails) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 1026, __func__), ERR_set_error)((58), (188), ((void *)0));
    ret = 0;
    goto err;
  }
  err:
  if (ret == 0 && OSSL_CMP_CTX_snprint_PKIStatus(ctx, buf, (sizeof((buf)))) != ((void *)0))
    ERR_add_error_data(1, buf);
  end:
  OSSL_CMP_MSG_free(rr);
  OSSL_CMP_MSG_free(rp);
  return ret;
}

c_fn struct stack_st_OSSL_CMP_ITAV * OSSL_CMP_exec_GENM_ses(OSSL_CMP_CTX * ctx) {
  OSSL_CMP_MSG * genm;
  OSSL_CMP_MSG * genp = ((void *)0);
  struct stack_st_OSSL_CMP_ITAV * itavs = ((void *)0);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_client.c", 1049, __func__), ERR_set_error)((58), (100), ((void *)0));
    return ((void *)0);
  }
  ctx->status = -3;
  if ((genm = ossl_cmp_genm_new(ctx)) == ((void *)0))
    goto err;
  if (!send_receive_also_delayed(ctx, genm, &genp, 22))
    goto err;
  ctx->status = 0;
  itavs = genp->body->value.genp;
  if (itavs == ((void *)0))
    itavs = ((struct stack_st_OSSL_CMP_ITAV *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_OSSL_CMP_ITAV_cmpfunc_thunk), sk_OSSL_CMP_ITAV_copyfunc_thunk), sk_OSSL_CMP_ITAV_freefunc_thunk));
  genp->body->value.genp = ((void *)0);
  err:
  OSSL_CMP_MSG_free(genm);
  OSSL_CMP_MSG_free(genp);
  return itavs;
}

c_tu_end sourceTU

end OpenSSL.CryptoCmp.CmpClient
