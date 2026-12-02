import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCmp.CmpGenm

open C99

c_tu_begin sourceTU "crypto/cmp/cmp_genm.c"


c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_shift(OPENSSL_STACK * st);

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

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

c_fwd struct stack_st_ASN1_UTF8STRING;

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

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

c_typedef int (*X509_STORE_CTX_verify_cb)(int, X509_STORE_CTX *);

c_typedef int (*X509_STORE_CTX_get_issuer_fn)(X509 * *, X509_STORE_CTX *, const X509 *);

c_typedef int (*X509_STORE_CTX_check_issued_fn)(X509_STORE_CTX *, const X509 *, const X509 *);

c_proto X509_STORE * X509_STORE_new(void);

c_proto void X509_STORE_free(X509_STORE * xs);

c_proto struct stack_st_X509 * X509_STORE_get1_all_certs(X509_STORE * xs);

c_proto int X509_STORE_set1_param(X509_STORE * xs, const X509_VERIFY_PARAM * pm);

c_proto X509_VERIFY_PARAM * X509_STORE_get0_param(const X509_STORE * xs);

c_proto X509_STORE_CTX_verify_cb X509_STORE_get_verify_cb(const X509_STORE * xs);

c_proto X509_STORE_CTX * X509_STORE_CTX_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto void X509_STORE_CTX_free(X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_init(X509_STORE_CTX * ctx, X509_STORE * trust_store, const X509 * target, struct stack_st_X509 * untrusted);

c_proto X509_STORE * X509_STORE_CTX_get0_store(const X509_STORE_CTX * ctx);

c_proto struct stack_st_X509 * X509_STORE_CTX_get0_untrusted(const X509_STORE_CTX * ctx);

c_proto void X509_STORE_CTX_set_verify_cb(X509_STORE_CTX * ctx, X509_STORE_CTX_verify_cb verify);

c_proto X509_STORE_CTX_check_issued_fn X509_STORE_CTX_get_check_issued(const X509_STORE_CTX * ctx);

c_proto int X509_STORE_add_cert(X509_STORE * xs, const X509 * x);

c_proto int X509_STORE_CTX_get_error(const X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_get_error_depth(const X509_STORE_CTX * ctx);

c_proto struct stack_st_X509 * X509_STORE_CTX_get0_chain(const X509_STORE_CTX * ctx);

c_proto void X509_STORE_CTX_set_flags(X509_STORE_CTX * ctx, unsigned long flags);

c_typedef BIO * (*OSSL_HTTP_bio_cb_t)(BIO *, void *, int, int);

c_proto extern X509 * X509_dup(const X509 * a);

c_proto int X509_check_certificate_times(const X509_VERIFY_PARAM * vpm, const X509 * x, int * error);

c_proto extern void X509_free(X509 * a);

c_proto char * X509_NAME_oneline(const X509_NAME * a, char * buf, int size);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto int X509_up_ref(X509 * x);

c_proto int X509_CRL_up_ref(X509_CRL * crl);

c_proto int X509_add_cert(struct stack_st_X509 * sk, const X509 * cert, int flags);

c_proto int X509_add_certs(struct stack_st_X509 * sk, const struct stack_st_X509 * certs, int flags);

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

c_proto uint32_t X509_get_extension_flags(const X509 * x);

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

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_CMP_ITAV_sk_type(const struct stack_st_OSSL_CMP_ITAV * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OSSL_CMP_ITAV_sk_type(struct stack_st_OSSL_CMP_ITAV * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct ossl_cmp_crlstatus_st;

c_typedef struct ossl_cmp_crlstatus_st OSSL_CMP_CRLSTATUS;

c_fwd struct stack_st_OSSL_CMP_CRLSTATUS;

c_typedef int (*sk_OSSL_CMP_CRLSTATUS_compfunc)(const OSSL_CMP_CRLSTATUS *const *, const OSSL_CMP_CRLSTATUS *const *);

c_typedef void (*sk_OSSL_CMP_CRLSTATUS_freefunc)(OSSL_CMP_CRLSTATUS *);

c_typedef OSSL_CMP_CRLSTATUS * (*sk_OSSL_CMP_CRLSTATUS_copyfunc)(const OSSL_CMP_CRLSTATUS *);

c_fn static inline void sk_OSSL_CMP_CRLSTATUS_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_CMP_CRLSTATUS_freefunc freefunc = (sk_OSSL_CMP_CRLSTATUS_freefunc)freefunc_arg;
  freefunc((OSSL_CMP_CRLSTATUS *)ptr);
}

c_fn static inline void * sk_OSSL_CMP_CRLSTATUS_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_CMP_CRLSTATUS_copyfunc copyfunc = (sk_OSSL_CMP_CRLSTATUS_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_CMP_CRLSTATUS *)ptr);
}

c_fn static inline int sk_OSSL_CMP_CRLSTATUS_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_CMP_CRLSTATUS *const *, const OSSL_CMP_CRLSTATUS *const *) = (int (*)(const OSSL_CMP_CRLSTATUS *const *, const OSSL_CMP_CRLSTATUS *const *))(cmp);
  const OSSL_CMP_CRLSTATUS *const * at = (const OSSL_CMP_CRLSTATUS *const *)a;
  const OSSL_CMP_CRLSTATUS *const * bt = (const OSSL_CMP_CRLSTATUS *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_CMP_CRLSTATUS * ossl_check_OSSL_CMP_CRLSTATUS_type(OSSL_CMP_CRLSTATUS * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OSSL_CMP_CRLSTATUS_sk_type(struct stack_st_OSSL_CMP_CRLSTATUS * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_OSSL_CMP_CRLSTATUS_compfunc_type(sk_OSSL_CMP_CRLSTATUS_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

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

c_proto ASN1_OBJECT * OSSL_CMP_ITAV_get0_type(const OSSL_CMP_ITAV * itav);

c_proto void OSSL_CMP_ITAV_free(OSSL_CMP_ITAV * itav);

c_proto OSSL_CMP_ITAV * OSSL_CMP_ITAV_new_caCerts(const struct stack_st_X509 * caCerts);

c_proto int OSSL_CMP_ITAV_get0_caCerts(const OSSL_CMP_ITAV * itav, struct stack_st_X509 * * out);

c_proto OSSL_CMP_ITAV * OSSL_CMP_ITAV_new_rootCaCert(const X509 * rootCaCert);

c_proto int OSSL_CMP_ITAV_get0_rootCaKeyUpdate(const OSSL_CMP_ITAV * itav, X509 * * newWithNew, X509 * * newWithOld, X509 * * oldWithNew);

c_proto OSSL_CMP_CRLSTATUS * OSSL_CMP_CRLSTATUS_create(const X509_CRL * crl, const X509 * cert, int only_DN);

c_proto void OSSL_CMP_CRLSTATUS_free(OSSL_CMP_CRLSTATUS * crlstatus);

c_proto OSSL_CMP_ITAV * OSSL_CMP_ITAV_new0_crlStatusList(struct stack_st_OSSL_CMP_CRLSTATUS * crlStatusList);

c_proto int OSSL_CMP_ITAV_get0_crls(const OSSL_CMP_ITAV * it, struct stack_st_X509_CRL * * out);

c_proto OSSL_CMP_ITAV * OSSL_CMP_ITAV_new0_certReqTemplate(OSSL_CRMF_CERTTEMPLATE * certTemplate, OSSL_CMP_ATAVS * keySpec);

c_proto int OSSL_CMP_ITAV_get1_certReqTemplate(const OSSL_CMP_ITAV * itav, OSSL_CRMF_CERTTEMPLATE * * certTemplate, OSSL_CMP_ATAVS * * keySpec);

c_proto OSSL_LIB_CTX * OSSL_CMP_CTX_get0_libctx(const OSSL_CMP_CTX * ctx);

c_proto const char * OSSL_CMP_CTX_get0_propq(const OSSL_CMP_CTX * ctx);

c_typedef OSSL_CMP_MSG * (*OSSL_CMP_transfer_cb_t)(OSSL_CMP_CTX *, const OSSL_CMP_MSG *);

c_proto X509_STORE * OSSL_CMP_CTX_get0_trustedStore(const OSSL_CMP_CTX * ctx);

c_proto int OSSL_CMP_CTX_push0_genm_ITAV(OSSL_CMP_CTX * ctx, OSSL_CMP_ITAV * itav);

c_typedef int (*OSSL_CMP_certConf_cb_t)(OSSL_CMP_CTX *, X509 *, int, const char * *);

c_proto int OSSL_CMP_CTX_get_status(const OSSL_CMP_CTX * ctx);

c_proto struct stack_st_OSSL_CMP_ITAV * OSSL_CMP_exec_GENM_ses(OSSL_CMP_CTX * ctx);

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

c_proto int ossl_x509_add_cert_new(struct stack_st_X509 * * sk, const X509 * cert, int flags);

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

c_struct ossl_cmp_crlsource_st {
  int type;
  union {
    DIST_POINT_NAME * dpn;
    GENERAL_NAMES * issuer;
  } value;
};

c_typedef struct ossl_cmp_crlsource_st OSSL_CMP_CRLSOURCE;

c_struct ossl_cmp_crlstatus_st {
  OSSL_CMP_CRLSOURCE * source;
  ASN1_TIME * thisUpdate;
};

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

c_proto int ossl_cmp_print_log(OSSL_CMP_severity level, const OSSL_CMP_CTX * ctx, const char * func, const char * file, int line, const char * level_str, const char * format, ...);

c_fn static const X509_VERIFY_PARAM * get0_trustedStore_vpm(const OSSL_CMP_CTX * ctx) {
  const X509_STORE * ts = OSSL_CMP_CTX_get0_trustedStore(ctx);
  return ts == ((void *)0) ? ((void *)0) : X509_STORE_get0_param(ts);
}

c_fn static void cert_msg(const char * func, const char * file, int lineno, OSSL_CMP_severity level, OSSL_CMP_CTX * ctx, const char * source, X509 * cert, const char * msg) {
  char * subj = X509_NAME_oneline(X509_get_subject_name(cert), ((void *)0), 0);
  ossl_cmp_print_log(level, ctx, func, file, lineno, level == 4 ? "WARN" : "ERR", "certificate from '%s' with subject '%s' %s", source, subj, msg);
  CRYPTO_free(subj, "crypto/cmp/cmp_genm.c", 31);
}

c_fn static int ossl_X509_check(OSSL_CMP_CTX * ctx, const char * source, X509 * cert, int type_CA, const X509_VERIFY_PARAM * vpm) {
  uint32_t ex_flags = X509_get_extension_flags(cert);
  int ret;
  int err;
  OSSL_CMP_severity level = vpm == ((void *)0) ? 4 : 3;
  ret = X509_check_certificate_times(vpm, cert, &err);
  if (!ret) {
    const char * msg;
    switch (err) {
    case 9:
      msg = "not yet valid";
    break;
    case 10:
      msg = "has expired";
    break;
    case 13:
      msg = "has an invalid not before field";
    break;
    case 14:
      msg = "has an invalid not after field";
    break;
    default:
      msg = "is invalid for an unspecfied reason";
    break;
    }
    cert_msg(__func__, "crypto/cmp/cmp_genm.c", 63, level, ctx, source, cert, msg);
  }
  if (type_CA >= 0 && (ex_flags & 64) == 0) {
    int is_CA = (ex_flags & 16) != 0;
    if ((type_CA != 0) != is_CA) {
      cert_msg(__func__, "crypto/cmp/cmp_genm.c", 70, level, ctx, source, cert, is_CA ? "is not an EE cert" : "is not a CA cert");
      ret = 0;
    }
  }
  return ret;
}

c_fn static int ossl_X509_check_all(OSSL_CMP_CTX * ctx, const char * source, struct stack_st_X509 * certs, int type_CA, const X509_VERIFY_PARAM * vpm) {
  int i;
  int ret = 1;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)); i++)
    ret = ossl_X509_check(ctx, source, ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certs), (i))), type_CA, vpm) && ret;
  return ret;
}

c_fn static OSSL_CMP_ITAV * get_genm_itav(OSSL_CMP_CTX * ctx, OSSL_CMP_ITAV * req, int expected, const char * desc) {
  struct stack_st_OSSL_CMP_ITAV * itavs = ((void *)0);
  int i;
  int n;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_genm.c", 101, __func__), ERR_set_error)((58), (103), ((void *)0));
    goto err;
  }
  if (OSSL_CMP_CTX_get_status(ctx) != -1) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_genm.c", 105, __func__), ERR_set_error)(58, 191, "client context in unsuitable state; should call CMPclient_reinit() before");
    goto err;
  }
  if (!OSSL_CMP_CTX_push0_genm_ITAV(ctx, req))
    goto err;
  req = ((void *)0);
  itavs = OSSL_CMP_exec_GENM_ses(ctx);
  if (itavs == ((void *)0)) {
    if (OSSL_CMP_CTX_get_status(ctx) != -3 && OSSL_CMP_CTX_get_status(ctx) != 2)
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_genm.c", 117, __func__), ERR_set_error)(58, 192, "with infoType %s", desc);
    return ((void *)0);
  }
  if ((n = OPENSSL_sk_num(ossl_check_const_OSSL_CMP_ITAV_sk_type(itavs))) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_genm.c", 123, __func__), ERR_set_error)(58, 193, "response on genm requesting infoType %s does not include suitable value", desc);
    OPENSSL_sk_free(ossl_check_OSSL_CMP_ITAV_sk_type(itavs));
    return ((void *)0);
  }
  if (n > 1)
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_genm.c", 132, "WARN", "response on genm contains %d ITAVs; will use the first ITAV with infoType id-it-%s", n, desc);
  for (i = 0; i < n; i++) {
    OSSL_CMP_ITAV * itav = ((OSSL_CMP_ITAV *)OPENSSL_sk_shift(ossl_check_OSSL_CMP_ITAV_sk_type(itavs)));
    ASN1_OBJECT * obj = OSSL_CMP_ITAV_get0_type(itav);
    char name[128];
    if (OBJ_obj2nid(obj) == expected) {
      for (i++; i < n; i++)
        OSSL_CMP_ITAV_free(((OSSL_CMP_ITAV *)OPENSSL_sk_shift(ossl_check_OSSL_CMP_ITAV_sk_type(itavs))));
      OPENSSL_sk_free(ossl_check_OSSL_CMP_ITAV_sk_type(itavs));
      return itav;
    }
    if (OBJ_obj2txt(name, (sizeof((name))), obj, 0) < 0)
      name[0] = '\x00';
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_genm.c", 149, "WARN", "genp contains InfoType '%s' while expecting 'id-it-%s'", name[0] == '\x00' ? "<unknown>" : name, desc);
    OSSL_CMP_ITAV_free(itav);
  }
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_genm.c", 152, __func__), ERR_set_error)(58, 193, "could not find any suitable ITAV for %s", desc);
  err:
  OPENSSL_sk_free(ossl_check_OSSL_CMP_ITAV_sk_type(itavs));
  OSSL_CMP_ITAV_free(req);
  return ((void *)0);
}

c_fn int OSSL_CMP_get1_caCerts(OSSL_CMP_CTX * ctx, struct stack_st_X509 * * out) {
  OSSL_CMP_ITAV * req;
  OSSL_CMP_ITAV * itav;
  struct stack_st_X509 * certs = ((void *)0);
  int ret = 0;
  if (out == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_genm.c", 168, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  *out = ((void *)0);
  if ((req = OSSL_CMP_ITAV_new_caCerts(((void *)0))) == ((void *)0))
    return 0;
  if ((itav = get_genm_itav(ctx, req, 1223, "caCerts")) == ((void *)0))
    return 0;
  if (!OSSL_CMP_ITAV_get0_caCerts(itav, &certs))
    goto end;
  ret = 1;
  if (certs == ((void *)0))
    goto end;
  if (!ossl_X509_check_all(ctx, "genp", certs, 1, get0_trustedStore_vpm(ctx))) {
    ret = 0;
    goto end;
  }
  *out = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_X509_compfunc_type(((void *)0)), (OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)))), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk));
  if (!X509_add_certs(*out, certs, 1 | 4)) {
    OPENSSL_sk_pop_free(ossl_check_X509_sk_type(*out), ossl_check_X509_freefunc_type(X509_free));
    *out = ((void *)0);
    ret = 0;
  }
  end:
  OSSL_CMP_ITAV_free(itav);
  return ret;
}

c_fn static int selfsigned_verify_cb(int ok, X509_STORE_CTX * store_ctx) {
  if (ok == 0 && X509_STORE_CTX_get_error_depth(store_ctx) == 0 && X509_STORE_CTX_get_error(store_ctx) == 18) {
    int i;
    struct stack_st_X509 * trust;
    struct stack_st_X509 * chain = X509_STORE_CTX_get0_chain(store_ctx);
    struct stack_st_X509 * untrusted = X509_STORE_CTX_get0_untrusted(store_ctx);
    X509_STORE_CTX_check_issued_fn check_issued = X509_STORE_CTX_get_check_issued(store_ctx);
    X509 * cert = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (0)));
    X509 * issuer;
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(untrusted)); i++) {
      cert = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(untrusted), (i)));
      if (!X509_add_cert(chain, cert, 1))
        return 0;
    }
    trust = X509_STORE_get1_all_certs(X509_STORE_CTX_get0_store(store_ctx));
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(trust)); i++) {
      issuer = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(trust), (i)));
      if ((*check_issued)(store_ctx, cert, issuer)) {
        if (X509_add_cert(chain, issuer, 1))
          ok = 1;
        break;
      }
    }
    OPENSSL_sk_pop_free(ossl_check_X509_sk_type(trust), ossl_check_X509_freefunc_type(X509_free));
    return ok;
  } else {
    X509_STORE * ts = X509_STORE_CTX_get0_store(store_ctx);
    X509_STORE_CTX_verify_cb verify_cb;
    if (ts == ((void *)0) || (verify_cb = X509_STORE_get_verify_cb(ts)) == ((void *)0))
      return ok;
    return (*verify_cb)(ok, store_ctx);
  }
}

c_fn static int verify_ss_cert(OSSL_LIB_CTX * libctx, const char * propq, X509_STORE * ts, struct stack_st_X509 * untrusted, X509 * target) {
  X509_STORE_CTX * csc = ((void *)0);
  int ok = 0;
  if (ts == ((void *)0) || target == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_genm.c", 252, __func__), ERR_set_error)((58), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((csc = X509_STORE_CTX_new_ex(libctx, propq)) == ((void *)0) || !X509_STORE_CTX_init(csc, ts, target, untrusted))
    goto err;
  X509_STORE_CTX_set_flags(csc, 16384);
  X509_STORE_CTX_set_verify_cb(csc, selfsigned_verify_cb);
  ok = X509_verify_cert(csc) > 0;
  err:
  X509_STORE_CTX_free(csc);
  return ok;
}

c_fn static int verify_ss_cert_trans(OSSL_CMP_CTX * ctx, X509 * trusted, X509 * trans, X509 * target, const char * desc) {
  X509_STORE * ts = OSSL_CMP_CTX_get0_trustedStore(ctx);
  struct stack_st_X509 * untrusted = ((void *)0);
  int res = 0;
  if (trusted != ((void *)0)) {
    X509_VERIFY_PARAM * vpm = (ts == ((void *)0)) ? ((void *)0) : X509_STORE_get0_param(ts);
    if ((ts = X509_STORE_new()) == ((void *)0))
      return 0;
    if (!X509_STORE_set1_param(ts, vpm) || !X509_STORE_add_cert(ts, trusted))
      goto err;
  }
  if (trans != ((void *)0) && !ossl_x509_add_cert_new(&untrusted, trans, 1))
    goto err;
  res = verify_ss_cert(OSSL_CMP_CTX_get0_libctx(ctx), OSSL_CMP_CTX_get0_propq(ctx), ts, untrusted, target);
  if (!res)
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_genm.c", 296, __func__), ERR_set_error)(58, 195, "failed to validate %s certificate received in genp %s", desc, trusted == ((void *)0) ? "using trust store" : "with given certificate as trust anchor");
  err:
  OPENSSL_sk_pop_free(ossl_check_X509_sk_type(untrusted), ossl_check_X509_freefunc_type(X509_free));
  if (trusted != ((void *)0))
    X509_STORE_free(ts);
  return res;
}

c_fn int OSSL_CMP_get1_rootCaKeyUpdate(OSSL_CMP_CTX * ctx, const X509 * oldWithOld, X509 * * newWithNew, X509 * * newWithOld, X509 * * oldWithNew) {
  X509 * oldWithOld_copy = ((void *)0);
  X509 * my_newWithOld;
  X509 * my_oldWithNew;
  OSSL_CMP_ITAV * req;
  OSSL_CMP_ITAV * itav;
  int res = 0;
  if (newWithNew == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_genm.c", 316, __func__), ERR_set_error)((58), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  *newWithNew = ((void *)0);
  if ((req = OSSL_CMP_ITAV_new_rootCaCert(oldWithOld)) == ((void *)0))
    return 0;
  itav = get_genm_itav(ctx, req, 1224, "rootCaKeyUpdate");
  if (itav == ((void *)0))
    return 0;
  if (!OSSL_CMP_ITAV_get0_rootCaKeyUpdate(itav, newWithNew, &my_newWithOld, &my_oldWithNew))
    goto end;
  if (*newWithNew == ((void *)0)) {
    res = 1;
    goto end;
  }
  if ((oldWithOld_copy = X509_dup(oldWithOld)) == ((void *)0) && oldWithOld != ((void *)0))
    goto end;
  if (!verify_ss_cert_trans(ctx, oldWithOld_copy, my_newWithOld, *newWithNew, "newWithNew")) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_genm.c", 339, __func__), ERR_set_error)((58), (195), ((void *)0));
    goto end;
  }
  if (my_oldWithNew != ((void *)0)) {
    if (oldWithOld == ((void *)0)) {
      ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_genm.c", 344, "WARN", "%s", "oldWithNew certificate received in genp for verifying oldWithOld, but oldWithOld was not provided");
    } else
      if (!verify_ss_cert_trans(ctx, *newWithNew, my_oldWithNew, oldWithOld_copy, "oldWithOld")) {
        (ERR_new(), ERR_set_debug("crypto/cmp/cmp_genm.c", 347, __func__), ERR_set_error)((58), (195), ((void *)0));
        goto end;
      }
  }
  if (!X509_up_ref(*newWithNew))
    goto end;
  if (newWithOld != ((void *)0) && (*newWithOld = my_newWithOld) != ((void *)0) && !X509_up_ref(*newWithOld))
    goto free;
  if (oldWithNew == ((void *)0) || (*oldWithNew = my_oldWithNew) == ((void *)0) || X509_up_ref(*oldWithNew)) {
    res = 1;
    goto end;
  }
  if (newWithOld != ((void *)0))
    X509_free(*newWithOld);
  free:
  X509_free(*newWithNew);
  end:
  OSSL_CMP_ITAV_free(itav);
  X509_free(oldWithOld_copy);
  return res;
}

c_fn int OSSL_CMP_get1_crlUpdate(OSSL_CMP_CTX * ctx, const X509 * crlcert, const X509_CRL * last_crl, X509_CRL * * crl) {
  OSSL_CMP_CRLSTATUS * status = ((void *)0);
  struct stack_st_OSSL_CMP_CRLSTATUS * list = ((void *)0);
  OSSL_CMP_ITAV * req = ((void *)0);
  OSSL_CMP_ITAV * itav = ((void *)0);
  struct stack_st_X509_CRL * crls = ((void *)0);
  int res = 0;
  if (crl == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_genm.c", 382, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  *crl = ((void *)0);
  if ((status = OSSL_CMP_CRLSTATUS_create(last_crl, crlcert, 1)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_genm.c", 388, __func__), ERR_set_error)((58), (198), ((void *)0));
    goto end;
  }
  if ((list = ((struct stack_st_OSSL_CMP_CRLSTATUS *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_OSSL_CMP_CRLSTATUS_compfunc_type(((void *)0)), (1)), sk_OSSL_CMP_CRLSTATUS_cmpfunc_thunk), sk_OSSL_CMP_CRLSTATUS_copyfunc_thunk), sk_OSSL_CMP_CRLSTATUS_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_genm.c", 392, __func__), ERR_set_error)((58), (198), ((void *)0));
    goto end;
  }
  (void)OPENSSL_sk_push(ossl_check_OSSL_CMP_CRLSTATUS_sk_type(list), ossl_check_OSSL_CMP_CRLSTATUS_type(status));
  if ((req = OSSL_CMP_ITAV_new0_crlStatusList(list)) == ((void *)0))
    goto end;
  status = ((void *)0);
  list = ((void *)0);
  if ((itav = get_genm_itav(ctx, req, 1257, "crl")) == ((void *)0))
    goto end;
  if (!OSSL_CMP_ITAV_get0_crls(itav, &crls))
    goto end;
  if (crls == ((void *)0)) {
    res = 1;
    goto end;
  }
  if (OPENSSL_sk_num(ossl_check_const_X509_CRL_sk_type(crls)) != 1) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_genm.c", 413, __func__), ERR_set_error)(58, 193, "Unexpected number of CRLs in genp: %d", OPENSSL_sk_num(ossl_check_const_X509_CRL_sk_type(crls)));
    goto end;
  }
  if ((*crl = ((X509_CRL *)OPENSSL_sk_value(ossl_check_const_X509_CRL_sk_type(crls), (0)))) == ((void *)0) || !X509_CRL_up_ref(*crl)) {
    *crl = ((void *)0);
    goto end;
  }
  res = 1;
  end:
  OSSL_CMP_CRLSTATUS_free(status);
  OPENSSL_sk_free(ossl_check_OSSL_CMP_CRLSTATUS_sk_type(list));
  OSSL_CMP_ITAV_free(itav);
  return res;
}

c_fn int OSSL_CMP_get1_certReqTemplate(OSSL_CMP_CTX * ctx, OSSL_CRMF_CERTTEMPLATE * * certTemplate, OSSL_CMP_ATAVS * * keySpec) {
  OSSL_CMP_ITAV * req;
  OSSL_CMP_ITAV * itav = ((void *)0);
  int res = 0;
  if (keySpec != ((void *)0))
    *keySpec = ((void *)0);
  if (certTemplate == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_genm.c", 441, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  *certTemplate = ((void *)0);
  if ((req = OSSL_CMP_ITAV_new0_certReqTemplate(((void *)0), ((void *)0))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_genm.c", 447, __func__), ERR_set_error)((58), (197), ((void *)0));
    return 0;
  }
  if ((itav = get_genm_itav(ctx, req, 1225, "certReqTemplate")) == ((void *)0))
    return 0;
  if (!OSSL_CMP_ITAV_get1_certReqTemplate(itav, certTemplate, keySpec))
    goto end;
  res = 1;
  end:
  OSSL_CMP_ITAV_free(itav);
  return res;
}

c_tu_end sourceTU

end OpenSSL.CryptoCmp.CmpGenm
