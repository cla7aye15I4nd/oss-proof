import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoOcsp.OcspVfy

open C99

c_tu_begin sourceTU "crypto/ocsp/ocsp_vfy.c"


c_typedef unsigned long size_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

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

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto OPENSSL_STACK * OPENSSL_sk_dup(const OPENSSL_STACK * st);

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

c_fwd struct ocsp_responder_id_st;

c_typedef struct ocsp_responder_id_st OCSP_RESPID;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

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

c_proto int ASN1_item_verify_ex(const ASN1_ITEM * it, const X509_ALGOR * alg, const ASN1_BIT_STRING * signature, const void * data, const ASN1_OCTET_STRING * id, EVP_PKEY * pkey, OSSL_LIB_CTX * libctx, const char * propq);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_proto int EVP_MD_get_size(const EVP_MD * md);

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

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_fwd struct X509_crl_info_st;

c_typedef struct X509_crl_info_st X509_CRL_INFO;

c_fwd struct stack_st_OCSP_RESPONSE;

c_proto int X509_check_trust(const X509 * x, int id, int flags);

c_proto int X509_verify_cert(X509_STORE_CTX * ctx);

c_typedef int (*X509_STORE_CTX_get_issuer_fn)(X509 * *, X509_STORE_CTX *, const X509 *);

c_typedef int (*X509_STORE_CTX_check_issued_fn)(X509_STORE_CTX *, const X509 *, const X509 *);

c_proto X509_STORE_CTX * X509_STORE_CTX_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto void X509_STORE_CTX_free(X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_init(X509_STORE_CTX * ctx, X509_STORE * trust_store, const X509 * target, struct stack_st_X509 * untrusted);

c_proto int X509_STORE_CTX_get_error(const X509_STORE_CTX * ctx);

c_proto struct stack_st_X509 * X509_STORE_CTX_get1_chain(const X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_set_purpose(X509_STORE_CTX * ctx, int purpose);

c_proto int X509_STORE_CTX_set_trust(X509_STORE_CTX * ctx, int trust);

c_proto X509_VERIFY_PARAM * X509_STORE_CTX_get0_param(const X509_STORE_CTX * ctx);

c_proto int X509_VERIFY_PARAM_set_flags(X509_VERIFY_PARAM * param, unsigned long flags);

c_proto int X509_VERIFY_PARAM_clear_flags(X509_VERIFY_PARAM * param, unsigned long flags);

c_proto const char * X509_verify_cert_error_string(long n);

c_proto int X509_pubkey_digest(const X509 * data, const EVP_MD * type, unsigned char * md, unsigned int * len);

c_proto int X509_NAME_digest(const X509_NAME * data, const EVP_MD * type, unsigned char * md, unsigned int * len);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

c_proto int X509_add_certs(struct stack_st_X509 * sk, const struct stack_st_X509 * certs, int flags);

c_proto int X509_get_ext_by_NID(const X509 * x, int nid, int lastpos);

c_proto X509 * X509_find_by_subject(const struct stack_st_X509 * sk, const X509_NAME * name);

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

c_proto uint32_t X509_get_extended_key_usage(const X509 * x);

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

c_fwd struct ocsp_cert_id_st;

c_typedef struct ocsp_cert_id_st OCSP_CERTID;

c_fwd struct ocsp_req_info_st;

c_typedef struct ocsp_req_info_st OCSP_REQINFO;

c_fwd struct ocsp_signature_st;

c_typedef struct ocsp_signature_st OCSP_SIGNATURE;

c_fwd struct ocsp_request_st;

c_typedef struct ocsp_request_st OCSP_REQUEST;

c_fwd struct stack_st_OCSP_ONEREQ;

c_fwd struct ocsp_revoked_info_st;

c_typedef struct ocsp_revoked_info_st OCSP_REVOKEDINFO;

c_fwd struct ocsp_cert_status_st;

c_typedef struct ocsp_cert_status_st OCSP_CERTSTATUS;

c_fwd struct ocsp_single_response_st;

c_typedef struct ocsp_single_response_st OCSP_SINGLERESP;

c_fwd struct stack_st_OCSP_SINGLERESP;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OCSP_SINGLERESP_sk_type(const struct stack_st_OCSP_SINGLERESP * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct ocsp_response_data_st;

c_typedef struct ocsp_response_data_st OCSP_RESPDATA;

c_fwd struct ocsp_basic_response_st;

c_typedef struct ocsp_basic_response_st OCSP_BASICRESP;

c_proto int OCSP_id_issuer_cmp(const OCSP_CERTID * a, const OCSP_CERTID * b);

c_proto extern const ASN1_ITEM * OCSP_RESPDATA_it(void);

c_proto extern const ASN1_ITEM * OCSP_REQINFO_it(void);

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

c_proto void ossl_x509_get0_libctx(const X509 * x, OSSL_LIB_CTX * * libctx, const char * * propq);

c_struct ocsp_cert_id_st {
  X509_ALGOR hashAlgorithm;
  ASN1_OCTET_STRING issuerNameHash;
  ASN1_OCTET_STRING issuerKeyHash;
  ASN1_INTEGER serialNumber;
};

c_struct ocsp_req_info_st {
  ASN1_INTEGER * version;
  GENERAL_NAME * requestorName;
  struct stack_st_OCSP_ONEREQ * requestList;
  struct stack_st_X509_EXTENSION * requestExtensions;
};

c_struct ocsp_signature_st {
  X509_ALGOR signatureAlgorithm;
  ASN1_BIT_STRING * signature;
  struct stack_st_X509 * certs;
};

c_struct ocsp_request_st {
  OCSP_REQINFO tbsRequest;
  OCSP_SIGNATURE * optionalSignature;
};

c_struct ocsp_responder_id_st {
  int type;
  union {
    X509_NAME * byName;
    ASN1_OCTET_STRING * byKey;
  } value;
};

c_struct ocsp_revoked_info_st {
  ASN1_GENERALIZEDTIME * revocationTime;
  ASN1_ENUMERATED * revocationReason;
};

c_struct ocsp_cert_status_st {
  int type;
  union {
    ASN1_NULL * good;
    OCSP_REVOKEDINFO * revoked;
    ASN1_NULL * unknown;
  } value;
};

c_struct ocsp_single_response_st {
  OCSP_CERTID * certId;
  OCSP_CERTSTATUS * certStatus;
  ASN1_GENERALIZEDTIME * thisUpdate;
  ASN1_GENERALIZEDTIME * nextUpdate;
  struct stack_st_X509_EXTENSION * singleExtensions;
};

c_struct ocsp_response_data_st {
  ASN1_INTEGER * version;
  OCSP_RESPID responderId;
  ASN1_GENERALIZEDTIME * producedAt;
  struct stack_st_OCSP_SINGLERESP * responses;
  struct stack_st_X509_EXTENSION * responseExtensions;
};

c_struct ocsp_basic_response_st {
  OCSP_RESPDATA tbsResponseData;
  X509_ALGOR signatureAlgorithm;
  ASN1_BIT_STRING * signature;
  struct stack_st_X509 * certs;
};

c_proto static int ocsp_find_signer(X509 * * psigner, OCSP_BASICRESP * bs, const struct stack_st_X509 * certs, unsigned long flags);

c_proto static X509 * ocsp_find_signer_sk(const struct stack_st_X509 * certs, OCSP_RESPID * id);

c_proto static int ocsp_check_issuer(OCSP_BASICRESP * bs, struct stack_st_X509 * chain);

c_proto static int ocsp_check_ids(struct stack_st_OCSP_SINGLERESP * sresp, OCSP_CERTID * * ret);

c_proto static int ocsp_match_issuerid(X509 * cert, OCSP_CERTID * cid, struct stack_st_OCSP_SINGLERESP * sresp);

c_proto static int ocsp_check_delegated(X509 * x);

c_proto static int ocsp_req_find_signer(X509 * * psigner, OCSP_REQUEST * req, const X509_NAME * nm, const struct stack_st_X509 * certs, unsigned long flags);

c_fn static int ocsp_verify_signer(X509 * signer, int response, X509_STORE * st, unsigned long flags, struct stack_st_X509 * untrusted, struct stack_st_X509 * * chain) {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  X509_STORE_CTX * ctx;
  X509_VERIFY_PARAM * vp;
  int ret = -1;
  ossl_x509_get0_libctx(signer, &libctx, &propq);
  if ((ctx = X509_STORE_CTX_new_ex(libctx, propq)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_vfy.c", 43, __func__), ERR_set_error)((39), ((11 | (2 << 18L))), ((void *)0));
    goto end;
  }
  if (!X509_STORE_CTX_init(ctx, st, signer, untrusted)) {
    (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_vfy.c", 47, __func__), ERR_set_error)((39), ((11 | (2 << 18L))), ((void *)0));
    goto end;
  }
  if ((vp = X509_STORE_CTX_get0_param(ctx)) == ((void *)0))
    goto end;
  if ((flags & 4096) != 0)
    X509_VERIFY_PARAM_set_flags(vp, 524288);
  if (response && X509_get_ext_by_NID(signer, 369, -1) >= 0)
    X509_VERIFY_PARAM_clear_flags(vp, 4);
  X509_STORE_CTX_set_purpose(ctx, 8);
  X509_STORE_CTX_set_trust(ctx, 7);
  ret = X509_verify_cert(ctx);
  if (ret <= 0) {
    int err = X509_STORE_CTX_get_error(ctx);
    (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_vfy.c", 68, __func__), ERR_set_error)(39, 101, "Verify error: %s", X509_verify_cert_error_string(err));
    goto end;
  }
  if (chain != ((void *)0))
    *chain = X509_STORE_CTX_get1_chain(ctx);
  end:
  X509_STORE_CTX_free(ctx);
  return ret;
}

c_fn static int ocsp_verify(OCSP_REQUEST * req, OCSP_BASICRESP * bs, X509 * signer, unsigned long flags) {
  EVP_PKEY * skey;
  OSSL_LIB_CTX * libctx;
  const char * propq;
  int ret = 1;
  if ((flags & 4) == 0) {
    if ((skey = X509_get0_pubkey(signer)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_vfy.c", 90, __func__), ERR_set_error)((39), (130), ((void *)0));
      return -1;
    }
    ossl_x509_get0_libctx(signer, &libctx, &propq);
    if (req != ((void *)0))
      ret = ASN1_item_verify_ex((OCSP_REQINFO_it()), &(req)->optionalSignature->signatureAlgorithm, (req)->optionalSignature->signature, &(req)->tbsRequest, ((void *)0), skey, libctx, propq);
    else
      ret = ASN1_item_verify_ex((OCSP_RESPDATA_it()), &(bs)->signatureAlgorithm, (bs)->signature, &(bs)->tbsResponseData, ((void *)0), skey, libctx, propq);
    if (ret <= 0)
      (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_vfy.c", 99, __func__), ERR_set_error)((39), (117), ((void *)0));
  }
  return ret;
}

c_fn int OCSP_basic_verify(OCSP_BASICRESP * bs, const struct stack_st_X509 * certs, X509_STORE * st, unsigned long flags) {
  X509 * signer;
  X509 * x;
  struct stack_st_X509 * chain = ((void *)0);
  struct stack_st_X509 * untrusted = ((void *)0);
  int ret = ocsp_find_signer(&signer, bs, certs, flags);
  if (ret == 0) {
    (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_vfy.c", 114, __func__), ERR_set_error)((39), (118), ((void *)0));
    goto end;
  }
  if ((ret == 2) && (flags & 512) != 0)
    flags |= 16;
  if ((ret = ocsp_verify(((void *)0), bs, signer, flags)) <= 0)
    goto end;
  if ((flags & 16) == 0) {
    ret = -1;
    if ((flags & 8) == 0) {
      if ((untrusted = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_dup(ossl_check_const_X509_sk_type(bs->certs)), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk))) == ((void *)0))
        goto end;
      if (!X509_add_certs(untrusted, certs, 0))
        goto end;
    }
    ret = ocsp_verify_signer(signer, 1, st, flags, untrusted, &chain);
    if (ret <= 0)
      goto end;
    if ((flags & 256) != 0) {
      ret = 1;
      goto end;
    }
    ret = ocsp_check_issuer(bs, chain);
    if (ret != 0)
      goto end;
    if ((flags & 32) != 0)
      goto end;
    x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)) - 1)));
    if (X509_check_trust(x, 180, 0) != 1) {
      (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_vfy.c", 156, __func__), ERR_set_error)((39), (112), ((void *)0));
      ret = 0;
      goto end;
    }
    ret = 1;
  }
  end:
  OSSL_STACK_OF_X509_free(chain);
  OPENSSL_sk_free(ossl_check_X509_sk_type(untrusted));
  return ret;
}

c_fn int OCSP_resp_get0_signer(OCSP_BASICRESP * bs, X509 * * signer, const struct stack_st_X509 * extra_certs) {
  return ocsp_find_signer(signer, bs, extra_certs, 0) > 0;
}

c_fn static int ocsp_find_signer(X509 * * psigner, OCSP_BASICRESP * bs, const struct stack_st_X509 * certs, unsigned long flags) {
  X509 * signer;
  OCSP_RESPID * rid = &bs->tbsResponseData.responderId;
  if ((signer = ocsp_find_signer_sk(certs, rid)) != ((void *)0)) {
    *psigner = signer;
    return 2;
  }
  if ((flags & 2) == 0 && (signer = ocsp_find_signer_sk(bs->certs, rid))) {
    *psigner = signer;
    return 1;
  }
  *psigner = ((void *)0);
  return 0;
}

c_fn static X509 * ocsp_find_signer_sk(const struct stack_st_X509 * certs, OCSP_RESPID * id) {
  int i;
  int r;
  unsigned char tmphash[20];
  unsigned char * keyhash;
  EVP_MD * md;
  X509 * x;
  OSSL_LIB_CTX * libctx;
  const char * propq;
  if (id->type == 0)
    return X509_find_by_subject(certs, id->value.byName);
  if (id->value.byKey->length != 20)
    return ((void *)0);
  keyhash = id->value.byKey->data;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)); i++) {
    if ((x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certs), (i)))) != ((void *)0)) {
      ossl_x509_get0_libctx(x, &libctx, &propq);
      if ((md = EVP_MD_fetch(libctx, "SHA1", propq)) == ((void *)0))
        break;
      r = X509_pubkey_digest(x, md, tmphash, ((void *)0));
      EVP_MD_free(md);
      if (!r)
        break;
      if (memcmp(keyhash, tmphash, 20) == 0)
        return x;
    }
  }
  return ((void *)0);
}

c_fn static int ocsp_check_issuer(OCSP_BASICRESP * bs, struct stack_st_X509 * chain) {
  struct stack_st_OCSP_SINGLERESP * sresp = bs->tbsResponseData.responses;
  X509 * signer;
  X509 * sca;
  OCSP_CERTID * caid = ((void *)0);
  int ret;
  if (OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_vfy.c", 239, __func__), ERR_set_error)((39), (105), ((void *)0));
    return -1;
  }
  ret = ocsp_check_ids(sresp, &caid);
  if (ret <= 0)
    return ret;
  signer = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (0)));
  if (OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)) > 1) {
    sca = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (1)));
    ret = ocsp_match_issuerid(sca, caid, sresp);
    if (ret < 0)
      return ret;
    if (ret != 0) {
      if (ocsp_check_delegated(signer))
        return 1;
      return 0;
    }
  }
  return ocsp_match_issuerid(signer, caid, sresp);
}

c_fn static int ocsp_check_ids(struct stack_st_OCSP_SINGLERESP * sresp, OCSP_CERTID * * ret) {
  OCSP_CERTID * tmpid;
  OCSP_CERTID * cid;
  int i;
  int idcount;
  idcount = OPENSSL_sk_num(ossl_check_const_OCSP_SINGLERESP_sk_type(sresp));
  if (idcount <= 0) {
    (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_vfy.c", 283, __func__), ERR_set_error)((39), (111), ((void *)0));
    return -1;
  }
  cid = ((OCSP_SINGLERESP *)OPENSSL_sk_value(ossl_check_const_OCSP_SINGLERESP_sk_type(sresp), (0)))->certId;
  *ret = ((void *)0);
  for (i = 1; i < idcount; i++) {
    tmpid = ((OCSP_SINGLERESP *)OPENSSL_sk_value(ossl_check_const_OCSP_SINGLERESP_sk_type(sresp), (i)))->certId;
    if (OCSP_id_issuer_cmp(cid, tmpid)) {
      if (OBJ_cmp(tmpid->hashAlgorithm.algorithm, cid->hashAlgorithm.algorithm))
        return 2;
      return 0;
    }
  }
  *ret = cid;
  return 1;
}

c_fn static int ocsp_match_issuerid(X509 * cert, OCSP_CERTID * cid, struct stack_st_OCSP_SINGLERESP * sresp) {
  int ret = -1;
  EVP_MD * dgst = ((void *)0);
  if (cid != ((void *)0)) {
    char name[50];
    const X509_NAME * iname;
    int mdlen;
    unsigned char md[64];
    OBJ_obj2txt(name, (sizeof((name))), cid->hashAlgorithm.algorithm, 0);
    dgst = EVP_MD_fetch(((void *)0), name, ((void *)0));
    if (dgst == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_vfy.c", 329, __func__), ERR_set_error)((39), (119), ((void *)0));
      goto end;
    }
    mdlen = EVP_MD_get_size(dgst);
    if (mdlen <= 0) {
      (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_vfy.c", 335, __func__), ERR_set_error)((39), (107), ((void *)0));
      goto end;
    }
    if (cid->issuerNameHash.length != mdlen || cid->issuerKeyHash.length != mdlen) {
      ret = 0;
      goto end;
    }
    iname = X509_get_subject_name(cert);
    if (!X509_NAME_digest(iname, dgst, md, ((void *)0)))
      goto end;
    if (memcmp(md, cid->issuerNameHash.data, mdlen) != 0) {
      ret = 0;
      goto end;
    }
    if (!X509_pubkey_digest(cert, dgst, md, ((void *)0))) {
      (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_vfy.c", 350, __func__), ERR_set_error)((39), (102), ((void *)0));
      goto end;
    }
    ret = memcmp(md, cid->issuerKeyHash.data, mdlen) == 0;
    goto end;
  } else {
    int i;
    OCSP_CERTID * tmpid;
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OCSP_SINGLERESP_sk_type(sresp)); i++) {
      tmpid = ((OCSP_SINGLERESP *)OPENSSL_sk_value(ossl_check_const_OCSP_SINGLERESP_sk_type(sresp), (i)))->certId;
      ret = ocsp_match_issuerid(cert, tmpid, ((void *)0));
      if (ret <= 0)
        return ret;
    }
  }
  return 1;
  end:
  EVP_MD_free(dgst);
  return ret;
}

c_fn static int ocsp_check_delegated(X509 * x) {
  if ((X509_get_extension_flags(x) & 4) && (X509_get_extended_key_usage(x) & 32))
    return 1;
  (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_vfy.c", 378, __func__), ERR_set_error)((39), (103), ((void *)0));
  return 0;
}

c_fn int OCSP_request_verify(OCSP_REQUEST * req, const struct stack_st_X509 * certs, X509_STORE * store, unsigned long flags) {
  X509 * signer;
  const X509_NAME * nm;
  GENERAL_NAME * gen;
  int ret;
  if (!req->optionalSignature) {
    (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_vfy.c", 396, __func__), ERR_set_error)((39), (128), ((void *)0));
    return 0;
  }
  gen = req->tbsRequest.requestorName;
  if (!gen || gen->type != 4) {
    (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_vfy.c", 401, __func__), ERR_set_error)((39), (129), ((void *)0));
    return 0;
  }
  nm = gen->d.directoryName;
  ret = ocsp_req_find_signer(&signer, req, nm, certs, flags);
  if (ret <= 0) {
    (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_vfy.c", 407, __func__), ERR_set_error)((39), (118), ((void *)0));
    return 0;
  }
  if ((ret == 2) && (flags & 512) != 0)
    flags |= 16;
  if ((ret = ocsp_verify(req, ((void *)0), signer, flags)) <= 0)
    return 0;
  if ((flags & 16) != 0)
    return 1;
  return ocsp_verify_signer(signer, 0, store, flags, (flags & 8) != 0 ? ((void *)0) : req->optionalSignature->certs, ((void *)0)) > 0;
}

c_fn static int ocsp_req_find_signer(X509 * * psigner, OCSP_REQUEST * req, const X509_NAME * nm, const struct stack_st_X509 * certs, unsigned long flags) {
  X509 * signer;
  if ((flags & 2) == 0) {
    signer = X509_find_by_subject(req->optionalSignature->certs, nm);
    if (signer != ((void *)0)) {
      *psigner = signer;
      return 1;
    }
  }
  if ((signer = X509_find_by_subject(certs, nm)) != ((void *)0)) {
    *psigner = signer;
    return 2;
  }
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoOcsp.OcspVfy
