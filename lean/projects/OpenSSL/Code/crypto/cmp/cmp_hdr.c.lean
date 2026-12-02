import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCmp.CmpHdr

open C99

c_tu_begin sourceTU "crypto/cmp/cmp_hdr.c"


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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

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

c_proto extern void ASN1_TYPE_free(ASN1_TYPE * a);

c_fwd struct stack_st_ASN1_OBJECT;

c_fwd struct stack_st_ASN1_INTEGER;

c_proto ASN1_GENERALIZEDTIME * ASN1_GENERALIZEDTIME_set(ASN1_GENERALIZEDTIME * s, time_t t);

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
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_UTF8STRING_sk_type(struct stack_st_ASN1_UTF8STRING * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto extern ASN1_NULL * ASN1_NULL_new(void);

c_proto extern ASN1_GENERALIZEDTIME * ASN1_GENERALIZEDTIME_new(void);

c_proto int ASN1_INTEGER_get_int64(int64_t * pr, const ASN1_INTEGER * a);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_fwd struct stack_st_X509;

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

c_fwd struct stack_st_CONF_VALUE;

c_typedef BIO * (*OSSL_HTTP_bio_cb_t)(BIO *, void *, int, int);

c_proto const X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto const X509_NAME * X509_REQ_get_subject_name(const X509_REQ * req);

c_proto const X509_NAME_ENTRY * X509_NAME_get_entry(const X509_NAME * name, int loc);

c_typedef void * (*X509V3_EXT_NEW)(void);

c_typedef void (*X509V3_EXT_FREE)(void *);

c_typedef void * (*X509V3_EXT_D2I)(void *, const unsigned char * *, long);

c_typedef int (*X509V3_EXT_I2D)(const void *, unsigned char * *);

c_fwd struct v3_ext_method;

c_typedef struct stack_st_CONF_VALUE * (*X509V3_EXT_I2V)(const struct v3_ext_method *, void *, struct stack_st_CONF_VALUE *);

c_fwd struct v3_ext_ctx;

c_typedef void * (*X509V3_EXT_V2I)(const struct v3_ext_method *, struct v3_ext_ctx *, struct stack_st_CONF_VALUE *);

c_typedef char * (*X509V3_EXT_I2S)(const struct v3_ext_method *, void *);

c_typedef void * (*X509V3_EXT_S2I)(const struct v3_ext_method *, struct v3_ext_ctx *, const char *);

c_typedef int (*X509V3_EXT_I2R)(const struct v3_ext_method *, void *, BIO *, int);

c_typedef void * (*X509V3_EXT_R2I)(const struct v3_ext_method *, struct v3_ext_ctx *, const char *);

c_struct v3_ext_method {
  int ext_nid;
  int ext_flags;
  ASN1_ITEM_EXP * it;
  X509V3_EXT_NEW ext_new;
  X509V3_EXT_FREE ext_free;
  X509V3_EXT_D2I d2i;
  X509V3_EXT_I2D i2d;
  X509V3_EXT_I2S i2s;
  X509V3_EXT_S2I s2i;
  X509V3_EXT_I2V i2v;
  X509V3_EXT_V2I v2i;
  X509V3_EXT_I2R i2r;
  X509V3_EXT_R2I r2i;
  void * usr_data;
};

c_struct X509V3_CONF_METHOD_st {
  char * (*get_string)(void *, const char *, const char *);
  struct stack_st_CONF_VALUE * (*get_section)(void *, const char *);
  void (*free_string)(void *, char *);
  void (*free_section)(void *, struct stack_st_CONF_VALUE *);
};

c_typedef struct X509V3_CONF_METHOD_st X509V3_CONF_METHOD;

c_struct v3_ext_ctx {
  int flags;
  X509 * issuer_cert;
  X509 * subject_cert;
  X509_REQ * subject_req;
  X509_CRL * crl;
  X509V3_CONF_METHOD * db_meth;
  void * db;
  EVP_PKEY * issuer_pkey;
};

c_typedef struct v3_ext_method X509V3_EXT_METHOD;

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

c_proto int GENERAL_NAME_set1_X509_NAME(GENERAL_NAME * * tgt, const X509_NAME * src);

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

c_proto char * i2s_ASN1_OCTET_STRING(X509V3_EXT_METHOD * method, const ASN1_OCTET_STRING * ia5);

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

c_proto extern OSSL_CMP_ITAV * OSSL_CMP_ITAV_dup(const OSSL_CMP_ITAV * a);

c_fwd struct stack_st_OSSL_CMP_ITAV;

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

c_fwd struct stack_st_OSSL_CMP_PKISI;

c_fwd struct ossl_cmp_certrepmessage_st;

c_typedef struct ossl_cmp_certrepmessage_st OSSL_CMP_CERTREPMESSAGE;

c_fwd struct stack_st_OSSL_CMP_POLLREP;

c_typedef struct stack_st_OSSL_CMP_POLLREP OSSL_CMP_POLLREPCONTENT;

c_fwd struct stack_st_OSSL_CMP_CERTRESPONSE;

c_typedef struct stack_st_ASN1_UTF8STRING OSSL_CMP_PKIFREETEXT;

c_proto OSSL_CMP_ITAV * OSSL_CMP_ITAV_create(ASN1_OBJECT * type, ASN1_TYPE * value);

c_proto int OSSL_CMP_ITAV_push0_stack_item(struct stack_st_OSSL_CMP_ITAV * * sk_p, OSSL_CMP_ITAV * itav);

c_proto void OSSL_CMP_ITAV_free(OSSL_CMP_ITAV * itav);

c_typedef OSSL_CMP_MSG * (*OSSL_CMP_transfer_cb_t)(OSSL_CMP_CTX *, const OSSL_CMP_MSG *);

c_typedef int (*OSSL_CMP_certConf_cb_t)(OSSL_CMP_CTX *, X509 *, int, const char * *);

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

c_proto int ossl_cmp_sk_ASN1_UTF8STRING_push_str(struct stack_st_ASN1_UTF8STRING * sk, const char * text, size_t len);

c_proto int ossl_cmp_asn1_octet_string_set1(ASN1_OCTET_STRING * * tgt, const ASN1_OCTET_STRING * src);

c_proto int ossl_cmp_asn1_octet_string_set1_bytes(ASN1_OCTET_STRING * * tgt, const unsigned char * bytes, int len);

c_proto int ossl_cmp_print_log(OSSL_CMP_severity level, const OSSL_CMP_CTX * ctx, const char * func, const char * file, int line, const char * level_str, const char * format, ...);

c_proto int ossl_cmp_hdr_set_pvno(OSSL_CMP_PKIHEADER * hdr, int pvno);

c_proto int ossl_cmp_hdr_set1_sender(OSSL_CMP_PKIHEADER * hdr, const X509_NAME * nm);

c_proto int ossl_cmp_hdr_set1_recipient(OSSL_CMP_PKIHEADER * hdr, const X509_NAME * nm);

c_proto int ossl_cmp_hdr_update_messageTime(OSSL_CMP_PKIHEADER * hdr);

c_proto int ossl_cmp_hdr_push1_freeText(OSSL_CMP_PKIHEADER * hdr, ASN1_UTF8STRING * text);

c_proto int ossl_cmp_hdr_generalInfo_push0_item(OSSL_CMP_PKIHEADER * hdr, OSSL_CMP_ITAV * itav);

c_proto int ossl_cmp_hdr_set_transactionID(OSSL_CMP_CTX * ctx, OSSL_CMP_PKIHEADER * hdr);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_fn int ossl_cmp_hdr_set_pvno(OSSL_CMP_PKIHEADER * hdr, int pvno) {
  if (!__builtin_expect(!!((hdr != ((void *)0)) != 0), 1))
    return 0;
  return ASN1_INTEGER_set(hdr->pvno, pvno);
}

c_fn int ossl_cmp_hdr_get_pvno(const OSSL_CMP_PKIHEADER * hdr) {
  int64_t pvno;
  if (!__builtin_expect(!!((hdr != ((void *)0)) != 0), 1))
    return -1;
  if (!ASN1_INTEGER_get_int64(&pvno, hdr->pvno) || pvno < 0 || pvno > 2147483647)
    return -1;
  return (int)pvno;
}

c_fn int ossl_cmp_hdr_get_protection_nid(const OSSL_CMP_PKIHEADER * hdr) {
  if (!__builtin_expect(!!((hdr != ((void *)0)) != 0), 1) || hdr->protectionAlg == ((void *)0))
    return 0;
  return OBJ_obj2nid(hdr->protectionAlg->algorithm);
}

c_fn ASN1_OCTET_STRING * OSSL_CMP_HDR_get0_transactionID(const OSSL_CMP_PKIHEADER * hdr) {
  if (hdr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_hdr.c", 46, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return hdr->transactionID;
}

c_fn ASN1_OCTET_STRING * ossl_cmp_hdr_get0_senderNonce(const OSSL_CMP_PKIHEADER * hdr) {
  if (!__builtin_expect(!!((hdr != ((void *)0)) != 0), 1))
    return ((void *)0);
  return hdr->senderNonce;
}

c_fn ASN1_OCTET_STRING * OSSL_CMP_HDR_get0_recipNonce(const OSSL_CMP_PKIHEADER * hdr) {
  if (hdr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_hdr.c", 62, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return hdr->recipNonce;
}

c_fn struct stack_st_OSSL_CMP_ITAV * OSSL_CMP_HDR_get0_geninfo_ITAVs(const OSSL_CMP_PKIHEADER * hdr) {
  if (hdr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_hdr.c", 72, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return hdr->generalInfo;
}

c_fn int ossl_cmp_general_name_is_NULL_DN(GENERAL_NAME * name) {
  return name == ((void *)0) || (name->type == 4 && (X509_NAME_get_entry(name->d.directoryName, 0) == ((void *)0)));
}

c_fn int ossl_cmp_hdr_set1_sender(OSSL_CMP_PKIHEADER * hdr, const X509_NAME * nm) {
  if (!__builtin_expect(!!((hdr != ((void *)0)) != 0), 1))
    return 0;
  return GENERAL_NAME_set1_X509_NAME(&hdr->sender, nm);
}

c_fn int ossl_cmp_hdr_set1_recipient(OSSL_CMP_PKIHEADER * hdr, const X509_NAME * nm) {
  if (!__builtin_expect(!!((hdr != ((void *)0)) != 0), 1))
    return 0;
  return GENERAL_NAME_set1_X509_NAME(&hdr->recipient, nm);
}

c_fn int ossl_cmp_hdr_update_messageTime(OSSL_CMP_PKIHEADER * hdr) {
  if (!__builtin_expect(!!((hdr != ((void *)0)) != 0), 1))
    return 0;
  if (hdr->messageTime == ((void *)0) && (hdr->messageTime = ASN1_GENERALIZEDTIME_new()) == ((void *)0))
    return 0;
  return ASN1_GENERALIZEDTIME_set(hdr->messageTime, time(((void *)0))) != ((void *)0);
}

c_fn static int set_random(ASN1_OCTET_STRING * * tgt, OSSL_CMP_CTX * ctx, int len) {
  unsigned char * bytes = CRYPTO_malloc(len, "crypto/cmp/cmp_hdr.c", 117);
  int res = 0;
  if (bytes == ((void *)0) || RAND_bytes_ex(ctx->libctx, bytes, len, 0) <= 0)
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_hdr.c", 121, __func__), ERR_set_error)((58), (110), ((void *)0));
  else
    res = ossl_cmp_asn1_octet_string_set1_bytes(tgt, bytes, len);
  CRYPTO_free(bytes, "crypto/cmp/cmp_hdr.c", 124);
  return res;
}

c_fn int ossl_cmp_hdr_set1_senderKID(OSSL_CMP_PKIHEADER * hdr, const ASN1_OCTET_STRING * senderKID) {
  if (!__builtin_expect(!!((hdr != ((void *)0)) != 0), 1))
    return 0;
  return ossl_cmp_asn1_octet_string_set1(&hdr->senderKID, senderKID);
}

c_fn int ossl_cmp_hdr_push0_freeText(OSSL_CMP_PKIHEADER * hdr, ASN1_UTF8STRING * text) {
  if (!__builtin_expect(!!((hdr != ((void *)0) && text != ((void *)0)) != 0), 1))
    return 0;
  if (hdr->freeText == ((void *)0) && (hdr->freeText = ((struct stack_st_ASN1_UTF8STRING *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ASN1_UTF8STRING_cmpfunc_thunk), sk_ASN1_UTF8STRING_copyfunc_thunk), sk_ASN1_UTF8STRING_freefunc_thunk))) == ((void *)0))
    return 0;
  return OPENSSL_sk_push(ossl_check_ASN1_UTF8STRING_sk_type(hdr->freeText), ossl_check_ASN1_UTF8STRING_type(text));
}

c_fn int ossl_cmp_hdr_push1_freeText(OSSL_CMP_PKIHEADER * hdr, ASN1_UTF8STRING * text) {
  if (!__builtin_expect(!!((hdr != ((void *)0) && text != ((void *)0)) != 0), 1))
    return 0;
  if (hdr->freeText == ((void *)0) && (hdr->freeText = ((struct stack_st_ASN1_UTF8STRING *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ASN1_UTF8STRING_cmpfunc_thunk), sk_ASN1_UTF8STRING_copyfunc_thunk), sk_ASN1_UTF8STRING_freefunc_thunk))) == ((void *)0))
    return 0;
  return ossl_cmp_sk_ASN1_UTF8STRING_push_str(hdr->freeText, (char *)text->data, text->length);
}

c_fn int ossl_cmp_hdr_generalInfo_push0_item(OSSL_CMP_PKIHEADER * hdr, OSSL_CMP_ITAV * itav) {
  if (!__builtin_expect(!!((hdr != ((void *)0) && itav != ((void *)0)) != 0), 1))
    return 0;
  return OSSL_CMP_ITAV_push0_stack_item(&hdr->generalInfo, itav);
}

c_fn int ossl_cmp_hdr_generalInfo_push1_items(OSSL_CMP_PKIHEADER * hdr, const struct stack_st_OSSL_CMP_ITAV * itavs) {
  int i;
  OSSL_CMP_ITAV * itav;
  if (!__builtin_expect(!!((hdr != ((void *)0)) != 0), 1))
    return 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OSSL_CMP_ITAV_sk_type(itavs)); i++) {
    itav = OSSL_CMP_ITAV_dup(((OSSL_CMP_ITAV *)OPENSSL_sk_value(ossl_check_const_OSSL_CMP_ITAV_sk_type(itavs), (i))));
    if (itav == ((void *)0))
      return 0;
    if (!ossl_cmp_hdr_generalInfo_push0_item(hdr, itav)) {
      OSSL_CMP_ITAV_free(itav);
      return 0;
    }
  }
  return 1;
}

c_fn int ossl_cmp_hdr_set_implicitConfirm(OSSL_CMP_PKIHEADER * hdr) {
  OSSL_CMP_ITAV * itav;
  ASN1_TYPE * asn1null;
  if (!__builtin_expect(!!((hdr != ((void *)0)) != 0), 1))
    return 0;
  asn1null = (ASN1_TYPE *)ASN1_NULL_new();
  if (asn1null == ((void *)0))
    return 0;
  if ((itav = OSSL_CMP_ITAV_create(OBJ_nid2obj(310), asn1null)) == ((void *)0))
    goto err;
  if (!ossl_cmp_hdr_generalInfo_push0_item(hdr, itav))
    goto err;
  return 1;
  err:
  ASN1_TYPE_free(asn1null);
  OSSL_CMP_ITAV_free(itav);
  return 0;
}

c_fn int ossl_cmp_hdr_has_implicitConfirm(const OSSL_CMP_PKIHEADER * hdr) {
  int itavCount;
  int i;
  OSSL_CMP_ITAV * itav;
  if (!__builtin_expect(!!((hdr != ((void *)0)) != 0), 1))
    return 0;
  itavCount = OPENSSL_sk_num(ossl_check_const_OSSL_CMP_ITAV_sk_type(hdr->generalInfo));
  for (i = 0; i < itavCount; i++) {
    itav = ((OSSL_CMP_ITAV *)OPENSSL_sk_value(ossl_check_const_OSSL_CMP_ITAV_sk_type(hdr->generalInfo), (i)));
    if (itav != ((void *)0) && OBJ_obj2nid(itav->infoType) == 310)
      return 1;
  }
  return 0;
}

c_fn int ossl_cmp_hdr_set_transactionID(OSSL_CMP_CTX * ctx, OSSL_CMP_PKIHEADER * hdr) {
  if (ctx->transactionID == ((void *)0)) {
    char * tid;
    if (!set_random(&ctx->transactionID, ctx, 16))
      return 0;
    tid = i2s_ASN1_OCTET_STRING(((void *)0), ctx->transactionID);
    if (tid != ((void *)0))
      ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_hdr.c", 257, "DEBUG", "Starting new transaction with ID=%s", tid);
    CRYPTO_free(tid, "crypto/cmp/cmp_hdr.c", 258);
  }
  return ossl_cmp_asn1_octet_string_set1(&hdr->transactionID, ctx->transactionID);
}

c_fn int ossl_cmp_hdr_init(OSSL_CMP_CTX * ctx, OSSL_CMP_PKIHEADER * hdr) {
  const X509_NAME * sender;
  const X509_NAME * rcp = ((void *)0);
  if (!__builtin_expect(!!((ctx != ((void *)0) && hdr != ((void *)0)) != 0), 1))
    return 0;
  if (!ossl_cmp_hdr_set_pvno(hdr, 2))
    return 0;
  sender = ctx->cert != ((void *)0) ? X509_get_subject_name(ctx->cert) : ctx->oldCert != ((void *)0) ? X509_get_subject_name(ctx->oldCert) : ctx->p10CSR != ((void *)0) ? X509_REQ_get_subject_name(ctx->p10CSR) : ctx->subjectName;
  if (!ossl_cmp_hdr_set1_sender(hdr, sender))
    return 0;
  if (ctx->recipient != ((void *)0))
    rcp = ctx->recipient;
  else
    if (ctx->srvCert != ((void *)0))
      rcp = X509_get_subject_name(ctx->srvCert);
    else
      if (ctx->issuer != ((void *)0))
        rcp = ctx->issuer;
      else
        if (ctx->oldCert != ((void *)0))
          rcp = X509_get_issuer_name(ctx->oldCert);
        else
          if (ctx->cert != ((void *)0))
            rcp = X509_get_issuer_name(ctx->cert);
  if (!ossl_cmp_hdr_set1_recipient(hdr, rcp))
    return 0;
  if (!ossl_cmp_hdr_update_messageTime(hdr))
    return 0;
  if (ctx->recipNonce != ((void *)0) && !ossl_cmp_asn1_octet_string_set1(&hdr->recipNonce, ctx->recipNonce))
    return 0;
  if (!ossl_cmp_hdr_set_transactionID(ctx, hdr))
    return 0;
  if (!set_random(&hdr->senderNonce, ctx, 16))
    return 0;
  if (!OSSL_CMP_CTX_set1_senderNonce(ctx, hdr->senderNonce))
    return 0;
  if (ctx->freeText != ((void *)0) && !ossl_cmp_hdr_push1_freeText(hdr, ctx->freeText))
    return 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoCmp.CmpHdr
