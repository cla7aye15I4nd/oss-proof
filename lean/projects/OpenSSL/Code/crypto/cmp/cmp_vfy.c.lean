import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCmp.CmpVfy

open C99

c_tu_begin sourceTU "crypto/cmp/cmp_vfy.c"


c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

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

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto const BIO_METHOD * BIO_s_mem(void);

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

c_fwd struct stack_st_ASN1_OBJECT;

c_proto extern void ASN1_BIT_STRING_free(ASN1_BIT_STRING * a);

c_fwd struct stack_st_ASN1_INTEGER;

c_proto int ASN1_OCTET_STRING_cmp(const ASN1_OCTET_STRING * a, const ASN1_OCTET_STRING * b);

c_fwd struct stack_st_ASN1_UTF8STRING;

c_proto int ASN1_item_verify_ex(const ASN1_ITEM * it, const X509_ALGOR * alg, const ASN1_BIT_STRING * signature, const void * data, const ASN1_OCTET_STRING * id, EVP_PKEY * pkey, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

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

c_proto X509_VERIFY_PARAM * X509_STORE_get0_param(const X509_STORE * xs);

c_proto X509_STORE_CTX_verify_cb X509_STORE_get_verify_cb(const X509_STORE * xs);

c_proto X509_STORE_CTX * X509_STORE_CTX_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto X509_STORE_CTX * X509_STORE_CTX_new(void);

c_proto void X509_STORE_CTX_free(X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_init(X509_STORE_CTX * ctx, X509_STORE * trust_store, const X509 * target, struct stack_st_X509 * untrusted);

c_proto void X509_STORE_CTX_set_error(X509_STORE_CTX * ctx, int s);

c_proto void X509_STORE_CTX_set_current_cert(X509_STORE_CTX * ctx, X509 * x);

c_proto int X509_REQ_verify_ex(X509_REQ * a, EVP_PKEY * r, OSSL_LIB_CTX * libctx, const char * propq);

c_fwd struct stack_st_CONF_VALUE;

c_typedef BIO * (*OSSL_HTTP_bio_cb_t)(BIO *, void *, int, int);

c_proto int X509_check_certificate_times(const X509_VERIFY_PARAM * vpm, const X509 * x, int * error);

c_proto extern void X509_free(X509 * a);

c_proto char * X509_NAME_oneline(const X509_NAME * a, char * buf, int size);

c_proto const X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto EVP_PKEY * X509_get_pubkey(const X509 * x);

c_proto EVP_PKEY * X509_REQ_get0_pubkey(const X509_REQ * req);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

c_proto int X509_cmp(const X509 * a, const X509 * b);

c_proto int X509_NAME_cmp(const X509_NAME * a, const X509_NAME * b);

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

c_proto int X509_check_issued(const X509 * issuer, const X509 * subject);

c_proto uint32_t X509_get_key_usage(const X509 * x);

c_proto const ASN1_OCTET_STRING * X509_get0_subject_key_id(const X509 * x);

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

c_fwd struct ossl_crmf_encryptedkey_st;

c_typedef struct ossl_crmf_encryptedkey_st OSSL_CRMF_ENCRYPTEDKEY;

c_fwd struct stack_st_OSSL_CRMF_MSG;

c_fwd struct ossl_crmf_certid_st;

c_typedef struct ossl_crmf_certid_st OSSL_CRMF_CERTID;

c_fwd struct stack_st_OSSL_CRMF_CERTID;

c_fwd struct ossl_crmf_pkipublicationinfo_st;

c_typedef struct ossl_crmf_pkipublicationinfo_st OSSL_CRMF_PKIPUBLICATIONINFO;

c_typedef struct stack_st_OSSL_CRMF_MSG OSSL_CRMF_MSGS;

c_proto int OSSL_CRMF_MSGS_verify_popo(const OSSL_CRMF_MSGS * reqs, int rid, int acceptRAVerified, OSSL_LIB_CTX * libctx, const char * propq);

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

c_fwd struct stack_st_OSSL_CMP_ITAV;

c_fwd struct ossl_cmp_revrepcontent_st;

c_typedef struct ossl_cmp_revrepcontent_st OSSL_CMP_REVREPCONTENT;

c_fwd struct ossl_cmp_pkisi_st;

c_typedef struct ossl_cmp_pkisi_st OSSL_CMP_PKISI;

c_fwd struct stack_st_OSSL_CMP_PKISI;

c_fwd struct ossl_cmp_certrepmessage_st;

c_typedef struct ossl_cmp_certrepmessage_st OSSL_CMP_CERTREPMESSAGE;

c_fwd struct stack_st_OSSL_CMP_POLLREP;

c_typedef struct stack_st_OSSL_CMP_POLLREP OSSL_CMP_POLLREPCONTENT;

c_fwd struct ossl_cmp_certresponse_st;

c_typedef struct ossl_cmp_certresponse_st OSSL_CMP_CERTRESPONSE;

c_fwd struct stack_st_OSSL_CMP_CERTRESPONSE;

c_typedef struct stack_st_ASN1_UTF8STRING OSSL_CMP_PKIFREETEXT;

c_proto void OSSL_CMP_CTX_print_errors(const OSSL_CMP_CTX * ctx);

c_typedef OSSL_CMP_MSG * (*OSSL_CMP_transfer_cb_t)(OSSL_CMP_CTX *, const OSSL_CMP_MSG *);

c_typedef int (*OSSL_CMP_certConf_cb_t)(OSSL_CMP_CTX *, X509 *, int, const char * *);

c_proto int OSSL_CMP_CTX_set1_transactionID(OSSL_CMP_CTX * ctx, const ASN1_OCTET_STRING * id);

c_proto OSSL_CMP_PKIHEADER * OSSL_CMP_MSG_get0_header(const OSSL_CMP_MSG * msg);

c_proto int OSSL_CMP_MSG_get_bodytype(const OSSL_CMP_MSG * msg);

c_proto int OSSL_CMP_validate_msg(OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * msg);

c_proto int OSSL_CMP_validate_cert_path(const OSSL_CMP_CTX * ctx, X509_STORE * trusted_store, X509 * cert);

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_REASON(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return errcode & ((unsigned int)2147483647);
  return errcode & 8388607;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_peek_last_error(void);

c_proto void ERR_add_error_txt(const char * sepr, const char * txt);

c_proto void ERR_add_error_mem_bio(const char * sep, BIO * bio);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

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

c_proto int ossl_x509_print_ex_brief(BIO * bio, const X509 * cert, unsigned long neg_cflags);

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

c_fwd struct stack_st_OSSL_CMP_MSG;

c_typedef struct stack_st_OSSL_CMP_MSG OSSL_CMP_MSGS;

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

c_struct ossl_cmp_protectedpart_st {
  OSSL_CMP_PKIHEADER * header;
  OSSL_CMP_PKIBODY * body;
};

c_typedef struct ossl_cmp_protectedpart_st OSSL_CMP_PROTECTEDPART;

c_proto extern const ASN1_ITEM * OSSL_CMP_PROTECTEDPART_it(void);

c_proto int ossl_cmp_X509_STORE_add1_certs(X509_STORE * store, struct stack_st_X509 * certs, int only_self_issued);

c_proto int ossl_cmp_print_log(OSSL_CMP_severity level, const OSSL_CMP_CTX * ctx, const char * func, const char * file, int line, const char * level_str, const char * format, ...);

c_proto int ossl_cmp_ctx_set1_validatedPeerCert(OSSL_CMP_CTX * ctx, X509 * cert);

c_proto int ossl_cmp_ctx_set1_recipNonce(OSSL_CMP_CTX * ctx, const ASN1_OCTET_STRING * nonce);

c_proto int ossl_cmp_hdr_get_pvno(const OSSL_CMP_PKIHEADER * hdr);

c_proto int ossl_cmp_hdr_get_protection_nid(const OSSL_CMP_PKIHEADER * hdr);

c_proto OSSL_CMP_CERTRESPONSE * ossl_cmp_certrepmessage_get0_certresponse(const OSSL_CMP_CERTREPMESSAGE * crm, int rid);

c_proto X509 * ossl_cmp_certresponse_get1_cert(const OSSL_CMP_CTX * ctx, const OSSL_CMP_CERTRESPONSE * crep);

c_proto ASN1_BIT_STRING * ossl_cmp_calc_protection(const OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * msg);

c_typedef int (*ossl_cmp_allow_unprotected_cb_t)(const OSSL_CMP_CTX *, const OSSL_CMP_MSG *, int, int);

c_fn static int verify_signature(const OSSL_CMP_CTX * cmp_ctx, const OSSL_CMP_MSG * msg, X509 * cert) {
  OSSL_CMP_PROTECTEDPART prot_part;
  EVP_PKEY * pubkey = ((void *)0);
  BIO * bio;
  int res = 0;
  if (!__builtin_expect(!!((cmp_ctx != ((void *)0) && msg != ((void *)0) && cert != ((void *)0)) != 0), 1))
    return 0;
  bio = BIO_new(BIO_s_mem());
  if (bio == ((void *)0))
    return 0;
  if (!cmp_ctx->ignore_keyusage && (X509_get_key_usage(cert) & 128) == 0) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 34, __func__), ERR_set_error)((58), (142), ((void *)0));
    goto sig_err;
  }
  pubkey = X509_get_pubkey(cert);
  if (pubkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 40, __func__), ERR_set_error)((58), (141), ((void *)0));
    goto sig_err;
  }
  prot_part.header = msg->header;
  prot_part.body = msg->body;
  if (ASN1_item_verify_ex((OSSL_CMP_PROTECTEDPART_it()), msg->header->protectionAlg, msg->protection, &prot_part, ((void *)0), pubkey, cmp_ctx->libctx, cmp_ctx->propq) > 0) {
    res = 1;
    goto end;
  }
  sig_err:
  res = ossl_x509_print_ex_brief(bio, cert, (1L << 8));
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 58, __func__), ERR_set_error)((58), (171), ((void *)0));
  if (res) {
    ERR_add_error_txt(((void *)0), "\x0a");
    ERR_add_error_mem_bio(((void *)0), bio);
  }
  res = 0;
  end:
  EVP_PKEY_free(pubkey);
  BIO_free(bio);
  return res;
}

c_fn static int verify_PBMAC(OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * msg) {
  ASN1_BIT_STRING * protection = ((void *)0);
  int valid = 0;
  if ((protection = ossl_cmp_calc_protection(ctx, msg)) == ((void *)0))
    return 0;
  valid = msg->protection != ((void *)0) && msg->protection->length >= 0 && msg->protection->type == protection->type && msg->protection->length == protection->length && CRYPTO_memcmp(msg->protection->data, protection->data, protection->length) == 0;
  ASN1_BIT_STRING_free(protection);
  if (!valid)
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 90, __func__), ERR_set_error)((58), (155), ((void *)0));
  return valid;
}

c_fn int OSSL_CMP_validate_cert_path(const OSSL_CMP_CTX * ctx, X509_STORE * trusted_store, X509 * cert) {
  int valid = 0;
  X509_STORE_CTX * csc = ((void *)0);
  int err;
  if (ctx == ((void *)0) || cert == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 110, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (trusted_store == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 115, __func__), ERR_set_error)((58), (144), ((void *)0));
    return 0;
  }
  if ((csc = X509_STORE_CTX_new_ex(ctx->libctx, ctx->propq)) == ((void *)0) || !X509_STORE_CTX_init(csc, trusted_store, cert, ctx->untrusted))
    goto err;
  valid = X509_verify_cert(csc) > 0;
  err = ERR_peek_last_error();
  if (!valid && ERR_GET_REASON(err) != 147)
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 129, __func__), ERR_set_error)((58), (147), ((void *)0));
  err:
  OSSL_CMP_CTX_print_errors(ctx);
  X509_STORE_CTX_free(csc);
  return valid;
}

c_fn static int verify_cb_cert(X509_STORE * ts, X509 * cert, int err) {
  X509_STORE_CTX_verify_cb verify_cb;
  X509_STORE_CTX * csc;
  int ok = 0;
  if (ts == ((void *)0) || (verify_cb = X509_STORE_get_verify_cb(ts)) == ((void *)0))
    return ok;
  if ((csc = X509_STORE_CTX_new()) != ((void *)0) && X509_STORE_CTX_init(csc, ts, cert, ((void *)0))) {
    X509_STORE_CTX_set_error(csc, err);
    X509_STORE_CTX_set_current_cert(csc, cert);
    ok = (*verify_cb)(0, csc);
  }
  X509_STORE_CTX_free(csc);
  return ok;
}

c_fn static int check_name(const OSSL_CMP_CTX * ctx, int log_success, const char * actual_desc, const X509_NAME * actual_name, const char * expect_desc, const X509_NAME * expect_name) {
  char * str;
  if (expect_name == ((void *)0))
    return 1;
  if (actual_name == ((void *)0)) {
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_vfy.c", 168, "WARN", "missing %s", actual_desc);
    return 0;
  }
  str = X509_NAME_oneline(actual_name, ((void *)0), 0);
  if (X509_NAME_cmp(actual_name, expect_name) == 0) {
    if (log_success && str != ((void *)0))
      ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 175, "INFO", " %s matches %s: %s", actual_desc, expect_desc, str);
    CRYPTO_free(str, "crypto/cmp/cmp_vfy.c", 176);
    return 1;
  }
  if (str != ((void *)0))
    ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 181, "INFO", " actual name in %s = %s", actual_desc, str);
  CRYPTO_free(str, "crypto/cmp/cmp_vfy.c", 182);
  if ((str = X509_NAME_oneline(expect_name, ((void *)0), 0)) != ((void *)0))
    ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 184, "INFO", " does not match %s = %s", expect_desc, str);
  CRYPTO_free(str, "crypto/cmp/cmp_vfy.c", 185);
  return 0;
}

c_fn static int check_kid(const OSSL_CMP_CTX * ctx, const ASN1_OCTET_STRING * ckid, const ASN1_OCTET_STRING * skid) {
  char * str;
  if (skid == ((void *)0))
    return 1;
  if (ckid == ((void *)0)) {
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_vfy.c", 201, "WARN", "%s", "missing Subject Key Identifier in certificate");
    return 0;
  }
  str = i2s_ASN1_OCTET_STRING(((void *)0), ckid);
  if (ASN1_OCTET_STRING_cmp(ckid, skid) == 0) {
    if (str != ((void *)0))
      ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 207, "INFO", " subjectKID matches senderKID: %s", str);
    CRYPTO_free(str, "crypto/cmp/cmp_vfy.c", 208);
    return 1;
  }
  if (str != ((void *)0))
    ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 213, "INFO", " cert Subject Key Identifier = %s", str);
  CRYPTO_free(str, "crypto/cmp/cmp_vfy.c", 214);
  if ((str = i2s_ASN1_OCTET_STRING(((void *)0), skid)) != ((void *)0))
    ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 216, "INFO", " does not match senderKID    = %s", str);
  CRYPTO_free(str, "crypto/cmp/cmp_vfy.c", 217);
  return 0;
}

c_fn static int already_checked(const X509 * cert, const struct stack_st_X509 * already_checked) {
  int i;
  for (i = OPENSSL_sk_num(ossl_check_const_X509_sk_type(already_checked)); i > 0; i.-)
    if (X509_cmp(((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(already_checked), (i - 1))), cert) == 0)
      return 1;
  return 0;
}

c_fn static int cert_acceptable(const OSSL_CMP_CTX * ctx, const char * desc1, const char * desc2, X509 * cert, const struct stack_st_X509 * already_checked1, const struct stack_st_X509 * already_checked2, const OSSL_CMP_MSG * msg) {
  X509_STORE * ts = ctx->trusted;
  int self_issued = X509_check_issued(cert, cert) == 0;
  char * str;
  X509_VERIFY_PARAM * vpm = ts != ((void *)0) ? X509_STORE_get0_param(ts) : ((void *)0);
  int err;
  ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 253, "INFO", " considering %s%s %s with..", self_issued ? "self-issued " : "", desc1, desc2);
  if ((str = X509_NAME_oneline(X509_get_subject_name(cert), ((void *)0), 0)) != ((void *)0))
    ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 255, "INFO", "  subject = %s", str);
  CRYPTO_free(str, "crypto/cmp/cmp_vfy.c", 256);
  if (!self_issued) {
    str = X509_NAME_oneline(X509_get_issuer_name(cert), ((void *)0), 0);
    if (str != ((void *)0))
      ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 260, "INFO", "  issuer  = %s", str);
    CRYPTO_free(str, "crypto/cmp/cmp_vfy.c", 261);
  }
  if (already_checked(cert, already_checked1) || already_checked(cert, already_checked2)) {
    ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 266, "INFO", "%s", " cert has already been checked");
    return 0;
  }
  if (!X509_check_certificate_times(vpm, cert, &err)) {
    const char * message;
    switch (err) {
    case 9:
      message = "cert is not yet valid";
    break;
    case 10:
      message = "cert has expired";
    break;
    case 13:
      message = "cert has an invalid not before field";
    break;
    case 14:
      message = "cert has an invalid not after field";
    break;
    default:
      message = "cert is invalid for an unspecfied reason";
    break;
    }
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_vfy.c", 291, "WARN", "%s", message);
    if (ctx->log_cb != ((void *)0) && verify_cb_cert(ts, cert, err) <= 0)
      return 0;
  }
  if (!check_name(ctx, 1, "cert subject", X509_get_subject_name(cert), "sender field", msg->header->sender->d.directoryName))
    return 0;
  if (!check_kid(ctx, X509_get0_subject_key_id(cert), msg->header->senderKID))
    return 0;
  if (!ossl_x509v3_cache_extensions(cert)) {
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_vfy.c", 306, "WARN", "%s", "cert appears to be invalid");
    return 0;
  }
  if (!verify_signature(ctx, msg, cert)) {
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_vfy.c", 310, "WARN", "%s", "msg signature verification failed");
    return 0;
  }
  ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 314, "INFO", "%s", " cert seems acceptable");
  return 1;
}

c_fn static int check_cert_path(const OSSL_CMP_CTX * ctx, X509_STORE * store, X509 * scrt) {
  if (OSSL_CMP_validate_cert_path(ctx, store, scrt))
    return 1;
  ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_vfy.c", 325, "WARN", "%s", "msg signature validates but cert path validation failed");
  return 0;
}

c_fn static int check_cert_path_3gpp(const OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * msg, X509 * scrt) {
  int valid = 0;
  X509_STORE * store;
  struct stack_st_X509 * extraCerts;
  if (!ctx->permitTAInExtraCertsForIR)
    return 0;
  extraCerts = ctx->extraCertsIn == ((void *)0) ? msg->extraCerts : ctx->extraCertsIn;
  if ((store = X509_STORE_new()) == ((void *)0) || !ossl_cmp_X509_STORE_add1_certs(store, extraCerts, 1))
    goto err;
  valid = OSSL_CMP_validate_cert_path(ctx, store, scrt);
  if (!valid) {
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_vfy.c", 364, "WARN", "%s", "also exceptional 3GPP mode cert path validation failed");
  } else
    if (OSSL_CMP_MSG_get_bodytype(msg) == 1) {
      OSSL_CMP_CERTRESPONSE * crep = ossl_cmp_certrepmessage_get0_certresponse(msg->body->value.ip, 0);
      X509 * newcrt = ((void *)0);
      valid = crep != ((void *)0) && (newcrt = ossl_cmp_certresponse_get1_cert(ctx, crep)) != ((void *)0) && OSSL_CMP_validate_cert_path(ctx, store, newcrt);
      X509_free(newcrt);
    }
  err:
  X509_STORE_free(store);
  return valid;
}

c_fn static int check_msg_given_cert(const OSSL_CMP_CTX * ctx, X509 * cert, const OSSL_CMP_MSG * msg) {
  return cert_acceptable(ctx, "previously validated", "sender cert", cert, ((void *)0), ((void *)0), msg);
}

c_fn static int check_msg_with_certs(OSSL_CMP_CTX * ctx, const struct stack_st_X509 * certs, const char * desc, const struct stack_st_X509 * already_checked1, const struct stack_st_X509 * already_checked2, const OSSL_CMP_MSG * msg, int mode_3gpp) {
  int in_extraCerts = already_checked1 == ((void *)0);
  int n_acceptable_certs = 0;
  int i;
  if (OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)) <= 0) {
    ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 409, "INFO", "no %s", desc);
    return 0;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)); i++) {
    X509 * cert = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certs), (i)));
    if (!__builtin_expect(!!((cert != ((void *)0)) != 0), 1))
      return 0;
    if (!cert_acceptable(ctx, "cert from", desc, cert, already_checked1, already_checked2, msg))
      continue;
    n_acceptable_certs++;
    if (mode_3gpp ? check_cert_path_3gpp(ctx, msg, cert) : check_cert_path(ctx, ctx->trusted, cert)) {
      return ossl_cmp_ctx_set1_validatedPeerCert(ctx, cert);
    }
  }
  if (in_extraCerts && n_acceptable_certs == 0)
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_vfy.c", 429, "WARN", "no acceptable %s", desc);
  return 0;
}

c_fn static int check_msg_all_certs(OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * msg, int mode_3gpp) {
  int ret = 0;
  if (ctx->permitTAInExtraCertsForIR && OSSL_CMP_MSG_get_bodytype(msg) == 1)
    ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 445, "INFO", "%s", mode_3gpp ? "normal mode failed; trying now 3GPP mode trusting extraCerts" : "trying first normal mode using trust store");
  else
    if (mode_3gpp)
      return 0;
  if (check_msg_with_certs(ctx, msg->extraCerts, "extraCerts", ((void *)0), ((void *)0), msg, mode_3gpp))
    return 1;
  if (check_msg_with_certs(ctx, ctx->untrusted, "untrusted certs", msg->extraCerts, ((void *)0), msg, mode_3gpp))
    return 1;
  if (ctx->trusted == ((void *)0)) {
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_vfy.c", 457, "WARN", "%s", mode_3gpp ? "no self-issued extraCerts" : "no trusted store");
  } else {
    struct stack_st_X509 * trusted = X509_STORE_get1_all_certs(ctx->trusted);
    ret = check_msg_with_certs(ctx, trusted, mode_3gpp ? "self-issued extraCerts" : "certs in trusted store", msg->extraCerts, ctx->untrusted, msg, mode_3gpp);
    OSSL_STACK_OF_X509_free(trusted);
  }
  return ret;
}

c_fn static int check_msg_find_cert(OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * msg) {
  X509 * scrt = ctx->validatedPeerCert;
  GENERAL_NAME * sender = msg->header->sender;
  char * sname = ((void *)0);
  char * skid_str = ((void *)0);
  const ASN1_OCTET_STRING * skid = msg->header->senderKID;
  OSSL_CMP_log_cb_t backup_log_cb = ctx->log_cb;
  int res = 0;
  if (sender == ((void *)0) || msg->body == ((void *)0))
    return 0;
  if (sender->type != 4) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 489, __func__), ERR_set_error)((58), (150), ((void *)0));
    return 0;
  }
  OSSL_CMP_CTX_print_errors(ctx);
  (void)ERR_set_mark();
  ctx->log_cb = ((void *)0);
  if (scrt != ((void *)0)) {
    if (check_msg_given_cert(ctx, scrt, msg)) {
      ctx->log_cb = backup_log_cb;
      (void)ERR_pop_to_mark();
      return 1;
    }
    ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 515, "INFO", "%s", "trying to verify msg signature with previously validated cert");
    ctx->log_cb = backup_log_cb;
    (void)check_msg_given_cert(ctx, scrt, msg);
    ctx->log_cb = ((void *)0);
    (void)ossl_cmp_ctx_set1_validatedPeerCert(ctx, ((void *)0));
  }
  res = check_msg_all_certs(ctx, msg, 0) || check_msg_all_certs(ctx, msg, 1);
  ctx->log_cb = backup_log_cb;
  (void)ERR_pop_to_mark();
  if (res)
    goto end;
  sname = X509_NAME_oneline(sender->d.directoryName, ((void *)0), 0);
  skid_str = skid == ((void *)0) ? ((void *)0) : i2s_ASN1_OCTET_STRING(((void *)0), skid);
  if (ctx->log_cb != ((void *)0)) {
    ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 536, "INFO", "%s", "trying to verify msg signature with a valid cert that..");
    if (sname != ((void *)0))
      ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 538, "INFO", "matches msg sender    = %s", sname);
    if (skid_str != ((void *)0))
      ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 540, "INFO", "matches msg senderKID = %s", skid_str);
    else
      ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 542, "INFO", "%s", "while msg header does not contain senderKID");
    (void)check_msg_all_certs(ctx, msg, 0);
    (void)check_msg_all_certs(ctx, msg, 1);
  }
  (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 548, __func__), ERR_set_error)((58), (145), ((void *)0));
  if (sname != ((void *)0)) {
    ERR_add_error_txt(((void *)0), "for msg sender name = ");
    ERR_add_error_txt(((void *)0), sname);
  }
  if (skid_str != ((void *)0)) {
    ERR_add_error_txt(" and ", "for msg senderKID = ");
    ERR_add_error_txt(((void *)0), skid_str);
  }
  end:
  CRYPTO_free(sname, "crypto/cmp/cmp_vfy.c", 559);
  CRYPTO_free(skid_str, "crypto/cmp/cmp_vfy.c", 560);
  return res;
}

c_fn int OSSL_CMP_validate_msg(OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * msg) {
  X509 * scrt;
  ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_vfy.c", 585, "DEBUG", "%s", "validating CMP message");
  if (ctx == ((void *)0) || msg == ((void *)0) || msg->header == ((void *)0) || msg->body == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 588, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if (msg->header->protectionAlg == ((void *)0) || msg->protection == ((void *)0) || msg->protection->data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 594, __func__), ERR_set_error)((58), (143), ((void *)0));
    return 0;
  }
  switch (ossl_cmp_hdr_get_protection_nid(msg->header)) {
  case 782:
    if (ctx->secretValue == ((void *)0)) {
      ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 602, "INFO", "%s", "no secret available for verifying PBM-based CMP message protection");
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 603, __func__), ERR_set_error)((58), (178), ((void *)0));
      return 0;
    }
  if (verify_PBMAC(ctx, msg)) {
    switch (OSSL_CMP_MSG_get_bodytype(msg)) {
    case -1:
      return 0;
    case 1:
    case 3:
    case 8:
    case 14:
      if (ctx->trusted != ((void *)0)) {
        struct stack_st_X509 * certs = msg->body->value.ip->caPubs;
        if (!ossl_cmp_X509_STORE_add1_certs(ctx->trusted, certs, 0))
          return 0;
      }
    break;
    default:
      break;
    }
    ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_vfy.c", 633, "DEBUG", "%s", "successfully validated PBM-based CMP message protection");
    return 1;
  }
  ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_vfy.c", 636, "WARN", "%s", "verifying PBM-based CMP message protection failed");
  break;
  case 783:
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 644, __func__), ERR_set_error)((58), (154), ((void *)0));
  break;
  default:
    scrt = ctx->srvCert;
  if (scrt == ((void *)0)) {
    if (ctx->trusted == ((void *)0) && ctx->secretValue != ((void *)0)) {
      ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_vfy.c", 654, "INFO", "%s", "no trust store nor pinned sender cert available for verifying signature-based CMP message protection");
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 655, __func__), ERR_set_error)((58), (179), ((void *)0));
      return 0;
    }
    if (check_msg_find_cert(ctx, msg)) {
      ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_vfy.c", 661, "DEBUG", "successfully validated signature-based CMP message protection using trust store%s", ctx->permitTAInExtraCertsForIR ? " or 3GPP mode" : "");
      return 1;
    }
  } else {
    if (verify_signature(ctx, msg, scrt)) {
      ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_vfy.c", 668, "DEBUG", "%s", "successfully validated signature-based CMP message protection using pinned sender cert");
      return ossl_cmp_ctx_set1_validatedPeerCert(ctx, scrt);
    }
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_vfy.c", 671, "WARN", "%s", "CMP message signature verification failed");
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 672, __func__), ERR_set_error)((58), (151), ((void *)0));
  }
  break;
  }
  return 0;
}

c_fn static int check_transactionID_or_nonce(OSSL_CMP_CTX * ctx, const ASN1_OCTET_STRING * expected, const ASN1_OCTET_STRING * actual, int bodytype, int reason) {
  if (expected != ((void *)0) && (actual == ((void *)0) || ASN1_OCTET_STRING_cmp(expected, actual) != 0)) {
    char * expected_str;
    char * actual_str;
    char * expected_msg;
    char * actual_msg;
    const int strict = bodytype != 23 || !ctx->nonmatchedErrorNonces;
    int res = 0;
    if (reason == 0)
      return res;
    expected_str = i2s_ASN1_OCTET_STRING(((void *)0), expected);
    expected_msg = expected_str == ((void *)0) ? "?" : expected_str;
    actual_str = actual == ((void *)0) ? ((void *)0) : i2s_ASN1_OCTET_STRING(((void *)0), actual);
    actual_msg = actual == ((void *)0) ? "(none)" : actual_str == ((void *)0) ? "?" : actual_str;
    if (strict) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 697, __func__), ERR_set_error)(58, reason, "expected = %s, actual = %s", expected_msg, actual_msg);
    } else {
      ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_vfy.c", 702, "WARN", "ignoring missing or non-matching %s of error message, expected = %s, actual = %s", reason == 152 ? "transactionID" : "recipNonce", expected_msg, actual_msg);
      res = 1;
    }
    CRYPTO_free(expected_str, "crypto/cmp/cmp_vfy.c", 705);
    CRYPTO_free(actual_str, "crypto/cmp/cmp_vfy.c", 706);
    return res;
  }
  return 1;
}

c_fn int ossl_cmp_msg_check_update(OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * msg, ossl_cmp_allow_unprotected_cb_t cb, int cb_arg) {
  OSSL_CMP_PKIHEADER * hdr;
  const X509_NAME * expected_sender;
  int bodytype;
  int end_of_polling;
  int num_untrusted;
  int num_added;
  int res;
  if (!__builtin_expect(!!((ctx != ((void *)0) && msg != ((void *)0) && msg->header != ((void *)0)) != 0), 1))
    return 0;
  hdr = OSSL_CMP_MSG_get0_header(msg);
  bodytype = OSSL_CMP_MSG_get_bodytype(msg);
  expected_sender = ctx->expected_sender;
  if (expected_sender == ((void *)0) && ctx->srvCert != ((void *)0))
    expected_sender = X509_get_subject_name(ctx->srvCert);
  if (expected_sender != ((void *)0)) {
    const X509_NAME * actual_sender;
    char * str;
    if (hdr->sender == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 755, __func__), ERR_set_error)((58), (111), ((void *)0));
      return 0;
    }
    if (hdr->sender->type != 4) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 760, __func__), ERR_set_error)((58), (150), ((void *)0));
      return 0;
    }
    actual_sender = hdr->sender->d.directoryName;
    if (!check_name(ctx, 0, "sender DN field", actual_sender, "expected sender", expected_sender)) {
      str = X509_NAME_oneline(actual_sender, ((void *)0), 0);
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 772, __func__), ERR_set_error)(58, 106, "%s", str != ((void *)0) ? str : "<unknown>");
      CRYPTO_free(str, "crypto/cmp/cmp_vfy.c", 774);
      return 0;
    }
  }
  num_added = OPENSSL_sk_num(ossl_check_const_X509_sk_type(msg->extraCerts));
  if (num_added > 10)
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_vfy.c", 785, "WARN", "received CMP message contains %d extraCerts", num_added);
  num_untrusted = ctx->untrusted == ((void *)0) ? 0 : OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->untrusted));
  res = ossl_x509_add_certs_new(&ctx->untrusted, msg->extraCerts, 1 | 4 | 2);
  num_added = (ctx->untrusted == ((void *)0) ? 0 : OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->untrusted))) - num_untrusted;
  if (!res) {
    while (num_added.- > 0)
      X509_free(((X509 *)OPENSSL_sk_shift(ossl_check_X509_sk_type(ctx->untrusted))));
    return 0;
  }
  if (hdr->protectionAlg != ((void *)0))
    res = OSSL_CMP_validate_msg(ctx, msg) || (cb != ((void *)0) && (*cb)(ctx, msg, 1, cb_arg) > 0);
  else
    res = cb != ((void *)0) && (*cb)(ctx, msg, 0, cb_arg) > 0;
  if (ctx->noCacheExtraCerts || res != 1)
    while (num_added.- > 0)
      X509_free(((X509 *)OPENSSL_sk_shift(ossl_check_X509_sk_type(ctx->untrusted))));
  if (!res) {
    if (hdr->protectionAlg != ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 831, __func__), ERR_set_error)((58), (140), ((void *)0));
    else
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 833, __func__), ERR_set_error)((58), (143), ((void *)0));
    return 0;
  }
  if (ossl_cmp_hdr_get_pvno(hdr) != 2 && ossl_cmp_hdr_get_pvno(hdr) != 3) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 841, __func__), ERR_set_error)((58), (153), ((void *)0));
    return 0;
  }
  if (bodytype < 0) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 848, __func__), ERR_set_error)((58), (146), ((void *)0));
    return 0;
  }
  if (!check_transactionID_or_nonce(ctx, ctx->transactionID, hdr->transactionID, bodytype, 152))
    return 0;
  end_of_polling = ctx->first_senderNonce != ((void *)0) && bodytype != 26;
  if (!check_transactionID_or_nonce(ctx, ctx->senderNonce, hdr->recipNonce, bodytype, end_of_polling ? 0 : 148)) {
    if (!end_of_polling || !check_transactionID_or_nonce(ctx, ctx->first_senderNonce, hdr->recipNonce, bodytype, 148))
      return 0;
  }
  if (ctx->transactionID == ((void *)0) && !OSSL_CMP_CTX_set1_transactionID(ctx, hdr->transactionID))
    return 0;
  if (!ossl_cmp_ctx_set1_recipNonce(ctx, hdr->senderNonce))
    return 0;
  if (ossl_cmp_hdr_get_protection_nid(hdr) == 782) {
    switch (bodytype) {
    case 1:
    case 3:
    case 8:
    case 14:
      if (ctx->trusted != ((void *)0)) {
        struct stack_st_X509 * certs = msg->body->value.ip->caPubs;
        if (!ossl_cmp_X509_STORE_add1_certs(ctx->trusted, certs, 0))
          return 0;
      }
    break;
    default:
      break;
    }
  }
  return 1;
}

c_fn int ossl_cmp_verify_popo(const OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * msg, int acceptRAVerified) {
  if (!__builtin_expect(!!((msg != ((void *)0) && msg->body != ((void *)0)) != 0), 1))
    return 0;
  switch (msg->body->type) {
  case 4:
    {
      X509_REQ * req = msg->body->value.p10cr;
      if (X509_REQ_verify_ex(req, X509_REQ_get0_pubkey(req), ctx->libctx, ctx->propq) <= 0) {
        (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 928, __func__), ERR_set_error)((58), (149), ((void *)0));
        return 0;
      }
    }
  break;
  case 0:
  case 2:
  case 7:
    if (!OSSL_CRMF_MSGS_verify_popo(msg->body->value.ir, 0, acceptRAVerified, ctx->libctx, ctx->propq)) {
      return 0;
    }
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_vfy.c", 945, __func__), ERR_set_error)((58), (146), ((void *)0));
  return 0;
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoCmp.CmpVfy
