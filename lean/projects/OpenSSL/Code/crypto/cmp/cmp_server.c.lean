import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCmp.CmpServer

open C99

c_tu_begin sourceTU "crypto/cmp/cmp_server.c"


c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef __int64_t int64_t;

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

c_fwd struct stack_st_ASN1_OBJECT;

c_fwd struct stack_st_ASN1_INTEGER;

c_proto int ASN1_OCTET_STRING_cmp(const ASN1_OCTET_STRING * a, const ASN1_OCTET_STRING * b);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_fwd struct stack_st_ASN1_UTF8STRING;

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

c_proto extern void X509_free(X509 * a);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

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

c_fwd struct ossl_crmf_msg_st;

c_typedef struct ossl_crmf_msg_st OSSL_CRMF_MSG;

c_fwd struct stack_st_OSSL_CRMF_MSG;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_CRMF_MSG_sk_type(const struct stack_st_OSSL_CRMF_MSG * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE;

c_fwd struct ossl_crmf_certid_st;

c_typedef struct ossl_crmf_certid_st OSSL_CRMF_CERTID;

c_proto extern void OSSL_CRMF_CERTID_free(OSSL_CRMF_CERTID * a);

c_fwd struct stack_st_OSSL_CRMF_CERTID;

c_fwd struct ossl_crmf_certtemplate_st;

c_typedef struct ossl_crmf_certtemplate_st OSSL_CRMF_CERTTEMPLATE;

c_typedef struct stack_st_OSSL_CRMF_MSG OSSL_CRMF_MSGS;

c_proto OSSL_CRMF_CERTID * OSSL_CRMF_CERTID_gen(const X509_NAME * issuer, const ASN1_INTEGER * serial);

c_proto int OSSL_CRMF_MSG_get_certReqId(const OSSL_CRMF_MSG * crm);

c_proto const X509_NAME * OSSL_CRMF_CERTTEMPLATE_get0_issuer(const OSSL_CRMF_CERTTEMPLATE * tmpl);

c_proto const ASN1_INTEGER * OSSL_CRMF_CERTTEMPLATE_get0_serialNumber(const OSSL_CRMF_CERTTEMPLATE * tmpl);

c_proto int OSSL_CRMF_MSG_centralkeygen_requested(const OSSL_CRMF_MSG * crm, const X509_REQ * p10);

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

c_fwd struct ossl_cmp_certstatus_st;

c_typedef struct ossl_cmp_certstatus_st OSSL_CMP_CERTSTATUS;

c_fwd struct stack_st_OSSL_CMP_CERTSTATUS;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_CMP_CERTSTATUS_sk_type(const struct stack_st_OSSL_CMP_CERTSTATUS * sk) {
  return (const OPENSSL_STACK *)sk;
}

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

c_proto extern void OSSL_CMP_PKISI_free(OSSL_CMP_PKISI * a);

c_fwd struct stack_st_OSSL_CMP_PKISI;

c_fwd struct ossl_cmp_certrepmessage_st;

c_typedef struct ossl_cmp_certrepmessage_st OSSL_CMP_CERTREPMESSAGE;

c_fwd struct stack_st_OSSL_CMP_POLLREP;

c_typedef struct stack_st_OSSL_CMP_POLLREP OSSL_CMP_POLLREPCONTENT;

c_fwd struct stack_st_OSSL_CMP_CERTRESPONSE;

c_typedef struct stack_st_ASN1_UTF8STRING OSSL_CMP_PKIFREETEXT;

c_proto void OSSL_CMP_ITAV_free(OSSL_CMP_ITAV * itav);

c_proto void OSSL_CMP_MSG_free(OSSL_CMP_MSG * msg);

c_proto OSSL_CMP_CTX * OSSL_CMP_CTX_new(OSSL_LIB_CTX * libctx, const char * propq);

c_proto void OSSL_CMP_CTX_free(OSSL_CMP_CTX * ctx);

c_proto int OSSL_CMP_CTX_set_option(OSSL_CMP_CTX * ctx, int opt, int val);

c_proto int OSSL_CMP_CTX_get_option(const OSSL_CMP_CTX * ctx, int opt);

c_proto void OSSL_CMP_CTX_print_errors(const OSSL_CMP_CTX * ctx);

c_typedef OSSL_CMP_MSG * (*OSSL_CMP_transfer_cb_t)(OSSL_CMP_CTX *, const OSSL_CMP_MSG *);

c_proto void * OSSL_CMP_CTX_get_transfer_cb_arg(const OSSL_CMP_CTX * ctx);

c_proto int OSSL_CMP_CTX_set1_recipient(OSSL_CMP_CTX * ctx, const X509_NAME * name);

c_proto int OSSL_CMP_CTX_set0_newPkey(OSSL_CMP_CTX * ctx, int priv, EVP_PKEY * pkey);

c_typedef int (*OSSL_CMP_certConf_cb_t)(OSSL_CMP_CTX *, X509 *, int, const char * *);

c_proto int OSSL_CMP_CTX_set1_transactionID(OSSL_CMP_CTX * ctx, const ASN1_OCTET_STRING * id);

c_proto int OSSL_CMP_CTX_set1_senderNonce(OSSL_CMP_CTX * ctx, const ASN1_OCTET_STRING * nonce);

c_proto OSSL_CMP_PKISI * OSSL_CMP_STATUSINFO_new(int status, int fail_info, const char * text);

c_proto ASN1_OCTET_STRING * OSSL_CMP_HDR_get0_transactionID(const OSSL_CMP_PKIHEADER * hdr);

c_proto OSSL_CMP_PKIHEADER * OSSL_CMP_MSG_get0_header(const OSSL_CMP_MSG * msg);

c_proto int OSSL_CMP_MSG_get_bodytype(const OSSL_CMP_MSG * msg);

c_fwd struct ossl_cmp_srv_ctx_st;

c_typedef struct ossl_cmp_srv_ctx_st OSSL_CMP_SRV_CTX;

c_proto OSSL_CMP_MSG * OSSL_CMP_SRV_process_request(OSSL_CMP_SRV_CTX * srv_ctx, const OSSL_CMP_MSG * req);

c_proto void OSSL_CMP_SRV_CTX_free(OSSL_CMP_SRV_CTX * srv_ctx);

c_typedef OSSL_CMP_PKISI * (*OSSL_CMP_SRV_cert_request_cb_t)(OSSL_CMP_SRV_CTX *, const OSSL_CMP_MSG *, int, const OSSL_CRMF_MSG *, const X509_REQ *, X509 * *, struct stack_st_X509 * *, struct stack_st_X509 * *);

c_typedef OSSL_CMP_PKISI * (*OSSL_CMP_SRV_rr_cb_t)(OSSL_CMP_SRV_CTX *, const OSSL_CMP_MSG *, const X509_NAME *, const ASN1_INTEGER *);

c_typedef int (*OSSL_CMP_SRV_genm_cb_t)(OSSL_CMP_SRV_CTX *, const OSSL_CMP_MSG *, const struct stack_st_OSSL_CMP_ITAV *, struct stack_st_OSSL_CMP_ITAV * *);

c_typedef void (*OSSL_CMP_SRV_error_cb_t)(OSSL_CMP_SRV_CTX *, const OSSL_CMP_MSG *, const OSSL_CMP_PKISI *, const ASN1_INTEGER *, const OSSL_CMP_PKIFREETEXT *);

c_typedef int (*OSSL_CMP_SRV_certConf_cb_t)(OSSL_CMP_SRV_CTX *, const OSSL_CMP_MSG *, int, const ASN1_OCTET_STRING *, const OSSL_CMP_PKISI *);

c_typedef int (*OSSL_CMP_SRV_pollReq_cb_t)(OSSL_CMP_SRV_CTX *, const OSSL_CMP_MSG *, int, OSSL_CMP_MSG * *, int64_t *);

c_typedef int (*OSSL_CMP_SRV_delayed_delivery_cb_t)(OSSL_CMP_SRV_CTX *, const OSSL_CMP_MSG *);

c_typedef int (*OSSL_CMP_SRV_clean_transaction_cb_t)(OSSL_CMP_SRV_CTX *, const ASN1_OCTET_STRING *);

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_REASON(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return errcode & ((unsigned int)2147483647);
  return errcode & 8388607;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_peek_error(void);

c_proto unsigned long ERR_peek_error_data(const char * * data, int * flags);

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

c_struct ossl_cmp_revdetails_st {
  OSSL_CRMF_CERTTEMPLATE * certDetails;
  X509_EXTENSIONS * crlEntryDetails;
};

c_typedef struct ossl_cmp_revdetails_st OSSL_CMP_REVDETAILS;

c_fwd struct stack_st_OSSL_CMP_REVDETAILS;

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_CMP_REVDETAILS_num(const struct stack_st_OSSL_CMP_REVDETAILS * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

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

c_struct ossl_cmp_certstatus_st {
  ASN1_OCTET_STRING * certHash;
  ASN1_INTEGER * certReqId;
  OSSL_CMP_PKISI * statusInfo;
  X509_ALGOR * hashAlg;
};

c_typedef struct stack_st_OSSL_CMP_CERTSTATUS OSSL_CMP_CERTCONFIRMCONTENT;

c_struct ossl_cmp_certrepmessage_st {
  struct stack_st_X509 * caPubs;
  struct stack_st_OSSL_CMP_CERTRESPONSE * response;
};

c_struct ossl_cmp_pollreq_st {
  ASN1_INTEGER * certReqId;
};

c_typedef struct ossl_cmp_pollreq_st OSSL_CMP_POLLREQ;

c_fwd struct stack_st_OSSL_CMP_POLLREQ;

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_CMP_POLLREQ_num(const struct stack_st_OSSL_CMP_POLLREQ * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_CMP_POLLREQ * sk_OSSL_CMP_POLLREQ_value(const struct stack_st_OSSL_CMP_POLLREQ * sk, int idx) {
  return (OSSL_CMP_POLLREQ *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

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

c_proto int ossl_cmp_asn1_get_int(const ASN1_INTEGER * a);

c_proto int ossl_cmp_print_log(OSSL_CMP_severity level, const OSSL_CMP_CTX * ctx, const char * func, const char * file, int line, const char * level_str, const char * format, ...);

c_proto int ossl_cmp_ctx_set1_recipNonce(OSSL_CMP_CTX * ctx, const ASN1_OCTET_STRING * nonce);

c_proto int ossl_cmp_pkisi_get_status(const OSSL_CMP_PKISI * si);

c_proto const char * ossl_cmp_PKIStatus_to_string(int status);

c_proto int ossl_cmp_hdr_get_protection_nid(const OSSL_CMP_PKIHEADER * hdr);

c_proto int ossl_cmp_hdr_has_implicitConfirm(const OSSL_CMP_PKIHEADER * hdr);

c_proto const char * ossl_cmp_bodytype_to_string(int type);

c_proto OSSL_CMP_MSG * ossl_cmp_certrep_new(OSSL_CMP_CTX * ctx, int bodytype, int certReqId, const OSSL_CMP_PKISI * si, X509 * cert, const EVP_PKEY * pkey, const X509 * encryption_recip, const struct stack_st_X509 * chain, struct stack_st_X509 * caPubs, int unprotectedErrors);

c_proto OSSL_CMP_MSG * ossl_cmp_rp_new(OSSL_CMP_CTX * ctx, const OSSL_CMP_PKISI * si, const OSSL_CRMF_CERTID * cid, int unprotectedErrors);

c_proto OSSL_CMP_MSG * ossl_cmp_pkiconf_new(OSSL_CMP_CTX * ctx);

c_proto OSSL_CMP_MSG * ossl_cmp_pollRep_new(OSSL_CMP_CTX * ctx, int crid, int64_t poll_after);

c_proto OSSL_CMP_MSG * ossl_cmp_genp_new(OSSL_CMP_CTX * ctx, const struct stack_st_OSSL_CMP_ITAV * itavs);

c_proto OSSL_CMP_MSG * ossl_cmp_error_new(OSSL_CMP_CTX * ctx, const OSSL_CMP_PKISI * si, int64_t errorCode, const char * details, int unprotected);

c_proto int ossl_cmp_is_error_with_waiting(const OSSL_CMP_MSG * msg);

c_typedef int (*ossl_cmp_allow_unprotected_cb_t)(const OSSL_CMP_CTX *, const OSSL_CMP_MSG *, int, int);

c_proto int ossl_cmp_msg_check_update(OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * msg, ossl_cmp_allow_unprotected_cb_t cb, int cb_arg);

c_proto int ossl_cmp_verify_popo(const OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * msg, int accept_RAVerified);

c_struct ossl_cmp_srv_ctx_st {
  OSSL_CMP_CTX * ctx;
  void * custom_ctx;
  int certReqId;
  int polling;
  OSSL_CMP_SRV_cert_request_cb_t process_cert_request;
  OSSL_CMP_SRV_rr_cb_t process_rr;
  OSSL_CMP_SRV_genm_cb_t process_genm;
  OSSL_CMP_SRV_error_cb_t process_error;
  OSSL_CMP_SRV_certConf_cb_t process_certConf;
  OSSL_CMP_SRV_pollReq_cb_t process_pollReq;
  OSSL_CMP_SRV_delayed_delivery_cb_t delayed_delivery;
  OSSL_CMP_SRV_clean_transaction_cb_t clean_transaction;
  int sendUnprotectedErrors;
  int acceptUnprotected;
  int acceptRAVerified;
  int grantImplicitConfirm;
};

c_fn void OSSL_CMP_SRV_CTX_free(OSSL_CMP_SRV_CTX * srv_ctx) {
  if (srv_ctx == ((void *)0))
    return;
  OSSL_CMP_CTX_free(srv_ctx->ctx);
  CRYPTO_free(srv_ctx, "crypto/cmp/cmp_server.c", 45);
}

c_fn OSSL_CMP_SRV_CTX * OSSL_CMP_SRV_CTX_new(OSSL_LIB_CTX * libctx, const char * propq) {
  OSSL_CMP_SRV_CTX * ctx = CRYPTO_zalloc((sizeof(OSSL_CMP_SRV_CTX)), "crypto/cmp/cmp_server.c", 50);
  if (ctx == ((void *)0))
    goto err;
  if ((ctx->ctx = OSSL_CMP_CTX_new(libctx, propq)) == ((void *)0))
    goto err;
  ctx->certReqId = -2;
  return ctx;
  err:
  OSSL_CMP_SRV_CTX_free(ctx);
  return ((void *)0);
}

c_fn int OSSL_CMP_SRV_CTX_init(OSSL_CMP_SRV_CTX * srv_ctx, void * custom_ctx, OSSL_CMP_SRV_cert_request_cb_t process_cert_request, OSSL_CMP_SRV_rr_cb_t process_rr, OSSL_CMP_SRV_genm_cb_t process_genm, OSSL_CMP_SRV_error_cb_t process_error, OSSL_CMP_SRV_certConf_cb_t process_certConf, OSSL_CMP_SRV_pollReq_cb_t process_pollReq) {
  if (srv_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 75, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  srv_ctx->custom_ctx = custom_ctx;
  srv_ctx->process_cert_request = process_cert_request;
  srv_ctx->process_rr = process_rr;
  srv_ctx->process_genm = process_genm;
  srv_ctx->process_error = process_error;
  srv_ctx->process_certConf = process_certConf;
  srv_ctx->process_pollReq = process_pollReq;
  return 1;
}

c_fn int OSSL_CMP_SRV_CTX_init_trans(OSSL_CMP_SRV_CTX * srv_ctx, OSSL_CMP_SRV_delayed_delivery_cb_t delay, OSSL_CMP_SRV_clean_transaction_cb_t clean) {
  if (srv_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 93, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  srv_ctx->delayed_delivery = delay;
  srv_ctx->clean_transaction = clean;
  return 1;
}

c_fn OSSL_CMP_CTX * OSSL_CMP_SRV_CTX_get0_cmp_ctx(const OSSL_CMP_SRV_CTX * srv_ctx) {
  if (srv_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 104, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return srv_ctx->ctx;
}

c_fn void * OSSL_CMP_SRV_CTX_get0_custom_ctx(const OSSL_CMP_SRV_CTX * srv_ctx) {
  if (srv_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 113, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  return srv_ctx->custom_ctx;
}

c_fn int OSSL_CMP_SRV_CTX_set_send_unprotected_errors(OSSL_CMP_SRV_CTX * srv_ctx, int val) {
  if (srv_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 123, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  srv_ctx->sendUnprotectedErrors = val != 0;
  return 1;
}

c_fn int OSSL_CMP_SRV_CTX_set_accept_unprotected(OSSL_CMP_SRV_CTX * srv_ctx, int val) {
  if (srv_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 133, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  srv_ctx->acceptUnprotected = val != 0;
  return 1;
}

c_fn int OSSL_CMP_SRV_CTX_set_accept_raverified(OSSL_CMP_SRV_CTX * srv_ctx, int val) {
  if (srv_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 143, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  srv_ctx->acceptRAVerified = val != 0;
  return 1;
}

c_fn int OSSL_CMP_SRV_CTX_set_grant_implicit_confirm(OSSL_CMP_SRV_CTX * srv_ctx, int val) {
  if (srv_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 154, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  srv_ctx->grantImplicitConfirm = val != 0;
  return 1;
}

c_fn static OSSL_CMP_MSG * delayed_delivery(OSSL_CMP_SRV_CTX * srv_ctx, const OSSL_CMP_MSG * req) {
  int ret;
  unsigned long err;
  int status = 3;
  int fail_info = 0;
  int errorCode = 0;
  const char * txt = ((void *)0);
  const char * details = ((void *)0);
  OSSL_CMP_PKISI * si;
  OSSL_CMP_MSG * msg;
  if (!__builtin_expect(!!((srv_ctx != ((void *)0) && srv_ctx->ctx != ((void *)0) && req != ((void *)0) && srv_ctx->delayed_delivery != ((void *)0)) != 0), 1))
    return ((void *)0);
  ret = srv_ctx->delayed_delivery(srv_ctx, req);
  if (ret == 0)
    return ((void *)0);
  if (ret == 1) {
    srv_ctx->polling = 1;
  } else {
    status = 2;
    fail_info = 1 << 25;
    txt = "server application error";
    err = ERR_peek_error();
    errorCode = ERR_GET_REASON(err);
    details = ERR_reason_error_string(err);
  }
  si = OSSL_CMP_STATUSINFO_new(status, fail_info, txt);
  if (si == ((void *)0))
    return ((void *)0);
  msg = ossl_cmp_error_new(srv_ctx->ctx, si, errorCode, details, srv_ctx->sendUnprotectedErrors);
  OSSL_CMP_PKISI_free(si);
  return msg;
}

c_fn static OSSL_CMP_MSG * process_cert_request(OSSL_CMP_SRV_CTX * srv_ctx, const OSSL_CMP_MSG * req) {
  OSSL_CMP_MSG * msg = ((void *)0);
  OSSL_CMP_PKISI * si = ((void *)0);
  X509 * certOut = ((void *)0);
  EVP_PKEY * keyOut = ((void *)0);
  struct stack_st_X509 * chainOut = ((void *)0);
  struct stack_st_X509 * caPubs = ((void *)0);
  const OSSL_CRMF_MSG * crm = ((void *)0);
  const X509_REQ * p10cr = ((void *)0);
  int bodytype;
  int certReqId;
  int central_keygen;
  if (!__builtin_expect(!!((srv_ctx != ((void *)0) && srv_ctx->ctx != ((void *)0) && req != ((void *)0)) != 0), 1))
    return ((void *)0);
  switch (OSSL_CMP_MSG_get_bodytype(req)) {
  case 4:
  case 2:
    bodytype = 3;
  break;
  case 0:
    bodytype = 1;
  break;
  case 7:
    bodytype = 8;
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 234, __func__), ERR_set_error)((58), (133), ((void *)0));
  return ((void *)0);
  }
  if (OSSL_CMP_MSG_get_bodytype(req) == 4) {
    certReqId = -1;
    p10cr = req->body->value.p10cr;
  } else {
    OSSL_CRMF_MSGS * reqs = req->body->value.ir;
    if (OPENSSL_sk_num(ossl_check_const_OSSL_CRMF_MSG_sk_type(reqs)) != 1) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 245, __func__), ERR_set_error)((58), (161), ((void *)0));
      return ((void *)0);
    }
    if ((crm = ((OSSL_CRMF_MSG *)OPENSSL_sk_value(ossl_check_const_OSSL_CRMF_MSG_sk_type(reqs), (0)))) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 249, __func__), ERR_set_error)((58), (157), ((void *)0));
      return ((void *)0);
    }
    certReqId = OSSL_CRMF_MSG_get_certReqId(crm);
    if (certReqId != 0) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 254, __func__), ERR_set_error)((58), (108), ((void *)0));
      return ((void *)0);
    }
  }
  srv_ctx->certReqId = certReqId;
  central_keygen = OSSL_CRMF_MSG_centralkeygen_requested(crm, p10cr);
  if (central_keygen < 0)
    return ((void *)0);
  if (central_keygen == 0 && !ossl_cmp_verify_popo(srv_ctx->ctx, req, srv_ctx->acceptRAVerified)) {
    si = OSSL_CMP_STATUSINFO_new(2, 1 << 9, ERR_reason_error_string(ERR_peek_error()));
    if (si == ((void *)0))
      return ((void *)0);
  } else {
    OSSL_CMP_PKIHEADER * hdr = OSSL_CMP_MSG_get0_header(req);
    si = srv_ctx->process_cert_request(srv_ctx, req, certReqId, crm, p10cr, &certOut, &chainOut, &caPubs);
    if (si == ((void *)0))
      goto err;
    if (ossl_cmp_pkisi_get_status(si) == 3)
      srv_ctx->polling = 1;
    if (!OSSL_CMP_CTX_set_option(srv_ctx->ctx, 25, ossl_cmp_hdr_has_implicitConfirm(hdr) && srv_ctx->grantImplicitConfirm && certOut != ((void *)0)))
      goto err;
    if (central_keygen == 1 && srv_ctx->ctx->newPkey_priv && srv_ctx->ctx->newPkey != ((void *)0))
      keyOut = srv_ctx->ctx->newPkey;
  }
  msg = ossl_cmp_certrep_new(srv_ctx->ctx, bodytype, certReqId, si, certOut, keyOut, ((void *)0), chainOut, caPubs, srv_ctx->sendUnprotectedErrors);
  if (msg == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 298, __func__), ERR_set_error)((58), (117), ((void *)0));
  err:
  OSSL_CMP_PKISI_free(si);
  X509_free(certOut);
  OSSL_CMP_CTX_set0_newPkey(srv_ctx->ctx, 0, ((void *)0));
  OSSL_STACK_OF_X509_free(chainOut);
  OSSL_STACK_OF_X509_free(caPubs);
  return msg;
}

c_fn static OSSL_CMP_MSG * process_rr(OSSL_CMP_SRV_CTX * srv_ctx, const OSSL_CMP_MSG * req) {
  OSSL_CMP_MSG * msg = ((void *)0);
  OSSL_CMP_REVDETAILS * details;
  OSSL_CRMF_CERTID * certId = ((void *)0);
  OSSL_CRMF_CERTTEMPLATE * tmpl;
  const X509_NAME * issuer;
  const ASN1_INTEGER * serial;
  OSSL_CMP_PKISI * si;
  if (!__builtin_expect(!!((srv_ctx != ((void *)0) && srv_ctx->ctx != ((void *)0) && req != ((void *)0)) != 0), 1))
    return ((void *)0);
  if (sk_OSSL_CMP_REVDETAILS_num(req->body->value.rr) != 1) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 324, __func__), ERR_set_error)((58), (161), ((void *)0));
    return ((void *)0);
  }
  details = sk_OSSL_CMP_REVDETAILS_value(req->body->value.rr, 0);
  if (details == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 329, __func__), ERR_set_error)((58), (158), ((void *)0));
    return ((void *)0);
  }
  tmpl = details->certDetails;
  issuer = OSSL_CRMF_CERTTEMPLATE_get0_issuer(tmpl);
  serial = OSSL_CRMF_CERTTEMPLATE_get0_serialNumber(tmpl);
  if (issuer != ((void *)0) && serial != ((void *)0) && (certId = OSSL_CRMF_CERTID_gen(issuer, serial)) == ((void *)0))
    return ((void *)0);
  if ((si = srv_ctx->process_rr(srv_ctx, req, issuer, serial)) == ((void *)0))
    goto err;
  if ((msg = ossl_cmp_rp_new(srv_ctx->ctx, si, certId, srv_ctx->sendUnprotectedErrors)) == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 345, __func__), ERR_set_error)((58), (126), ((void *)0));
  err:
  OSSL_CRMF_CERTID_free(certId);
  OSSL_CMP_PKISI_free(si);
  return msg;
}

c_fn static OSSL_CMP_MSG * process_genm(OSSL_CMP_SRV_CTX * srv_ctx, const OSSL_CMP_MSG * req) {
  OSSL_CMP_GENMSGCONTENT * itavs;
  OSSL_CMP_MSG * msg;
  if (!__builtin_expect(!!((srv_ctx != ((void *)0) && srv_ctx->ctx != ((void *)0) && req != ((void *)0)) != 0), 1))
    return ((void *)0);
  if (!srv_ctx->process_genm(srv_ctx, req, req->body->value.genm, &itavs))
    return ((void *)0);
  msg = ossl_cmp_genp_new(srv_ctx->ctx, itavs);
  OPENSSL_sk_pop_free(ossl_check_OSSL_CMP_ITAV_sk_type(itavs), ossl_check_OSSL_CMP_ITAV_freefunc_type(OSSL_CMP_ITAV_free));
  return msg;
}

c_fn static OSSL_CMP_MSG * process_error(OSSL_CMP_SRV_CTX * srv_ctx, const OSSL_CMP_MSG * req) {
  OSSL_CMP_ERRORMSGCONTENT * errorContent;
  OSSL_CMP_MSG * msg;
  if (!__builtin_expect(!!((srv_ctx != ((void *)0) && srv_ctx->ctx != ((void *)0) && req != ((void *)0)) != 0), 1))
    return ((void *)0);
  errorContent = req->body->value.error;
  srv_ctx->process_error(srv_ctx, req, errorContent->pKIStatusInfo, errorContent->errorCode, errorContent->errorDetails);
  if ((msg = ossl_cmp_pkiconf_new(srv_ctx->ctx)) == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 387, __func__), ERR_set_error)((58), (122), ((void *)0));
  return msg;
}

c_fn static OSSL_CMP_MSG * process_certConf(OSSL_CMP_SRV_CTX * srv_ctx, const OSSL_CMP_MSG * req) {
  OSSL_CMP_CTX * ctx;
  OSSL_CMP_CERTCONFIRMCONTENT * ccc;
  int num;
  OSSL_CMP_MSG * msg = ((void *)0);
  OSSL_CMP_CERTSTATUS * status = ((void *)0);
  if (!__builtin_expect(!!((srv_ctx != ((void *)0) && srv_ctx->ctx != ((void *)0) && req != ((void *)0)) != 0), 1))
    return ((void *)0);
  ctx = srv_ctx->ctx;
  ccc = req->body->value.certConf;
  num = OPENSSL_sk_num(ossl_check_const_OSSL_CMP_CERTSTATUS_sk_type(ccc));
  if (OSSL_CMP_CTX_get_option(ctx, 25) == 1 || ctx->status != -2) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 409, __func__), ERR_set_error)((58), (160), ((void *)0));
    return ((void *)0);
  }
  if (num == 0) {
    ossl_cmp_print_log(3, ctx, __func__, "crypto/cmp/cmp_server.c", 414, "ERROR", "%s", "certificate rejected by client");
  } else {
    if (num > 1)
      ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_server.c", 417, "WARN", "%s", "All CertStatus but the first will be ignored");
    status = ((OSSL_CMP_CERTSTATUS *)OPENSSL_sk_value(ossl_check_const_OSSL_CMP_CERTSTATUS_sk_type(ccc), (0)));
  }
  if (status != ((void *)0)) {
    int certReqId = ossl_cmp_asn1_get_int(status->certReqId);
    ASN1_OCTET_STRING * certHash = status->certHash;
    OSSL_CMP_PKISI * si = status->statusInfo;
    if (certReqId != srv_ctx->certReqId) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 427, __func__), ERR_set_error)((58), (108), ((void *)0));
      return ((void *)0);
    }
    if (!srv_ctx->process_certConf(srv_ctx, req, certReqId, certHash, si))
      return ((void *)0);
    if (si != ((void *)0) && ossl_cmp_pkisi_get_status(si) != 0) {
      int pki_status = ossl_cmp_pkisi_get_status(si);
      const char * str = ossl_cmp_PKIStatus_to_string(pki_status);
      ossl_cmp_print_log(6, ctx, __func__, "crypto/cmp/cmp_server.c", 440, "INFO", "certificate rejected by client %s %s", str == ((void *)0) ? "without" : "with", str == ((void *)0) ? "PKIStatus" : str);
    }
  }
  if ((msg = ossl_cmp_pkiconf_new(ctx)) == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 445, __func__), ERR_set_error)((58), (122), ((void *)0));
  return msg;
}

c_fn static OSSL_CMP_MSG * process_non_polling_request(OSSL_CMP_SRV_CTX * srv_ctx, const OSSL_CMP_MSG * req) {
  OSSL_CMP_MSG * rsp = ((void *)0);
  if (!__builtin_expect(!!((srv_ctx != ((void *)0) && srv_ctx->ctx != ((void *)0) && req != ((void *)0) && req->body != ((void *)0)) != 0), 1))
    return ((void *)0);
  switch (OSSL_CMP_MSG_get_bodytype(req)) {
  case 0:
  case 2:
  case 4:
  case 7:
    if (srv_ctx->process_cert_request == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 465, __func__), ERR_set_error)((58), (101), ((void *)0));
    else
      rsp = process_cert_request(srv_ctx, req);
  break;
  case 11:
    if (srv_ctx->process_rr == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 471, __func__), ERR_set_error)((58), (101), ((void *)0));
    else
      rsp = process_rr(srv_ctx, req);
  break;
  case 21:
    if (srv_ctx->process_genm == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 477, __func__), ERR_set_error)((58), (101), ((void *)0));
    else
      rsp = process_genm(srv_ctx, req);
  break;
  case 23:
    if (srv_ctx->process_error == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 483, __func__), ERR_set_error)((58), (101), ((void *)0));
    else
      rsp = process_error(srv_ctx, req);
  break;
  case 24:
    if (srv_ctx->process_certConf == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 489, __func__), ERR_set_error)((58), (101), ((void *)0));
    else
      rsp = process_certConf(srv_ctx, req);
  break;
  case 25:
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 495, __func__), ERR_set_error)((58), (133), ((void *)0));
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 498, __func__), ERR_set_error)((58), (101), ((void *)0));
  break;
  }
  return rsp;
}

c_fn static OSSL_CMP_MSG * process_pollReq(OSSL_CMP_SRV_CTX * srv_ctx, const OSSL_CMP_MSG * req) {
  OSSL_CMP_POLLREQCONTENT * prc;
  OSSL_CMP_POLLREQ * pr;
  int certReqId;
  OSSL_CMP_MSG * orig_req;
  int64_t check_after = 0;
  OSSL_CMP_MSG * msg = ((void *)0);
  if (!__builtin_expect(!!((srv_ctx != ((void *)0) && srv_ctx->ctx != ((void *)0) && req != ((void *)0)) != 0), 1))
    return ((void *)0);
  if (!srv_ctx->polling) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 519, __func__), ERR_set_error)((58), (133), ((void *)0));
    return ((void *)0);
  }
  prc = req->body->value.pollReq;
  if (sk_OSSL_CMP_POLLREQ_num(prc) != 1) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 525, __func__), ERR_set_error)((58), (161), ((void *)0));
    return ((void *)0);
  }
  pr = sk_OSSL_CMP_POLLREQ_value(prc, 0);
  certReqId = ossl_cmp_asn1_get_int(pr->certReqId);
  if (!srv_ctx->process_pollReq(srv_ctx, req, certReqId, &orig_req, &check_after))
    return ((void *)0);
  if (orig_req != ((void *)0)) {
    srv_ctx->polling = 0;
    msg = process_non_polling_request(srv_ctx, orig_req);
    OSSL_CMP_MSG_free(orig_req);
  } else {
    if ((msg = ossl_cmp_pollRep_new(srv_ctx->ctx, certReqId, check_after)) == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 543, __func__), ERR_set_error)((58), (123), ((void *)0));
  }
  return msg;
}

c_fn static int unprotected_exception(const OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * req, int invalid_protection, int accept_unprotected_requests) {
  if (!__builtin_expect(!!((ctx != ((void *)0) && req != ((void *)0)) != 0), 1))
    return -1;
  if (accept_unprotected_requests) {
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_server.c", 562, "WARN", "ignoring %s protection of request message", invalid_protection ? "invalid" : "missing");
    return 1;
  }
  if (OSSL_CMP_MSG_get_bodytype(req) == 23 && OSSL_CMP_CTX_get_option(ctx, 31) == 1) {
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_server.c", 567, "WARN", "%s", "ignoring missing protection of error message");
    return 1;
  }
  return 0;
}

c_fn static int assuming_new_transaction(OSSL_CMP_CTX * ctx, const OSSL_CMP_MSG * req) {
  int body_type = OSSL_CMP_MSG_get_bodytype(req);
  ASN1_OCTET_STRING * tid;
  if (ctx->transactionID == ((void *)0))
    return 1;
  tid = OSSL_CMP_HDR_get0_transactionID(OSSL_CMP_MSG_get0_header(req));
  if (tid != ((void *)0) && ASN1_OCTET_STRING_cmp(tid, ctx->transactionID) != 0) {
    char * ctx_str = i2s_ASN1_OCTET_STRING(((void *)0), ctx->transactionID);
    char * tid_str = i2s_ASN1_OCTET_STRING(((void *)0), tid);
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_server.c", 588, "WARN", "Assuming that last transaction with ID=%s got aborted, new ID=%s", ctx_str != ((void *)0) ? ctx_str : "(null)", tid_str != ((void *)0) ? tid_str : "(null)");
    CRYPTO_free(tid_str, "crypto/cmp/cmp_server.c", 589);
    CRYPTO_free(ctx_str, "crypto/cmp/cmp_server.c", 590);
    return 1;
  }
  switch (body_type) {
  case 0:
  case 2:
  case 4:
  case 7:
  case 11:
  case 21:
    ossl_cmp_print_log(4, ctx, __func__, "crypto/cmp/cmp_server.c", 602, "WARN", "Assuming new transaction due to received body type %s", ossl_cmp_bodytype_to_string(body_type));
  return 1;
  default:
    return 0;
  }
}

c_fn static int transaction_reinit(OSSL_CMP_SRV_CTX * srv_ctx) {
  int ret = 1;
  srv_ctx->ctx->status = -1;
  srv_ctx->certReqId = -2;
  srv_ctx->polling = 0;
  if (srv_ctx->clean_transaction != ((void *)0))
    ret = srv_ctx->clean_transaction(srv_ctx, srv_ctx->ctx->transactionID);
  if (!OSSL_CMP_CTX_set1_transactionID(srv_ctx->ctx, ((void *)0)))
    ret = 0;
  if (!OSSL_CMP_CTX_set1_senderNonce(srv_ctx->ctx, ((void *)0)))
    ret = 0;
  return ret;
}

c_fn OSSL_CMP_MSG * OSSL_CMP_SRV_process_request(OSSL_CMP_SRV_CTX * srv_ctx, const OSSL_CMP_MSG * req) {
  OSSL_CMP_CTX * ctx;
  ASN1_OCTET_STRING * backup_secret = ((void *)0);
  OSSL_CMP_PKIHEADER * hdr;
  int req_type;
  int rsp_type;
  int req_verified = 0;
  OSSL_CMP_MSG * rsp = ((void *)0);
  if (srv_ctx == ((void *)0) || srv_ctx->ctx == ((void *)0) || req == ((void *)0) || req->body == ((void *)0) || (hdr = OSSL_CMP_MSG_get0_header(req)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 643, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  ctx = srv_ctx->ctx;
  req_type = OSSL_CMP_MSG_get_bodytype(req);
  ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_server.c", 649, "DEBUG", "received %s", ossl_cmp_bodytype_to_string(req_type));
  if (hdr->sender->type != 4) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 656, __func__), ERR_set_error)((58), (150), ((void *)0));
    goto err;
  }
  if (!OSSL_CMP_CTX_set1_recipient(ctx, hdr->sender->d.directoryName))
    goto err;
  if (assuming_new_transaction(ctx, req)) {
    (void)OSSL_CMP_CTX_set1_transactionID(ctx, ((void *)0));
    if (!transaction_reinit(srv_ctx)) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 670, __func__), ERR_set_error)((58), (158), ((void *)0));
      goto err;
    }
  } else {
    if (ctx->transactionID == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 677, __func__), ERR_set_error)((58), (133), ((void *)0));
      goto err;
    }
    if (srv_ctx->polling && req_type != 25 && req_type != 23) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 683, __func__), ERR_set_error)((58), (104), ((void *)0));
      goto err;
    }
  }
  req_verified = ossl_cmp_msg_check_update(ctx, req, unprotected_exception, srv_ctx->acceptUnprotected);
  if (ctx->secretValue != ((void *)0) && ctx->pkey != ((void *)0) && ossl_cmp_hdr_get_protection_nid(hdr) != 782) {
    backup_secret = ctx->secretValue;
    ctx->secretValue = ((void *)0);
  }
  if (!req_verified)
    goto err;
  if (req_type == 25) {
    if (srv_ctx->process_pollReq == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 700, __func__), ERR_set_error)((58), (101), ((void *)0));
    else
      rsp = process_pollReq(srv_ctx, req);
  } else {
    if (srv_ctx->delayed_delivery != ((void *)0) && (rsp = delayed_delivery(srv_ctx, req)) != ((void *)0)) {
      goto err;
    }
    rsp = process_non_polling_request(srv_ctx, req);
  }
  err:
  if (rsp == ((void *)0)) {
    const char * data = ((void *)0);
    const char * reason = ((void *)0);
    int flags = 0;
    unsigned long err = ERR_peek_error_data(&data, &flags);
    int fail_info = 1 << 2;
    OSSL_CMP_PKISI * si = ((void *)0);
    if (!req_verified) {
      if (ctx->transactionID == ((void *)0))
        (void)OSSL_CMP_CTX_set1_transactionID(ctx, hdr->transactionID);
      (void)ossl_cmp_ctx_set1_recipNonce(ctx, hdr->senderNonce);
    }
    if ((flags & 2) == 0 || *data == '\x00')
      data = ((void *)0);
    reason = ERR_reason_error_string(err);
    if ((si = OSSL_CMP_STATUSINFO_new(2, fail_info, reason)) != ((void *)0)) {
      rsp = ossl_cmp_error_new(srv_ctx->ctx, si, err, data, srv_ctx->sendUnprotectedErrors);
      OSSL_CMP_PKISI_free(si);
    }
  }
  OSSL_CMP_CTX_print_errors(ctx);
  if (backup_secret != ((void *)0)) {
    if (ctx->secretValue == ((void *)0)) {
      ctx->secretValue = backup_secret;
    } else {
      OPENSSL_cleanse(backup_secret->data, backup_secret->length);
      ASN1_OCTET_STRING_free(backup_secret);
    }
  }
  rsp_type = rsp != ((void *)0) ? OSSL_CMP_MSG_get_bodytype(rsp) : 23;
  if (rsp != ((void *)0))
    ossl_cmp_print_log(7, ctx, __func__, "crypto/cmp/cmp_server.c", 757, "DEBUG", "sending %s", ossl_cmp_bodytype_to_string(rsp_type));
  else
    ossl_cmp_print_log(3, ctx, __func__, "crypto/cmp/cmp_server.c", 759, "ERR", "%s", "cannot send proper CMP response");
  ctx->status = -2;
  switch (rsp_type) {
  case 1:
  case 3:
  case 8:
    if (OSSL_CMP_CTX_get_option(ctx, 25) == 0)
      break;
  case 23:
    if (rsp != ((void *)0) && ossl_cmp_is_error_with_waiting(rsp))
      break;
  case 12:
  case 19:
  case 22:
    (void)transaction_reinit(srv_ctx);
  default:
    break;
  }
  return rsp;
}

c_fn OSSL_CMP_MSG * OSSL_CMP_CTX_server_perform(OSSL_CMP_CTX * client_ctx, const OSSL_CMP_MSG * req) {
  OSSL_CMP_SRV_CTX * srv_ctx = ((void *)0);
  if (client_ctx == ((void *)0) || req == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 802, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  if ((srv_ctx = OSSL_CMP_CTX_get_transfer_cb_arg(client_ctx)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_server.c", 807, __func__), ERR_set_error)((58), (159), ((void *)0));
    return ((void *)0);
  }
  return OSSL_CMP_SRV_process_request(srv_ctx, req);
}

c_tu_end sourceTU

end OpenSSL.CryptoCmp.CmpServer
