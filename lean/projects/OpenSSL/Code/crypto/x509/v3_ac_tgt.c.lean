import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3AcTgt

open C99

c_tu_begin sourceTU "crypto/x509/v3_ac_tgt.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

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

c_fwd struct asn1_pctx_st;

c_typedef struct asn1_pctx_st ASN1_PCTX;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct dh_st;

c_fwd struct dsa_st;

c_fwd struct rsa_st;

c_fwd struct ec_key_st;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct x509_crl_method_st;

c_typedef struct x509_crl_method_st X509_CRL_METHOD;

c_fwd struct x509_revoked_st;

c_typedef struct x509_revoked_st X509_REVOKED;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_sig_info_st;

c_typedef struct x509_sig_info_st X509_SIG_INFO;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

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

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_fwd struct stack_st_X509_ALGOR;

c_struct ASN1_ENCODING_st {
  unsigned char * enc;
  long len;
  int modified;
};

c_typedef struct ASN1_ENCODING_st ASN1_ENCODING;

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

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

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern const ASN1_ITEM * ASN1_ENUMERATED_it(void);

c_proto int i2a_ASN1_INTEGER(BIO * bp, const ASN1_INTEGER * a);

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

c_proto int i2a_ASN1_STRING(BIO * bp, const ASN1_STRING * a, int type);

c_proto int ASN1_ENUMERATED_get_int64(int64_t * pr, const ASN1_ENUMERATED * a);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_find_sigid_algs(int signid, int * pdig_nid, int * ppkey_nid);

c_fwd struct stack_st_X509_REVOKED;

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

c_proto int X509_signature_dump(BIO * bp, const ASN1_STRING * sig, int indent);

c_fwd struct stack_st_CONF_VALUE;

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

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

c_proto extern const ASN1_ITEM * GENERAL_NAME_it(void);

c_proto int GENERAL_NAME_print(BIO * out, GENERAL_NAME * gen);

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

c_proto int OSSL_GENERAL_NAMES_print(BIO * out, GENERAL_NAMES * gens, int indent);

c_fwd struct ossl_object_digest_info_st;

c_typedef struct ossl_object_digest_info_st OSSL_OBJECT_DIGEST_INFO;

c_fwd struct ossl_issuer_serial_st;

c_typedef struct ossl_issuer_serial_st OSSL_ISSUER_SERIAL;

c_struct TARGET_CERT_st {
  OSSL_ISSUER_SERIAL * targetCertificate;
  GENERAL_NAME * targetName;
  OSSL_OBJECT_DIGEST_INFO * certDigestInfo;
};

c_typedef struct TARGET_CERT_st OSSL_TARGET_CERT;

c_struct TARGET_st {
  int type;
  union {
    GENERAL_NAME * targetName;
    GENERAL_NAME * targetGroup;
    OSSL_TARGET_CERT * targetCert;
  } choice;
};

c_typedef struct TARGET_st OSSL_TARGET;

c_fwd struct stack_st_OSSL_TARGET;

c_typedef struct stack_st_OSSL_TARGET OSSL_TARGETS;

c_fwd struct stack_st_OSSL_TARGETS;

c_typedef struct stack_st_OSSL_TARGETS OSSL_TARGETING_INFORMATION;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_TARGET_sk_type(const struct stack_st_OSSL_TARGET * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_TARGETS_sk_type(const struct stack_st_OSSL_TARGETS * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto extern const ASN1_ITEM * OSSL_TARGET_it(void);

c_proto extern const ASN1_ITEM * OSSL_TARGETS_it(void);

c_proto extern const ASN1_ITEM * OSSL_TARGETING_INFORMATION_it(void);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct evp_pkey_asn1_method_st {
  int pkey_id;
  int pkey_base_id;
  unsigned long pkey_flags;
  char * pem_str;
  char * info;
  int (*pub_decode)(EVP_PKEY *, const X509_PUBKEY *);
  int (*pub_encode)(X509_PUBKEY *, const EVP_PKEY *);
  int (*pub_cmp)(const EVP_PKEY *, const EVP_PKEY *);
  int (*pub_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*priv_decode)(EVP_PKEY *, const PKCS8_PRIV_KEY_INFO *);
  int (*priv_encode)(PKCS8_PRIV_KEY_INFO *, const EVP_PKEY *);
  int (*priv_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*pkey_size)(const EVP_PKEY *);
  int (*pkey_bits)(const EVP_PKEY *);
  int (*pkey_security_bits)(const EVP_PKEY *);
  int (*param_decode)(EVP_PKEY *, const unsigned char * *, int);
  int (*param_encode)(const EVP_PKEY *, unsigned char * *);
  int (*param_missing)(const EVP_PKEY *);
  int (*param_copy)(EVP_PKEY *, const EVP_PKEY *);
  int (*param_cmp)(const EVP_PKEY *, const EVP_PKEY *);
  int (*param_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*sig_print)(BIO *, const X509_ALGOR *, const ASN1_STRING *, int, ASN1_PCTX *);
  void (*pkey_free)(EVP_PKEY *);
  int (*pkey_ctrl)(EVP_PKEY *, int, long, void *);
  int (*old_priv_decode)(EVP_PKEY *, const unsigned char * *, int);
  int (*old_priv_encode)(const EVP_PKEY *, unsigned char * *);
  int (*item_verify)(EVP_MD_CTX *, const ASN1_ITEM *, const void *, const X509_ALGOR *, const ASN1_BIT_STRING *, EVP_PKEY *);
  int (*item_sign)(EVP_MD_CTX *, const ASN1_ITEM *, const void *, X509_ALGOR *, X509_ALGOR *, ASN1_BIT_STRING *);
  int (*siginf_set)(X509_SIG_INFO *, const X509_ALGOR *, const ASN1_STRING *);
  int (*pkey_check)(const EVP_PKEY *);
  int (*pkey_public_check)(const EVP_PKEY *);
  int (*pkey_param_check)(const EVP_PKEY *);
  int (*set_priv_key)(EVP_PKEY *, const unsigned char *, size_t);
  int (*set_pub_key)(EVP_PKEY *, const unsigned char *, size_t);
  int (*get_priv_key)(const EVP_PKEY *, unsigned char *, size_t *);
  int (*get_pub_key)(const EVP_PKEY *, unsigned char *, size_t *);
  size_t (*dirty_cnt)(const EVP_PKEY *);
  int (*export_to)(const EVP_PKEY *, void *, OSSL_FUNC_keymgmt_import_fn *, OSSL_LIB_CTX *, const char *);
  OSSL_CALLBACK * import_from;
  int (*copy)(EVP_PKEY *, EVP_PKEY *);
  int (*priv_decode_ex)(EVP_PKEY *, const PKCS8_PRIV_KEY_INFO *, OSSL_LIB_CTX *, const char *);
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_struct asn1_pctx_st {
  unsigned long flags;
  unsigned long nm_flags;
  unsigned long cert_flags;
  unsigned long oid_flags;
  unsigned long str_flags;
};

c_struct ossl_object_digest_info_st {
  ASN1_ENUMERATED digestedObjectType;
  ASN1_OBJECT * otherObjectTypeID;
  X509_ALGOR digestAlgorithm;
  ASN1_BIT_STRING objectDigest;
};

c_struct ossl_issuer_serial_st {
  struct stack_st_GENERAL_NAME * issuer;
  ASN1_INTEGER serial;
  ASN1_BIT_STRING * issuerUID;
};

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct ASN1_TEMPLATE_st {
  unsigned long flags;
  long tag;
  unsigned long offset;
  const char * field_name;
  ASN1_ITEM_EXP * item;
};

c_struct ASN1_ITEM_st {
  char itype;
  long utype;
  const ASN1_TEMPLATE * templates;
  long tcount;
  const void * funcs;
  long size;
  const char * sname;
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_struct X509_name_st {
  struct stack_st_X509_NAME_ENTRY * entries;
  int modified;
  BUF_MEM * bytes;
  unsigned char * canon_enc;
  int canon_enclen;
  uint64_t canon_hash;
};

c_struct x509_sig_info_st {
  int mdnid;
  int pknid;
  int secbits;
  uint32_t flags;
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

c_struct x509_revoked_st {
  ASN1_INTEGER serialNumber;
  ASN1_TIME * revocationDate;
  struct stack_st_X509_EXTENSION * extensions;
  struct stack_st_GENERAL_NAME * issuer;
  int reason;
  int sequence;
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

c_struct pkcs8_priv_key_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR * pkeyalg;
  ASN1_OCTET_STRING * pkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
  ASN1_OCTET_STRING * kpub;
};

c_struct x509_crl_method_st {
  int flags;
  int (*crl_init)(X509_CRL *);
  int (*crl_free)(X509_CRL *);
  int (*crl_lookup)(X509_CRL *, X509_REVOKED * *, const ASN1_INTEGER *, const X509_NAME *);
  int (*crl_verify)(X509_CRL *, EVP_PKEY *);
};

c_typedef enum { ECX_KEY_TYPE_X25519, ECX_KEY_TYPE_X448, ECX_KEY_TYPE_ED25519, ECX_KEY_TYPE_ED448 } ECX_KEY_TYPE;

c_struct ecx_key_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned int haspubkey : 1;
  unsigned char pubkey[57];
  unsigned char * privkey;
  size_t keylen;
  ECX_KEY_TYPE type;
  CRYPTO_REF_COUNT references;
};

c_fwd struct stack_st_OP_CACHE_ELEM;

c_union legacy_pkey_st {
  void * ptr;
  struct rsa_st * rsa;
  struct dsa_st * dsa;
  struct dh_st * dh;
  struct ec_key_st * ec;
  ECX_KEY * ecx;
};

c_struct evp_pkey_st {
  int type;
  int save_type;
  const EVP_PKEY_ASN1_METHOD * ameth;
  union legacy_pkey_st pkey;
  union legacy_pkey_st legacy_cache_pkey;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  struct stack_st_X509_ATTRIBUTE * attributes;
  int save_parameters;
  CRYPTO_EX_DATA ex_data;
  EVP_KEYMGMT * keymgmt;
  void * keydata;
  size_t dirty_cnt;
  struct stack_st_OP_CACHE_ELEM * operation_cache;
  size_t dirty_cnt_copy;
  struct {
    int bits;
    int security_bits;
    int security_category;
    int size;
  } cache;
};

c_proto const EVP_PKEY_ASN1_METHOD * evp_pkey_asn1_find(int type);

c_proto static int i2r_ISSUER_SERIAL(X509V3_EXT_METHOD * method, OSSL_ISSUER_SERIAL * iss, BIO * out, int indent);

c_proto static int i2r_OBJECT_DIGEST_INFO(X509V3_EXT_METHOD * method, OSSL_OBJECT_DIGEST_INFO * odi, BIO * out, int indent);

c_proto static int i2r_TARGET_CERT(X509V3_EXT_METHOD * method, OSSL_TARGET_CERT * tc, BIO * out, int indent);

c_proto static int i2r_TARGET(X509V3_EXT_METHOD * method, OSSL_TARGET * target, BIO * out, int indent);

c_proto static int i2r_TARGETING_INFORMATION(X509V3_EXT_METHOD * method, OSSL_TARGETING_INFORMATION * tinfo, BIO * out, int indent);

c_global static const ASN1_TEMPLATE OSSL_ISSUER_SERIAL_seq_tt[3] = { { ((2 << 1)), (0), __builtin_offsetof(OSSL_ISSUER_SERIAL, issuer), "issuer", (GENERAL_NAME_it) }, { ((1 << 12)), (0), __builtin_offsetof(OSSL_ISSUER_SERIAL, serial), "serial", (ASN1_INTEGER_it) }, { ((1)), (0), __builtin_offsetof(OSSL_ISSUER_SERIAL, issuerUID), "issuerUID", (ASN1_BIT_STRING_it) } };

c_fn static const ASN1_ITEM * OSSL_ISSUER_SERIAL_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_ISSUER_SERIAL_seq_tt, (sizeof((OSSL_ISSUER_SERIAL_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_ISSUER_SERIAL)), "OSSL_ISSUER_SERIAL" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_OBJECT_DIGEST_INFO_seq_tt[4] = { { ((1 << 12)), (0), __builtin_offsetof(OSSL_OBJECT_DIGEST_INFO, digestedObjectType), "digestedObjectType", (ASN1_ENUMERATED_it) }, { ((1)), (0), __builtin_offsetof(OSSL_OBJECT_DIGEST_INFO, otherObjectTypeID), "otherObjectTypeID", (ASN1_OBJECT_it) }, { ((1 << 12)), (0), __builtin_offsetof(OSSL_OBJECT_DIGEST_INFO, digestAlgorithm), "digestAlgorithm", (X509_ALGOR_it) }, { ((1 << 12)), (0), __builtin_offsetof(OSSL_OBJECT_DIGEST_INFO, objectDigest), "objectDigest", (ASN1_BIT_STRING_it) } };

c_fn static const ASN1_ITEM * OSSL_OBJECT_DIGEST_INFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_OBJECT_DIGEST_INFO_seq_tt, (sizeof((OSSL_OBJECT_DIGEST_INFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_OBJECT_DIGEST_INFO)), "OSSL_OBJECT_DIGEST_INFO" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_TARGET_CERT_seq_tt[3] = { { (0), (0), __builtin_offsetof(OSSL_TARGET_CERT, targetCertificate), "targetCertificate", (OSSL_ISSUER_SERIAL_it) }, { ((1)), (0), __builtin_offsetof(OSSL_TARGET_CERT, targetName), "targetName", (GENERAL_NAME_it) }, { ((1)), (0), __builtin_offsetof(OSSL_TARGET_CERT, certDigestInfo), "certDigestInfo", (OSSL_OBJECT_DIGEST_INFO_it) } };

c_fn static const ASN1_ITEM * OSSL_TARGET_CERT_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_TARGET_CERT_seq_tt, (sizeof((OSSL_TARGET_CERT_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_TARGET_CERT)), "OSSL_TARGET_CERT" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_TARGET_ch_tt[3] = { { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(OSSL_TARGET, choice.targetName), "choice.targetName", (GENERAL_NAME_it) }, { (((2 << 3) | (2 << 6)) | (0)), (1), __builtin_offsetof(OSSL_TARGET, choice.targetGroup), "choice.targetGroup", (GENERAL_NAME_it) }, { (((1 << 3) | (2 << 6)) | (0)), (2), __builtin_offsetof(OSSL_TARGET, choice.targetCert), "choice.targetCert", (OSSL_TARGET_CERT_it) } };

c_fn const ASN1_ITEM * OSSL_TARGET_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OSSL_TARGET, type), OSSL_TARGET_ch_tt, (sizeof((OSSL_TARGET_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_TARGET)), "OSSL_TARGET" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_TARGETS_item_tt = { ((2 << 1)), (0), 0, "Targets", (OSSL_TARGET_it) };

c_fn const ASN1_ITEM * OSSL_TARGETS_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &OSSL_TARGETS_item_tt, 0, ((void *)0), 0, "OSSL_TARGETS" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_TARGETING_INFORMATION_item_tt = { ((2 << 1)), (0), 0, "TargetingInformation", (OSSL_TARGETS_it) };

c_fn const ASN1_ITEM * OSSL_TARGETING_INFORMATION_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &OSSL_TARGETING_INFORMATION_item_tt, 0, ((void *)0), 0, "OSSL_TARGETING_INFORMATION" };
  return &local_it;
}

c_fn OSSL_TARGET * d2i_OSSL_TARGET(OSSL_TARGET * * a, const unsigned char * * in, long len) {
  return (OSSL_TARGET *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_TARGET_it()));
}

c_fn int i2d_OSSL_TARGET(const OSSL_TARGET * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_TARGET_it()));
}

c_fn OSSL_TARGET * OSSL_TARGET_new(void) {
  return (OSSL_TARGET *)ASN1_item_new((OSSL_TARGET_it()));
}

c_fn void OSSL_TARGET_free(OSSL_TARGET * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_TARGET_it()));
}

c_fn OSSL_TARGETS * d2i_OSSL_TARGETS(OSSL_TARGETS * * a, const unsigned char * * in, long len) {
  return (OSSL_TARGETS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_TARGETS_it()));
}

c_fn int i2d_OSSL_TARGETS(const OSSL_TARGETS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_TARGETS_it()));
}

c_fn OSSL_TARGETS * OSSL_TARGETS_new(void) {
  return (OSSL_TARGETS *)ASN1_item_new((OSSL_TARGETS_it()));
}

c_fn void OSSL_TARGETS_free(OSSL_TARGETS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_TARGETS_it()));
}

c_fn OSSL_TARGETING_INFORMATION * d2i_OSSL_TARGETING_INFORMATION(OSSL_TARGETING_INFORMATION * * a, const unsigned char * * in, long len) {
  return (OSSL_TARGETING_INFORMATION *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_TARGETING_INFORMATION_it()));
}

c_fn int i2d_OSSL_TARGETING_INFORMATION(const OSSL_TARGETING_INFORMATION * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_TARGETING_INFORMATION_it()));
}

c_fn OSSL_TARGETING_INFORMATION * OSSL_TARGETING_INFORMATION_new(void) {
  return (OSSL_TARGETING_INFORMATION *)ASN1_item_new((OSSL_TARGETING_INFORMATION_it()));
}

c_fn void OSSL_TARGETING_INFORMATION_free(OSSL_TARGETING_INFORMATION * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_TARGETING_INFORMATION_it()));
}

c_fn static int i2r_ISSUER_SERIAL(X509V3_EXT_METHOD * method, OSSL_ISSUER_SERIAL * iss, BIO * out, int indent) {
  if (iss->issuer != ((void *)0)) {
    BIO_printf(out, "%*sIssuer Names:\x0a", indent, "");
    OSSL_GENERAL_NAMES_print(out, iss->issuer, indent);
    BIO_puts(out, "\x0a");
  } else {
    BIO_printf(out, "%*sIssuer Names: <none>\x0a", indent, "");
  }
  BIO_printf(out, "%*sIssuer Serial: ", indent, "");
  if (i2a_ASN1_INTEGER(out, &(iss->serial)) <= 0)
    return 0;
  BIO_puts(out, "\x0a");
  if (iss->issuerUID != ((void *)0)) {
    BIO_printf(out, "%*sIssuer UID: ", indent, "");
    if (i2a_ASN1_STRING(out, iss->issuerUID, 3) <= 0)
      return 0;
    BIO_puts(out, "\x0a");
  } else {
    BIO_printf(out, "%*sIssuer UID: <none>\x0a", indent, "");
  }
  return 1;
}

c_fn static int i2r_OBJECT_DIGEST_INFO(X509V3_EXT_METHOD * method, OSSL_OBJECT_DIGEST_INFO * odi, BIO * out, int indent) {
  int64_t dot = 0;
  int sig_nid;
  X509_ALGOR * digalg;
  ASN1_STRING * sig;
  if (odi == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_ac_tgt.c", 117, __func__), ERR_set_error)((13), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  sig = &odi->objectDigest;
  if (!ASN1_ENUMERATED_get_int64(&dot, &odi->digestedObjectType)) {
    return 0;
  }
  switch (dot) {
  case 0:
    BIO_printf(out, "%*sDigest Type: Public Key\x0a", indent, "");
  break;
  case 1:
    BIO_printf(out, "%*sDigest Type: Public Key Certificate\x0a", indent, "");
  break;
  case 2:
    BIO_printf(out, "%*sDigest Type: Other\x0a", indent, "");
  break;
  }
  if (odi->otherObjectTypeID != ((void *)0)) {
    BIO_printf(out, "%*sDigest Type Identifier: ", indent, "");
    i2a_ASN1_OBJECT(out, odi->otherObjectTypeID);
    BIO_puts(out, "\x0a");
  }
  if (BIO_printf(out, "%*sSignature Algorithm: ", indent, "") <= 0)
    return 0;
  if (i2a_ASN1_OBJECT(out, odi->digestAlgorithm.algorithm) <= 0)
    return 0;
  BIO_puts(out, "\x0a");
  if (BIO_printf(out, "\x0a%*sSignature Value: ", indent, "") <= 0)
    return 0;
  digalg = &odi->digestAlgorithm;
  sig_nid = OBJ_obj2nid(odi->digestAlgorithm.algorithm);
  if (sig_nid != 0) {
    int pkey_nid;
    int dig_nid;
    const EVP_PKEY_ASN1_METHOD * ameth;
    if (OBJ_find_sigid_algs(sig_nid, &dig_nid, &pkey_nid)) {
      ameth = evp_pkey_asn1_find(pkey_nid);
      if (ameth && ameth->sig_print)
        return ameth->sig_print(out, digalg, sig, indent + 4, 0);
    }
  }
  if (BIO_write(out, "\x0a", 1) != 1)
    return 0;
  if (sig)
    return X509_signature_dump(out, sig, indent + 4);
  return 1;
}

c_fn static int i2r_TARGET_CERT(X509V3_EXT_METHOD * method, OSSL_TARGET_CERT * tc, BIO * out, int indent) {
  BIO_printf(out, "%*s", indent, "");
  if (tc->targetCertificate != ((void *)0)) {
    BIO_puts(out, "Target Certificate:\x0a");
    i2r_ISSUER_SERIAL(method, tc->targetCertificate, out, indent + 2);
  }
  if (tc->targetName != ((void *)0)) {
    BIO_printf(out, "%*sTarget Name: ", indent, "");
    GENERAL_NAME_print(out, tc->targetName);
    BIO_puts(out, "\x0a");
  }
  if (tc->certDigestInfo != ((void *)0)) {
    BIO_printf(out, "%*sCertificate Digest Info:\x0a", indent, "");
    i2r_OBJECT_DIGEST_INFO(method, tc->certDigestInfo, out, indent + 2);
  }
  BIO_puts(out, "\x0a");
  return 1;
}

c_fn static int i2r_TARGET(X509V3_EXT_METHOD * method, OSSL_TARGET * target, BIO * out, int indent) {
  switch (target->type) {
  case 0:
    BIO_printf(out, "%*sTarget Name: ", indent, "");
  GENERAL_NAME_print(out, target->choice.targetName);
  BIO_puts(out, "\x0a");
  break;
  case 1:
    BIO_printf(out, "%*sTarget Group: ", indent, "");
  GENERAL_NAME_print(out, target->choice.targetGroup);
  BIO_puts(out, "\x0a");
  break;
  case 2:
    BIO_printf(out, "%*sTarget Cert:\x0a", indent, "");
  i2r_TARGET_CERT(method, target->choice.targetCert, out, indent + 2);
  break;
  }
  return 1;
}

c_fn static int i2r_TARGETS(X509V3_EXT_METHOD * method, OSSL_TARGETS * targets, BIO * out, int indent) {
  int i;
  OSSL_TARGET * target;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OSSL_TARGET_sk_type(targets)); i++) {
    BIO_printf(out, "%*sTarget:\x0a", indent, "");
    target = ((OSSL_TARGET *)OPENSSL_sk_value(ossl_check_const_OSSL_TARGET_sk_type(targets), (i)));
    i2r_TARGET(method, target, out, indent + 2);
  }
  return 1;
}

c_fn static int i2r_TARGETING_INFORMATION(X509V3_EXT_METHOD * method, OSSL_TARGETING_INFORMATION * tinfo, BIO * out, int indent) {
  int i;
  OSSL_TARGETS * targets;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OSSL_TARGETS_sk_type(tinfo)); i++) {
    BIO_printf(out, "%*sTargets:\x0a", indent, "");
    targets = ((OSSL_TARGETS *)OPENSSL_sk_value(ossl_check_const_OSSL_TARGETS_sk_type(tinfo), (i)));
    i2r_TARGETS(method, targets, out, indent + 2);
  }
  return 1;
}

c_global const X509V3_EXT_METHOD ossl_v3_targeting_information = {
  402, 0, (OSSL_TARGETING_INFORMATION_it), 0, 0, 0, 0, 0,
  0, 0, 0, (X509V3_EXT_I2R)i2r_TARGETING_INFORMATION, 0, ((void *)0)
};

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3AcTgt
