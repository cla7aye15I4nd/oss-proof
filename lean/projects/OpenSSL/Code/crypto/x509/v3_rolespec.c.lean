import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Rolespec

open C99

c_tu_begin sourceTU "crypto/x509/v3_rolespec.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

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

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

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

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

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

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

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

c_fwd struct stack_st_CONF_VALUE;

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

c_struct OSSL_ROLE_SPEC_CERT_ID_st {
  GENERAL_NAME * roleName;
  GENERAL_NAME * roleCertIssuer;
  ASN1_INTEGER * roleCertSerialNumber;
  GENERAL_NAMES * roleCertLocator;
};

c_typedef struct OSSL_ROLE_SPEC_CERT_ID_st OSSL_ROLE_SPEC_CERT_ID;

c_proto extern const ASN1_ITEM * OSSL_ROLE_SPEC_CERT_ID_it(void);

c_fwd struct stack_st_OSSL_ROLE_SPEC_CERT_ID;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_ROLE_SPEC_CERT_ID_sk_type(const struct stack_st_OSSL_ROLE_SPEC_CERT_ID * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_typedef struct stack_st_OSSL_ROLE_SPEC_CERT_ID OSSL_ROLE_SPEC_CERT_ID_SYNTAX;

c_proto extern const ASN1_ITEM * OSSL_ROLE_SPEC_CERT_ID_SYNTAX_it(void);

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

c_proto int ossl_serial_number_print(BIO * out, const ASN1_INTEGER * bs, int indent);

c_global static const ASN1_TEMPLATE OSSL_ROLE_SPEC_CERT_ID_seq_tt[4] = { { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(OSSL_ROLE_SPEC_CERT_ID, roleName), "roleName", (GENERAL_NAME_it) }, { (((2 << 3) | (2 << 6)) | (0)), (1), __builtin_offsetof(OSSL_ROLE_SPEC_CERT_ID, roleCertIssuer), "roleCertIssuer", (GENERAL_NAME_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (2), __builtin_offsetof(OSSL_ROLE_SPEC_CERT_ID, roleCertSerialNumber), "roleCertSerialNumber", (ASN1_INTEGER_it) }, { (((1 << 3) | (2 << 6)) | ((2 << 1) | (1))), (3), __builtin_offsetof(OSSL_ROLE_SPEC_CERT_ID, roleCertLocator), "roleCertLocator", (GENERAL_NAME_it) } };

c_fn const ASN1_ITEM * OSSL_ROLE_SPEC_CERT_ID_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_ROLE_SPEC_CERT_ID_seq_tt, (sizeof((OSSL_ROLE_SPEC_CERT_ID_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_ROLE_SPEC_CERT_ID)), "OSSL_ROLE_SPEC_CERT_ID" };
  return &local_it;
}

c_fn OSSL_ROLE_SPEC_CERT_ID * d2i_OSSL_ROLE_SPEC_CERT_ID(OSSL_ROLE_SPEC_CERT_ID * * a, const unsigned char * * in, long len) {
  return (OSSL_ROLE_SPEC_CERT_ID *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_ROLE_SPEC_CERT_ID_it()));
}

c_fn int i2d_OSSL_ROLE_SPEC_CERT_ID(const OSSL_ROLE_SPEC_CERT_ID * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_ROLE_SPEC_CERT_ID_it()));
}

c_fn OSSL_ROLE_SPEC_CERT_ID * OSSL_ROLE_SPEC_CERT_ID_new(void) {
  return (OSSL_ROLE_SPEC_CERT_ID *)ASN1_item_new((OSSL_ROLE_SPEC_CERT_ID_it()));
}

c_fn void OSSL_ROLE_SPEC_CERT_ID_free(OSSL_ROLE_SPEC_CERT_ID * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_ROLE_SPEC_CERT_ID_it()));
}

c_global static const ASN1_TEMPLATE OSSL_ROLE_SPEC_CERT_ID_SYNTAX_item_tt = { ((2 << 1)), (0), 0, "OSSL_ROLE_SPEC_CERT_ID_SYNTAX", (OSSL_ROLE_SPEC_CERT_ID_it) };

c_fn const ASN1_ITEM * OSSL_ROLE_SPEC_CERT_ID_SYNTAX_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &OSSL_ROLE_SPEC_CERT_ID_SYNTAX_item_tt, 0, ((void *)0), 0, "OSSL_ROLE_SPEC_CERT_ID_SYNTAX" };
  return &local_it;
}

c_fn OSSL_ROLE_SPEC_CERT_ID_SYNTAX * d2i_OSSL_ROLE_SPEC_CERT_ID_SYNTAX(OSSL_ROLE_SPEC_CERT_ID_SYNTAX * * a, const unsigned char * * in, long len) {
  return (OSSL_ROLE_SPEC_CERT_ID_SYNTAX *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_ROLE_SPEC_CERT_ID_SYNTAX_it()));
}

c_fn int i2d_OSSL_ROLE_SPEC_CERT_ID_SYNTAX(const OSSL_ROLE_SPEC_CERT_ID_SYNTAX * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_ROLE_SPEC_CERT_ID_SYNTAX_it()));
}

c_fn OSSL_ROLE_SPEC_CERT_ID_SYNTAX * OSSL_ROLE_SPEC_CERT_ID_SYNTAX_new(void) {
  return (OSSL_ROLE_SPEC_CERT_ID_SYNTAX *)ASN1_item_new((OSSL_ROLE_SPEC_CERT_ID_SYNTAX_it()));
}

c_fn void OSSL_ROLE_SPEC_CERT_ID_SYNTAX_free(OSSL_ROLE_SPEC_CERT_ID_SYNTAX * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_ROLE_SPEC_CERT_ID_SYNTAX_it()));
}

c_fn static int i2r_OSSL_ROLE_SPEC_CERT_ID(X509V3_EXT_METHOD * method, OSSL_ROLE_SPEC_CERT_ID * rscid, BIO * out, int indent) {
  if (BIO_printf(out, "%*sRole Name: ", indent, "") <= 0)
    return 0;
  if (GENERAL_NAME_print(out, rscid->roleName) <= 0)
    return 0;
  if (BIO_puts(out, "\x0a") <= 0)
    return 0;
  if (BIO_printf(out, "%*sRole Certificate Issuer: ", indent, "") <= 0)
    return 0;
  if (GENERAL_NAME_print(out, rscid->roleCertIssuer) <= 0)
    return 0;
  if (rscid->roleCertSerialNumber != ((void *)0)) {
    if (BIO_puts(out, "\x0a") <= 0)
      return 0;
    if (BIO_printf(out, "%*sRole Certificate Serial Number:", indent, "") <= 0)
      return 0;
    if (ossl_serial_number_print(out, rscid->roleCertSerialNumber, indent) != 0)
      return 0;
  }
  if (rscid->roleCertLocator != ((void *)0)) {
    if (BIO_puts(out, "\x0a") <= 0)
      return 0;
    if (BIO_printf(out, "%*sRole Certificate Locator:\x0a", indent, "") <= 0)
      return 0;
    if (OSSL_GENERAL_NAMES_print(out, rscid->roleCertLocator, indent) <= 0)
      return 0;
  }
  return BIO_puts(out, "\x0a");
}

c_fn static int i2r_OSSL_ROLE_SPEC_CERT_ID_SYNTAX(X509V3_EXT_METHOD * method, OSSL_ROLE_SPEC_CERT_ID_SYNTAX * rscids, BIO * out, int indent) {
  OSSL_ROLE_SPEC_CERT_ID * rscid;
  int i;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OSSL_ROLE_SPEC_CERT_ID_sk_type(rscids)); i++) {
    if (i > 0 && BIO_puts(out, "\x0a") <= 0)
      return 0;
    if (BIO_printf(out, "%*sRole Specification Certificate Identifier #%d:\x0a", indent, "", i + 1) <= 0)
      return 0;
    rscid = ((OSSL_ROLE_SPEC_CERT_ID *)OPENSSL_sk_value(ossl_check_const_OSSL_ROLE_SPEC_CERT_ID_sk_type(rscids), (i)));
    if (i2r_OSSL_ROLE_SPEC_CERT_ID(method, rscid, out, indent + 4) != 1)
      return 0;
  }
  return 1;
}

c_global const X509V3_EXT_METHOD ossl_v3_role_spec_cert_identifier = {
  1296, 4, (OSSL_ROLE_SPEC_CERT_ID_SYNTAX_it), 0, 0, 0, 0, 0,
  0, 0, 0, (X509V3_EXT_I2R)i2r_OSSL_ROLE_SPEC_CERT_ID_SYNTAX, ((void *)0), ((void *)0)
};

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Rolespec
