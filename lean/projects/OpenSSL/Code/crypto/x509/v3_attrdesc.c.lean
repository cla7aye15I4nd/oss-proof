import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Attrdesc

open C99

c_tu_begin sourceTU "crypto/x509/v3_attrdesc.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_UTF8STRING_it(void);

c_proto extern const ASN1_ITEM * DIRECTORYSTRING_it(void);

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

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

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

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

c_proto extern const ASN1_ITEM * GENERAL_NAMES_it(void);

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

c_struct OSSL_HASH_st {
  X509_ALGOR * algorithmIdentifier;
  ASN1_BIT_STRING * hashValue;
};

c_typedef struct OSSL_HASH_st OSSL_HASH;

c_struct OSSL_INFO_SYNTAX_POINTER_st {
  GENERAL_NAMES * name;
  OSSL_HASH * hash;
};

c_typedef struct OSSL_INFO_SYNTAX_POINTER_st OSSL_INFO_SYNTAX_POINTER;

c_struct OSSL_INFO_SYNTAX_st {
  int type;
  union {
    ASN1_STRING * content;
    OSSL_INFO_SYNTAX_POINTER * pointer;
  } choice;
};

c_typedef struct OSSL_INFO_SYNTAX_st OSSL_INFO_SYNTAX;

c_struct OSSL_PRIVILEGE_POLICY_ID_st {
  ASN1_OBJECT * privilegePolicy;
  OSSL_INFO_SYNTAX * privPolSyntax;
};

c_typedef struct OSSL_PRIVILEGE_POLICY_ID_st OSSL_PRIVILEGE_POLICY_ID;

c_struct OSSL_ATTRIBUTE_DESCRIPTOR_st {
  ASN1_OBJECT * identifier;
  ASN1_STRING * attributeSyntax;
  ASN1_UTF8STRING * name;
  ASN1_UTF8STRING * description;
  OSSL_PRIVILEGE_POLICY_ID * dominationRule;
};

c_typedef struct OSSL_ATTRIBUTE_DESCRIPTOR_st OSSL_ATTRIBUTE_DESCRIPTOR;

c_proto extern const ASN1_ITEM * OSSL_HASH_it(void);

c_proto extern const ASN1_ITEM * OSSL_INFO_SYNTAX_it(void);

c_proto extern const ASN1_ITEM * OSSL_INFO_SYNTAX_POINTER_it(void);

c_proto extern const ASN1_ITEM * OSSL_PRIVILEGE_POLICY_ID_it(void);

c_proto extern const ASN1_ITEM * OSSL_ATTRIBUTE_DESCRIPTOR_it(void);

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

c_proto int ossl_print_attribute_value(BIO * out, int obj_nid, const ASN1_TYPE * av, int indent);

c_proto int ossl_bio_print_hex(BIO * out, unsigned char * buf, int len);

c_global static const ASN1_TEMPLATE OSSL_HASH_seq_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_HASH, algorithmIdentifier), "algorithmIdentifier", (X509_ALGOR_it) }, { ((1)), (0), __builtin_offsetof(OSSL_HASH, hashValue), "hashValue", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * OSSL_HASH_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_HASH_seq_tt, (sizeof((OSSL_HASH_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_HASH)), "OSSL_HASH" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_INFO_SYNTAX_POINTER_seq_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_INFO_SYNTAX_POINTER, name), "name", (GENERAL_NAMES_it) }, { ((1)), (0), __builtin_offsetof(OSSL_INFO_SYNTAX_POINTER, hash), "hash", (OSSL_HASH_it) } };

c_fn const ASN1_ITEM * OSSL_INFO_SYNTAX_POINTER_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_INFO_SYNTAX_POINTER_seq_tt, (sizeof((OSSL_INFO_SYNTAX_POINTER_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_INFO_SYNTAX_POINTER)), "OSSL_INFO_SYNTAX_POINTER" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_INFO_SYNTAX_ch_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_INFO_SYNTAX, choice.content), "choice.content", (DIRECTORYSTRING_it) }, { (0), (0), __builtin_offsetof(OSSL_INFO_SYNTAX, choice.pointer), "choice.pointer", (OSSL_INFO_SYNTAX_POINTER_it) } };

c_fn const ASN1_ITEM * OSSL_INFO_SYNTAX_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OSSL_INFO_SYNTAX, type), OSSL_INFO_SYNTAX_ch_tt, (sizeof((OSSL_INFO_SYNTAX_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_INFO_SYNTAX)), "OSSL_INFO_SYNTAX" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_PRIVILEGE_POLICY_ID_seq_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_PRIVILEGE_POLICY_ID, privilegePolicy), "privilegePolicy", (ASN1_OBJECT_it) }, { (0), (0), __builtin_offsetof(OSSL_PRIVILEGE_POLICY_ID, privPolSyntax), "privPolSyntax", (OSSL_INFO_SYNTAX_it) } };

c_fn const ASN1_ITEM * OSSL_PRIVILEGE_POLICY_ID_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_PRIVILEGE_POLICY_ID_seq_tt, (sizeof((OSSL_PRIVILEGE_POLICY_ID_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_PRIVILEGE_POLICY_ID)), "OSSL_PRIVILEGE_POLICY_ID" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_ATTRIBUTE_DESCRIPTOR_seq_tt[5] = { { (0), (0), __builtin_offsetof(OSSL_ATTRIBUTE_DESCRIPTOR, identifier), "identifier", (ASN1_OBJECT_it) }, { (0), (0), __builtin_offsetof(OSSL_ATTRIBUTE_DESCRIPTOR, attributeSyntax), "attributeSyntax", (ASN1_OCTET_STRING_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OSSL_ATTRIBUTE_DESCRIPTOR, name), "name", (ASN1_UTF8STRING_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(OSSL_ATTRIBUTE_DESCRIPTOR, description), "description", (ASN1_UTF8STRING_it) }, { (0), (0), __builtin_offsetof(OSSL_ATTRIBUTE_DESCRIPTOR, dominationRule), "dominationRule", (OSSL_PRIVILEGE_POLICY_ID_it) } };

c_fn const ASN1_ITEM * OSSL_ATTRIBUTE_DESCRIPTOR_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_ATTRIBUTE_DESCRIPTOR_seq_tt, (sizeof((OSSL_ATTRIBUTE_DESCRIPTOR_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_ATTRIBUTE_DESCRIPTOR)), "OSSL_ATTRIBUTE_DESCRIPTOR" };
  return &local_it;
}

c_fn OSSL_HASH * d2i_OSSL_HASH(OSSL_HASH * * a, const unsigned char * * in, long len) {
  return (OSSL_HASH *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_HASH_it()));
}

c_fn int i2d_OSSL_HASH(const OSSL_HASH * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_HASH_it()));
}

c_fn OSSL_HASH * OSSL_HASH_new(void) {
  return (OSSL_HASH *)ASN1_item_new((OSSL_HASH_it()));
}

c_fn void OSSL_HASH_free(OSSL_HASH * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_HASH_it()));
}

c_fn OSSL_INFO_SYNTAX * d2i_OSSL_INFO_SYNTAX(OSSL_INFO_SYNTAX * * a, const unsigned char * * in, long len) {
  return (OSSL_INFO_SYNTAX *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_INFO_SYNTAX_it()));
}

c_fn int i2d_OSSL_INFO_SYNTAX(const OSSL_INFO_SYNTAX * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_INFO_SYNTAX_it()));
}

c_fn OSSL_INFO_SYNTAX * OSSL_INFO_SYNTAX_new(void) {
  return (OSSL_INFO_SYNTAX *)ASN1_item_new((OSSL_INFO_SYNTAX_it()));
}

c_fn void OSSL_INFO_SYNTAX_free(OSSL_INFO_SYNTAX * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_INFO_SYNTAX_it()));
}

c_fn OSSL_INFO_SYNTAX_POINTER * d2i_OSSL_INFO_SYNTAX_POINTER(OSSL_INFO_SYNTAX_POINTER * * a, const unsigned char * * in, long len) {
  return (OSSL_INFO_SYNTAX_POINTER *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_INFO_SYNTAX_POINTER_it()));
}

c_fn int i2d_OSSL_INFO_SYNTAX_POINTER(const OSSL_INFO_SYNTAX_POINTER * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_INFO_SYNTAX_POINTER_it()));
}

c_fn OSSL_INFO_SYNTAX_POINTER * OSSL_INFO_SYNTAX_POINTER_new(void) {
  return (OSSL_INFO_SYNTAX_POINTER *)ASN1_item_new((OSSL_INFO_SYNTAX_POINTER_it()));
}

c_fn void OSSL_INFO_SYNTAX_POINTER_free(OSSL_INFO_SYNTAX_POINTER * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_INFO_SYNTAX_POINTER_it()));
}

c_fn OSSL_PRIVILEGE_POLICY_ID * d2i_OSSL_PRIVILEGE_POLICY_ID(OSSL_PRIVILEGE_POLICY_ID * * a, const unsigned char * * in, long len) {
  return (OSSL_PRIVILEGE_POLICY_ID *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_PRIVILEGE_POLICY_ID_it()));
}

c_fn int i2d_OSSL_PRIVILEGE_POLICY_ID(const OSSL_PRIVILEGE_POLICY_ID * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_PRIVILEGE_POLICY_ID_it()));
}

c_fn OSSL_PRIVILEGE_POLICY_ID * OSSL_PRIVILEGE_POLICY_ID_new(void) {
  return (OSSL_PRIVILEGE_POLICY_ID *)ASN1_item_new((OSSL_PRIVILEGE_POLICY_ID_it()));
}

c_fn void OSSL_PRIVILEGE_POLICY_ID_free(OSSL_PRIVILEGE_POLICY_ID * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_PRIVILEGE_POLICY_ID_it()));
}

c_fn OSSL_ATTRIBUTE_DESCRIPTOR * d2i_OSSL_ATTRIBUTE_DESCRIPTOR(OSSL_ATTRIBUTE_DESCRIPTOR * * a, const unsigned char * * in, long len) {
  return (OSSL_ATTRIBUTE_DESCRIPTOR *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_ATTRIBUTE_DESCRIPTOR_it()));
}

c_fn int i2d_OSSL_ATTRIBUTE_DESCRIPTOR(const OSSL_ATTRIBUTE_DESCRIPTOR * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_ATTRIBUTE_DESCRIPTOR_it()));
}

c_fn OSSL_ATTRIBUTE_DESCRIPTOR * OSSL_ATTRIBUTE_DESCRIPTOR_new(void) {
  return (OSSL_ATTRIBUTE_DESCRIPTOR *)ASN1_item_new((OSSL_ATTRIBUTE_DESCRIPTOR_it()));
}

c_fn void OSSL_ATTRIBUTE_DESCRIPTOR_free(OSSL_ATTRIBUTE_DESCRIPTOR * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_ATTRIBUTE_DESCRIPTOR_it()));
}

c_fn static int i2r_HASH(X509V3_EXT_METHOD * method, OSSL_HASH * hash, BIO * out, int indent) {
  if (BIO_printf(out, "%*sAlgorithm: ", indent, "") <= 0)
    return 0;
  if (i2a_ASN1_OBJECT(out, hash->algorithmIdentifier->algorithm) <= 0)
    return 0;
  if (BIO_puts(out, "\x0a") <= 0)
    return 0;
  if (hash->algorithmIdentifier->parameter) {
    if (BIO_printf(out, "%*sParameter: ", indent, "") <= 0)
      return 0;
    if (ossl_print_attribute_value(out, 0, hash->algorithmIdentifier->parameter, indent + 4) <= 0)
      return 0;
    if (BIO_puts(out, "\x0a") <= 0)
      return 0;
  }
  if (BIO_printf(out, "%*sHash Value: ", indent, "") <= 0)
    return 0;
  if (hash->hashValue == ((void *)0))
    return 0;
  return ossl_bio_print_hex(out, hash->hashValue->data, hash->hashValue->length);
}

c_fn static int i2r_INFO_SYNTAX_POINTER(X509V3_EXT_METHOD * method, OSSL_INFO_SYNTAX_POINTER * pointer, BIO * out, int indent) {
  if (BIO_printf(out, "%*sNames:\x0a", indent, "") <= 0)
    return 0;
  if (OSSL_GENERAL_NAMES_print(out, pointer->name, indent) <= 0)
    return 0;
  if (BIO_puts(out, "\x0a") <= 0)
    return 0;
  if (pointer->hash != ((void *)0)) {
    if (BIO_printf(out, "%*sHash:\x0a", indent, "") <= 0)
      return 0;
    if (i2r_HASH(method, pointer->hash, out, indent + 4) <= 0)
      return 0;
  }
  return 1;
}

c_fn static int i2r_OSSL_INFO_SYNTAX(X509V3_EXT_METHOD * method, OSSL_INFO_SYNTAX * info, BIO * out, int indent) {
  switch (info->type) {
  case 0:
    if (BIO_printf(out, "%*sContent: ", indent, "") <= 0)
      return 0;
  if (BIO_printf(out, "%.*s", info->choice.content->length, info->choice.content->length ? info->choice.content->data : (const unsigned char *)"") <= 0)
    return 0;
  if (BIO_puts(out, "\x0a") <= 0)
    return 0;
  return 1;
  case 1:
    if (BIO_printf(out, "%*sPointer:\x0a", indent, "") <= 0)
      return 0;
  return i2r_INFO_SYNTAX_POINTER(method, info->choice.pointer, out, indent + 4);
  default:
    return 0;
  }
  return 0;
}

c_fn static int i2r_OSSL_PRIVILEGE_POLICY_ID(X509V3_EXT_METHOD * method, OSSL_PRIVILEGE_POLICY_ID * ppid, BIO * out, int indent) {
  char buf[80];
  if (OBJ_obj2txt(buf, (sizeof((buf))), ppid->privilegePolicy, 1) <= 0)
    return 0;
  if (BIO_printf(out, "%*sPrivilege Policy Identifier: %s\x0a", indent, "", buf) <= 0)
    return 0;
  if (BIO_printf(out, "%*sPrivilege Policy Syntax:\x0a", indent, "") <= 0)
    return 0;
  return i2r_OSSL_INFO_SYNTAX(method, ppid->privPolSyntax, out, indent + 4);
}

c_fn static int i2r_OSSL_ATTRIBUTE_DESCRIPTOR(X509V3_EXT_METHOD * method, OSSL_ATTRIBUTE_DESCRIPTOR * ad, BIO * out, int indent) {
  char buf[80];
  if (OBJ_obj2txt(buf, (sizeof((buf))), ad->identifier, 1) <= 0)
    return 0;
  if (BIO_printf(out, "%*sIdentifier: %s\x0a", indent, "", buf) <= 0)
    return 0;
  if (BIO_printf(out, "%*sSyntax:\x0a", indent, "") <= 0)
    return 0;
  if (BIO_printf(out, "%*s%.*s", indent + 4, "", ad->attributeSyntax->length, ad->attributeSyntax->length ? ad->attributeSyntax->data : (const unsigned char *)"") <= 0)
    return 0;
  if (BIO_puts(out, "\x0a\x0a") <= 0)
    return 0;
  if (ad->name != ((void *)0)) {
    if (BIO_printf(out, "%*sName: %.*s\x0a", indent, "", ad->name->length, ad->name->length ? ad->name->data : (const unsigned char *)"") <= 0)
      return 0;
  }
  if (ad->description != ((void *)0)) {
    if (BIO_printf(out, "%*sDescription: %.*s\x0a", indent, "", ad->description->length, ad->description->length ? ad->description->data : (const unsigned char *)"") <= 0)
      return 0;
  }
  if (BIO_printf(out, "%*sDomination Rule:\x0a", indent, "") <= 0)
    return 0;
  return i2r_OSSL_PRIVILEGE_POLICY_ID(method, ad->dominationRule, out, indent + 4);
}

c_global const X509V3_EXT_METHOD ossl_v3_attribute_descriptor = {
  1300, 4, (OSSL_ATTRIBUTE_DESCRIPTOR_it), 0, 0, 0, 0, 0,
  0, 0, 0, (X509V3_EXT_I2R)i2r_OSSL_ATTRIBUTE_DESCRIPTOR, ((void *)0), ((void *)0)
};

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Attrdesc
