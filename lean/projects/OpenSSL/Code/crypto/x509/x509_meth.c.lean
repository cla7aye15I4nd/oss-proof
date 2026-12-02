import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509Meth

open C99

c_tu_begin sourceTU "crypto/x509/x509_meth.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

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

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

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

c_fwd struct x509_revoked_st;

c_typedef struct x509_revoked_st X509_REVOKED;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_store_st;

c_typedef struct x509_store_st X509_STORE;

c_fwd struct x509_store_ctx_st;

c_typedef struct x509_store_ctx_st X509_STORE_CTX;

c_fwd struct x509_object_st;

c_typedef struct x509_object_st X509_OBJECT;

c_fwd struct x509_lookup_st;

c_typedef struct x509_lookup_st X509_LOOKUP;

c_fwd struct x509_lookup_method_st;

c_typedef struct x509_lookup_method_st X509_LOOKUP_METHOD;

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

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_fwd struct X509_crl_info_st;

c_typedef struct X509_crl_info_st X509_CRL_INFO;

c_fwd struct stack_st_OCSP_RESPONSE;

c_typedef enum { X509_LU_NONE = 0, X509_LU_X509, X509_LU_CRL } X509_LOOKUP_TYPE;

c_fwd struct stack_st_X509_LOOKUP;

c_fwd struct stack_st_X509_OBJECT;

c_typedef int (*X509_STORE_CTX_get_issuer_fn)(X509 * *, X509_STORE_CTX *, const X509 *);

c_typedef int (*X509_STORE_CTX_check_issued_fn)(X509_STORE_CTX *, const X509 *, const X509 *);

c_typedef int (*X509_LOOKUP_ctrl_fn)(X509_LOOKUP *, int, const char *, long, char * *);

c_typedef int (*X509_LOOKUP_get_by_subject_fn)(X509_LOOKUP *, X509_LOOKUP_TYPE, const X509_NAME *, X509_OBJECT *);

c_typedef int (*X509_LOOKUP_get_by_issuer_serial_fn)(X509_LOOKUP *, X509_LOOKUP_TYPE, const X509_NAME *, const ASN1_INTEGER *, X509_OBJECT *);

c_typedef int (*X509_LOOKUP_get_by_fingerprint_fn)(X509_LOOKUP *, X509_LOOKUP_TYPE, const unsigned char *, int, X509_OBJECT *);

c_typedef int (*X509_LOOKUP_get_by_alias_fn)(X509_LOOKUP *, X509_LOOKUP_TYPE, const char *, int, X509_OBJECT *);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct ossl_qnode_st;

c_typedef struct ossl_qnode_st OSSL_QNODE;

c_struct ossl_qnode_st {
  OSSL_QNODE * next;
  OSSL_QNODE * * prev;
};

c_struct ossl_queue_st {
  OSSL_QNODE * head;
};

c_typedef struct ossl_queue_st OSSL_QUEUE;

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

c_struct x509_object_st {
  X509_LOOKUP_TYPE type;
  union {
    X509 * x509;
    X509_CRL * crl;
  } data;
  OSSL_QNODE ossl_queue_x509_objs;
  uint64_t ossl_htable_hash_x509_objs;
  struct stack_st_X509_OBJECT * same;
};

c_fwd struct stack_st_X509_BUFFER;

c_struct X509_VERIFY_PARAM_st {
  char * name;
  int64_t check_time;
  uint32_t inh_flags;
  unsigned long flags;
  int purpose;
  int trust;
  int depth;
  int auth_level;
  struct stack_st_ASN1_OBJECT * policies;
  struct stack_st_X509_BUFFER * hosts;
  int (*validate_host)(const char *, size_t);
  struct stack_st_X509_BUFFER * ips;
  int (*validate_ip)(const uint8_t *, size_t);
  struct stack_st_X509_BUFFER * rfc822s;
  int (*validate_rfc822)(const char *, size_t);
  struct stack_st_X509_BUFFER * smtputf8s;
  int (*validate_smtputf8)(const char *, size_t);
  unsigned int hostflags;
  char * peername;
};

c_struct x509_crl_method_st {
  int flags;
  int (*crl_init)(X509_CRL *);
  int (*crl_free)(X509_CRL *);
  int (*crl_lookup)(X509_CRL *, X509_REVOKED * *, const ASN1_INTEGER *, const X509_NAME *);
  int (*crl_verify)(X509_CRL *, EVP_PKEY *);
};

c_struct x509_lookup_method_st {
  char * name;
  int (*new_item)(X509_LOOKUP *);
  void (*free)(X509_LOOKUP *);
  int (*init)(X509_LOOKUP *);
  int (*shutdown)(X509_LOOKUP *);
  int (*ctrl)(X509_LOOKUP *, int, const char *, long, char * *);
  int (*get_by_subject)(X509_LOOKUP *, X509_LOOKUP_TYPE, const X509_NAME *, X509_OBJECT *);
  int (*get_by_issuer_serial)(X509_LOOKUP *, X509_LOOKUP_TYPE, const X509_NAME *, const ASN1_INTEGER *, X509_OBJECT *);
  int (*get_by_fingerprint)(X509_LOOKUP *, X509_LOOKUP_TYPE, const unsigned char *, int, X509_OBJECT *);
  int (*get_by_alias)(X509_LOOKUP *, X509_LOOKUP_TYPE, const char *, int, X509_OBJECT *);
  int (*get_by_subject_ex)(X509_LOOKUP *, X509_LOOKUP_TYPE, const X509_NAME *, X509_OBJECT *, OSSL_LIB_CTX *, const char *);
  int (*ctrl_ex)(X509_LOOKUP *, int, const char *, long, char * *, OSSL_LIB_CTX *, const char *);
};

c_struct x509_lookup_st {
  int init;
  int skip;
  X509_LOOKUP_METHOD * method;
  void * method_data;
  X509_STORE * store_ctx;
};

c_struct ossl_htable_x509_objs_st {
  OSSL_QUEUE * dyn_buckets;
  size_t mask;
  size_t num;
  OSSL_QUEUE inline_buckets[8];
};

c_typedef struct ossl_htable_x509_objs_st OSSL_HTABLE_x509_objs;

c_struct x509_store_st {
  int cache;
  OSSL_HTABLE_x509_objs * objs_ht;
  struct stack_st_X509_OBJECT * objs;
  struct stack_st_X509_LOOKUP * get_cert_methods;
  X509_VERIFY_PARAM * param;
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
  CRYPTO_EX_DATA ex_data;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
};

c_fn X509_LOOKUP_METHOD * X509_LOOKUP_meth_new(const char * name) {
  X509_LOOKUP_METHOD * method = CRYPTO_zalloc((sizeof(X509_LOOKUP_METHOD)), "crypto/x509/x509_meth.c", 24);
  if (method != ((void *)0)) {
    method->name = CRYPTO_strdup(name, "crypto/x509/x509_meth.c", 27);
    if (method->name == ((void *)0))
      goto err;
  }
  return method;
  err:
  CRYPTO_free(method, "crypto/x509/x509_meth.c", 35);
  return ((void *)0);
}

c_fn void X509_LOOKUP_meth_free(X509_LOOKUP_METHOD * method) {
  if (method != ((void *)0))
    CRYPTO_free(method->name, "crypto/x509/x509_meth.c", 42);
  CRYPTO_free(method, "crypto/x509/x509_meth.c", 43);
}

c_fn int X509_LOOKUP_meth_set_new_item(X509_LOOKUP_METHOD * method, int (*new_item)(X509_LOOKUP *)) {
  method->new_item = new_item;
  return 1;
}

c_typedef int (*c2lean_fnret_1)(X509_LOOKUP *);

c_fn c2lean_fnret_1 X509_LOOKUP_meth_get_new_item(const X509_LOOKUP_METHOD * method) {
  return method->new_item;
}

c_fn int X509_LOOKUP_meth_set_free(X509_LOOKUP_METHOD * method, void (*free_fn)(X509_LOOKUP *)) {
  method->free = free_fn;
  return 1;
}

c_typedef void (*c2lean_fnret_2)(X509_LOOKUP *);

c_fn c2lean_fnret_2 X509_LOOKUP_meth_get_free(const X509_LOOKUP_METHOD * method) {
  return method->free;
}

c_fn int X509_LOOKUP_meth_set_init(X509_LOOKUP_METHOD * method, int (*init)(X509_LOOKUP *)) {
  method->init = init;
  return 1;
}

c_fn c2lean_fnret_1 X509_LOOKUP_meth_get_init(const X509_LOOKUP_METHOD * method) {
  return method->init;
}

c_fn int X509_LOOKUP_meth_set_shutdown(X509_LOOKUP_METHOD * method, int (*shutdown)(X509_LOOKUP *)) {
  method->shutdown = shutdown;
  return 1;
}

c_fn c2lean_fnret_1 X509_LOOKUP_meth_get_shutdown(const X509_LOOKUP_METHOD * method) {
  return method->shutdown;
}

c_fn int X509_LOOKUP_meth_set_ctrl(X509_LOOKUP_METHOD * method, X509_LOOKUP_ctrl_fn ctrl) {
  method->ctrl = ctrl;
  return 1;
}

c_fn X509_LOOKUP_ctrl_fn X509_LOOKUP_meth_get_ctrl(const X509_LOOKUP_METHOD * method) {
  return method->ctrl;
}

c_fn int X509_LOOKUP_meth_set_get_by_subject(X509_LOOKUP_METHOD * method, X509_LOOKUP_get_by_subject_fn get_by_subject) {
  method->get_by_subject = get_by_subject;
  return 1;
}

c_fn X509_LOOKUP_get_by_subject_fn X509_LOOKUP_meth_get_get_by_subject(const X509_LOOKUP_METHOD * method) {
  return method->get_by_subject;
}

c_fn int X509_LOOKUP_meth_set_get_by_issuer_serial(X509_LOOKUP_METHOD * method, X509_LOOKUP_get_by_issuer_serial_fn get_by_issuer_serial) {
  method->get_by_issuer_serial = get_by_issuer_serial;
  return 1;
}

c_fn X509_LOOKUP_get_by_issuer_serial_fn X509_LOOKUP_meth_get_get_by_issuer_serial(const X509_LOOKUP_METHOD * method) {
  return method->get_by_issuer_serial;
}

c_fn int X509_LOOKUP_meth_set_get_by_fingerprint(X509_LOOKUP_METHOD * method, X509_LOOKUP_get_by_fingerprint_fn get_by_fingerprint) {
  method->get_by_fingerprint = get_by_fingerprint;
  return 1;
}

c_fn X509_LOOKUP_get_by_fingerprint_fn X509_LOOKUP_meth_get_get_by_fingerprint(const X509_LOOKUP_METHOD * method) {
  return method->get_by_fingerprint;
}

c_fn int X509_LOOKUP_meth_set_get_by_alias(X509_LOOKUP_METHOD * method, X509_LOOKUP_get_by_alias_fn get_by_alias) {
  method->get_by_alias = get_by_alias;
  return 1;
}

c_fn X509_LOOKUP_get_by_alias_fn X509_LOOKUP_meth_get_get_by_alias(const X509_LOOKUP_METHOD * method) {
  return method->get_by_alias;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509Meth
