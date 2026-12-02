import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Asid

open C99

c_tu_begin sourceTU "crypto/x509/v3_asid.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strspn(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern unsigned long strspn(const char * __s, const char * __accept);

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void * OPENSSL_sk_set(OPENSSL_STACK * st, int i, const void * data);

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto int OPENSSL_sk_reserve(OPENSSL_STACK * st, int n);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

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

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_typedef unsigned long BN_ULONG;

c_proto BIGNUM * BN_new(void);

c_proto int BN_add_word(BIGNUM * a, BN_ULONG w);

c_proto void BN_free(BIGNUM * a);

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

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto int ASN1_INTEGER_cmp(const ASN1_INTEGER * x, const ASN1_INTEGER * y);

c_proto extern ASN1_NULL * ASN1_NULL_new(void);

c_proto extern const ASN1_ITEM * ASN1_NULL_it(void);

c_proto ASN1_INTEGER * BN_to_ASN1_INTEGER(const BIGNUM * bn, ASN1_INTEGER * ai);

c_proto BIGNUM * ASN1_INTEGER_to_BN(const ASN1_INTEGER * ai, BIGNUM * bn);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_add_error_data(int num, ...);

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CONF_VALUE_sk_type(const struct stack_st_CONF_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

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

c_fwd struct stack_st_X509;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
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

c_fwd struct stack_st_X509_LOOKUP;

c_fwd struct stack_st_X509_OBJECT;

c_typedef int (*X509_STORE_CTX_get_issuer_fn)(X509 * *, X509_STORE_CTX *, const X509 *);

c_typedef int (*X509_STORE_CTX_check_issued_fn)(X509_STORE_CTX *, const X509 *, const X509 *);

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

c_proto int X509V3_get_value_int(const CONF_VALUE * value, ASN1_INTEGER * * aint);

c_proto char * i2s_ASN1_INTEGER(X509V3_EXT_METHOD * meth, const ASN1_INTEGER * aint);

c_proto ASN1_INTEGER * s2i_ASN1_INTEGER(X509V3_EXT_METHOD * meth, const char * value);

c_struct ASRange_st {
  ASN1_INTEGER * min;
  ASN1_INTEGER * max;
};

c_typedef struct ASRange_st ASRange;

c_struct ASIdOrRange_st {
  int type;
  union {
    ASN1_INTEGER * id;
    ASRange * range;
  } u;
};

c_typedef struct ASIdOrRange_st ASIdOrRange;

c_fwd struct stack_st_ASIdOrRange;

c_typedef int (*sk_ASIdOrRange_compfunc)(const ASIdOrRange *const *, const ASIdOrRange *const *);

c_typedef void (*sk_ASIdOrRange_freefunc)(ASIdOrRange *);

c_typedef ASIdOrRange * (*sk_ASIdOrRange_copyfunc)(const ASIdOrRange *);

c_fn static inline void sk_ASIdOrRange_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_ASIdOrRange_freefunc freefunc = (sk_ASIdOrRange_freefunc)freefunc_arg;
  freefunc((ASIdOrRange *)ptr);
}

c_fn static inline void * sk_ASIdOrRange_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_ASIdOrRange_copyfunc copyfunc = (sk_ASIdOrRange_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const ASIdOrRange *)ptr);
}

c_fn static inline int sk_ASIdOrRange_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const ASIdOrRange *const *, const ASIdOrRange *const *) = (int (*)(const ASIdOrRange *const *, const ASIdOrRange *const *))(cmp);
  const ASIdOrRange *const * at = (const ASIdOrRange *const *)a;
  const ASIdOrRange *const * bt = (const ASIdOrRange *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline ASIdOrRange * ossl_check_ASIdOrRange_type(ASIdOrRange * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASIdOrRange_sk_type(const struct stack_st_ASIdOrRange * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASIdOrRange_sk_type(struct stack_st_ASIdOrRange * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_ASIdOrRange_compfunc_type(sk_ASIdOrRange_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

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

c_typedef struct ASIdentifiers_st ASIdentifiers;

c_proto extern ASRange * ASRange_new(void);

c_proto extern const ASN1_ITEM * ASRange_it(void);

c_proto extern ASIdOrRange * ASIdOrRange_new(void);

c_proto extern void ASIdOrRange_free(ASIdOrRange * a);

c_proto extern const ASN1_ITEM * ASIdOrRange_it(void);

c_proto extern ASIdentifierChoice * ASIdentifierChoice_new(void);

c_proto extern void ASIdentifierChoice_free(ASIdentifierChoice * a);

c_proto extern const ASN1_ITEM * ASIdentifierChoice_it(void);

c_proto extern ASIdentifiers * ASIdentifiers_new(void);

c_proto extern void ASIdentifiers_free(ASIdentifiers * a);

c_proto extern const ASN1_ITEM * ASIdentifiers_it(void);

c_fwd struct stack_st_IPAddressFamily;

c_proto int X509v3_asid_add_inherit(ASIdentifiers * asid, int which);

c_proto int X509v3_asid_add_id_or_range(ASIdentifiers * asid, int which, ASN1_INTEGER * min, ASN1_INTEGER * max);

c_proto int X509v3_asid_is_canonical(ASIdentifiers * asid);

c_proto int X509v3_asid_canonize(ASIdentifiers * asid);

c_proto int X509v3_asid_inherits(ASIdentifiers * asid);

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

c_proto int ossl_v3_name_cmp(const char * name, const char * cmp);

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

c_global static const ASN1_TEMPLATE ASRange_seq_tt[2] = { { (0), (0), __builtin_offsetof(ASRange, min), "min", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(ASRange, max), "max", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * ASRange_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, ASRange_seq_tt, (sizeof((ASRange_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(ASRange)), "ASRange" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE ASIdOrRange_ch_tt[2] = { { (0), (0), __builtin_offsetof(ASIdOrRange, u.id), "u.id", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(ASIdOrRange, u.range), "u.range", (ASRange_it) } };

c_fn const ASN1_ITEM * ASIdOrRange_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(ASIdOrRange, type), ASIdOrRange_ch_tt, (sizeof((ASIdOrRange_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(ASIdOrRange)), "ASIdOrRange" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE ASIdentifierChoice_ch_tt[2] = { { (0), (0), __builtin_offsetof(ASIdentifierChoice, u.inherit), "u.inherit", (ASN1_NULL_it) }, { ((2 << 1)), (0), __builtin_offsetof(ASIdentifierChoice, u.asIdsOrRanges), "u.asIdsOrRanges", (ASIdOrRange_it) } };

c_fn const ASN1_ITEM * ASIdentifierChoice_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(ASIdentifierChoice, type), ASIdentifierChoice_ch_tt, (sizeof((ASIdentifierChoice_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(ASIdentifierChoice)), "ASIdentifierChoice" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE ASIdentifiers_seq_tt[2] = { { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(ASIdentifiers, asnum), "asnum", (ASIdentifierChoice_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(ASIdentifiers, rdi), "rdi", (ASIdentifierChoice_it) } };

c_fn const ASN1_ITEM * ASIdentifiers_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, ASIdentifiers_seq_tt, (sizeof((ASIdentifiers_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(ASIdentifiers)), "ASIdentifiers" };
  return &local_it;
}

c_fn ASRange * d2i_ASRange(ASRange * * a, const unsigned char * * in, long len) {
  return (ASRange *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASRange_it()));
}

c_fn int i2d_ASRange(const ASRange * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASRange_it()));
}

c_fn ASRange * ASRange_new(void) {
  return (ASRange *)ASN1_item_new((ASRange_it()));
}

c_fn void ASRange_free(ASRange * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ASRange_it()));
}

c_fn ASIdOrRange * d2i_ASIdOrRange(ASIdOrRange * * a, const unsigned char * * in, long len) {
  return (ASIdOrRange *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASIdOrRange_it()));
}

c_fn int i2d_ASIdOrRange(const ASIdOrRange * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASIdOrRange_it()));
}

c_fn ASIdOrRange * ASIdOrRange_new(void) {
  return (ASIdOrRange *)ASN1_item_new((ASIdOrRange_it()));
}

c_fn void ASIdOrRange_free(ASIdOrRange * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ASIdOrRange_it()));
}

c_fn ASIdentifierChoice * d2i_ASIdentifierChoice(ASIdentifierChoice * * a, const unsigned char * * in, long len) {
  return (ASIdentifierChoice *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASIdentifierChoice_it()));
}

c_fn int i2d_ASIdentifierChoice(const ASIdentifierChoice * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASIdentifierChoice_it()));
}

c_fn ASIdentifierChoice * ASIdentifierChoice_new(void) {
  return (ASIdentifierChoice *)ASN1_item_new((ASIdentifierChoice_it()));
}

c_fn void ASIdentifierChoice_free(ASIdentifierChoice * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ASIdentifierChoice_it()));
}

c_fn ASIdentifiers * d2i_ASIdentifiers(ASIdentifiers * * a, const unsigned char * * in, long len) {
  return (ASIdentifiers *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ASIdentifiers_it()));
}

c_fn int i2d_ASIdentifiers(const ASIdentifiers * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ASIdentifiers_it()));
}

c_fn ASIdentifiers * ASIdentifiers_new(void) {
  return (ASIdentifiers *)ASN1_item_new((ASIdentifiers_it()));
}

c_fn void ASIdentifiers_free(ASIdentifiers * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ASIdentifiers_it()));
}

c_fn static int i2r_ASIdentifierChoice(BIO * out, ASIdentifierChoice * choice, int indent, const char * msg) {
  int i;
  char * s;
  if (choice == ((void *)0))
    return 1;
  BIO_printf(out, "%*s%s:\x0a", indent, "", msg);
  switch (choice->type) {
  case 0:
    BIO_printf(out, "%*sinherit\x0a", indent + 2, "");
  break;
  case 1:
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASIdOrRange_sk_type(choice->u.asIdsOrRanges)); i++) {
      ASIdOrRange * aor = ((ASIdOrRange *)OPENSSL_sk_value(ossl_check_const_ASIdOrRange_sk_type(choice->u.asIdsOrRanges), (i)));
      switch (aor->type) {
      case 0:
        if ((s = i2s_ASN1_INTEGER(((void *)0), aor->u.id)) == ((void *)0))
          return 0;
      BIO_printf(out, "%*s%s\x0a", indent + 2, "", s);
      CRYPTO_free(s, "crypto/x509/v3_asid.c", 83);
      break;
      case 1:
        if ((s = i2s_ASN1_INTEGER(((void *)0), aor->u.range->min)) == ((void *)0))
          return 0;
      BIO_printf(out, "%*s%s-", indent + 2, "", s);
      CRYPTO_free(s, "crypto/x509/v3_asid.c", 89);
      if ((s = i2s_ASN1_INTEGER(((void *)0), aor->u.range->max)) == ((void *)0))
        return 0;
      BIO_printf(out, "%s\x0a", s);
      CRYPTO_free(s, "crypto/x509/v3_asid.c", 93);
      break;
      default:
        return 0;
      }
    }
  break;
  default:
    return 0;
  }
  return 1;
}

c_fn static int i2r_ASIdentifiers(const X509V3_EXT_METHOD * method, void * ext, BIO * out, int indent) {
  ASIdentifiers * asid = ext;
  return (i2r_ASIdentifierChoice(out, asid->asnum, indent, "Autonomous System Numbers") && i2r_ASIdentifierChoice(out, asid->rdi, indent, "Routing Domain Identifiers"));
}

c_fn static int ASIdOrRange_cmp(const ASIdOrRange *const * a_, const ASIdOrRange *const * b_) {
  const ASIdOrRange * a = *a_;
  const ASIdOrRange * b = *b_;
  ((void)(0));
  ((void)(0));
  if (a->type == 0 && b->type == 0)
    return ASN1_INTEGER_cmp(a->u.id, b->u.id);
  if (a->type == 1 && b->type == 1) {
    int r = ASN1_INTEGER_cmp(a->u.range->min, b->u.range->min);
    return r != 0 ? r : ASN1_INTEGER_cmp(a->u.range->max, b->u.range->max);
  }
  if (a->type == 0)
    return ASN1_INTEGER_cmp(a->u.id, b->u.range->min);
  else
    return ASN1_INTEGER_cmp(a->u.range->min, b->u.id);
}

c_fn int X509v3_asid_add_inherit(ASIdentifiers * asid, int which) {
  ASIdentifierChoice * * choice;
  if (asid == ((void *)0))
    return 0;
  switch (which) {
  case 0:
    choice = &asid->asnum;
  break;
  case 1:
    choice = &asid->rdi;
  break;
  default:
    return 0;
  }
  if (*choice == ((void *)0)) {
    if ((*choice = ASIdentifierChoice_new()) == ((void *)0))
      return 0;
    if (((*choice)->u.inherit = ASN1_NULL_new()) == ((void *)0)) {
      ASIdentifierChoice_free(*choice);
      *choice = ((void *)0);
      return 0;
    }
    (*choice)->type = 0;
  }
  return (*choice)->type == 0;
}

c_fn int X509v3_asid_add_id_or_range(ASIdentifiers * asid, int which, ASN1_INTEGER * min, ASN1_INTEGER * max) {
  ASIdentifierChoice * * choice;
  ASIdOrRange * aor;
  if (asid == ((void *)0))
    return 0;
  switch (which) {
  case 0:
    choice = &asid->asnum;
  break;
  case 1:
    choice = &asid->rdi;
  break;
  default:
    return 0;
  }
  if (*choice != ((void *)0) && (*choice)->type != 1)
    return 0;
  if (*choice == ((void *)0)) {
    if ((*choice = ASIdentifierChoice_new()) == ((void *)0))
      return 0;
    (*choice)->u.asIdsOrRanges = ((struct stack_st_ASIdOrRange *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new(ossl_check_ASIdOrRange_compfunc_type(ASIdOrRange_cmp)), sk_ASIdOrRange_cmpfunc_thunk), sk_ASIdOrRange_copyfunc_thunk), sk_ASIdOrRange_freefunc_thunk));
    if ((*choice)->u.asIdsOrRanges == ((void *)0)) {
      ASIdentifierChoice_free(*choice);
      *choice = ((void *)0);
      return 0;
    }
    (*choice)->type = 1;
  }
  if ((aor = ASIdOrRange_new()) == ((void *)0))
    return 0;
  if (!OPENSSL_sk_reserve(ossl_check_ASIdOrRange_sk_type((*choice)->u.asIdsOrRanges), (1)))
    goto err;
  if (max == ((void *)0)) {
    aor->type = 0;
    aor->u.id = min;
  } else {
    aor->type = 1;
    if ((aor->u.range = ASRange_new()) == ((void *)0))
      goto err;
    ASN1_INTEGER_free(aor->u.range->min);
    aor->u.range->min = min;
    ASN1_INTEGER_free(aor->u.range->max);
    aor->u.range->max = max;
  }
  if (!__builtin_expect(!!((OPENSSL_sk_push(ossl_check_ASIdOrRange_sk_type((*choice)->u.asIdsOrRanges), ossl_check_ASIdOrRange_type(aor))) != 0), 1))
    goto err;
  return 1;
  err:
  ASIdOrRange_free(aor);
  return 0;
}

c_fn static int extract_min_max(ASIdOrRange * aor, ASN1_INTEGER * * min, ASN1_INTEGER * * max) {
  if (!__builtin_expect(!!((aor != ((void *)0)) != 0), 1))
    return 0;
  switch (aor->type) {
  case 0:
    *min = aor->u.id;
  *max = aor->u.id;
  return 1;
  case 1:
    *min = aor->u.range->min;
  *max = aor->u.range->max;
  return 1;
  }
  return 0;
}

c_fn static int ASIdentifierChoice_is_canonical(ASIdentifierChoice * choice) {
  ASN1_INTEGER * a_max_plus_one = ((void *)0);
  ASN1_INTEGER * orig;
  BIGNUM * bn = ((void *)0);
  int i;
  int ret = 0;
  if (choice == ((void *)0) || choice->type == 0)
    return 1;
  if (choice->type != 1 || OPENSSL_sk_num(ossl_check_const_ASIdOrRange_sk_type(choice->u.asIdsOrRanges)) == 0)
    return 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASIdOrRange_sk_type(choice->u.asIdsOrRanges)) - 1; i++) {
    ASIdOrRange * a = ((ASIdOrRange *)OPENSSL_sk_value(ossl_check_const_ASIdOrRange_sk_type(choice->u.asIdsOrRanges), (i)));
    ASIdOrRange * b = ((ASIdOrRange *)OPENSSL_sk_value(ossl_check_const_ASIdOrRange_sk_type(choice->u.asIdsOrRanges), (i + 1)));
    ASN1_INTEGER * a_min = ((void *)0);
    ASN1_INTEGER * a_max = ((void *)0);
    ASN1_INTEGER * b_min = ((void *)0);
    ASN1_INTEGER * b_max = ((void *)0);
    if (!extract_min_max(a, &a_min, &a_max) || !extract_min_max(b, &b_min, &b_max))
      goto done;
    if (ASN1_INTEGER_cmp(a_min, b_min) >= 0 || ASN1_INTEGER_cmp(a_min, a_max) > 0 || ASN1_INTEGER_cmp(b_min, b_max) > 0)
      goto done;
    if ((bn == ((void *)0) && (bn = BN_new()) == ((void *)0)) || ASN1_INTEGER_to_BN(a_max, bn) == ((void *)0) || !BN_add_word(bn, 1)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_asid.c", 301, __func__), ERR_set_error)((34), ((3 | (2 << 18L))), ((void *)0));
      goto done;
    }
    if ((a_max_plus_one = BN_to_ASN1_INTEGER(bn, orig = a_max_plus_one)) == ((void *)0)) {
      a_max_plus_one = orig;
      (ERR_new(), ERR_set_debug("crypto/x509/v3_asid.c", 307, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      goto done;
    }
    if (ASN1_INTEGER_cmp(a_max_plus_one, b_min) >= 0)
      goto done;
  }
  i = OPENSSL_sk_num(ossl_check_const_ASIdOrRange_sk_type(choice->u.asIdsOrRanges)) - 1;
  {
    ASIdOrRange * a = ((ASIdOrRange *)OPENSSL_sk_value(ossl_check_const_ASIdOrRange_sk_type(choice->u.asIdsOrRanges), (i)));
    ASN1_INTEGER * a_min;
    ASN1_INTEGER * a_max;
    if (a != ((void *)0) && a->type == 1) {
      if (!extract_min_max(a, &a_min, &a_max) || ASN1_INTEGER_cmp(a_min, a_max) > 0)
        goto done;
    }
  }
  ret = 1;
  done:
  ASN1_INTEGER_free(a_max_plus_one);
  BN_free(bn);
  return ret;
}

c_fn int X509v3_asid_is_canonical(ASIdentifiers * asid) {
  return (asid == ((void *)0) || (ASIdentifierChoice_is_canonical(asid->asnum) && ASIdentifierChoice_is_canonical(asid->rdi)));
}

c_fn static int ASIdentifierChoice_canonize(ASIdentifierChoice * choice) {
  ASN1_INTEGER * a_max_plus_one = ((void *)0);
  ASN1_INTEGER * orig;
  BIGNUM * bn = ((void *)0);
  int read;
  int write = 0;
  int n;
  int ret = 0;
  if (choice == ((void *)0) || choice->type == 0)
    return 1;
  if (choice->type != 1 || OPENSSL_sk_num(ossl_check_const_ASIdOrRange_sk_type(choice->u.asIdsOrRanges)) == 0) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_asid.c", 384, __func__), ERR_set_error)((34), (116), ((void *)0));
    return 0;
  }
  OPENSSL_sk_sort(ossl_check_ASIdOrRange_sk_type(choice->u.asIdsOrRanges));
  n = OPENSSL_sk_num(ossl_check_const_ASIdOrRange_sk_type(choice->u.asIdsOrRanges));
  for (read = 0; read < n; read++) {
    ASIdOrRange * cur = ((ASIdOrRange *)OPENSSL_sk_value(ossl_check_const_ASIdOrRange_sk_type(choice->u.asIdsOrRanges), (read)));
    ASN1_INTEGER * c_min = ((void *)0);
    ASN1_INTEGER * c_max = ((void *)0);
    if (!extract_min_max(cur, &c_min, &c_max))
      goto done;
    if (ASN1_INTEGER_cmp(c_min, c_max) > 0)
      goto done;
    if (write > 0) {
      ASIdOrRange * prev = ((ASIdOrRange *)OPENSSL_sk_value(ossl_check_const_ASIdOrRange_sk_type(choice->u.asIdsOrRanges), (write - 1)));
      ASN1_INTEGER * p_min = ((void *)0);
      ASN1_INTEGER * p_max = ((void *)0);
      if (!extract_min_max(prev, &p_min, &p_max))
        goto done;
      if (!__builtin_expect(!!((ASN1_INTEGER_cmp(p_min, c_min) <= 0) != 0), 1))
        goto done;
      if (ASN1_INTEGER_cmp(p_max, c_min) >= 0) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_asid.c", 425, __func__), ERR_set_error)((34), (116), ((void *)0));
        goto done;
      }
      if ((bn == ((void *)0) && (bn = BN_new()) == ((void *)0)) || ASN1_INTEGER_to_BN(p_max, bn) == ((void *)0) || !BN_add_word(bn, 1)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_asid.c", 435, __func__), ERR_set_error)((34), ((3 | (2 << 18L))), ((void *)0));
        goto done;
      }
      if ((a_max_plus_one = BN_to_ASN1_INTEGER(bn, orig = a_max_plus_one)) == ((void *)0)) {
        a_max_plus_one = orig;
        (ERR_new(), ERR_set_debug("crypto/x509/v3_asid.c", 442, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
        goto done;
      }
      if (ASN1_INTEGER_cmp(a_max_plus_one, c_min) == 0) {
        ASRange * r;
        switch (prev->type) {
        case 0:
          if ((r = CRYPTO_malloc((sizeof((*r))), "crypto/x509/v3_asid.c", 454)) == ((void *)0))
            goto done;
        r->min = p_min;
        r->max = c_max;
        prev->type = 1;
        prev->u.range = r;
        break;
        case 1:
          ASN1_INTEGER_free(prev->u.range->max);
        prev->u.range->max = c_max;
        break;
        }
        switch (cur->type) {
        case 0:
          cur->u.id = ((void *)0);
        break;
        case 1:
          cur->u.range->max = ((void *)0);
        break;
        }
        ASIdOrRange_free(cur);
        (void)((ASIdOrRange *)OPENSSL_sk_set(ossl_check_ASIdOrRange_sk_type(choice->u.asIdsOrRanges), (read), ossl_check_ASIdOrRange_type(((void *)0))));
        continue;
      }
    }
    if (write != read) {
      (void)((ASIdOrRange *)OPENSSL_sk_set(ossl_check_ASIdOrRange_sk_type(choice->u.asIdsOrRanges), (write), ossl_check_ASIdOrRange_type(cur)));
      (void)((ASIdOrRange *)OPENSSL_sk_set(ossl_check_ASIdOrRange_sk_type(choice->u.asIdsOrRanges), (read), ossl_check_ASIdOrRange_type(((void *)0))));
    }
    write++;
  }
  ret = 1;
  done:
  {
    int w = 0;
    int r;
    for (r = 0; r < OPENSSL_sk_num(ossl_check_const_ASIdOrRange_sk_type(choice->u.asIdsOrRanges)); r++) {
      ASIdOrRange * v = ((ASIdOrRange *)OPENSSL_sk_value(ossl_check_const_ASIdOrRange_sk_type(choice->u.asIdsOrRanges), (r)));
      if (v != ((void *)0)) {
        if (w != r)
          (void)((ASIdOrRange *)OPENSSL_sk_set(ossl_check_ASIdOrRange_sk_type(choice->u.asIdsOrRanges), (w), ossl_check_ASIdOrRange_type(v)));
        w++;
      }
    }
    while (OPENSSL_sk_num(ossl_check_const_ASIdOrRange_sk_type(choice->u.asIdsOrRanges)) > w)
      (void)((ASIdOrRange *)OPENSSL_sk_pop(ossl_check_ASIdOrRange_sk_type(choice->u.asIdsOrRanges)));
  }
  if (ret) {
    if (!__builtin_expect(!!((ASIdentifierChoice_is_canonical(choice)) != 0), 1))
      ret = 0;
  }
  ASN1_INTEGER_free(a_max_plus_one);
  BN_free(bn);
  return ret;
}

c_fn int X509v3_asid_canonize(ASIdentifiers * asid) {
  return (asid == ((void *)0) || (ASIdentifierChoice_canonize(asid->asnum) && ASIdentifierChoice_canonize(asid->rdi)));
}

c_fn static void * v2i_ASIdentifiers(const struct v3_ext_method * method, struct v3_ext_ctx * ctx, struct stack_st_CONF_VALUE * values) {
  ASN1_INTEGER * min = ((void *)0);
  ASN1_INTEGER * max = ((void *)0);
  ASIdentifiers * asid = ((void *)0);
  int i;
  if ((asid = ASIdentifiers_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_asid.c", 565, __func__), ERR_set_error)((34), ((34 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(values)); i++) {
    CONF_VALUE * val = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(values), (i)));
    int i1 = 0;
    int i2 = 0;
    int i3 = 0;
    int is_range = 0;
    int which = 0;
    if (!ossl_v3_name_cmp(val->name, "AS")) {
      which = 0;
    } else
      if (!ossl_v3_name_cmp(val->name, "RDI")) {
        which = 1;
      } else {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_asid.c", 581, __func__), ERR_set_error)((34), (115), ((void *)0));
        ERR_add_error_data(4, "name=", (val)->name, ", value=", (val)->value);
        goto err;
      }
    if (val->value == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_asid.c", 587, __func__), ERR_set_error)((34), (116), ((void *)0));
      goto err;
    }
    if (strcmp(val->value, "inherit") == 0) {
      if (X509v3_asid_add_inherit(asid, which))
        continue;
      (ERR_new(), ERR_set_debug("crypto/x509/v3_asid.c", 597, __func__), ERR_set_error)((34), (165), ((void *)0));
      ERR_add_error_data(4, "name=", (val)->name, ", value=", (val)->value);
      goto err;
    }
    i1 = (int)strspn(val->value, "0123456789");
    if (val->value[i1] == '\x00') {
      is_range = 0;
    } else {
      is_range = 1;
      i2 = i1 + (int)strspn(val->value + i1, " \x09");
      if (val->value[i2] != '-') {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_asid.c", 612, __func__), ERR_set_error)((34), (162), ((void *)0));
        ERR_add_error_data(4, "name=", (val)->name, ", value=", (val)->value);
        goto err;
      }
      i2++;
      i2 = i2 + (int)strspn(val->value + i2, " \x09");
      i3 = i2 + (int)strspn(val->value + i2, "0123456789");
      if (val->value[i3] != '\x00') {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_asid.c", 620, __func__), ERR_set_error)((34), (163), ((void *)0));
        ERR_add_error_data(4, "name=", (val)->name, ", value=", (val)->value);
        goto err;
      }
    }
    if (!is_range) {
      if (!X509V3_get_value_int(val, &min)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_asid.c", 631, __func__), ERR_set_error)((34), ((34 | (2 << 18L))), ((void *)0));
        goto err;
      }
    } else {
      char * s = CRYPTO_strdup(val->value, "crypto/x509/v3_asid.c", 635);
      if (s == ((void *)0))
        goto err;
      s[i1] = '\x00';
      min = s2i_ASN1_INTEGER(((void *)0), s);
      max = s2i_ASN1_INTEGER(((void *)0), s + i2);
      CRYPTO_free(s, "crypto/x509/v3_asid.c", 641);
      if (min == ((void *)0) || max == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_asid.c", 643, __func__), ERR_set_error)((34), ((34 | (2 << 18L))), ((void *)0));
        goto err;
      }
      if (ASN1_INTEGER_cmp(min, max) > 0) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_asid.c", 647, __func__), ERR_set_error)((34), (116), ((void *)0));
        goto err;
      }
    }
    if (!X509v3_asid_add_id_or_range(asid, which, min, max)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_asid.c", 652, __func__), ERR_set_error)((34), ((34 | (2 << 18L))), ((void *)0));
      goto err;
    }
    min = max = ((void *)0);
  }
  if (!X509v3_asid_canonize(asid))
    goto err;
  return asid;
  err:
  ASIdentifiers_free(asid);
  ASN1_INTEGER_free(min);
  ASN1_INTEGER_free(max);
  return ((void *)0);
}

c_global const X509V3_EXT_METHOD ossl_v3_asid = {
  291, 0, (ASIdentifiers_it), 0, 0, 0, 0, 0,
  0, 0, v2i_ASIdentifiers, i2r_ASIdentifiers, 0, ((void *)0)
};

c_fn int X509v3_asid_inherits(ASIdentifiers * asid) {
  return (asid != ((void *)0) && ((asid->asnum != ((void *)0) && asid->asnum->type == 0) || (asid->rdi != ((void *)0) && asid->rdi->type == 0)));
}

c_fn static int asid_contains(ASIdOrRanges * parent, ASIdOrRanges * child) {
  ASN1_INTEGER * p_min = ((void *)0);
  ASN1_INTEGER * p_max = ((void *)0);
  ASN1_INTEGER * c_min = ((void *)0);
  ASN1_INTEGER * c_max = ((void *)0);
  int p;
  int c;
  if (child == ((void *)0) || parent == child)
    return 1;
  if (parent == ((void *)0))
    return 0;
  p = 0;
  for (c = 0; c < OPENSSL_sk_num(ossl_check_const_ASIdOrRange_sk_type(child)); c++) {
    if (!extract_min_max(((ASIdOrRange *)OPENSSL_sk_value(ossl_check_const_ASIdOrRange_sk_type(child), (c))), &c_min, &c_max))
      return 0;
    for (; ; p++) {
      if (p >= OPENSSL_sk_num(ossl_check_const_ASIdOrRange_sk_type(parent)))
        return 0;
      if (!extract_min_max(((ASIdOrRange *)OPENSSL_sk_value(ossl_check_const_ASIdOrRange_sk_type(parent), (p))), &p_min, &p_max))
        return 0;
      if (ASN1_INTEGER_cmp(p_max, c_max) < 0)
        continue;
      if (ASN1_INTEGER_cmp(p_min, c_min) > 0)
        return 0;
      break;
    }
  }
  return 1;
}

c_fn int X509v3_asid_subset(ASIdentifiers * a, ASIdentifiers * b) {
  int subset;
  if (a == ((void *)0) || a == b)
    return 1;
  if (b == ((void *)0))
    return 0;
  if (X509v3_asid_inherits(a) || X509v3_asid_inherits(b))
    return 0;
  subset = a->asnum == ((void *)0) || (b->asnum != ((void *)0) && asid_contains(b->asnum->u.asIdsOrRanges, a->asnum->u.asIdsOrRanges));
  if (!subset)
    return 0;
  return a->rdi == ((void *)0) || (b->rdi != ((void *)0) && asid_contains(b->rdi->u.asIdsOrRanges, a->rdi->u.asIdsOrRanges));
}

c_fn static int asid_validate_path_internal(X509_STORE_CTX * ctx, const struct stack_st_X509 * chain, ASIdentifiers * ext) {
  ASIdOrRanges * child_as = ((void *)0);
  ASIdOrRanges * child_rdi = ((void *)0);
  int i;
  int ret = 1;
  int inherit_as = 0;
  int inherit_rdi = 0;
  X509 * x;
  if (!__builtin_expect(!!((chain != ((void *)0) && OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)) > 0) != 0), 1) || !__builtin_expect(!!((ctx != ((void *)0) || ext != ((void *)0)) != 0), 1) || !__builtin_expect(!!((ctx == ((void *)0) || ctx->verify_cb != ((void *)0)) != 0), 1)) {
    if (ctx != ((void *)0))
      ctx->error = 1;
    return 0;
  }
  if (ext != ((void *)0)) {
    i = -1;
    x = ((void *)0);
  } else {
    i = 0;
    x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (i)));
    if ((ext = x->rfc3779_asid) == ((void *)0))
      goto done;
  }
  if (!X509v3_asid_is_canonical(ext))
    do {
      if (ctx != ((void *)0)) {
        ctx->error = 41;
        ctx->error_depth = i;
        ctx->current_cert = x;
        ret = ctx->verify_cb(0, ctx);
      } else {
        ret = 0;
      }
      if (!ret)
        goto done;
    } while (0);
  if (ext->asnum != ((void *)0)) {
    switch (ext->asnum->type) {
    case 0:
      inherit_as = 1;
    break;
    case 1:
      child_as = ext->asnum->u.asIdsOrRanges;
    break;
    }
  }
  if (ext->rdi != ((void *)0)) {
    switch (ext->rdi->type) {
    case 0:
      inherit_rdi = 1;
    break;
    case 1:
      child_rdi = ext->rdi->u.asIdsOrRanges;
    break;
    }
  }
  for (i++; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)); i++) {
    x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (i)));
    if (!__builtin_expect(!!((x != ((void *)0)) != 0), 1)) {
      if (ctx != ((void *)0))
        ctx->error = 1;
      return 0;
    }
    if (x->rfc3779_asid == ((void *)0)) {
      if (child_as != ((void *)0) || child_rdi != ((void *)0))
        do {
          if (ctx != ((void *)0)) {
            ctx->error = 46;
            ctx->error_depth = i;
            ctx->current_cert = x;
            ret = ctx->verify_cb(0, ctx);
          } else {
            ret = 0;
          }
          if (!ret)
            goto done;
        } while (0);
      continue;
    }
    if (!X509v3_asid_is_canonical(x->rfc3779_asid))
      do {
        if (ctx != ((void *)0)) {
          ctx->error = 41;
          ctx->error_depth = i;
          ctx->current_cert = x;
          ret = ctx->verify_cb(0, ctx);
        } else {
          ret = 0;
        }
        if (!ret)
          goto done;
      } while (0);
    if (x->rfc3779_asid->asnum == ((void *)0) && child_as != ((void *)0)) {
      do {
        if (ctx != ((void *)0)) {
          ctx->error = 46;
          ctx->error_depth = i;
          ctx->current_cert = x;
          ret = ctx->verify_cb(0, ctx);
        } else {
          ret = 0;
        }
        if (!ret)
          goto done;
      } while (0);
      child_as = ((void *)0);
      inherit_as = 0;
    }
    if (x->rfc3779_asid->asnum != ((void *)0) && x->rfc3779_asid->asnum->type == 1) {
      if (inherit_as || asid_contains(x->rfc3779_asid->asnum->u.asIdsOrRanges, child_as)) {
        child_as = x->rfc3779_asid->asnum->u.asIdsOrRanges;
        inherit_as = 0;
      } else {
        do {
          if (ctx != ((void *)0)) {
            ctx->error = 46;
            ctx->error_depth = i;
            ctx->current_cert = x;
            ret = ctx->verify_cb(0, ctx);
          } else {
            ret = 0;
          }
          if (!ret)
            goto done;
        } while (0);
      }
    }
    if (x->rfc3779_asid->rdi == ((void *)0) && child_rdi != ((void *)0)) {
      do {
        if (ctx != ((void *)0)) {
          ctx->error = 46;
          ctx->error_depth = i;
          ctx->current_cert = x;
          ret = ctx->verify_cb(0, ctx);
        } else {
          ret = 0;
        }
        if (!ret)
          goto done;
      } while (0);
      child_rdi = ((void *)0);
      inherit_rdi = 0;
    }
    if (x->rfc3779_asid->rdi != ((void *)0) && x->rfc3779_asid->rdi->type == 1) {
      if (inherit_rdi || asid_contains(x->rfc3779_asid->rdi->u.asIdsOrRanges, child_rdi)) {
        child_rdi = x->rfc3779_asid->rdi->u.asIdsOrRanges;
        inherit_rdi = 0;
      } else {
        do {
          if (ctx != ((void *)0)) {
            ctx->error = 46;
            ctx->error_depth = i;
            ctx->current_cert = x;
            ret = ctx->verify_cb(0, ctx);
          } else {
            ret = 0;
          }
          if (!ret)
            goto done;
        } while (0);
      }
    }
  }
  if (!__builtin_expect(!!((x != ((void *)0)) != 0), 1)) {
    if (ctx != ((void *)0))
      ctx->error = 1;
    return 0;
  }
  if (x->rfc3779_asid != ((void *)0)) {
    if (x->rfc3779_asid->asnum != ((void *)0) && x->rfc3779_asid->asnum->type == 0)
      do {
        if (ctx != ((void *)0)) {
          ctx->error = 46;
          ctx->error_depth = i;
          ctx->current_cert = x;
          ret = ctx->verify_cb(0, ctx);
        } else {
          ret = 0;
        }
        if (!ret)
          goto done;
      } while (0);
    if (x->rfc3779_asid->rdi != ((void *)0) && x->rfc3779_asid->rdi->type == 0)
      do {
        if (ctx != ((void *)0)) {
          ctx->error = 46;
          ctx->error_depth = i;
          ctx->current_cert = x;
          ret = ctx->verify_cb(0, ctx);
        } else {
          ret = 0;
        }
        if (!ret)
          goto done;
      } while (0);
  }
  done:
  return ret;
}

c_fn int X509v3_asid_validate_path(X509_STORE_CTX * ctx) {
  if (ctx->chain == ((void *)0) || OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain)) == 0 || ctx->verify_cb == ((void *)0)) {
    ctx->error = 1;
    return 0;
  }
  return asid_validate_path_internal(ctx, ctx->chain, ((void *)0));
}

c_fn int X509v3_asid_validate_resource_set(const struct stack_st_X509 * chain, ASIdentifiers * ext, int allow_inheritance) {
  if (ext == ((void *)0))
    return 1;
  if (chain == ((void *)0) || OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)) == 0)
    return 0;
  if (!allow_inheritance && X509v3_asid_inherits(ext))
    return 0;
  return asid_validate_path_internal(((void *)0), chain, ext);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Asid
