import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Ncons

open C99

c_tu_begin sourceTU "crypto/x509/v3_ncons.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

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

c_fwd struct v3_ext_ctx;

c_typedef struct v3_ext_ctx X509V3_CTX;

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

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto int BN_is_zero(const BIGNUM * a);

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

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto BIGNUM * ASN1_INTEGER_to_BN(const ASN1_INTEGER * ai, BIGNUM * bn);

c_proto int ASN1_STRING_to_UTF8(unsigned char * * out, const ASN1_STRING * in);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto char * ossl_ipaddr_to_asc(const unsigned char * p, int len);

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
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CONF_VALUE_sk_type(const struct stack_st_CONF_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto int OSSL_parse_url(const char * url, char * * pscheme, char * * puser, char * * phost, char * * pport, int * pport_num, char * * ppath, char * * pquery, char * * pfrag);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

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

c_fwd struct X509_name_entry_st;

c_typedef struct X509_name_entry_st X509_NAME_ENTRY;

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

c_proto extern int i2d_X509_NAME(const X509_NAME * a, unsigned char * * out);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto int X509_NAME_entry_count(const X509_NAME * name);

c_proto int X509_NAME_get_index_by_NID(const X509_NAME * name, int nid, int lastpos);

c_proto const X509_NAME_ENTRY * X509_NAME_get_entry(const X509_NAME * name, int loc);

c_proto const ASN1_STRING * X509_NAME_ENTRY_get_data(const X509_NAME_ENTRY * ne);

c_typedef void * (*X509V3_EXT_NEW)(void);

c_typedef void (*X509V3_EXT_FREE)(void *);

c_typedef void * (*X509V3_EXT_D2I)(void *, const unsigned char * *, long);

c_typedef int (*X509V3_EXT_I2D)(const void *, unsigned char * *);

c_fwd struct v3_ext_method;

c_typedef struct stack_st_CONF_VALUE * (*X509V3_EXT_I2V)(const struct v3_ext_method *, void *, struct stack_st_CONF_VALUE *);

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

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_GENERAL_NAME_sk_type(const struct stack_st_GENERAL_NAME * sk) {
  return (const OPENSSL_STACK *)sk;
}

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

c_struct GENERAL_SUBTREE_st {
  GENERAL_NAME * base;
  ASN1_INTEGER * minimum;
  ASN1_INTEGER * maximum;
};

c_typedef struct GENERAL_SUBTREE_st GENERAL_SUBTREE;

c_fwd struct stack_st_GENERAL_SUBTREE;

c_typedef void (*sk_GENERAL_SUBTREE_freefunc)(GENERAL_SUBTREE *);

c_typedef GENERAL_SUBTREE * (*sk_GENERAL_SUBTREE_copyfunc)(const GENERAL_SUBTREE *);

c_fn static inline void sk_GENERAL_SUBTREE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_GENERAL_SUBTREE_freefunc freefunc = (sk_GENERAL_SUBTREE_freefunc)freefunc_arg;
  freefunc((GENERAL_SUBTREE *)ptr);
}

c_fn static inline void * sk_GENERAL_SUBTREE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_GENERAL_SUBTREE_copyfunc copyfunc = (sk_GENERAL_SUBTREE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const GENERAL_SUBTREE *)ptr);
}

c_fn static inline int sk_GENERAL_SUBTREE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const GENERAL_SUBTREE *const *, const GENERAL_SUBTREE *const *) = (int (*)(const GENERAL_SUBTREE *const *, const GENERAL_SUBTREE *const *))(cmp);
  const GENERAL_SUBTREE *const * at = (const GENERAL_SUBTREE *const *)a;
  const GENERAL_SUBTREE *const * bt = (const GENERAL_SUBTREE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline GENERAL_SUBTREE * ossl_check_GENERAL_SUBTREE_type(GENERAL_SUBTREE * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_GENERAL_SUBTREE_sk_type(const struct stack_st_GENERAL_SUBTREE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_GENERAL_SUBTREE_sk_type(struct stack_st_GENERAL_SUBTREE * sk) {
  return (OPENSSL_STACK *)sk;
}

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

c_proto extern const ASN1_ITEM * GENERAL_SUBTREE_it(void);

c_proto extern GENERAL_SUBTREE * GENERAL_SUBTREE_new(void);

c_proto extern void GENERAL_SUBTREE_free(GENERAL_SUBTREE * a);

c_proto extern const ASN1_ITEM * NAME_CONSTRAINTS_it(void);

c_proto extern NAME_CONSTRAINTS * NAME_CONSTRAINTS_new(void);

c_proto extern void NAME_CONSTRAINTS_free(NAME_CONSTRAINTS * a);

c_proto GENERAL_NAME * v2i_GENERAL_NAME_ex(GENERAL_NAME * out, const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, CONF_VALUE * cnf, int is_nc);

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

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_proto int ossl_a2ulabel(const char * in, char * out, size_t outlen);

c_pp "__attribute__((unused))"
c_fn static inline int safe_add_int(int a, int b, int * err) {
  int r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a < 0 ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_sub_int(int a, int b, int * err) {
  int r;
  if (!__builtin_sub_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a < 0 ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_mul_int(int a, int b, int * err) {
  int r;
  if (!__builtin_mul_overflow(a, b, &r))
    return r;
  *err |= 1;
  return (a < 0) ^ (b < 0) ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_div_int(int a, int b, int * err) {
  if (b == 0) {
    *err |= 1;
    return a < 0 ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  if (b == -1 && a == (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1)) {
    *err |= 1;
    return ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  return a / b;
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_mod_int(int a, int b, int * err) {
  if (b == 0) {
    *err |= 1;
    return 0;
  }
  if (b == -1 && a == (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1)) {
    *err |= 1;
    return ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  return a % b;
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_div_round_up_int(int a, int b, int * errp) {
  int x;
  int * err;
  int err_local = 0;
  err = errp != ((void *)0) ? errp : &err_local;
  if (b > 0 && a > 0) {
    if (a < ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - b)
      return (a + b - 1) / b;
    return a / b + (a % b != 0);
  }
  if (b == 0) {
    *err |= 1;
    return a == 0 ? 0 : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  if (a == 0)
    return 0;
  x = safe_mod_int(a, b, err);
  return safe_add_int(safe_div_int(a, b, err), x != 0, err);
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_neg_int(int a, int * err) {
  if (a != (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1))
    return -a;
  *err |= 1;
  return (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1);
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_muldiv_int(int a, int b, int c, int * err) {
  int e2 = 0;
  int negative;
  int q;
  int r;
  int x;
  int y;
  if (c == 0) {
    *err |= 1;
    return a == 0 || b == 0 ? 0 : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
  }
  x = safe_mul_int(a, b, &e2);
  if (!e2)
    return safe_div_int(x, c, err);
  negative = (a < 0) ^ (b < 0) ^ (c < 0);
  if (a > 0)
    a = -a;
  if (b > 0)
    b = -b;
  if (c > 0)
    c = -c;
  x = c == -1 ? a : -(a / c);
  y = c == -1 ? 0 : a % c;
  q = r = 0;
  e2 = 0;
  while (b != 0) {
    if (b % 2 != 0) {
      q = safe_add_int(q, x, &e2);
      if (r <= c - y) {
        r -= c - y;
        q = safe_add_int(q, -1, &e2);
      } else {
        r += y;
      }
      if (e2)
        goto overflow;
    }
    b /= 2;
    if (b == 0)
      break;
    x = safe_add_int(x, x, &e2);
    if (y <= c - y) {
      y -= c - y;
      x = safe_add_int(x, -1, &e2);
    } else {
      y += y;
    }
    if (e2)
      goto overflow;
  }
  return negative ? q : safe_neg_int(q, err);
  overflow:
  *err |= 1;
  return negative ? (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1) : ((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1));
}

c_pp "__attribute__((unused))"
c_fn static inline int safe_abs_int(int a, int * err) {
  if (a != (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1))
    return a < 0 ? -a : a;
  *err |= 1;
  return (-((int)((((int)1 << ((sizeof(int)) * 8 - 2)) - 1) * 2 + 1)) - 1);
}

c_proto static void * v2i_NAME_CONSTRAINTS(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval);

c_proto static int i2r_NAME_CONSTRAINTS(const X509V3_EXT_METHOD * method, void * a, BIO * bp, int ind);

c_proto static int do_i2r_name_constraints(const X509V3_EXT_METHOD * method, struct stack_st_GENERAL_SUBTREE * trees, BIO * bp, int ind, const char * name);

c_proto static int print_nc_ipadd(BIO * bp, ASN1_OCTET_STRING * ip);

c_proto static int nc_match(GENERAL_NAME * gen, NAME_CONSTRAINTS * nc);

c_proto static int nc_match_single(int effective_type, GENERAL_NAME * gen, GENERAL_NAME * base);

c_proto static int nc_dn(const X509_NAME * sub, const X509_NAME * nm);

c_proto static int nc_dns(ASN1_IA5STRING * sub, ASN1_IA5STRING * dns);

c_proto static int nc_email(ASN1_IA5STRING * sub, ASN1_IA5STRING * eml);

c_proto static int nc_email_eai(ASN1_TYPE * emltype, ASN1_IA5STRING * base);

c_proto static int nc_uri(ASN1_IA5STRING * uri, ASN1_IA5STRING * base);

c_proto static int nc_ip(ASN1_OCTET_STRING * ip, ASN1_OCTET_STRING * base);

c_global const X509V3_EXT_METHOD ossl_v3_name_constraints = {
  666, 0, (NAME_CONSTRAINTS_it), 0, 0, 0, 0, 0,
  0, 0, v2i_NAME_CONSTRAINTS, i2r_NAME_CONSTRAINTS, 0, ((void *)0)
};

c_global const X509V3_EXT_METHOD ossl_v3_holder_name_constraints = {
  1313, 0, (NAME_CONSTRAINTS_it), 0, 0, 0, 0, 0,
  0, 0, v2i_NAME_CONSTRAINTS, i2r_NAME_CONSTRAINTS, 0, ((void *)0)
};

c_global const X509V3_EXT_METHOD ossl_v3_delegated_name_constraints = {
  1298, 0, (NAME_CONSTRAINTS_it), 0, 0, 0, 0, 0,
  0, 0, v2i_NAME_CONSTRAINTS, i2r_NAME_CONSTRAINTS, 0, ((void *)0)
};

c_global static const ASN1_TEMPLATE GENERAL_SUBTREE_seq_tt[3] = { { (0), (0), __builtin_offsetof(GENERAL_SUBTREE, base), "base", (GENERAL_NAME_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(GENERAL_SUBTREE, minimum), "minimum", (ASN1_INTEGER_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(GENERAL_SUBTREE, maximum), "maximum", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * GENERAL_SUBTREE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, GENERAL_SUBTREE_seq_tt, (sizeof((GENERAL_SUBTREE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(GENERAL_SUBTREE)), "GENERAL_SUBTREE" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE NAME_CONSTRAINTS_seq_tt[2] = { { (((1 << 3) | (2 << 6)) | ((2 << 1) | (1))), (0), __builtin_offsetof(NAME_CONSTRAINTS, permittedSubtrees), "permittedSubtrees", (GENERAL_SUBTREE_it) }, { (((1 << 3) | (2 << 6)) | ((2 << 1) | (1))), (1), __builtin_offsetof(NAME_CONSTRAINTS, excludedSubtrees), "excludedSubtrees", (GENERAL_SUBTREE_it) } };

c_fn const ASN1_ITEM * NAME_CONSTRAINTS_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, NAME_CONSTRAINTS_seq_tt, (sizeof((NAME_CONSTRAINTS_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(NAME_CONSTRAINTS)), "NAME_CONSTRAINTS" };
  return &local_it;
}

c_fn GENERAL_SUBTREE * GENERAL_SUBTREE_new(void) {
  return (GENERAL_SUBTREE *)ASN1_item_new((GENERAL_SUBTREE_it()));
}

c_fn void GENERAL_SUBTREE_free(GENERAL_SUBTREE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (GENERAL_SUBTREE_it()));
}

c_fn NAME_CONSTRAINTS * NAME_CONSTRAINTS_new(void) {
  return (NAME_CONSTRAINTS *)ASN1_item_new((NAME_CONSTRAINTS_it()));
}

c_fn void NAME_CONSTRAINTS_free(NAME_CONSTRAINTS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (NAME_CONSTRAINTS_it()));
}

c_fn static char * ia5memrchr(ASN1_IA5STRING * str, int c) {
  int i;
  for (i = str->length; i > 0 && str->data[i - 1] != c; i.-)
    ;
  if (i == 0)
    return ((void *)0);
  return (char *)&str->data[i - 1];
}

c_fn static int ia5ncasecmp(const char * s1, const char * s2, size_t n) {
  for (; n > 0; n.-, s1++, s2++) {
    if (*s1 != *s2) {
      unsigned char c1 = (unsigned char)*s1;
      unsigned char c2 = (unsigned char)*s2;
      if (c1 >= 65 && c1 <= 90)
        c1 += 32;
      if (c2 >= 65 && c2 <= 90)
        c2 += 32;
      if (c1 == c2)
        continue;
      if (c1 < c2)
        return -1;
      return 1;
    }
  }
  return 0;
}

c_fn static void * v2i_NAME_CONSTRAINTS(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval) {
  int i;
  CONF_VALUE tval;
  CONF_VALUE * val;
  struct stack_st_GENERAL_SUBTREE * * ptree = ((void *)0);
  NAME_CONSTRAINTS * ncons = ((void *)0);
  GENERAL_SUBTREE * sub = ((void *)0);
  ncons = NAME_CONSTRAINTS_new();
  if (ncons == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_ncons.c", 159, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nval)); i++) {
    val = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (i)));
    if ((strncmp(val->name, "permitted", (sizeof(("permitted"))) - 1) == 0) && val->name[9]) {
      ptree = &ncons->permittedSubtrees;
      tval.name = val->name + 10;
    } else
      if ((strncmp(val->name, "excluded", (sizeof(("excluded"))) - 1) == 0) && val->name[8]) {
        ptree = &ncons->excludedSubtrees;
        tval.name = val->name + 9;
      } else {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_ncons.c", 171, __func__), ERR_set_error)((34), (143), ((void *)0));
        goto err;
      }
    tval.value = val->value;
    sub = GENERAL_SUBTREE_new();
    if (sub == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_ncons.c", 177, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!v2i_GENERAL_NAME_ex(sub->base, method, ctx, &tval, 1)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_ncons.c", 181, __func__), ERR_set_error)((34), ((34 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (*ptree == ((void *)0))
      *ptree = ((struct stack_st_GENERAL_SUBTREE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_GENERAL_SUBTREE_cmpfunc_thunk), sk_GENERAL_SUBTREE_copyfunc_thunk), sk_GENERAL_SUBTREE_freefunc_thunk));
    if (*ptree == ((void *)0) || !OPENSSL_sk_push(ossl_check_GENERAL_SUBTREE_sk_type(*ptree), ossl_check_GENERAL_SUBTREE_type(sub))) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_ncons.c", 187, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    sub = ((void *)0);
  }
  return ncons;
  err:
  NAME_CONSTRAINTS_free(ncons);
  GENERAL_SUBTREE_free(sub);
  return ((void *)0);
}

c_fn static int i2r_NAME_CONSTRAINTS(const X509V3_EXT_METHOD * method, void * a, BIO * bp, int ind) {
  NAME_CONSTRAINTS * ncons = a;
  do_i2r_name_constraints(method, ncons->permittedSubtrees, bp, ind, "Permitted");
  if (ncons->permittedSubtrees && ncons->excludedSubtrees)
    BIO_puts(bp, "\x0a");
  do_i2r_name_constraints(method, ncons->excludedSubtrees, bp, ind, "Excluded");
  return 1;
}

c_fn static int do_i2r_name_constraints(const X509V3_EXT_METHOD * method, struct stack_st_GENERAL_SUBTREE * trees, BIO * bp, int ind, const char * name) {
  GENERAL_SUBTREE * tree;
  int i;
  if (OPENSSL_sk_num(ossl_check_const_GENERAL_SUBTREE_sk_type(trees)) > 0)
    BIO_printf(bp, "%*s%s:\x0a", ind, "", name);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_GENERAL_SUBTREE_sk_type(trees)); i++) {
    if (i > 0)
      BIO_puts(bp, "\x0a");
    tree = ((GENERAL_SUBTREE *)OPENSSL_sk_value(ossl_check_const_GENERAL_SUBTREE_sk_type(trees), (i)));
    BIO_printf(bp, "%*s", ind + 2, "");
    if (tree->base->type == 7)
      print_nc_ipadd(bp, tree->base->d.ip);
    else
      GENERAL_NAME_print(bp, tree->base);
  }
  return 1;
}

c_fn static int print_nc_ipadd(BIO * bp, ASN1_OCTET_STRING * ip) {
  int len1 = ip->length >= 16 ? 16 : ip->length >= 4 ? 4 : ip->length;
  int len2 = ip->length - len1;
  char * ip1 = ossl_ipaddr_to_asc(ip->data, len1);
  char * ip2 = ossl_ipaddr_to_asc(ip->data + len1, len2);
  int ret = ip1 != ((void *)0) && ip2 != ((void *)0) && BIO_printf(bp, "IP:%s/%s", ip1, ip2) > 0;
  CRYPTO_free(ip1, "crypto/x509/v3_ncons.c", 247);
  CRYPTO_free(ip2, "crypto/x509/v3_ncons.c", 248);
  return ret;
}

c_fn static int add_lengths(int * out, int a, int b) {
  int err = 0;
  if (a < 0)
    a = 0;
  if (b < 0)
    b = 0;
  *out = safe_add_int(a, b, &err);
  return !err;
}

c_fn int NAME_CONSTRAINTS_check(const X509 * x, NAME_CONSTRAINTS * nc) {
  int r;
  int i;
  int name_count;
  int constraint_count;
  const X509_NAME * nm;
  nm = X509_get_subject_name(x);
  if (!add_lengths(&name_count, X509_NAME_entry_count(nm), OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(x->altname))) || !add_lengths(&constraint_count, OPENSSL_sk_num(ossl_check_const_GENERAL_SUBTREE_sk_type(nc->permittedSubtrees)), OPENSSL_sk_num(ossl_check_const_GENERAL_SUBTREE_sk_type(nc->excludedSubtrees))) || (name_count > 0 && constraint_count > (1 << 20) / name_count))
    return 1;
  if (X509_NAME_entry_count(nm) > 0) {
    GENERAL_NAME gntmp;
    gntmp.type = 4;
    gntmp.d.directoryName = (X509_NAME *)nm;
    r = nc_match(&gntmp, nc);
    if (r != 0)
      return r;
    gntmp.type = 1;
    for (i = -1; ; ) {
      const X509_NAME_ENTRY * ne;
      i = X509_NAME_get_index_by_NID(nm, 48, i);
      if (i == -1)
        break;
      ne = X509_NAME_get_entry(nm, i);
      gntmp.d.rfc822Name = (ASN1_STRING *)X509_NAME_ENTRY_get_data(ne);
      if (gntmp.d.rfc822Name->type != 22)
        return 53;
      r = nc_match(&gntmp, nc);
      if (r != 0)
        return r;
    }
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(x->altname)); i++) {
    GENERAL_NAME * gen = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(x->altname), (i)));
    r = nc_match(gen, nc);
    if (r != 0)
      return r;
  }
  return 0;
}

c_fn static int cn2dnsid(const ASN1_STRING * cn, unsigned char * * dnsid, size_t * idlen) {
  int utf8_length;
  unsigned char * utf8_value;
  int i;
  int isdnsname = 0;
  *dnsid = ((void *)0);
  *idlen = 0;
  if ((utf8_length = ASN1_STRING_to_UTF8(&utf8_value, cn)) < 0)
    return 17;
  while (utf8_length > 0 && utf8_value[utf8_length - 1] == '\x00')
    .-utf8_length;
  if (memchr(utf8_value, 0, utf8_length) != ((void *)0)) {
    CRYPTO_free(utf8_value, "crypto/x509/v3_ncons.c", 384);
    return 53;
  }
  for (i = 0; i < utf8_length; ++i) {
    unsigned char c = utf8_value[i];
    if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_')
      continue;
    if (i > 0 && i < utf8_length - 1) {
      if (c == '-')
        continue;
      if (c == '.' && utf8_value[i + 1] != '.' && utf8_value[i - 1] != '-' && utf8_value[i + 1] != '-') {
        isdnsname = 1;
        continue;
      }
    }
    isdnsname = 0;
    break;
  }
  if (isdnsname) {
    *dnsid = utf8_value;
    *idlen = (size_t)utf8_length;
    return 0;
  }
  CRYPTO_free(utf8_value, "crypto/x509/v3_ncons.c", 432);
  return 0;
}

c_fn int NAME_CONSTRAINTS_check_CN(const X509 * x, NAME_CONSTRAINTS * nc) {
  int r;
  int i;
  const X509_NAME * nm = X509_get_subject_name(x);
  ASN1_STRING stmp;
  GENERAL_NAME gntmp;
  stmp.flags = 0;
  stmp.type = 22;
  gntmp.type = 2;
  gntmp.d.dNSName = &stmp;
  for (i = -1; ; ) {
    const X509_NAME_ENTRY * ne;
    const ASN1_STRING * cn;
    unsigned char * idval;
    size_t idlen;
    i = X509_NAME_get_index_by_NID(nm, 13, i);
    if (i == -1)
      break;
    ne = X509_NAME_get_entry(nm, i);
    cn = X509_NAME_ENTRY_get_data(ne);
    if ((r = cn2dnsid(cn, &idval, &idlen)) != 0)
      return r;
    if (idlen == 0)
      continue;
    stmp.length = (int)idlen;
    stmp.data = idval;
    r = nc_match(&gntmp, nc);
    CRYPTO_free(idval, "crypto/x509/v3_ncons.c", 474);
    if (r != 0)
      return r;
  }
  return 0;
}

c_fn static int nc_minmax_valid(GENERAL_SUBTREE * sub) {
  BIGNUM * bn = ((void *)0);
  int ok = 1;
  if (sub->maximum)
    ok = 0;
  if (sub->minimum) {
    bn = ASN1_INTEGER_to_BN(sub->minimum, ((void *)0));
    if (bn == ((void *)0) || !BN_is_zero(bn))
      ok = 0;
    BN_free(bn);
  }
  return ok;
}

c_fn static int nc_match(GENERAL_NAME * gen, NAME_CONSTRAINTS * nc) {
  GENERAL_SUBTREE * sub;
  int i;
  int r;
  int match = 0;
  int effective_type = gen->type;
  if (effective_type == 0 && (OBJ_obj2nid(gen->d.otherName->type_id) == 1208)) {
    effective_type = 1;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_GENERAL_SUBTREE_sk_type(nc->permittedSubtrees)); i++) {
    sub = ((GENERAL_SUBTREE *)OPENSSL_sk_value(ossl_check_const_GENERAL_SUBTREE_sk_type(nc->permittedSubtrees), (i)));
    if (effective_type != sub->base->type || (effective_type == 0 && OBJ_cmp(gen->d.otherName->type_id, sub->base->d.otherName->type_id) != 0))
      continue;
    if (!nc_minmax_valid(sub))
      return 49;
    if (match == 2)
      continue;
    if (match == 0)
      match = 1;
    r = nc_match_single(effective_type, gen, sub->base);
    if (r == 0)
      match = 2;
    else
      if (r != 47)
        return r;
  }
  if (match == 1)
    return 47;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_GENERAL_SUBTREE_sk_type(nc->excludedSubtrees)); i++) {
    sub = ((GENERAL_SUBTREE *)OPENSSL_sk_value(ossl_check_const_GENERAL_SUBTREE_sk_type(nc->excludedSubtrees), (i)));
    if (effective_type != sub->base->type || (effective_type == 0 && OBJ_cmp(gen->d.otherName->type_id, sub->base->d.otherName->type_id) != 0))
      continue;
    if (!nc_minmax_valid(sub))
      return 49;
    r = nc_match_single(effective_type, gen, sub->base);
    if (r == 0)
      return 48;
    else
      if (r != 47)
        return r;
  }
  return 0;
}

c_fn static int nc_match_single(int effective_type, GENERAL_NAME * gen, GENERAL_NAME * base) {
  switch (gen->type) {
  case 0:
    switch (effective_type) {
    case 1:
      return nc_email_eai(gen->d.otherName->value, base->d.rfc822Name);
    default:
      return 51;
    }
  case 4:
    return nc_dn(gen->d.directoryName, base->d.directoryName);
  case 2:
    return nc_dns(gen->d.dNSName, base->d.dNSName);
  case 1:
    return nc_email(gen->d.rfc822Name, base->d.rfc822Name);
  case 6:
    return nc_uri(gen->d.uniformResourceIdentifier, base->d.uniformResourceIdentifier);
  case 7:
    return nc_ip(gen->d.iPAddress, base->d.iPAddress);
  default:
    return 51;
  }
}

c_fn static int nc_dn(const X509_NAME * nm, const X509_NAME * base) {
  if (nm->modified && i2d_X509_NAME(nm, ((void *)0)) < 0)
    return 17;
  if (base->modified && i2d_X509_NAME(base, ((void *)0)) < 0)
    return 17;
  if (base->canon_enclen > nm->canon_enclen)
    return 47;
  if (base->canon_enclen == 0)
    return 0;
  if (memcmp(base->canon_enc, nm->canon_enc, base->canon_enclen))
    return 47;
  return 0;
}

c_fn static int nc_dns(ASN1_IA5STRING * dns, ASN1_IA5STRING * base) {
  char * baseptr = (char *)base->data;
  char * dnsptr = (char *)dns->data;
  if (base->length == 0)
    return 0;
  if (dns->length < base->length)
    return 47;
  if (dns->length > base->length) {
    dnsptr += dns->length - base->length;
    if (*baseptr != '.' && dnsptr[-1] != '.')
      return 47;
  }
  if (ia5ncasecmp(baseptr, dnsptr, base->length))
    return 47;
  return 0;
}

c_fn static int nc_email_eai(ASN1_TYPE * emltype, ASN1_IA5STRING * base) {
  ASN1_UTF8STRING * eml;
  char * baseptr = ((void *)0);
  const char * emlptr;
  const char * emlat;
  char ulabel[256];
  size_t size = (sizeof((ulabel)));
  int ret = 0;
  size_t emlhostlen;
  if (base->length > 0 && memchr(base->data, 0, base->length) != ((void *)0))
    return 53;
  baseptr = CRYPTO_strndup((char *)base->data, base->length, "crypto/x509/v3_ncons.c", 680);
  if (baseptr == ((void *)0))
    return 17;
  if (emltype->type != 12) {
    ret = 53;
    goto end;
  }
  eml = emltype->value.utf8string;
  emlptr = (char *)eml->data;
  emlat = ia5memrchr(eml, '@');
  if (emlat == ((void *)0)) {
    ret = 53;
    goto end;
  }
  if (*baseptr == '.') {
    ulabel[0] = '.';
    if (ossl_a2ulabel(baseptr, ulabel + 1, size - 1) <= 0) {
      ret = 1;
      goto end;
    }
    if ((size_t)eml->length > strlen(ulabel)) {
      emlptr += eml->length - strlen(ulabel);
      if (ia5ncasecmp(ulabel, emlptr, strlen(ulabel)) == 0)
        goto end;
    }
    ret = 47;
    goto end;
  }
  if (ossl_a2ulabel(baseptr, ulabel, size) <= 0) {
    ret = 1;
    goto end;
  }
  emlptr = emlat + 1;
  emlhostlen = ((eml)->length - ((unsigned char *)(emlptr) - (eml)->data));
  if (emlhostlen != strlen(ulabel) || ia5ncasecmp(ulabel, emlptr, emlhostlen) != 0) {
    ret = 47;
    goto end;
  }
  end:
  CRYPTO_free(baseptr, "crypto/x509/v3_ncons.c", 730);
  return ret;
}

c_fn static int nc_email(ASN1_IA5STRING * eml, ASN1_IA5STRING * base) {
  const char * baseptr = (char *)base->data;
  const char * emlptr = (char *)eml->data;
  const char * baseat = ia5memrchr(base, '@');
  const char * emlat = ia5memrchr(eml, '@');
  size_t basehostlen;
  size_t emlhostlen;
  if (!emlat)
    return 53;
  if (!baseat && base->length > 0 && (*baseptr == '.')) {
    if (eml->length > base->length) {
      emlptr += eml->length - base->length;
      if (ia5ncasecmp(baseptr, emlptr, base->length) == 0)
        return 0;
    }
    return 47;
  }
  if (baseat) {
    if (baseat != baseptr) {
      if ((baseat - baseptr) != (emlat - emlptr))
        return 47;
      if (memchr(baseptr, 0, baseat - baseptr) || memchr(emlptr, 0, emlat - emlptr))
        return 53;
      if (strncmp(baseptr, emlptr, emlat - emlptr))
        return 47;
    }
    baseptr = baseat + 1;
  }
  emlptr = emlat + 1;
  basehostlen = ((base)->length - ((unsigned char *)(baseptr) - (base)->data));
  emlhostlen = ((eml)->length - ((unsigned char *)(emlptr) - (eml)->data));
  if (basehostlen != emlhostlen || ia5ncasecmp(baseptr, emlptr, emlhostlen))
    return 47;
  return 0;
}

c_fn static int nc_uri(ASN1_IA5STRING * uri, ASN1_IA5STRING * base) {
  const char * baseptr = (char *)base->data;
  char * uri_copy;
  char * scheme;
  char * host;
  int hostlen;
  int ret;
  if ((uri_copy = CRYPTO_strndup((const char *)uri->data, uri->length, "crypto/x509/v3_ncons.c", 788)) == ((void *)0))
    return 1;
  if (!OSSL_parse_url(uri_copy, &scheme, ((void *)0), &host, ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0))) {
    CRYPTO_free(uri_copy, "crypto/x509/v3_ncons.c", 792);
    return 53;
  }
  if (scheme == ((void *)0) || *scheme == '\x00') {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_ncons.c", 798, __func__), ERR_set_error)(34, 53, "x509: missing scheme in URI: %s\x0a", uri_copy);
    CRYPTO_free(scheme, "crypto/x509/v3_ncons.c", 800);
    CRYPTO_free(uri_copy, "crypto/x509/v3_ncons.c", 801);
    ret = 53;
    goto end;
  }
  CRYPTO_free(scheme, "crypto/x509/v3_ncons.c", 807);
  CRYPTO_free(uri_copy, "crypto/x509/v3_ncons.c", 808);
  hostlen = (int)strlen(host);
  if (base->length > 0 && *baseptr == '.') {
    if (hostlen > base->length) {
      if (ia5ncasecmp(host + hostlen - base->length, baseptr, base->length) == 0) {
        ret = 0;
        goto end;
      }
    }
    ret = 47;
    goto end;
  }
  if ((base->length != hostlen) || ia5ncasecmp(host, baseptr, hostlen) != 0) {
    ret = 47;
    goto end;
  }
  ret = 0;
  end:
  CRYPTO_free(host, "crypto/x509/v3_ncons.c", 832);
  return ret;
}

c_fn static int nc_ip(ASN1_OCTET_STRING * ip, ASN1_OCTET_STRING * base) {
  int hostlen;
  int baselen;
  int i;
  unsigned char * hostptr;
  unsigned char * baseptr;
  unsigned char * maskptr;
  hostptr = ip->data;
  hostlen = ip->length;
  baseptr = base->data;
  baselen = base->length;
  if (!((hostlen == 4) || (hostlen == 16)))
    return 53;
  if (!((baselen == 8) || (baselen == 32)))
    return 53;
  if (hostlen * 2 != baselen)
    return 47;
  maskptr = base->data + hostlen;
  for (i = 0; i < hostlen; i++)
    if ((hostptr[i] & maskptr[i]) != (baseptr[i] & maskptr[i]))
      return 47;
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Ncons
