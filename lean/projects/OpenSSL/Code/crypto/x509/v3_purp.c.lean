import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Purp

open C99

c_tu_begin sourceTU "crypto/x509/v3_purp.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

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

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct X509_POLICY_CACHE_st;

c_typedef struct X509_POLICY_CACHE_st X509_POLICY_CACHE;

c_fwd struct AUTHORITY_KEYID_st;

c_typedef struct AUTHORITY_KEYID_st AUTHORITY_KEYID;

c_fwd struct DIST_POINT_st;

c_typedef struct DIST_POINT_st DIST_POINT;

c_fwd struct NAME_CONSTRAINTS_st;

c_typedef struct NAME_CONSTRAINTS_st NAME_CONSTRAINTS;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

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

c_typedef void (*sk_ASN1_OBJECT_freefunc)(ASN1_OBJECT *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_OBJECT_sk_type(const struct stack_st_ASN1_OBJECT * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_OBJECT_sk_type(struct stack_st_ASN1_OBJECT * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_ASN1_OBJECT_freefunc_type(sk_ASN1_OBJECT_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto extern void ASN1_BIT_STRING_free(ASN1_BIT_STRING * a);

c_proto int ASN1_INTEGER_cmp(const ASN1_INTEGER * x, const ASN1_INTEGER * y);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto int ASN1_OCTET_STRING_cmp(const ASN1_OCTET_STRING * a, const ASN1_OCTET_STRING * b);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_typedef int (*OPENSSL_LH_COMPFUNC)(const void *, const void *);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNC)(const void *);

c_fwd struct lhash_st;

c_typedef struct lhash_st OPENSSL_LHASH;

c_proto int OPENSSL_LH_error(OPENSSL_LHASH * lh);

c_proto OPENSSL_LHASH * OPENSSL_LH_new(OPENSSL_LH_HASHFUNC h, OPENSSL_LH_COMPFUNC c);

c_proto void OPENSSL_LH_free(OPENSSL_LHASH * lh);

c_proto void * OPENSSL_LH_insert(OPENSSL_LHASH * lh, void * data);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_proto const void * OBJ_bsearch_(const void * key, const void * base, int num, int size, int (*cmp)(const void *, const void *));

c_proto int OBJ_find_sigid_algs(int signid, int * pdig_nid, int * ppkey_nid);

c_proto int EVP_PKEY_is_a(const EVP_PKEY * pkey, const char * name);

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

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_proto extern const ASN1_ITEM * X509_it(void);

c_proto long X509_get_version(const X509 * x);

c_proto const ASN1_INTEGER * X509_get0_serialNumber(const X509 * x);

c_proto const X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_proto int X509_NAME_cmp(const X509_NAME * a, const X509_NAME * b);

c_proto int X509_get_ext_count(const X509 * x);

c_proto int X509_get_ext_by_NID(const X509 * x, int nid, int lastpos);

c_proto const X509_EXTENSION * X509_get_ext(const X509 * x, int loc);

c_proto void * X509_get_ext_d2i(const X509 * x, int nid, int * crit, int * idx);

c_proto const ASN1_OBJECT * X509_EXTENSION_get_object(const X509_EXTENSION * ex);

c_proto int X509_EXTENSION_get_critical(const X509_EXTENSION * ex);

c_struct BASIC_CONSTRAINTS_st {
  int ca;
  ASN1_INTEGER * pathlen;
};

c_typedef struct BASIC_CONSTRAINTS_st BASIC_CONSTRAINTS;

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

c_typedef void (*sk_GENERAL_NAME_freefunc)(GENERAL_NAME *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_GENERAL_NAME_sk_type(const struct stack_st_GENERAL_NAME * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_GENERAL_NAME_sk_type(struct stack_st_GENERAL_NAME * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_GENERAL_NAME_freefunc_type(sk_GENERAL_NAME_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_typedef struct stack_st_ASN1_OBJECT EXTENDED_KEY_USAGE;

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_struct DIST_POINT_NAME_st {
  int type;
  union {
    GENERAL_NAMES * fullname;
    struct stack_st_X509_NAME_ENTRY * relativename;
  } name;
  X509_NAME * dpname;
};

c_typedef struct DIST_POINT_NAME_st DIST_POINT_NAME;

c_struct DIST_POINT_st {
  DIST_POINT_NAME * distpoint;
  ASN1_BIT_STRING * reasons;
  GENERAL_NAMES * CRLissuer;
  int dp_reasons;
};

c_fwd struct stack_st_DIST_POINT;

c_typedef void (*sk_DIST_POINT_freefunc)(DIST_POINT *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_DIST_POINT_sk_type(const struct stack_st_DIST_POINT * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_DIST_POINT_sk_type(struct stack_st_DIST_POINT * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_DIST_POINT_freefunc_type(sk_DIST_POINT_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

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

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_GENERAL_SUBTREE_sk_type(const struct stack_st_GENERAL_SUBTREE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_struct NAME_CONSTRAINTS_st {
  struct stack_st_GENERAL_SUBTREE * permittedSubtrees;
  struct stack_st_GENERAL_SUBTREE * excludedSubtrees;
};

c_struct PROXY_POLICY_st {
  ASN1_OBJECT * policyLanguage;
  ASN1_OCTET_STRING * policy;
};

c_typedef struct PROXY_POLICY_st PROXY_POLICY;

c_struct PROXY_CERT_INFO_EXTENSION_st {
  ASN1_INTEGER * pcPathLengthConstraint;
  PROXY_POLICY * proxyPolicy;
};

c_typedef struct PROXY_CERT_INFO_EXTENSION_st PROXY_CERT_INFO_EXTENSION;

c_proto extern void PROXY_CERT_INFO_EXTENSION_free(PROXY_CERT_INFO_EXTENSION * a);

c_struct x509_purpose_st {
  int purpose;
  int trust;
  int flags;
  int (*check_purpose)(const struct x509_purpose_st *, const X509 *, int);
  char * name;
  char * sname;
  void * usr_data;
};

c_typedef struct x509_purpose_st X509_PURPOSE;

c_fwd struct stack_st_X509_PURPOSE;

c_typedef int (*sk_X509_PURPOSE_compfunc)(const X509_PURPOSE *const *, const X509_PURPOSE *const *);

c_typedef void (*sk_X509_PURPOSE_freefunc)(X509_PURPOSE *);

c_typedef X509_PURPOSE * (*sk_X509_PURPOSE_copyfunc)(const X509_PURPOSE *);

c_fn static inline void sk_X509_PURPOSE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_PURPOSE_freefunc freefunc = (sk_X509_PURPOSE_freefunc)freefunc_arg;
  freefunc((X509_PURPOSE *)ptr);
}

c_fn static inline void * sk_X509_PURPOSE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_PURPOSE_copyfunc copyfunc = (sk_X509_PURPOSE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_PURPOSE *)ptr);
}

c_fn static inline int sk_X509_PURPOSE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_PURPOSE *const *, const X509_PURPOSE *const *) = (int (*)(const X509_PURPOSE *const *, const X509_PURPOSE *const *))(cmp);
  const X509_PURPOSE *const * at = (const X509_PURPOSE *const *)a;
  const X509_PURPOSE *const * bt = (const X509_PURPOSE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_PURPOSE * ossl_check_X509_PURPOSE_type(X509_PURPOSE * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_PURPOSE_sk_type(const struct stack_st_X509_PURPOSE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_PURPOSE_sk_type(struct stack_st_X509_PURPOSE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_X509_PURPOSE_compfunc_type(sk_X509_PURPOSE_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_PURPOSE_freefunc_type(sk_X509_PURPOSE_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto extern void BASIC_CONSTRAINTS_free(BASIC_CONSTRAINTS * a);

c_proto extern void AUTHORITY_KEYID_free(AUTHORITY_KEYID * a);

c_proto extern void GENERAL_NAME_free(GENERAL_NAME * a);

c_proto extern void DIST_POINT_free(DIST_POINT * a);

c_proto extern void NAME_CONSTRAINTS_free(NAME_CONSTRAINTS * a);

c_proto int X509_check_purpose(const X509 * x, int id, int ca);

c_proto int X509_supported_extension(const X509_EXTENSION * ex);

c_proto int X509_check_akid(const X509 * issuer, const AUTHORITY_KEYID * akid);

c_proto int X509_PURPOSE_get_count(void);

c_proto int X509_PURPOSE_get_by_sname(const char * sname);

c_proto int X509_PURPOSE_get_by_id(int id);

c_proto X509_PURPOSE * X509_PURPOSE_get0(int idx);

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

c_typedef struct ASIdentifiers_st ASIdentifiers;

c_proto extern void ASIdentifiers_free(ASIdentifiers * a);

c_fwd struct stack_st_IPAddressOrRange;

c_typedef struct stack_st_IPAddressOrRange IPAddressOrRanges;

c_struct IPAddressChoice_st {
  int type;
  union {
    ASN1_NULL * inherit;
    IPAddressOrRanges * addressesOrRanges;
  } u;
};

c_typedef struct IPAddressChoice_st IPAddressChoice;

c_struct IPAddressFamily_st {
  ASN1_OCTET_STRING * addressFamily;
  IPAddressChoice * ipAddressChoice;
};

c_typedef struct IPAddressFamily_st IPAddressFamily;

c_fwd struct stack_st_IPAddressFamily;

c_typedef void (*sk_IPAddressFamily_freefunc)(IPAddressFamily *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_IPAddressFamily_sk_type(struct stack_st_IPAddressFamily * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_IPAddressFamily_freefunc_type(sk_IPAddressFamily_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto extern void IPAddressFamily_free(IPAddressFamily * a);

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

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

c_fwd struct siphash_st;

c_typedef struct siphash_st SIPHASH;

c_proto int SipHash_set_hash_size(SIPHASH * ctx, size_t hash_size);

c_proto int SipHash_Init(SIPHASH * ctx, const unsigned char * k, int crounds, int drounds);

c_proto void SipHash_Update(SIPHASH * ctx, const unsigned char * in, size_t inlen);

c_proto int SipHash_Final(SIPHASH * ctx, unsigned char * out, size_t outlen);

c_struct siphash_st {
  uint64_t total_inlen;
  uint64_t v0;
  uint64_t v1;
  uint64_t v2;
  uint64_t v3;
  unsigned int len;
  unsigned int hash_size;
  unsigned int crounds;
  unsigned int drounds;
  unsigned char leavings[8];
};

c_struct X509_name_st {
  struct stack_st_X509_NAME_ENTRY * entries;
  int modified;
  BUF_MEM * bytes;
  unsigned char * canon_enc;
  int canon_enclen;
  uint64_t canon_hash;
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

c_proto int ossl_x509v3_cache_extensions(const X509 * x);

c_proto int ossl_x509_internal_fingerprint(const ASN1_ITEM * it, const void * val, unsigned char * hash);

c_proto void ossl_x509_get0_libctx(const X509 * x, OSSL_LIB_CTX * * libctx, const char * * propq);

c_struct X509_extension_st {
  ASN1_OBJECT * object;
  ASN1_BOOLEAN critical;
  ASN1_OCTET_STRING value;
};

c_proto int ossl_x509_likely_issued(const X509 * issuer, const X509 * subject);

c_proto int ossl_x509_signing_allowed(const X509 * issuer, const X509 * subject);

c_proto int ossl_rand_hash_salt(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num);

c_proto static int check_ssl_ca(const X509 * x);

c_proto static int check_purpose_ssl_client(const X509_PURPOSE * xp, const X509 * x, int non_leaf);

c_proto static int check_purpose_ssl_server(const X509_PURPOSE * xp, const X509 * x, int non_leaf);

c_proto static int check_purpose_ns_ssl_server(const X509_PURPOSE * xp, const X509 * x, int non_leaf);

c_proto static int purpose_smime(const X509 * x, int non_leaf);

c_proto static int check_purpose_smime_sign(const X509_PURPOSE * xp, const X509 * x, int non_leaf);

c_proto static int check_purpose_smime_encrypt(const X509_PURPOSE * xp, const X509 * x, int non_leaf);

c_proto static int check_purpose_crl_sign(const X509_PURPOSE * xp, const X509 * x, int non_leaf);

c_proto static int check_purpose_timestamp_sign(const X509_PURPOSE * xp, const X509 * x, int non_leaf);

c_proto static int check_purpose_code_sign(const X509_PURPOSE * xp, const X509 * x, int non_leaf);

c_proto static int no_check_purpose(const X509_PURPOSE * xp, const X509 * x, int non_leaf);

c_proto static int check_purpose_ocsp_helper(const X509_PURPOSE * xp, const X509 * x, int non_leaf);

c_proto static int check_name_constraints(const NAME_CONSTRAINTS * nc);

c_proto static int xp_cmp(const X509_PURPOSE *const * a, const X509_PURPOSE *const * b);

c_proto static void xptable_free(X509_PURPOSE * p);

c_global static X509_PURPOSE xstandard[10] = {
  { 1, 2, 0, check_purpose_ssl_client, "SSL client", "sslclient", ((void *)0) }, { 2, 3, 0, check_purpose_ssl_server, "SSL server", "sslserver", ((void *)0) }, { 3, 3, 0, check_purpose_ns_ssl_server, "Netscape SSL server", "nssslserver", ((void *)0) }, { 4, 4, 0, check_purpose_smime_sign, "S/MIME signing", "smimesign", ((void *)0) }, { 5, 4, 0, check_purpose_smime_encrypt, "S/MIME encryption", "smimeencrypt", ((void *)0) }, { 6, 1, 0, check_purpose_crl_sign, "CRL signing", "crlsign", ((void *)0) }, { 7, 0, 0, no_check_purpose, "Any Purpose", "any", ((void *)0) }, { 8, 1, 0, check_purpose_ocsp_helper, "OCSP helper", "ocsphelper", ((void *)0) },
  { 9, 8, 0, check_purpose_timestamp_sign, "Time Stamp signing", "timestampsign", ((void *)0) }, { 10, 5, 0, check_purpose_code_sign, "Code signing", "codesign", ((void *)0) }
};

c_global static struct stack_st_X509_PURPOSE * xptable = ((void *)0);

c_fn static int xp_cmp(const X509_PURPOSE *const * a, const X509_PURPOSE *const * b) {
  return (*a)->purpose - (*b)->purpose;
}

c_fn int X509_check_purpose(const X509 * x, int id, int non_leaf) {
  int idx;
  const X509_PURPOSE * pt;
  if (!ossl_x509v3_cache_extensions((X509 *)x))
    return -1;
  if (id == -1)
    return 1;
  idx = X509_PURPOSE_get_by_id(id);
  if (idx == -1)
    return -1;
  pt = X509_PURPOSE_get0(idx);
  return pt->check_purpose(pt, x, non_leaf);
}

c_fn int X509_PURPOSE_set(int * p, int purpose) {
  if (purpose != 0 && X509_PURPOSE_get_by_id(purpose) == -1) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_purp.c", 111, __func__), ERR_set_error)((34), (146), ((void *)0));
    return 0;
  }
  *p = purpose;
  return 1;
}

c_fn int X509_PURPOSE_get_count(void) {
  if (!xptable)
    return ((sizeof((xstandard))) / (sizeof(((xstandard)[0]))));
  return OPENSSL_sk_num(ossl_check_const_X509_PURPOSE_sk_type(xptable)) + ((sizeof((xstandard))) / (sizeof(((xstandard)[0]))));
}

c_fn int X509_PURPOSE_get_unused_id(OSSL_LIB_CTX * libctx) {
  int id = 10 + 1;
  while (X509_PURPOSE_get_by_id(id) != -1)
    id++;
  return id;
}

c_fn X509_PURPOSE * X509_PURPOSE_get0(int idx) {
  if (idx < 0)
    return ((void *)0);
  if (idx < (int)((sizeof((xstandard))) / (sizeof(((xstandard)[0])))))
    return xstandard + idx;
  return ((X509_PURPOSE *)OPENSSL_sk_value(ossl_check_const_X509_PURPOSE_sk_type(xptable), (idx - ((sizeof((xstandard))) / (sizeof(((xstandard)[0])))))));
}

c_fn int X509_PURPOSE_get_by_sname(const char * sname) {
  int i;
  X509_PURPOSE * xptmp;
  for (i = 0; i < X509_PURPOSE_get_count(); i++) {
    xptmp = X509_PURPOSE_get0(i);
    if (strcmp(xptmp->sname, sname) == 0)
      return i;
  }
  return -1;
}

c_fn int X509_PURPOSE_get_by_id(int purpose) {
  X509_PURPOSE tmp;
  int idx;
  if (purpose >= 1 && purpose <= 10)
    return purpose - 1;
  if (xptable == ((void *)0))
    return -1;
  tmp.purpose = purpose;
  idx = OPENSSL_sk_find(ossl_check_X509_PURPOSE_sk_type(xptable), ossl_check_X509_PURPOSE_type(&tmp));
  if (idx < 0)
    return -1;
  return idx + ((sizeof((xstandard))) / (sizeof(((xstandard)[0]))));
}

c_fn int X509_PURPOSE_add(int id, int trust, int flags, int (*ck)(const X509_PURPOSE *, const X509 *, int), const char * name, const char * sname, void * arg) {
  int old_id = 0;
  int idx;
  X509_PURPOSE * ptmp;
  char * new_name = ((void *)0);
  char * new_sname = ((void *)0);
  if (id < 1) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_purp.c", 188, __func__), ERR_set_error)((34), (146), ((void *)0));
    return 0;
  }
  if (trust < 0 || name == ((void *)0) || sname == ((void *)0) || ck == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_purp.c", 192, __func__), ERR_set_error)((34), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  flags &= ~1;
  flags |= 2;
  idx = X509_PURPOSE_get_by_sname(sname);
  if (idx == -1) {
    if (X509_PURPOSE_get_by_id(id) != -1) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_purp.c", 205, __func__), ERR_set_error)((34), (173), ((void *)0));
      return 0;
    }
    if ((ptmp = CRYPTO_malloc((sizeof((*ptmp))), "crypto/x509/v3_purp.c", 208)) == ((void *)0))
      return 0;
    ptmp->flags = 1;
    ptmp->name = ((void *)0);
    ptmp->sname = ((void *)0);
  } else {
    ptmp = X509_PURPOSE_get0(idx);
    old_id = ptmp->purpose;
    if (id != old_id && X509_PURPOSE_get_by_id(id) != -1) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_purp.c", 217, __func__), ERR_set_error)((34), (173), ((void *)0));
      return 0;
    }
  }
  new_name = CRYPTO_strdup(name, "crypto/x509/v3_purp.c", 223);
  new_sname = CRYPTO_strdup(sname, "crypto/x509/v3_purp.c", 224);
  if (new_name == ((void *)0) || new_sname == ((void *)0))
    goto err;
  if ((ptmp->flags & 2) != 0) {
    CRYPTO_free(ptmp->name, "crypto/x509/v3_purp.c", 229);
    CRYPTO_free(ptmp->sname, "crypto/x509/v3_purp.c", 230);
  }
  ptmp->name = new_name;
  ptmp->sname = new_sname;
  new_name = ((void *)0);
  new_sname = ((void *)0);
  ptmp->flags &= 1;
  ptmp->flags |= flags;
  ptmp->purpose = id;
  ptmp->trust = trust;
  ptmp->check_purpose = ck;
  ptmp->usr_data = arg;
  if (idx == -1) {
    if (xptable == ((void *)0) && (xptable = ((struct stack_st_X509_PURPOSE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new(ossl_check_X509_PURPOSE_compfunc_type(xp_cmp)), sk_X509_PURPOSE_cmpfunc_thunk), sk_X509_PURPOSE_copyfunc_thunk), sk_X509_PURPOSE_freefunc_thunk))) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_purp.c", 250, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!OPENSSL_sk_push(ossl_check_X509_PURPOSE_sk_type(xptable), ossl_check_X509_PURPOSE_type(ptmp))) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_purp.c", 254, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  } else
    if (id != old_id && idx >= (int)((sizeof((xstandard))) / (sizeof(((xstandard)[0]))))) {
      (void)((X509_PURPOSE *)OPENSSL_sk_set(ossl_check_X509_PURPOSE_sk_type(xptable), (idx - (int)((sizeof((xstandard))) / (sizeof(((xstandard)[0]))))), ossl_check_X509_PURPOSE_type(ptmp)));
    }
  return 1;
  err:
  CRYPTO_free(new_name, "crypto/x509/v3_purp.c", 263);
  CRYPTO_free(new_sname, "crypto/x509/v3_purp.c", 264);
  if (idx == -1) {
    CRYPTO_free(ptmp->name, "crypto/x509/v3_purp.c", 266);
    CRYPTO_free(ptmp->sname, "crypto/x509/v3_purp.c", 267);
    CRYPTO_free(ptmp, "crypto/x509/v3_purp.c", 268);
  }
  return 0;
}

c_fn static void xptable_free(X509_PURPOSE * p) {
  if (p == ((void *)0))
    return;
  if ((p->flags & 1) != 0) {
    if ((p->flags & 2) != 0) {
      CRYPTO_free(p->name, "crypto/x509/v3_purp.c", 279);
      CRYPTO_free(p->sname, "crypto/x509/v3_purp.c", 280);
    }
    CRYPTO_free(p, "crypto/x509/v3_purp.c", 282);
  }
}

c_fn void X509_PURPOSE_cleanup(void) {
  OPENSSL_sk_pop_free(ossl_check_X509_PURPOSE_sk_type(xptable), ossl_check_X509_PURPOSE_freefunc_type(xptable_free));
  xptable = ((void *)0);
}

c_fn int X509_PURPOSE_get_id(const X509_PURPOSE * xp) {
  return xp->purpose;
}

c_fn char * X509_PURPOSE_get0_name(const X509_PURPOSE * xp) {
  return xp->name;
}

c_fn char * X509_PURPOSE_get0_sname(const X509_PURPOSE * xp) {
  return xp->sname;
}

c_fn int X509_PURPOSE_get_trust(const X509_PURPOSE * xp) {
  return xp->trust;
}

c_fn static int nid_cmp(const int * a, const int * b) {
  return *a - *b;
}

c_proto static int nid_cmp_BSEARCH_CMP_FN(const void * arg0, const void * arg1);

c_proto static int * OBJ_bsearch_nid(int * key, const int * base, int num);

c_fn static int nid_cmp_BSEARCH_CMP_FN(const void * a_, const void * b_) {
  const int * a = a_;
  const int * b = b_;
  return nid_cmp(a, b);
}

c_fn static int * OBJ_bsearch_nid(int * key, const int * base, int num) {
  return (int *)OBJ_bsearch_(key, base, num, (sizeof(int)), nid_cmp_BSEARCH_CMP_FN);
}

c_proto extern void dummy_prototype(void);

c_fn int X509_supported_extension(const X509_EXTENSION * ex) {
  static const int supported_nids[15] = {
    71, 83, 85, 87, 89, 103, 126, 290,
    291, 369, 401, 663, 666, 747, 748
  };
  int ex_nid = OBJ_obj2nid(X509_EXTENSION_get_object(ex));
  if (ex_nid == 0)
    return 0;
  if (OBJ_bsearch_nid(&ex_nid, supported_nids, ((sizeof((supported_nids))) / (sizeof(((supported_nids)[0]))))))
    return 1;
  return 0;
}

c_fn static int setup_dp(DIST_POINT * dp) {
  if (dp->distpoint == ((void *)0) && OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(dp->CRLissuer)) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_purp.c", 373, __func__), ERR_set_error)((11), (143), ((void *)0));
    return 0;
  }
  if (dp->reasons != ((void *)0)) {
    if (dp->reasons->length > 0)
      dp->dp_reasons = dp->reasons->data[0];
    if (dp->reasons->length > 1)
      dp->dp_reasons |= (dp->reasons->data[1] << 8);
    dp->dp_reasons &= 32895;
  } else {
    dp->dp_reasons = 32895;
  }
  return 1;
}

c_fn static int setup_crldp(const X509 * x, struct stack_st_DIST_POINT * * tmp_crldp) {
  int i;
  *tmp_crldp = X509_get_ext_d2i(x, 103, &i, ((void *)0));
  if (*tmp_crldp == ((void *)0) && i != -1)
    return 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_DIST_POINT_sk_type(*tmp_crldp)); i++) {
    if (!setup_dp(((DIST_POINT *)OPENSSL_sk_value(ossl_check_const_DIST_POINT_sk_type(*tmp_crldp), (i)))))
      return 0;
  }
  return 1;
}

c_fn static int check_sig_alg_match(const EVP_PKEY * issuer_key, const X509 * subject) {
  int subj_sig_nid;
  if (issuer_key == ((void *)0))
    return 24;
  if (OBJ_find_sigid_algs(OBJ_obj2nid(subject->cert_info.signature.algorithm), ((void *)0), &subj_sig_nid) == 0)
    return 76;
  if (EVP_PKEY_is_a(issuer_key, OBJ_nid2sn(subj_sig_nid)) || (EVP_PKEY_is_a(issuer_key, "RSA") && subj_sig_nid == 912))
    return 0;
  return 77;
}

c_typedef struct {
  const ASN1_OBJECT * obj;
  const uint64_t * key;
} oid_hte;

c_fn static unsigned long oid_hash(const void * p) {
  const oid_hte * e = (const oid_hte *)p;
  SIPHASH sip = { 0 };
  unsigned char digest[8];
  unsigned long v = 0;
  if (!SipHash_set_hash_size(&sip, 8))
    return 0;
  if (!SipHash_Init(&sip, (const unsigned char *)e->key, 0, 0))
    return 0;
  SipHash_Update(&sip, (const unsigned char *)e->obj->data, e->obj->length);
  if (!SipHash_Final(&sip, digest, (sizeof((digest)))))
    return 0;
  memcpy(&v, digest, (sizeof((v))) < (sizeof((digest))) ? (sizeof((v))) : (sizeof((digest))));
  return v;
}

c_fn static int oid_cmp(const void * a, const void * b) {
  return OBJ_cmp(((const oid_hte *)a)->obj, ((const oid_hte *)b)->obj);
}

c_fn static void scan_ext_flags(const X509 * x509, uint32_t * flags) {
  OPENSSL_LHASH * h = ((void *)0);
  oid_hte * arr = ((void *)0);
  size_t num_entries = 0;
  uint64_t k[2];
  uint8_t ex_bitset[189];
  int count = X509_get_ext_count(x509);
  memset(ex_bitset, 0, (sizeof((ex_bitset))));
  {
    int i = 0;
    for (; i < count; i++) {
      const X509_EXTENSION * ex = X509_get_ext(x509, i);
      const ASN1_OBJECT * a = X509_EXTENSION_get_object(ex);
      int nid = OBJ_obj2nid(a);
      if (nid > 0 && nid < 1505) {
        unsigned int ex_bit = nid;
        if ((ex_bitset[ex_bit >> 3] & (1U << (ex_bit & 7))) != 0) {
          *flags |= 2097152;
          break;
        }
        ex_bitset[ex_bit >> 3] |= (1U << (ex_bit & 7));
      } else {
        if (a->length < 1) {
          *flags |= 128;
          break;
        }
        if (h == ((void *)0)) {
          OSSL_LIB_CTX * libctx = ((void *)0);
          ossl_x509_get0_libctx(x509, &libctx, ((void *)0));
          if (!ossl_rand_hash_salt(libctx, (unsigned char *)k, (sizeof((k)))) || (arr = CRYPTO_malloc_array(count - i, (sizeof((*arr))), "crypto/x509/v3_purp.c", 538)) == ((void *)0) || (h = OPENSSL_LH_new(oid_hash, oid_cmp)) == ((void *)0)) {
            *flags |= 128;
            break;
          }
        }
        arr[num_entries].obj = a;
        arr[num_entries].key = k;
        if (OPENSSL_LH_insert(h, &arr[num_entries]) != ((void *)0)) {
          *flags |= 2097152;
          break;
        }
        if (OPENSSL_LH_error(h) != 0) {
          *flags |= 128;
          break;
        }
        num_entries++;
      }
      if (nid == 857)
        *flags |= 4096;
      if (!X509_EXTENSION_get_critical(ex))
        continue;
      if (!X509_supported_extension(ex)) {
        *flags |= 512;
        break;
      }
    }
  }
  OPENSSL_LH_free(h);
  CRYPTO_free(arr, "crypto/x509/v3_purp.c", 566);
}

c_fn int ossl_x509v3_cache_extensions(const X509 * const_x) {
  BASIC_CONSTRAINTS * bs;
  PROXY_CERT_INFO_EXTENSION * pci;
  ASN1_BIT_STRING * usage;
  ASN1_BIT_STRING * ns;
  EXTENDED_KEY_USAGE * extusage;
  int i;
  int res;
  uint32_t tmp_ex_flags;
  unsigned char tmp_fingerprint[8];
  long tmp_ex_pathlen;
  long tmp_ex_pcpathlen;
  uint32_t tmp_ex_kusage;
  uint32_t tmp_ex_xkusage;
  uint32_t tmp_ex_nscert;
  ASN1_OCTET_STRING * tmp_skid = ((void *)0);
  AUTHORITY_KEYID * tmp_akid = ((void *)0);
  struct stack_st_GENERAL_NAME * tmp_altname = ((void *)0);
  NAME_CONSTRAINTS * tmp_nc = ((void *)0);
  struct stack_st_DIST_POINT * tmp_crldp = ((void *)0);
  struct stack_st_IPAddressFamily * tmp_rfc3779_addr = ((void *)0);
  struct ASIdentifiers_st * tmp_rfc3779_asid = ((void *)0);
  int ret = 0;
  if (__c11_atomic_load(((_Atomic(int) *)&const_x->ex_cached), memory_order_acquire)) {
    ret = (const_x->ex_flags & 128) == 0;
    goto done;
  }
  if (!CRYPTO_THREAD_read_lock(const_x->lock))
    goto done;
  tmp_ex_flags = const_x->ex_flags;
  tmp_ex_pcpathlen = const_x->ex_pcpathlen;
  tmp_ex_kusage = const_x->ex_kusage;
  tmp_ex_nscert = const_x->ex_nscert;
  if ((tmp_ex_flags & 256) != 0) {
    CRYPTO_THREAD_unlock(const_x->lock);
    ret = (tmp_ex_flags & 128) == 0;
    goto done;
  }
  ERR_set_mark();
  if (!ossl_x509_internal_fingerprint((X509_it()), const_x, tmp_fingerprint))
    tmp_ex_flags |= 1048576;
  if (X509_get_version(const_x) == 0)
    tmp_ex_flags |= 64;
  tmp_ex_pathlen = -1;
  if ((bs = X509_get_ext_d2i(const_x, 87, &i, ((void *)0))) != ((void *)0)) {
    if (bs->ca)
      tmp_ex_flags |= 16;
    if (bs->pathlen != ((void *)0)) {
      if (bs->pathlen->type == (2 | 256)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_purp.c", 658, __func__), ERR_set_error)((34), (168), ((void *)0));
        tmp_ex_flags |= 128;
      } else {
        tmp_ex_pathlen = ASN1_INTEGER_get(bs->pathlen);
        if (tmp_ex_pathlen < 0 || tmp_ex_pathlen > 255) {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_purp.c", 663, __func__), ERR_set_error)((34), (175), ((void *)0));
          tmp_ex_flags |= 128;
          tmp_ex_pathlen = -1;
        }
      }
    }
    BASIC_CONSTRAINTS_free(bs);
    tmp_ex_flags |= 1;
  } else
    if (i != -1) {
      tmp_ex_flags |= 128;
    }
  if ((pci = X509_get_ext_d2i(const_x, 663, &i, ((void *)0))) != ((void *)0)) {
    if ((tmp_ex_flags & 16) != 0 || X509_get_ext_by_NID(const_x, 85, -1) >= 0 || X509_get_ext_by_NID(const_x, 86, -1) >= 0) {
      tmp_ex_flags |= 128;
    }
    if (pci->pcPathLengthConstraint != ((void *)0)) {
      if (pci->pcPathLengthConstraint->type == (2 | 256)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_purp.c", 684, __func__), ERR_set_error)((34), (168), ((void *)0));
        tmp_ex_flags |= 128;
        tmp_ex_pcpathlen = -1;
      } else {
        tmp_ex_pcpathlen = ASN1_INTEGER_get(pci->pcPathLengthConstraint);
        if (tmp_ex_pcpathlen < 0 || tmp_ex_pcpathlen > 255) {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_purp.c", 690, __func__), ERR_set_error)((34), (175), ((void *)0));
          tmp_ex_flags |= 128;
          tmp_ex_pcpathlen = -1;
        }
      }
    } else {
      tmp_ex_pcpathlen = -1;
    }
    PROXY_CERT_INFO_EXTENSION_free(pci);
    tmp_ex_flags |= 1024;
  } else
    if (i != -1) {
      tmp_ex_flags |= 128;
    }
  if ((usage = X509_get_ext_d2i(const_x, 83, &i, ((void *)0))) != ((void *)0)) {
    tmp_ex_kusage = 0;
    if (usage->length > 0) {
      tmp_ex_kusage = usage->data[0];
      if (usage->length > 1)
        tmp_ex_kusage |= usage->data[1] << 8;
    }
    tmp_ex_flags |= 2;
    ASN1_BIT_STRING_free(usage);
    if (tmp_ex_kusage == 0) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_purp.c", 716, __func__), ERR_set_error)((34), (169), ((void *)0));
      tmp_ex_flags |= 128;
    }
  } else
    if (i != -1) {
      tmp_ex_flags |= 128;
    }
  tmp_ex_xkusage = 0;
  if ((extusage = X509_get_ext_d2i(const_x, 126, &i, ((void *)0))) != ((void *)0)) {
    tmp_ex_flags |= 4;
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_OBJECT_sk_type(extusage)); i++) {
      switch (OBJ_obj2nid(((ASN1_OBJECT *)OPENSSL_sk_value(ossl_check_const_ASN1_OBJECT_sk_type(extusage), (i))))) {
      case 129:
        tmp_ex_xkusage |= 1;
      break;
      case 130:
        tmp_ex_xkusage |= 2;
      break;
      case 132:
        tmp_ex_xkusage |= 4;
      break;
      case 131:
        tmp_ex_xkusage |= 8;
      break;
      case 137:
      case 139:
        tmp_ex_xkusage |= 16;
      break;
      case 180:
        tmp_ex_xkusage |= 32;
      break;
      case 133:
        tmp_ex_xkusage |= 64;
      break;
      case 297:
        tmp_ex_xkusage |= 128;
      break;
      case 910:
        tmp_ex_xkusage |= 256;
      break;
      default:
        break;
      }
    }
    OPENSSL_sk_pop_free(ossl_check_ASN1_OBJECT_sk_type(extusage), ossl_check_ASN1_OBJECT_freefunc_type(ASN1_OBJECT_free));
  } else
    if (i != -1) {
      tmp_ex_flags |= 128;
    }
  if ((ns = X509_get_ext_d2i(const_x, 71, &i, ((void *)0))) != ((void *)0)) {
    if (ns->length > 0)
      tmp_ex_nscert = ns->data[0];
    else
      tmp_ex_nscert = 0;
    tmp_ex_flags |= 8;
    ASN1_BIT_STRING_free(ns);
  } else
    if (i != -1) {
      tmp_ex_flags |= 128;
    }
  tmp_skid = X509_get_ext_d2i(const_x, 82, &i, ((void *)0));
  if (tmp_skid == ((void *)0) && i != -1)
    tmp_ex_flags |= 128;
  tmp_akid = X509_get_ext_d2i(const_x, 90, &i, ((void *)0));
  if (tmp_akid == ((void *)0) && i != -1)
    tmp_ex_flags |= 128;
  if (X509_NAME_cmp(X509_get_subject_name(const_x), X509_get_issuer_name(const_x)) == 0) {
    tmp_ex_flags |= 32;
    if ((tmp_akid == ((void *)0) || tmp_akid->keyid == ((void *)0) || tmp_skid == ((void *)0) || ASN1_OCTET_STRING_cmp(tmp_akid->keyid, tmp_skid) == 0) && X509_check_akid(const_x, tmp_akid) == 0 && check_sig_alg_match(X509_get0_pubkey(const_x), const_x) == 0) {
      tmp_ex_flags |= 8192;
    }
  }
  tmp_altname = X509_get_ext_d2i(const_x, 85, &i, ((void *)0));
  if (tmp_altname == ((void *)0) && i != -1)
    tmp_ex_flags |= 128;
  tmp_nc = X509_get_ext_d2i(const_x, 666, &i, ((void *)0));
  if (tmp_nc == ((void *)0) && i != -1)
    tmp_ex_flags |= 128;
  if (!check_name_constraints(tmp_nc))
    tmp_ex_flags |= 128;
  res = setup_crldp(const_x, &tmp_crldp);
  if (res == 0)
    tmp_ex_flags |= 128;
  tmp_rfc3779_addr = X509_get_ext_d2i(const_x, 290, &i, ((void *)0));
  if (tmp_rfc3779_addr == ((void *)0) && i != -1)
    tmp_ex_flags |= 128;
  tmp_rfc3779_asid = X509_get_ext_d2i(const_x, 291, &i, ((void *)0));
  if (tmp_rfc3779_asid == ((void *)0) && i != -1)
    tmp_ex_flags |= 128;
  scan_ext_flags(const_x, &tmp_ex_flags);
  tmp_ex_flags |= 256;
  ERR_pop_to_mark();
  CRYPTO_THREAD_unlock(const_x->lock);
  if (!CRYPTO_THREAD_write_lock(const_x->lock))
    goto done;
  if ((const_x->ex_flags & 256) != 0) {
    CRYPTO_THREAD_unlock(const_x->lock);
    ret = (const_x->ex_flags & 128) == 0;
    goto done;
  }
  ((X509 *)const_x)->ex_flags = tmp_ex_flags;
  ((X509 *)const_x)->ex_pathlen = tmp_ex_pathlen;
  ((X509 *)const_x)->ex_pcpathlen = tmp_ex_pcpathlen;
  if (!(tmp_ex_flags & 1048576))
    memcpy(((X509 *)const_x)->fingerprint, tmp_fingerprint, (sizeof((tmp_fingerprint))));
  if (tmp_ex_flags & 2)
    ((X509 *)const_x)->ex_kusage = tmp_ex_kusage;
  ((X509 *)const_x)->ex_xkusage = tmp_ex_xkusage;
  if (tmp_ex_flags & 8)
    ((X509 *)const_x)->ex_nscert = tmp_ex_nscert;
  ASN1_OCTET_STRING_free(((X509 *)const_x)->skid);
  ((X509 *)const_x)->skid = tmp_skid;
  tmp_skid = ((void *)0);
  AUTHORITY_KEYID_free(((X509 *)const_x)->akid);
  ((X509 *)const_x)->akid = tmp_akid;
  tmp_akid = ((void *)0);
  OPENSSL_sk_pop_free(ossl_check_GENERAL_NAME_sk_type(((X509 *)const_x)->altname), ossl_check_GENERAL_NAME_freefunc_type(GENERAL_NAME_free));
  ((X509 *)const_x)->altname = tmp_altname;
  tmp_altname = ((void *)0);
  NAME_CONSTRAINTS_free(((X509 *)const_x)->nc);
  ((X509 *)const_x)->nc = tmp_nc;
  tmp_nc = ((void *)0);
  OPENSSL_sk_pop_free(ossl_check_DIST_POINT_sk_type(((X509 *)const_x)->crldp), ossl_check_DIST_POINT_freefunc_type(DIST_POINT_free));
  ((X509 *)const_x)->crldp = tmp_crldp;
  tmp_crldp = ((void *)0);
  OPENSSL_sk_pop_free(ossl_check_IPAddressFamily_sk_type(((X509 *)const_x)->rfc3779_addr), ossl_check_IPAddressFamily_freefunc_type(IPAddressFamily_free));
  ((X509 *)const_x)->rfc3779_addr = tmp_rfc3779_addr;
  tmp_rfc3779_addr = ((void *)0);
  ASIdentifiers_free(((X509 *)const_x)->rfc3779_asid);
  ((X509 *)const_x)->rfc3779_asid = tmp_rfc3779_asid;
  tmp_rfc3779_asid = ((void *)0);
  __c11_atomic_store(((_Atomic(int) *)&const_x->ex_cached), (1), memory_order_release);
  CRYPTO_THREAD_unlock(const_x->lock);
  if (tmp_ex_flags & 128) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_purp.c", 906, __func__), ERR_set_error)((34), (158), ((void *)0));
    goto done;
  }
  ret = 1;
  done:
  ASN1_OCTET_STRING_free(tmp_skid);
  AUTHORITY_KEYID_free(tmp_akid);
  OPENSSL_sk_pop_free(ossl_check_GENERAL_NAME_sk_type(tmp_altname), ossl_check_GENERAL_NAME_freefunc_type(GENERAL_NAME_free));
  NAME_CONSTRAINTS_free(tmp_nc);
  OPENSSL_sk_pop_free(ossl_check_DIST_POINT_sk_type(tmp_crldp), ossl_check_DIST_POINT_freefunc_type(DIST_POINT_free));
  OPENSSL_sk_pop_free(ossl_check_IPAddressFamily_sk_type(tmp_rfc3779_addr), ossl_check_IPAddressFamily_freefunc_type(IPAddressFamily_free));
  ASIdentifiers_free(tmp_rfc3779_asid);
  return ret;
}

c_fn static int check_ca(const X509 * x) {
  if ((((x)->ex_flags & 2) != 0 && ((x)->ex_kusage & (4)) == 0))
    return 0;
  if ((x->ex_flags & 1) != 0) {
    return (x->ex_flags & 16) != 0;
  } else {
    if ((x->ex_flags & (64 | 8192)) == (64 | 8192))
      return 3;
    else
      if ((x->ex_flags & 2) != 0)
        return 4;
      else
        if ((x->ex_flags & 8) != 0 && (x->ex_nscert & (4 | 2 | 1)) != 0)
          return 5;
    return 0;
  }
}

c_fn void X509_set_proxy_flag(X509 * x) {
  if (CRYPTO_THREAD_write_lock(x->lock)) {
    x->ex_flags |= 1024;
    CRYPTO_THREAD_unlock(x->lock);
  }
}

c_fn void X509_set_proxy_pathlen(X509 * x, long l) {
  if (l < -1 || l > 255)
    l = 0;
  x->ex_pcpathlen = l;
}

c_fn int X509_check_ca(const X509 * x) {
  if (!ossl_x509v3_cache_extensions(x))
    return 0;
  return check_ca(x);
}

c_fn static int check_ssl_ca(const X509 * x) {
  int ca_ret = check_ca(x);
  if (ca_ret == 0)
    return 0;
  return ca_ret != 5 || (x->ex_nscert & 4) != 0;
}

c_fn static int check_purpose_ssl_client(const X509_PURPOSE * xp, const X509 * x, int non_leaf) {
  if ((((x)->ex_flags & 4) != 0 && ((x)->ex_xkusage & (2)) == 0))
    return 0;
  if (non_leaf)
    return check_ssl_ca(x);
  if ((((x)->ex_flags & 2) != 0 && ((x)->ex_kusage & (128 | 8)) == 0))
    return 0;
  if ((((x)->ex_flags & 8) != 0 && ((x)->ex_nscert & (128)) == 0))
    return 0;
  return 1;
}

c_fn static int check_purpose_ssl_server(const X509_PURPOSE * xp, const X509 * x, int non_leaf) {
  if ((((x)->ex_flags & 4) != 0 && ((x)->ex_xkusage & (1 | 16)) == 0))
    return 0;
  if (non_leaf)
    return check_ssl_ca(x);
  if ((((x)->ex_flags & 8) != 0 && ((x)->ex_nscert & (64)) == 0))
    return 0;
  if ((((x)->ex_flags & 2) != 0 && ((x)->ex_kusage & (128 | 32 | 8)) == 0))
    return 0;
  return 1;
}

c_fn static int check_purpose_ns_ssl_server(const X509_PURPOSE * xp, const X509 * x, int non_leaf) {
  int ret = check_purpose_ssl_server(xp, x, non_leaf);
  if (!ret || non_leaf)
    return ret;
  return (((x)->ex_flags & 2) != 0 && ((x)->ex_kusage & (32)) == 0) ? 0 : ret;
}

c_fn static int purpose_smime(const X509 * x, int non_leaf) {
  if ((((x)->ex_flags & 4) != 0 && ((x)->ex_xkusage & (4)) == 0))
    return 0;
  if (non_leaf) {
    int ca_ret = check_ca(x);
    if (ca_ret == 0)
      return 0;
    if (ca_ret != 5 || (x->ex_nscert & 2) != 0)
      return ca_ret;
    else
      return 0;
  }
  if ((x->ex_flags & 8) != 0) {
    if ((x->ex_nscert & 32) != 0)
      return 1;
    return (x->ex_nscert & 128) != 0 ? 2 : 0;
  }
  return 1;
}

c_fn static int check_purpose_smime_sign(const X509_PURPOSE * xp, const X509 * x, int non_leaf) {
  int ret = purpose_smime(x, non_leaf);
  if (!ret || non_leaf)
    return ret;
  return (((x)->ex_flags & 2) != 0 && ((x)->ex_kusage & (128 | 64)) == 0) ? 0 : ret;
}

c_fn static int check_purpose_smime_encrypt(const X509_PURPOSE * xp, const X509 * x, int non_leaf) {
  int ret = purpose_smime(x, non_leaf);
  if (!ret || non_leaf)
    return ret;
  return (((x)->ex_flags & 2) != 0 && ((x)->ex_kusage & (32)) == 0) ? 0 : ret;
}

c_fn static int check_purpose_crl_sign(const X509_PURPOSE * xp, const X509 * x, int non_leaf) {
  if (non_leaf) {
    int ca_ret = check_ca(x);
    return ca_ret == 2 ? 0 : ca_ret;
  }
  return !(((x)->ex_flags & 2) != 0 && ((x)->ex_kusage & (2)) == 0);
}

c_fn static int check_purpose_ocsp_helper(const X509_PURPOSE * xp, const X509 * x, int non_leaf) {
  if (non_leaf)
    return check_ca(x);
  return 1;
}

c_fn static int check_purpose_timestamp_sign(const X509_PURPOSE * xp, const X509 * x, int non_leaf) {
  int i_ext;
  if (non_leaf)
    return check_ca(x);
  if ((x->ex_flags & 2) != 0 && ((x->ex_kusage & ~(64 | 128)) || !(x->ex_kusage & (64 | 128))))
    return 0;
  if ((x->ex_flags & 4) == 0 || x->ex_xkusage != 64)
    return 0;
  i_ext = X509_get_ext_by_NID(x, 126, -1);
  if (i_ext >= 0 && !X509_EXTENSION_get_critical(X509_get_ext((X509 *)x, i_ext)))
    return 0;
  return 1;
}

c_fn static int check_purpose_code_sign(const X509_PURPOSE * xp, const X509 * x, int non_leaf) {
  int i_ext;
  if (non_leaf)
    return check_ca(x);
  if ((x->ex_flags & 2) == 0)
    return 0;
  if ((x->ex_kusage & 128) == 0)
    return 0;
  if ((x->ex_kusage & (4 | 2)) != 0)
    return 0;
  i_ext = X509_get_ext_by_NID(x, 83, -1);
  if (i_ext < 0)
    return 0;
  if (i_ext >= 0) {
    const X509_EXTENSION * ext = X509_get_ext((X509 *)x, i_ext);
    if (!X509_EXTENSION_get_critical(ext))
      return 0;
  }
  if ((x->ex_flags & 4) == 0)
    return 0;
  if ((x->ex_xkusage & 8) == 0)
    return 0;
  if ((x->ex_xkusage & (256 | 1)) != 0)
    return 0;
  return 1;
}

c_fn static int no_check_purpose(const X509_PURPOSE * xp, const X509 * x, int non_leaf) {
  return 1;
}

c_fn static int check_name_constraints(const NAME_CONSTRAINTS * nc) {
  GENERAL_SUBTREE * sub;
  int ret = 1;
  if (nc == ((void *)0))
    goto done;
  {
    int i = 0;
    for (; nc->permittedSubtrees != ((void *)0) && i < OPENSSL_sk_num(ossl_check_const_GENERAL_SUBTREE_sk_type(nc->permittedSubtrees)); i++) {
      sub = ((GENERAL_SUBTREE *)OPENSSL_sk_value(ossl_check_const_GENERAL_SUBTREE_sk_type(nc->permittedSubtrees), (i)));
      if (sub->base->type == 0 && OBJ_obj2nid(sub->base->d.otherName->type_id) == 1208) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_purp.c", 1245, __func__), ERR_set_error)((34), (51), ((void *)0));
        ret = 0;
        goto done;
      }
    }
  }
  {
    int i = 0;
    for (; nc->excludedSubtrees != ((void *)0) && i < OPENSSL_sk_num(ossl_check_const_GENERAL_SUBTREE_sk_type(nc->excludedSubtrees)); i++) {
      sub = ((GENERAL_SUBTREE *)OPENSSL_sk_value(ossl_check_const_GENERAL_SUBTREE_sk_type(nc->excludedSubtrees), (i)));
      if (sub->base->type == 0 && OBJ_obj2nid(sub->base->d.otherName->type_id) == 1208) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_purp.c", 1258, __func__), ERR_set_error)((34), (51), ((void *)0));
        ret = 0;
        goto done;
      }
    }
  }
  done:
  return ret;
}

c_fn int X509_check_issued(const X509 * issuer, const X509 * subject) {
  int ret;
  if ((ret = ossl_x509_likely_issued(issuer, subject)) != 0)
    return ret;
  return ossl_x509_signing_allowed(issuer, subject);
}

c_fn int ossl_x509_likely_issued(const X509 * issuer, const X509 * subject) {
  int ret;
  if (X509_NAME_cmp(X509_get_subject_name(issuer), X509_get_issuer_name(subject)) != 0)
    return 29;
  if (!ossl_x509v3_cache_extensions(issuer) || !ossl_x509v3_cache_extensions(subject))
    return 1;
  if (issuer == subject || (X509_NAME_cmp(X509_get_issuer_name(issuer), X509_get_issuer_name(subject)) == 0 && ASN1_INTEGER_cmp(X509_get0_serialNumber(issuer), X509_get0_serialNumber(subject)) == 0))
    return (issuer->ex_flags & 8192) != 0 ? 0 : 7;
  ret = X509_check_akid(issuer, subject->akid);
  if (ret != 0)
    return ret;
  return check_sig_alg_match(X509_get0_pubkey(issuer), subject);
}

c_fn int ossl_x509_signing_allowed(const X509 * issuer, const X509 * subject) {
  if ((subject->ex_flags & 1024) != 0) {
    if ((((issuer)->ex_flags & 2) != 0 && ((issuer)->ex_kusage & (128)) == 0))
      return 39;
  } else
    if ((((issuer)->ex_flags & 2) != 0 && ((issuer)->ex_kusage & (4)) == 0)) {
      return 32;
    }
  return 0;
}

c_fn int X509_check_akid(const X509 * issuer, const AUTHORITY_KEYID * akid) {
  if (akid == ((void *)0))
    return 0;
  if (akid->keyid && issuer->skid && ASN1_OCTET_STRING_cmp(akid->keyid, issuer->skid))
    return 30;
  if (akid->serial && ASN1_INTEGER_cmp(X509_get0_serialNumber(issuer), akid->serial))
    return 31;
  if (akid->issuer) {
    GENERAL_NAMES * gens = akid->issuer;
    GENERAL_NAME * gen;
    X509_NAME * nm = ((void *)0);
    int i;
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(gens)); i++) {
      gen = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(gens), (i)));
      if (gen->type == 4) {
        nm = gen->d.dirn;
        break;
      }
    }
    if (nm != ((void *)0) && X509_NAME_cmp(nm, X509_get_issuer_name(issuer)) != 0)
      return 31;
  }
  return 0;
}

c_fn uint32_t X509_get_extension_flags(const X509 * x) {
  X509_check_purpose(x, -1, 0);
  return x->ex_flags;
}

c_fn uint32_t X509_get_key_usage(const X509 * x) {
  if (X509_check_purpose(x, -1, 0) != 1)
    return 0;
  return (x->ex_flags & 2) != 0 ? x->ex_kusage : (4294967295U);
}

c_fn uint32_t X509_get_extended_key_usage(const X509 * x) {
  if (X509_check_purpose(x, -1, 0) != 1)
    return 0;
  return (x->ex_flags & 4) != 0 ? x->ex_xkusage : (4294967295U);
}

c_fn const ASN1_OCTET_STRING * X509_get0_subject_key_id(const X509 * x) {
  if (X509_check_purpose(x, -1, 0) != 1)
    return ((void *)0);
  return x->skid;
}

c_fn const ASN1_OCTET_STRING * X509_get0_authority_key_id(const X509 * x) {
  if (X509_check_purpose(x, -1, 0) != 1)
    return ((void *)0);
  return (x->akid != ((void *)0) ? x->akid->keyid : ((void *)0));
}

c_fn const GENERAL_NAMES * X509_get0_authority_issuer(const X509 * x) {
  if (X509_check_purpose(x, -1, 0) != 1)
    return ((void *)0);
  return (x->akid != ((void *)0) ? x->akid->issuer : ((void *)0));
}

c_fn const ASN1_INTEGER * X509_get0_authority_serial(const X509 * x) {
  if (X509_check_purpose(x, -1, 0) != 1)
    return ((void *)0);
  return (x->akid != ((void *)0) ? x->akid->serial : ((void *)0));
}

c_fn long X509_get_pathlen(const X509 * x) {
  if (X509_check_purpose(x, -1, 0) != 1 || (x->ex_flags & 1) == 0)
    return -1;
  return x->ex_pathlen;
}

c_fn long X509_get_proxy_pathlen(const X509 * x) {
  if (X509_check_purpose(x, -1, 0) != 1 || (x->ex_flags & 1024) == 0)
    return -1;
  return x->ex_pcpathlen;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Purp
