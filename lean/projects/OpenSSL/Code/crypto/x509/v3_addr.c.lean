import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Addr

open C99

c_tu_begin sourceTU "crypto/x509/v3_addr.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_pp "extern unsigned long strtoul(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern unsigned long strtoul(const char * __nptr, char * * __endptr, int __base);

c_typedef __int64_t int64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strspn(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern unsigned long strspn(const char * __s, const char * __accept);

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

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_proto OPENSSL_sk_compfunc OPENSSL_sk_set_cmp_func(OPENSSL_STACK * sk, OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_dup(const OPENSSL_STACK * st);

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

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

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

c_proto extern ASN1_BIT_STRING * ASN1_BIT_STRING_new(void);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto int ASN1_BIT_STRING_set1(ASN1_BIT_STRING * abs, const uint8_t * data, size_t length, int unused_bits);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto extern ASN1_NULL * ASN1_NULL_new(void);

c_proto extern const ASN1_ITEM * ASN1_NULL_it(void);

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

c_struct IPAddressRange_st {
  ASN1_BIT_STRING * min;
  ASN1_BIT_STRING * max;
};

c_typedef struct IPAddressRange_st IPAddressRange;

c_struct IPAddressOrRange_st {
  int type;
  union {
    ASN1_BIT_STRING * addressPrefix;
    IPAddressRange * addressRange;
  } u;
};

c_typedef struct IPAddressOrRange_st IPAddressOrRange;

c_fwd struct stack_st_IPAddressOrRange;

c_typedef int (*sk_IPAddressOrRange_compfunc)(const IPAddressOrRange *const *, const IPAddressOrRange *const *);

c_typedef void (*sk_IPAddressOrRange_freefunc)(IPAddressOrRange *);

c_typedef IPAddressOrRange * (*sk_IPAddressOrRange_copyfunc)(const IPAddressOrRange *);

c_fn static inline void sk_IPAddressOrRange_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_IPAddressOrRange_freefunc freefunc = (sk_IPAddressOrRange_freefunc)freefunc_arg;
  freefunc((IPAddressOrRange *)ptr);
}

c_fn static inline void * sk_IPAddressOrRange_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_IPAddressOrRange_copyfunc copyfunc = (sk_IPAddressOrRange_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const IPAddressOrRange *)ptr);
}

c_fn static inline int sk_IPAddressOrRange_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const IPAddressOrRange *const *, const IPAddressOrRange *const *) = (int (*)(const IPAddressOrRange *const *, const IPAddressOrRange *const *))(cmp);
  const IPAddressOrRange *const * at = (const IPAddressOrRange *const *)a;
  const IPAddressOrRange *const * bt = (const IPAddressOrRange *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline IPAddressOrRange * ossl_check_IPAddressOrRange_type(IPAddressOrRange * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_IPAddressOrRange_sk_type(const struct stack_st_IPAddressOrRange * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_IPAddressOrRange_sk_type(struct stack_st_IPAddressOrRange * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_IPAddressOrRange_compfunc_type(sk_IPAddressOrRange_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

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

c_typedef int (*sk_IPAddressFamily_compfunc)(const IPAddressFamily *const *, const IPAddressFamily *const *);

c_typedef void (*sk_IPAddressFamily_freefunc)(IPAddressFamily *);

c_typedef IPAddressFamily * (*sk_IPAddressFamily_copyfunc)(const IPAddressFamily *);

c_fn static inline void sk_IPAddressFamily_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_IPAddressFamily_freefunc freefunc = (sk_IPAddressFamily_freefunc)freefunc_arg;
  freefunc((IPAddressFamily *)ptr);
}

c_fn static inline void * sk_IPAddressFamily_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_IPAddressFamily_copyfunc copyfunc = (sk_IPAddressFamily_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const IPAddressFamily *)ptr);
}

c_fn static inline int sk_IPAddressFamily_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const IPAddressFamily *const *, const IPAddressFamily *const *) = (int (*)(const IPAddressFamily *const *, const IPAddressFamily *const *))(cmp);
  const IPAddressFamily *const * at = (const IPAddressFamily *const *)a;
  const IPAddressFamily *const * bt = (const IPAddressFamily *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline IPAddressFamily * ossl_check_IPAddressFamily_type(IPAddressFamily * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_IPAddressFamily_sk_type(const struct stack_st_IPAddressFamily * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_IPAddressFamily_sk_type(struct stack_st_IPAddressFamily * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_IPAddressFamily_compfunc_type(sk_IPAddressFamily_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_IPAddressFamily_freefunc_type(sk_IPAddressFamily_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_typedef struct stack_st_IPAddressFamily IPAddrBlocks;

c_proto extern IPAddressRange * IPAddressRange_new(void);

c_proto extern const ASN1_ITEM * IPAddressRange_it(void);

c_proto extern IPAddressOrRange * IPAddressOrRange_new(void);

c_proto extern void IPAddressOrRange_free(IPAddressOrRange * a);

c_proto extern const ASN1_ITEM * IPAddressOrRange_it(void);

c_proto extern IPAddressChoice * IPAddressChoice_new(void);

c_proto extern const ASN1_ITEM * IPAddressChoice_it(void);

c_proto extern IPAddressFamily * IPAddressFamily_new(void);

c_proto extern void IPAddressFamily_free(IPAddressFamily * a);

c_proto extern const ASN1_ITEM * IPAddressFamily_it(void);

c_proto extern const ASN1_ITEM * IPAddrBlocks_it(void);

c_proto int X509v3_addr_add_inherit(IPAddrBlocks * addr, unsigned int afi, const unsigned int * safi);

c_proto int X509v3_addr_add_prefix(IPAddrBlocks * addr, unsigned int afi, const unsigned int * safi, unsigned char * a, const int prefixlen);

c_proto int X509v3_addr_add_range(IPAddrBlocks * addr, unsigned int afi, const unsigned int * safi, unsigned char * min, unsigned char * max);

c_proto unsigned int X509v3_addr_get_afi(const IPAddressFamily * f);

c_proto int X509v3_addr_is_canonical(IPAddrBlocks * addr);

c_proto int X509v3_addr_canonize(IPAddrBlocks * addr);

c_proto int X509v3_addr_inherits(IPAddrBlocks * addr);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_add_error_data(int num, ...);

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

c_proto int ossl_a2i_ipadd(unsigned char * ipout, const char * ipasc);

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

c_global static const ASN1_TEMPLATE IPAddressRange_seq_tt[2] = { { (0), (0), __builtin_offsetof(IPAddressRange, min), "min", (ASN1_BIT_STRING_it) }, { (0), (0), __builtin_offsetof(IPAddressRange, max), "max", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * IPAddressRange_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, IPAddressRange_seq_tt, (sizeof((IPAddressRange_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(IPAddressRange)), "IPAddressRange" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE IPAddressOrRange_ch_tt[2] = { { (0), (0), __builtin_offsetof(IPAddressOrRange, u.addressPrefix), "u.addressPrefix", (ASN1_BIT_STRING_it) }, { (0), (0), __builtin_offsetof(IPAddressOrRange, u.addressRange), "u.addressRange", (IPAddressRange_it) } };

c_fn const ASN1_ITEM * IPAddressOrRange_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(IPAddressOrRange, type), IPAddressOrRange_ch_tt, (sizeof((IPAddressOrRange_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(IPAddressOrRange)), "IPAddressOrRange" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE IPAddressChoice_ch_tt[2] = { { (0), (0), __builtin_offsetof(IPAddressChoice, u.inherit), "u.inherit", (ASN1_NULL_it) }, { ((2 << 1)), (0), __builtin_offsetof(IPAddressChoice, u.addressesOrRanges), "u.addressesOrRanges", (IPAddressOrRange_it) } };

c_fn const ASN1_ITEM * IPAddressChoice_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(IPAddressChoice, type), IPAddressChoice_ch_tt, (sizeof((IPAddressChoice_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(IPAddressChoice)), "IPAddressChoice" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE IPAddressFamily_seq_tt[2] = { { (0), (0), __builtin_offsetof(IPAddressFamily, addressFamily), "addressFamily", (ASN1_OCTET_STRING_it) }, { (0), (0), __builtin_offsetof(IPAddressFamily, ipAddressChoice), "ipAddressChoice", (IPAddressChoice_it) } };

c_fn const ASN1_ITEM * IPAddressFamily_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, IPAddressFamily_seq_tt, (sizeof((IPAddressFamily_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(IPAddressFamily)), "IPAddressFamily" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE IPAddrBlocks_item_tt = { ((2 << 1)), (0), 0, "IPAddrBlocks", (IPAddressFamily_it) };

c_fn const ASN1_ITEM * IPAddrBlocks_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &IPAddrBlocks_item_tt, 0, ((void *)0), 0, "IPAddrBlocks" };
  return &local_it;
}

c_fn IPAddrBlocks * d2i_IPAddrBlocks(IPAddrBlocks * * a, const unsigned char * * in, long len) {
  return (IPAddrBlocks *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (IPAddrBlocks_it()));
}

c_fn int i2d_IPAddrBlocks(const IPAddrBlocks * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (IPAddrBlocks_it()));
}

c_fn IPAddrBlocks * IPAddrBlocks_new(void) {
  return (IPAddrBlocks *)ASN1_item_new((IPAddrBlocks_it()));
}

c_fn void IPAddrBlocks_free(IPAddrBlocks * a) {
  ASN1_item_free((ASN1_VALUE *)a, (IPAddrBlocks_it()));
}

c_fn IPAddressRange * d2i_IPAddressRange(IPAddressRange * * a, const unsigned char * * in, long len) {
  return (IPAddressRange *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (IPAddressRange_it()));
}

c_fn int i2d_IPAddressRange(const IPAddressRange * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (IPAddressRange_it()));
}

c_fn IPAddressRange * IPAddressRange_new(void) {
  return (IPAddressRange *)ASN1_item_new((IPAddressRange_it()));
}

c_fn void IPAddressRange_free(IPAddressRange * a) {
  ASN1_item_free((ASN1_VALUE *)a, (IPAddressRange_it()));
}

c_fn IPAddressOrRange * d2i_IPAddressOrRange(IPAddressOrRange * * a, const unsigned char * * in, long len) {
  return (IPAddressOrRange *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (IPAddressOrRange_it()));
}

c_fn int i2d_IPAddressOrRange(const IPAddressOrRange * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (IPAddressOrRange_it()));
}

c_fn IPAddressOrRange * IPAddressOrRange_new(void) {
  return (IPAddressOrRange *)ASN1_item_new((IPAddressOrRange_it()));
}

c_fn void IPAddressOrRange_free(IPAddressOrRange * a) {
  ASN1_item_free((ASN1_VALUE *)a, (IPAddressOrRange_it()));
}

c_fn IPAddressChoice * d2i_IPAddressChoice(IPAddressChoice * * a, const unsigned char * * in, long len) {
  return (IPAddressChoice *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (IPAddressChoice_it()));
}

c_fn int i2d_IPAddressChoice(const IPAddressChoice * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (IPAddressChoice_it()));
}

c_fn IPAddressChoice * IPAddressChoice_new(void) {
  return (IPAddressChoice *)ASN1_item_new((IPAddressChoice_it()));
}

c_fn void IPAddressChoice_free(IPAddressChoice * a) {
  ASN1_item_free((ASN1_VALUE *)a, (IPAddressChoice_it()));
}

c_fn IPAddressFamily * d2i_IPAddressFamily(IPAddressFamily * * a, const unsigned char * * in, long len) {
  return (IPAddressFamily *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (IPAddressFamily_it()));
}

c_fn int i2d_IPAddressFamily(const IPAddressFamily * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (IPAddressFamily_it()));
}

c_fn IPAddressFamily * IPAddressFamily_new(void) {
  return (IPAddressFamily *)ASN1_item_new((IPAddressFamily_it()));
}

c_fn void IPAddressFamily_free(IPAddressFamily * a) {
  ASN1_item_free((ASN1_VALUE *)a, (IPAddressFamily_it()));
}

c_fn static int length_from_afi(const unsigned int afi) {
  switch (afi) {
  case 1:
    return 4;
  case 2:
    return 16;
  default:
    return 0;
  }
}

c_fn unsigned int X509v3_addr_get_afi(const IPAddressFamily * f) {
  if (f == ((void *)0) || f->addressFamily == ((void *)0) || f->addressFamily->data == ((void *)0) || f->addressFamily->length < 2)
    return 0;
  return (f->addressFamily->data[0] << 8) | f->addressFamily->data[1];
}

c_fn unsigned int X509v3_addr_get_safi(const IPAddressFamily * f) {
  if (f == ((void *)0) || f->addressFamily == ((void *)0) || f->addressFamily->data == ((void *)0) || f->addressFamily->length < 3) {
    return 0;
  }
  return f->addressFamily->data[2];
}

c_fn static int addr_expand(unsigned char * addr, const ASN1_BIT_STRING * bs, const int length, const unsigned char fill) {
  if (bs->length < 0 || bs->length > length)
    return 0;
  if (bs->length > 0) {
    memcpy(addr, bs->data, bs->length);
    if ((bs->flags & 7) != 0) {
      unsigned char mask = 255 >> (8 - (bs->flags & 7));
      if (fill == 0)
        addr[bs->length - 1] &= ~mask;
      else
        addr[bs->length - 1] |= mask;
    }
  }
  memset(addr + bs->length, fill, length - bs->length);
  return 1;
}

c_fn static int i2r_address(BIO * out, const unsigned int afi, const unsigned char fill, const ASN1_BIT_STRING * bs) {
  unsigned char addr[16];
  int i;
  int n;
  if (bs->length < 0)
    return 0;
  switch (afi) {
  case 1:
    if (!addr_expand(addr, bs, 4, fill))
      return 0;
  BIO_printf(out, "%d.%d.%d.%d", addr[0], addr[1], addr[2], addr[3]);
  break;
  case 2:
    if (!addr_expand(addr, bs, 16, fill))
      return 0;
  for (n = 16; n > 1 && addr[n - 1] == 0 && addr[n - 2] == 0; n -= 2)
    ;
  for (i = 0; i < n; i += 2)
    BIO_printf(out, "%x%s", (addr[i] << 8) | addr[i + 1], (i < 14 ? ":" : ""));
  if (i < 16)
    BIO_puts(out, ":");
  if (i == 0)
    BIO_puts(out, ":");
  break;
  default:
    for (i = 0; i < bs->length; i++)
      BIO_printf(out, "%s%02x", (i > 0 ? ":" : ""), bs->data[i]);
  BIO_printf(out, "[%d]", (int)(bs->flags & 7));
  break;
  }
  return 1;
}

c_fn static int i2r_IPAddressOrRanges(BIO * out, const int indent, const IPAddressOrRanges * aors, const unsigned int afi) {
  int i;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_IPAddressOrRange_sk_type(aors)); i++) {
    const IPAddressOrRange * aor = ((IPAddressOrRange *)OPENSSL_sk_value(ossl_check_const_IPAddressOrRange_sk_type(aors), (i)));
    BIO_printf(out, "%*s", indent, "");
    switch (aor->type) {
    case 0:
      if (!i2r_address(out, afi, 0, aor->u.addressPrefix))
        return 0;
    BIO_printf(out, "/%d\x0a", ((int)((aor->u.addressPrefix)->length * 8 - ((aor->u.addressPrefix)->flags & 7))));
    continue;
    case 1:
      if (!i2r_address(out, afi, 0, aor->u.addressRange->min))
        return 0;
    BIO_puts(out, "-");
    if (!i2r_address(out, afi, 255, aor->u.addressRange->max))
      return 0;
    BIO_puts(out, "\x0a");
    continue;
    }
  }
  return 1;
}

c_fn static int i2r_IPAddrBlocks(const X509V3_EXT_METHOD * method, void * ext, BIO * out, int indent) {
  const IPAddrBlocks * addr = ext;
  int i;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_IPAddressFamily_sk_type(addr)); i++) {
    IPAddressFamily * f = ((IPAddressFamily *)OPENSSL_sk_value(ossl_check_const_IPAddressFamily_sk_type(addr), (i)));
    const unsigned int afi = X509v3_addr_get_afi(f);
    switch (afi) {
    case 1:
      BIO_printf(out, "%*sIPv4", indent, "");
    break;
    case 2:
      BIO_printf(out, "%*sIPv6", indent, "");
    break;
    default:
      BIO_printf(out, "%*sUnknown AFI %u", indent, "", afi);
    break;
    }
    if (f->addressFamily->length > 2) {
      switch (f->addressFamily->data[2]) {
      case 1:
        BIO_puts(out, " (Unicast)");
      break;
      case 2:
        BIO_puts(out, " (Multicast)");
      break;
      case 3:
        BIO_puts(out, " (Unicast/Multicast)");
      break;
      case 4:
        BIO_puts(out, " (MPLS)");
      break;
      case 64:
        BIO_puts(out, " (Tunnel)");
      break;
      case 65:
        BIO_puts(out, " (VPLS)");
      break;
      case 66:
        BIO_puts(out, " (BGP MDT)");
      break;
      case 128:
        BIO_puts(out, " (MPLS-labeled VPN)");
      break;
      default:
        BIO_printf(out, " (Unknown SAFI %u)", (unsigned int)f->addressFamily->data[2]);
      break;
      }
    }
    switch (f->ipAddressChoice->type) {
    case 0:
      BIO_puts(out, ": inherit\x0a");
    break;
    case 1:
      BIO_puts(out, ":\x0a");
    if (!i2r_IPAddressOrRanges(out, indent + 2, f->ipAddressChoice->u.addressesOrRanges, afi))
      return 0;
    break;
    }
  }
  return 1;
}

c_fn static int IPAddressOrRange_cmp(const IPAddressOrRange * a, const IPAddressOrRange * b, const int length) {
  unsigned char addr_a[16];
  unsigned char addr_b[16];
  int prefixlen_a = 0;
  int prefixlen_b = 0;
  int r;
  switch (a->type) {
  case 0:
    if (!addr_expand(addr_a, a->u.addressPrefix, length, 0))
      return -1;
  prefixlen_a = ((int)((a->u.addressPrefix)->length * 8 - ((a->u.addressPrefix)->flags & 7)));
  break;
  case 1:
    if (!addr_expand(addr_a, a->u.addressRange->min, length, 0))
      return -1;
  prefixlen_a = length * 8;
  break;
  default:
    return -1;
  }
  switch (b->type) {
  case 0:
    if (!addr_expand(addr_b, b->u.addressPrefix, length, 0))
      return -1;
  prefixlen_b = ((int)((b->u.addressPrefix)->length * 8 - ((b->u.addressPrefix)->flags & 7)));
  break;
  case 1:
    if (!addr_expand(addr_b, b->u.addressRange->min, length, 0))
      return -1;
  prefixlen_b = length * 8;
  break;
  default:
    return -1;
  }
  if ((r = memcmp(addr_a, addr_b, length)) != 0)
    return r;
  else
    return prefixlen_a - prefixlen_b;
}

c_fn static int v4IPAddressOrRange_cmp(const IPAddressOrRange *const * a, const IPAddressOrRange *const * b) {
  return IPAddressOrRange_cmp(*a, *b, 4);
}

c_fn static int v6IPAddressOrRange_cmp(const IPAddressOrRange *const * a, const IPAddressOrRange *const * b) {
  return IPAddressOrRange_cmp(*a, *b, 16);
}

c_fn static int range_should_be_prefix(const unsigned char * min, const unsigned char * max, const int length) {
  unsigned char mask;
  int i;
  int j;
  ((void)(0));
  for (i = 0; i < length && min[i] == max[i]; i++)
    ;
  for (j = length - 1; j >= 0 && min[j] == 0 && max[j] == 255; j.-)
    ;
  if (i < j)
    return -1;
  if (i > j)
    return i * 8;
  mask = min[i] ^ max[i];
  switch (mask) {
  case 1:
    j = 7;
  break;
  case 3:
    j = 6;
  break;
  case 7:
    j = 5;
  break;
  case 15:
    j = 4;
  break;
  case 31:
    j = 3;
  break;
  case 63:
    j = 2;
  break;
  case 127:
    j = 1;
  break;
  default:
    return -1;
  }
  if ((min[i] & mask) != 0 || (max[i] & mask) != mask)
    return -1;
  else
    return i * 8 + j;
}

c_fn static int make_addressPrefix(IPAddressOrRange * * result, unsigned char * addr, const int prefixlen, const int afilen) {
  int bytelen;
  int bitlen;
  IPAddressOrRange * aor;
  unsigned char * prefix = ((void *)0);
  uint8_t unused_bits = 0;
  if (prefixlen < 0 || prefixlen > (afilen * 8) || (prefixlen > 0 && addr == ((void *)0)))
    return 0;
  bytelen = (prefixlen + 7) / 8;
  bitlen = prefixlen % 8;
  if (bitlen > 0)
    unused_bits = 8 - bitlen;
  if ((aor = IPAddressOrRange_new()) == ((void *)0))
    return 0;
  aor->type = 0;
  if (aor->u.addressPrefix == ((void *)0) && (aor->u.addressPrefix = ASN1_BIT_STRING_new()) == ((void *)0))
    goto err;
  if (bytelen > 0) {
    prefix = CRYPTO_malloc(bytelen, "crypto/x509/v3_addr.c", 446);
    if (prefix == ((void *)0))
      goto err;
    memcpy(prefix, addr, bytelen);
    if (unused_bits)
      prefix[bytelen - 1] &= ~(255 >> bitlen);
  }
  if (!ASN1_BIT_STRING_set1(aor->u.addressPrefix, prefix, bytelen, unused_bits))
    goto err;
  *result = aor;
  CRYPTO_free(prefix, "crypto/x509/v3_addr.c", 457);
  return 1;
  err:
  CRYPTO_free(prefix, "crypto/x509/v3_addr.c", 461);
  IPAddressOrRange_free(aor);
  return 0;
}

c_fn static int make_addressRange(IPAddressOrRange * * result, unsigned char * min, unsigned char * max, const int length) {
  IPAddressOrRange * aor;
  int i;
  int prefixlen;
  if (memcmp(min, max, length) > 0)
    return 0;
  if ((prefixlen = range_should_be_prefix(min, max, length)) >= 0)
    return make_addressPrefix(result, min, prefixlen, length);
  if ((aor = IPAddressOrRange_new()) == ((void *)0))
    return 0;
  aor->type = 1;
  if ((aor->u.addressRange = IPAddressRange_new()) == ((void *)0))
    goto err;
  if (aor->u.addressRange->min == ((void *)0) && (aor->u.addressRange->min = ASN1_BIT_STRING_new()) == ((void *)0))
    goto err;
  if (aor->u.addressRange->max == ((void *)0) && (aor->u.addressRange->max = ASN1_BIT_STRING_new()) == ((void *)0))
    goto err;
  for (i = length; i > 0 && min[i - 1] == 0; .-i)
    ;
  if (!ASN1_BIT_STRING_set1(aor->u.addressRange->min, min, i, 0))
    goto err;
  if (i > 0) {
    unsigned char b = min[i - 1];
    int j = 1;
    while ((b & (255U >> j)) != 0)
      ++j;
    aor->u.addressRange->min->flags |= 8 - j;
  }
  for (i = length; i > 0 && max[i - 1] == 255; .-i)
    ;
  if (!ASN1_BIT_STRING_set1(aor->u.addressRange->max, max, i, 0))
    goto err;
  if (i > 0) {
    unsigned char b = max[i - 1];
    int j = 1;
    while ((b & (255U >> j)) != (255U >> j))
      ++j;
    aor->u.addressRange->max->flags |= 8 - j;
  }
  *result = aor;
  return 1;
  err:
  IPAddressOrRange_free(aor);
  return 0;
}

c_fn static IPAddressFamily * make_IPAddressFamily(IPAddrBlocks * addr, const unsigned int afi, const unsigned int * safi) {
  IPAddressFamily * f;
  unsigned char key[3];
  int keylen;
  int i;
  key[0] = (afi >> 8) & 255;
  key[1] = afi & 255;
  if (safi != ((void *)0)) {
    key[2] = *safi & 255;
    keylen = 3;
  } else {
    keylen = 2;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_IPAddressFamily_sk_type(addr)); i++) {
    f = ((IPAddressFamily *)OPENSSL_sk_value(ossl_check_const_IPAddressFamily_sk_type(addr), (i)));
    if (f->addressFamily->length == keylen && !memcmp(f->addressFamily->data, key, keylen))
      return f;
  }
  if ((f = IPAddressFamily_new()) == ((void *)0))
    goto err;
  if (f->ipAddressChoice == ((void *)0) && (f->ipAddressChoice = IPAddressChoice_new()) == ((void *)0))
    goto err;
  if (f->addressFamily == ((void *)0) && (f->addressFamily = ASN1_OCTET_STRING_new()) == ((void *)0))
    goto err;
  if (!ASN1_OCTET_STRING_set(f->addressFamily, key, keylen))
    goto err;
  if (!OPENSSL_sk_push(ossl_check_IPAddressFamily_sk_type(addr), ossl_check_IPAddressFamily_type(f)))
    goto err;
  return f;
  err:
  IPAddressFamily_free(f);
  return ((void *)0);
}

c_fn int X509v3_addr_add_inherit(IPAddrBlocks * addr, unsigned int afi, const unsigned int * safi) {
  IPAddressFamily * f = make_IPAddressFamily(addr, afi, safi);
  if (f == ((void *)0) || f->ipAddressChoice == ((void *)0) || (f->ipAddressChoice->type == 1 && f->ipAddressChoice->u.addressesOrRanges != ((void *)0)))
    return 0;
  if (f->ipAddressChoice->type == 0 && f->ipAddressChoice->u.inherit != ((void *)0))
    return 1;
  if (f->ipAddressChoice->u.inherit == ((void *)0) && (f->ipAddressChoice->u.inherit = ASN1_NULL_new()) == ((void *)0))
    return 0;
  f->ipAddressChoice->type = 0;
  return 1;
}

c_fn static IPAddressOrRanges * make_prefix_or_range(IPAddrBlocks * addr, const unsigned int afi, const unsigned int * safi) {
  IPAddressFamily * f = make_IPAddressFamily(addr, afi, safi);
  IPAddressOrRanges * aors = ((void *)0);
  if (f == ((void *)0) || f->ipAddressChoice == ((void *)0) || (f->ipAddressChoice->type == 0 && f->ipAddressChoice->u.inherit != ((void *)0)))
    return ((void *)0);
  if (f->ipAddressChoice->type == 1)
    aors = f->ipAddressChoice->u.addressesOrRanges;
  if (aors != ((void *)0))
    return aors;
  if ((aors = ((struct stack_st_IPAddressOrRange *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_IPAddressOrRange_cmpfunc_thunk), sk_IPAddressOrRange_copyfunc_thunk), sk_IPAddressOrRange_freefunc_thunk))) == ((void *)0))
    return ((void *)0);
  switch (afi) {
  case 1:
    (void)((sk_IPAddressOrRange_compfunc)OPENSSL_sk_set_cmp_func(ossl_check_IPAddressOrRange_sk_type(aors), ossl_check_IPAddressOrRange_compfunc_type(v4IPAddressOrRange_cmp)));
  break;
  case 2:
    (void)((sk_IPAddressOrRange_compfunc)OPENSSL_sk_set_cmp_func(ossl_check_IPAddressOrRange_sk_type(aors), ossl_check_IPAddressOrRange_compfunc_type(v6IPAddressOrRange_cmp)));
  break;
  }
  f->ipAddressChoice->type = 1;
  f->ipAddressChoice->u.addressesOrRanges = aors;
  return aors;
}

c_fn int X509v3_addr_add_prefix(IPAddrBlocks * addr, const unsigned int afi, const unsigned int * safi, unsigned char * a, int prefixlen) {
  IPAddressOrRanges * aors = make_prefix_or_range(addr, afi, safi);
  IPAddressOrRange * aor;
  if (aors == ((void *)0) || !make_addressPrefix(&aor, a, prefixlen, length_from_afi(afi)))
    return 0;
  if (OPENSSL_sk_push(ossl_check_IPAddressOrRange_sk_type(aors), ossl_check_IPAddressOrRange_type(aor)))
    return 1;
  IPAddressOrRange_free(aor);
  return 0;
}

c_fn int X509v3_addr_add_range(IPAddrBlocks * addr, unsigned int afi, const unsigned int * safi, unsigned char * min, unsigned char * max) {
  IPAddressOrRanges * aors = make_prefix_or_range(addr, afi, safi);
  IPAddressOrRange * aor;
  int length = length_from_afi(afi);
  if (aors == ((void *)0))
    return 0;
  if (!make_addressRange(&aor, min, max, length))
    return 0;
  if (OPENSSL_sk_push(ossl_check_IPAddressOrRange_sk_type(aors), ossl_check_IPAddressOrRange_type(aor)))
    return 1;
  IPAddressOrRange_free(aor);
  return 0;
}

c_fn static int extract_min_max(IPAddressOrRange * aor, unsigned char * min, unsigned char * max, int length) {
  if (aor == ((void *)0) || min == ((void *)0) || max == ((void *)0))
    return 0;
  switch (aor->type) {
  case 0:
    return (addr_expand(min, aor->u.addressPrefix, length, 0) && addr_expand(max, aor->u.addressPrefix, length, 255));
  case 1:
    return (addr_expand(min, aor->u.addressRange->min, length, 0) && addr_expand(max, aor->u.addressRange->max, length, 255));
  }
  return 0;
}

c_fn int X509v3_addr_get_range(IPAddressOrRange * aor, unsigned int afi, unsigned char * min, unsigned char * max, int length) {
  int afi_length = length_from_afi(afi);
  if (aor == ((void *)0) || min == ((void *)0) || max == ((void *)0) || afi_length == 0 || length < afi_length || (aor->type != 0 && aor->type != 1) || !extract_min_max(aor, min, max, afi_length))
    return 0;
  return afi_length;
}

c_fn static int IPAddressFamily_cmp(const IPAddressFamily *const * a_, const IPAddressFamily *const * b_) {
  const ASN1_OCTET_STRING * a = (*a_)->addressFamily;
  const ASN1_OCTET_STRING * b = (*b_)->addressFamily;
  int cmp;
  int len = (a->length <= b->length) ? a->length : b->length;
  if (len > 0) {
    cmp = memcmp(a->data, b->data, len);
    if (cmp != 0)
      return cmp;
  }
  return a->length - b->length;
}

c_fn static int IPAddressFamily_check_len(const IPAddressFamily * f) {
  if (f->addressFamily->length < 2 || f->addressFamily->length > 3)
    return 0;
  else
    return 1;
}

c_fn int X509v3_addr_is_canonical(IPAddrBlocks * addr) {
  unsigned char a_min[16];
  unsigned char a_max[16];
  unsigned char b_min[16];
  unsigned char b_max[16];
  IPAddressOrRanges * aors;
  int i;
  int j;
  int k;
  if (addr == ((void *)0))
    return 1;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_IPAddressFamily_sk_type(addr)) - 1; i++) {
    const IPAddressFamily * a = ((IPAddressFamily *)OPENSSL_sk_value(ossl_check_const_IPAddressFamily_sk_type(addr), (i)));
    const IPAddressFamily * b = ((IPAddressFamily *)OPENSSL_sk_value(ossl_check_const_IPAddressFamily_sk_type(addr), (i + 1)));
    if (!IPAddressFamily_check_len(a) || !IPAddressFamily_check_len(b))
      return 0;
    if (IPAddressFamily_cmp(&a, &b) >= 0)
      return 0;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_IPAddressFamily_sk_type(addr)); i++) {
    IPAddressFamily * f = ((IPAddressFamily *)OPENSSL_sk_value(ossl_check_const_IPAddressFamily_sk_type(addr), (i)));
    int length = length_from_afi(X509v3_addr_get_afi(f));
    if (f == ((void *)0) || f->ipAddressChoice == ((void *)0))
      return 0;
    switch (f->ipAddressChoice->type) {
    case 0:
      continue;
    case 1:
      break;
    default:
      return 0;
    }
    if (!IPAddressFamily_check_len(f))
      return 0;
    aors = f->ipAddressChoice->u.addressesOrRanges;
    if (OPENSSL_sk_num(ossl_check_const_IPAddressOrRange_sk_type(aors)) == 0)
      return 0;
    for (j = 0; j < OPENSSL_sk_num(ossl_check_const_IPAddressOrRange_sk_type(aors)) - 1; j++) {
      IPAddressOrRange * a = ((IPAddressOrRange *)OPENSSL_sk_value(ossl_check_const_IPAddressOrRange_sk_type(aors), (j)));
      IPAddressOrRange * b = ((IPAddressOrRange *)OPENSSL_sk_value(ossl_check_const_IPAddressOrRange_sk_type(aors), (j + 1)));
      if (!extract_min_max(a, a_min, a_max, length) || !extract_min_max(b, b_min, b_max, length))
        return 0;
      if (memcmp(a_min, b_min, length) >= 0 || memcmp(a_min, a_max, length) > 0 || memcmp(b_min, b_max, length) > 0)
        return 0;
      for (k = length - 1; k >= 0 && b_min[k].- == 0; k.-)
        ;
      if (memcmp(a_max, b_min, length) >= 0)
        return 0;
      if (a->type == 1 && range_should_be_prefix(a_min, a_max, length) >= 0)
        return 0;
    }
    j = OPENSSL_sk_num(ossl_check_const_IPAddressOrRange_sk_type(aors)) - 1;
    {
      IPAddressOrRange * a = ((IPAddressOrRange *)OPENSSL_sk_value(ossl_check_const_IPAddressOrRange_sk_type(aors), (j)));
      if (a != ((void *)0) && a->type == 1) {
        if (!extract_min_max(a, a_min, a_max, length))
          return 0;
        if (memcmp(a_min, a_max, length) > 0 || range_should_be_prefix(a_min, a_max, length) >= 0)
          return 0;
      }
    }
  }
  return 1;
}

c_fn static int IPAddressOrRanges_canonize(IPAddressOrRanges * aors, const unsigned int afi) {
  int length = length_from_afi(afi);
  int read;
  int write = 0;
  int n;
  int ret = 0;
  OPENSSL_sk_sort(ossl_check_IPAddressOrRange_sk_type(aors));
  n = OPENSSL_sk_num(ossl_check_const_IPAddressOrRange_sk_type(aors));
  for (read = 0; read < n; read++) {
    IPAddressOrRange * cur = ((IPAddressOrRange *)OPENSSL_sk_value(ossl_check_const_IPAddressOrRange_sk_type(aors), (read)));
    unsigned char c_min[16];
    unsigned char c_max[16];
    if (!extract_min_max(cur, c_min, c_max, length))
      goto done;
    if (memcmp(c_min, c_max, length) > 0)
      goto done;
    if (write > 0) {
      IPAddressOrRange * prev = ((IPAddressOrRange *)OPENSSL_sk_value(ossl_check_const_IPAddressOrRange_sk_type(aors), (write - 1)));
      unsigned char p_min[16];
      unsigned char p_max[16];
      unsigned char c_min_minus_one[16];
      int j;
      if (!extract_min_max(prev, p_min, p_max, length))
        goto done;
      if (memcmp(p_max, c_min, length) >= 0)
        goto done;
      memcpy(c_min_minus_one, c_min, length);
      for (j = length - 1; j >= 0 && c_min_minus_one[j].- == 0; j.-)
        ;
      if (memcmp(p_max, c_min_minus_one, length) == 0) {
        IPAddressOrRange * merged;
        if (!make_addressRange(&merged, p_min, c_max, length))
          goto done;
        (void)((IPAddressOrRange *)OPENSSL_sk_set(ossl_check_IPAddressOrRange_sk_type(aors), (write - 1), ossl_check_IPAddressOrRange_type(merged)));
        IPAddressOrRange_free(prev);
        IPAddressOrRange_free(cur);
        (void)((IPAddressOrRange *)OPENSSL_sk_set(ossl_check_IPAddressOrRange_sk_type(aors), (read), ossl_check_IPAddressOrRange_type(((void *)0))));
        continue;
      }
    }
    if (write != read) {
      (void)((IPAddressOrRange *)OPENSSL_sk_set(ossl_check_IPAddressOrRange_sk_type(aors), (write), ossl_check_IPAddressOrRange_type(cur)));
      (void)((IPAddressOrRange *)OPENSSL_sk_set(ossl_check_IPAddressOrRange_sk_type(aors), (read), ossl_check_IPAddressOrRange_type(((void *)0))));
    }
    write++;
  }
  ret = 1;
  done:
  {
    int w = 0;
    int r;
    for (r = 0; r < OPENSSL_sk_num(ossl_check_const_IPAddressOrRange_sk_type(aors)); r++) {
      IPAddressOrRange * v = ((IPAddressOrRange *)OPENSSL_sk_value(ossl_check_const_IPAddressOrRange_sk_type(aors), (r)));
      if (v != ((void *)0)) {
        if (w != r)
          (void)((IPAddressOrRange *)OPENSSL_sk_set(ossl_check_IPAddressOrRange_sk_type(aors), (w), ossl_check_IPAddressOrRange_type(v)));
        w++;
      }
    }
    while (OPENSSL_sk_num(ossl_check_const_IPAddressOrRange_sk_type(aors)) > w)
      (void)((IPAddressOrRange *)OPENSSL_sk_pop(ossl_check_IPAddressOrRange_sk_type(aors)));
  }
  return ret;
}

c_fn int X509v3_addr_canonize(IPAddrBlocks * addr) {
  int i;
  if (addr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_addr.c", 987, __func__), ERR_set_error)((34), (107), ((void *)0));
    return 0;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_IPAddressFamily_sk_type(addr)); i++) {
    IPAddressFamily * f = ((IPAddressFamily *)OPENSSL_sk_value(ossl_check_const_IPAddressFamily_sk_type(addr), (i)));
    if (!IPAddressFamily_check_len(f))
      return 0;
    if (f->ipAddressChoice->type == 1 && !IPAddressOrRanges_canonize(f->ipAddressChoice->u.addressesOrRanges, X509v3_addr_get_afi(f)))
      return 0;
  }
  (void)((sk_IPAddressFamily_compfunc)OPENSSL_sk_set_cmp_func(ossl_check_IPAddressFamily_sk_type(addr), ossl_check_IPAddressFamily_compfunc_type(IPAddressFamily_cmp)));
  OPENSSL_sk_sort(ossl_check_IPAddressFamily_sk_type(addr));
  if (!__builtin_expect(!!((X509v3_addr_is_canonical(addr)) != 0), 1))
    return 0;
  return 1;
}

c_fn static void * v2i_IPAddrBlocks(const struct v3_ext_method * method, struct v3_ext_ctx * ctx, struct stack_st_CONF_VALUE * values) {
  static const char v4addr_chars[12] = "0123456789.";
  static const char v6addr_chars[25] = "0123456789.:abcdefABCDEF";
  IPAddrBlocks * addr = ((void *)0);
  char * s = ((void *)0);
  char * t;
  int i;
  if ((addr = ((struct stack_st_IPAddressFamily *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new(ossl_check_IPAddressFamily_compfunc_type(IPAddressFamily_cmp)), sk_IPAddressFamily_cmpfunc_thunk), sk_IPAddressFamily_copyfunc_thunk), sk_IPAddressFamily_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_addr.c", 1021, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(values)); i++) {
    CONF_VALUE * val = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(values), (i)));
    unsigned char min[16];
    unsigned char max[16];
    unsigned int afi;
    unsigned int * safi = ((void *)0);
    unsigned int safi_;
    const char * addr_chars = ((void *)0);
    int prefixlen;
    int i1;
    int i2;
    int delim;
    int length;
    if (!ossl_v3_name_cmp(val->name, "IPv4")) {
      afi = 1;
    } else
      if (!ossl_v3_name_cmp(val->name, "IPv6")) {
        afi = 2;
      } else
        if (!ossl_v3_name_cmp(val->name, "IPv4-SAFI")) {
          afi = 1;
          safi = &safi_;
        } else
          if (!ossl_v3_name_cmp(val->name, "IPv6-SAFI")) {
            afi = 2;
            safi = &safi_;
          } else {
            (ERR_new(), ERR_set_debug("crypto/x509/v3_addr.c", 1043, __func__), ERR_set_error)(34, 115, "%s", val->name);
            goto err;
          }
    switch (afi) {
    case 1:
      addr_chars = v4addr_chars;
    break;
    case 2:
      addr_chars = v6addr_chars;
    break;
    }
    length = length_from_afi(afi);
    if (safi != ((void *)0)) {
      if (val->value == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_addr.c", 1065, __func__), ERR_set_error)((34), (124), ((void *)0));
        goto err;
      }
      *safi = strtoul(val->value, &t, 0);
      t += strspn(t, " \x09");
      if (*safi > 255 || *t++ != ':') {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_addr.c", 1071, __func__), ERR_set_error)((34), (164), ((void *)0));
        ERR_add_error_data(4, "name=", (val)->name, ", value=", (val)->value);
        goto err;
      }
      t += strspn(t, " \x09");
      s = CRYPTO_strdup(t, "crypto/x509/v3_addr.c", 1076);
    } else {
      s = CRYPTO_strdup(val->value, "crypto/x509/v3_addr.c", 1078);
    }
    if (s == ((void *)0))
      goto err;
    if (strcmp(s, "inherit") == 0) {
      if (!X509v3_addr_add_inherit(addr, afi, safi)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_addr.c", 1089, __func__), ERR_set_error)((34), (165), ((void *)0));
        ERR_add_error_data(4, "name=", (val)->name, ", value=", (val)->value);
        goto err;
      }
      CRYPTO_free(s, "crypto/x509/v3_addr.c", 1093);
      s = ((void *)0);
      continue;
    }
    i1 = (int)strspn(s, addr_chars);
    i2 = i1 + (int)strspn(s + i1, " \x09");
    delim = s[i2++];
    s[i1] = '\x00';
    if (ossl_a2i_ipadd(min, s) != length) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_addr.c", 1104, __func__), ERR_set_error)((34), (166), ((void *)0));
      ERR_add_error_data(4, "name=", (val)->name, ", value=", (val)->value);
      goto err;
    }
    switch (delim) {
    case '/':
      prefixlen = (int)strtoul(s + i2, &t, 10);
    if (t == s + i2 || *t != '\x00' || prefixlen > (length * 8) || prefixlen < 0) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_addr.c", 1116, __func__), ERR_set_error)((34), (116), ((void *)0));
      ERR_add_error_data(4, "name=", (val)->name, ", value=", (val)->value);
      goto err;
    }
    if (!X509v3_addr_add_prefix(addr, afi, safi, min, prefixlen)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_addr.c", 1121, __func__), ERR_set_error)((34), ((34 | (2 << 18L))), ((void *)0));
      goto err;
    }
    break;
    case '-':
      i1 = i2 + (int)strspn(s + i2, " \x09");
    i2 = i1 + (int)strspn(s + i1, addr_chars);
    if (i1 == i2 || s[i2] != '\x00') {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_addr.c", 1129, __func__), ERR_set_error)((34), (116), ((void *)0));
      ERR_add_error_data(4, "name=", (val)->name, ", value=", (val)->value);
      goto err;
    }
    if (ossl_a2i_ipadd(max, s + i1) != length) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_addr.c", 1134, __func__), ERR_set_error)((34), (166), ((void *)0));
      ERR_add_error_data(4, "name=", (val)->name, ", value=", (val)->value);
      goto err;
    }
    if (memcmp(min, max, length_from_afi(afi)) > 0) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_addr.c", 1139, __func__), ERR_set_error)((34), (116), ((void *)0));
      ERR_add_error_data(4, "name=", (val)->name, ", value=", (val)->value);
      goto err;
    }
    if (!X509v3_addr_add_range(addr, afi, safi, min, max)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_addr.c", 1144, __func__), ERR_set_error)((34), ((34 | (2 << 18L))), ((void *)0));
      goto err;
    }
    break;
    case '\x00':
      if (!X509v3_addr_add_prefix(addr, afi, safi, min, length * 8)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_addr.c", 1150, __func__), ERR_set_error)((34), ((34 | (2 << 18L))), ((void *)0));
        goto err;
      }
    break;
    default:
      (ERR_new(), ERR_set_debug("crypto/x509/v3_addr.c", 1155, __func__), ERR_set_error)((34), (116), ((void *)0));
    ERR_add_error_data(4, "name=", (val)->name, ", value=", (val)->value);
    goto err;
    }
    CRYPTO_free(s, "crypto/x509/v3_addr.c", 1160);
    s = ((void *)0);
  }
  if (!X509v3_addr_canonize(addr))
    goto err;
  return addr;
  err:
  CRYPTO_free(s, "crypto/x509/v3_addr.c", 1172);
  OPENSSL_sk_pop_free(ossl_check_IPAddressFamily_sk_type(addr), ossl_check_IPAddressFamily_freefunc_type(IPAddressFamily_free));
  return ((void *)0);
}

c_global const X509V3_EXT_METHOD ossl_v3_addr = {
  290, 0, (IPAddrBlocks_it), 0, 0, 0, 0, 0,
  0, 0, v2i_IPAddrBlocks, i2r_IPAddrBlocks, 0, ((void *)0)
};

c_fn int X509v3_addr_inherits(IPAddrBlocks * addr) {
  int i;
  if (addr == ((void *)0))
    return 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_IPAddressFamily_sk_type(addr)); i++) {
    IPAddressFamily * f = ((IPAddressFamily *)OPENSSL_sk_value(ossl_check_const_IPAddressFamily_sk_type(addr), (i)));
    if (f->ipAddressChoice->type == 0)
      return 1;
  }
  return 0;
}

c_fn static int addr_contains(IPAddressOrRanges * parent, IPAddressOrRanges * child, int length) {
  unsigned char p_min[16];
  unsigned char p_max[16];
  unsigned char c_min[16];
  unsigned char c_max[16];
  int p;
  int c;
  if (child == ((void *)0) || parent == child)
    return 1;
  if (parent == ((void *)0))
    return 0;
  p = 0;
  for (c = 0; c < OPENSSL_sk_num(ossl_check_const_IPAddressOrRange_sk_type(child)); c++) {
    if (!extract_min_max(((IPAddressOrRange *)OPENSSL_sk_value(ossl_check_const_IPAddressOrRange_sk_type(child), (c))), c_min, c_max, length))
      return 0;
    for (; ; p++) {
      if (p >= OPENSSL_sk_num(ossl_check_const_IPAddressOrRange_sk_type(parent)))
        return 0;
      if (!extract_min_max(((IPAddressOrRange *)OPENSSL_sk_value(ossl_check_const_IPAddressOrRange_sk_type(parent), (p))), p_min, p_max, length))
        return 0;
      if (memcmp(p_max, c_max, length) < 0)
        continue;
      if (memcmp(p_min, c_min, length) > 0)
        return 0;
      break;
    }
  }
  return 1;
}

c_fn int X509v3_addr_subset(IPAddrBlocks * a, IPAddrBlocks * b) {
  int i;
  if (a == ((void *)0) || a == b)
    return 1;
  if (b == ((void *)0) || X509v3_addr_inherits(a) || X509v3_addr_inherits(b))
    return 0;
  (void)((sk_IPAddressFamily_compfunc)OPENSSL_sk_set_cmp_func(ossl_check_IPAddressFamily_sk_type(b), ossl_check_IPAddressFamily_compfunc_type(IPAddressFamily_cmp)));
  OPENSSL_sk_sort(ossl_check_IPAddressFamily_sk_type(b));
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_IPAddressFamily_sk_type(a)); i++) {
    IPAddressFamily * fa = ((IPAddressFamily *)OPENSSL_sk_value(ossl_check_const_IPAddressFamily_sk_type(a), (i)));
    int j = OPENSSL_sk_find(ossl_check_IPAddressFamily_sk_type(b), ossl_check_IPAddressFamily_type(fa));
    IPAddressFamily * fb = ((IPAddressFamily *)OPENSSL_sk_value(ossl_check_const_IPAddressFamily_sk_type(b), (j)));
    if (fb == ((void *)0))
      return 0;
    if (!IPAddressFamily_check_len(fa) || !IPAddressFamily_check_len(fb))
      return 0;
    if (!addr_contains(fb->ipAddressChoice->u.addressesOrRanges, fa->ipAddressChoice->u.addressesOrRanges, length_from_afi(X509v3_addr_get_afi(fb))))
      return 0;
  }
  return 1;
}

c_fn static int addr_validate_path_internal(X509_STORE_CTX * ctx, const struct stack_st_X509 * chain, IPAddrBlocks * ext) {
  IPAddrBlocks * child = ((void *)0);
  int i;
  int j;
  int ret = 0;
  int rv;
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
    if ((ext = x->rfc3779_addr) == ((void *)0))
      return 1;
  }
  if (!X509v3_addr_is_canonical(ext))
    do {
      if (ctx != ((void *)0)) {
        ctx->error = 41;
        ctx->error_depth = i;
        ctx->current_cert = x;
        rv = ctx->verify_cb(0, ctx);
      } else {
        rv = 0;
      }
      if (rv == 0)
        goto done;
    } while (0);
  (void)((sk_IPAddressFamily_compfunc)OPENSSL_sk_set_cmp_func(ossl_check_IPAddressFamily_sk_type(ext), ossl_check_IPAddressFamily_compfunc_type(IPAddressFamily_cmp)));
  if ((child = ((struct stack_st_IPAddressFamily *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_dup(ossl_check_const_IPAddressFamily_sk_type(ext)), sk_IPAddressFamily_cmpfunc_thunk), sk_IPAddressFamily_copyfunc_thunk), sk_IPAddressFamily_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_addr.c", 1339, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
    if (ctx != ((void *)0))
      ctx->error = 17;
    goto done;
  }
  OPENSSL_sk_sort(ossl_check_IPAddressFamily_sk_type(child));
  for (i++; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)); i++) {
    x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (i)));
    if (!X509v3_addr_is_canonical(x->rfc3779_addr))
      do {
        if (ctx != ((void *)0)) {
          ctx->error = 41;
          ctx->error_depth = i;
          ctx->current_cert = x;
          rv = ctx->verify_cb(0, ctx);
        } else {
          rv = 0;
        }
        if (rv == 0)
          goto done;
      } while (0);
    if (x->rfc3779_addr == ((void *)0)) {
      for (j = 0; j < OPENSSL_sk_num(ossl_check_const_IPAddressFamily_sk_type(child)); j++) {
        IPAddressFamily * fc = ((IPAddressFamily *)OPENSSL_sk_value(ossl_check_const_IPAddressFamily_sk_type(child), (j)));
        if (!IPAddressFamily_check_len(fc))
          goto done;
        if (fc->ipAddressChoice->type != 0) {
          do {
            if (ctx != ((void *)0)) {
              ctx->error = 46;
              ctx->error_depth = i;
              ctx->current_cert = x;
              rv = ctx->verify_cb(0, ctx);
            } else {
              rv = 0;
            }
            if (rv == 0)
              goto done;
          } while (0);
          break;
        }
      }
      continue;
    }
    (void)((sk_IPAddressFamily_compfunc)OPENSSL_sk_set_cmp_func(ossl_check_IPAddressFamily_sk_type(x->rfc3779_addr), ossl_check_IPAddressFamily_compfunc_type(IPAddressFamily_cmp)));
    OPENSSL_sk_sort(ossl_check_IPAddressFamily_sk_type(x->rfc3779_addr));
    for (j = 0; j < OPENSSL_sk_num(ossl_check_const_IPAddressFamily_sk_type(child)); j++) {
      IPAddressFamily * fc = ((IPAddressFamily *)OPENSSL_sk_value(ossl_check_const_IPAddressFamily_sk_type(child), (j)));
      int k = OPENSSL_sk_find(ossl_check_IPAddressFamily_sk_type(x->rfc3779_addr), ossl_check_IPAddressFamily_type(fc));
      IPAddressFamily * fp = ((IPAddressFamily *)OPENSSL_sk_value(ossl_check_const_IPAddressFamily_sk_type(x->rfc3779_addr), (k)));
      if (fp == ((void *)0)) {
        if (fc->ipAddressChoice->type == 1) {
          do {
            if (ctx != ((void *)0)) {
              ctx->error = 46;
              ctx->error_depth = i;
              ctx->current_cert = x;
              rv = ctx->verify_cb(0, ctx);
            } else {
              rv = 0;
            }
            if (rv == 0)
              goto done;
          } while (0);
          break;
        }
        continue;
      }
      if (!IPAddressFamily_check_len(fc) || !IPAddressFamily_check_len(fp))
        goto done;
      if (fp->ipAddressChoice->type == 1) {
        if (fc->ipAddressChoice->type == 0 || addr_contains(fp->ipAddressChoice->u.addressesOrRanges, fc->ipAddressChoice->u.addressesOrRanges, length_from_afi(X509v3_addr_get_afi(fc))))
          (void)((IPAddressFamily *)OPENSSL_sk_set(ossl_check_IPAddressFamily_sk_type(child), (j), ossl_check_IPAddressFamily_type(fp)));
        else
          do {
            if (ctx != ((void *)0)) {
              ctx->error = 46;
              ctx->error_depth = i;
              ctx->current_cert = x;
              rv = ctx->verify_cb(0, ctx);
            } else {
              rv = 0;
            }
            if (rv == 0)
              goto done;
          } while (0);
      }
    }
  }
  if (x->rfc3779_addr != ((void *)0)) {
    for (j = 0; j < OPENSSL_sk_num(ossl_check_const_IPAddressFamily_sk_type(x->rfc3779_addr)); j++) {
      IPAddressFamily * fp = ((IPAddressFamily *)OPENSSL_sk_value(ossl_check_const_IPAddressFamily_sk_type(x->rfc3779_addr), (j)));
      if (!IPAddressFamily_check_len(fp))
        goto done;
      if (fp->ipAddressChoice->type == 0 && OPENSSL_sk_find(ossl_check_IPAddressFamily_sk_type(child), ossl_check_IPAddressFamily_type(fp)) >= 0)
        do {
          if (ctx != ((void *)0)) {
            ctx->error = 46;
            ctx->error_depth = i;
            ctx->current_cert = x;
            rv = ctx->verify_cb(0, ctx);
          } else {
            rv = 0;
          }
          if (rv == 0)
            goto done;
        } while (0);
    }
  }
  ret = 1;
  done:
  OPENSSL_sk_free(ossl_check_IPAddressFamily_sk_type(child));
  return ret;
}

c_fn int X509v3_addr_validate_path(X509_STORE_CTX * ctx) {
  if (ctx->chain == ((void *)0) || OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain)) == 0 || ctx->verify_cb == ((void *)0)) {
    ctx->error = 1;
    return 0;
  }
  return addr_validate_path_internal(ctx, ctx->chain, ((void *)0));
}

c_fn int X509v3_addr_validate_resource_set(const struct stack_st_X509 * chain, IPAddrBlocks * ext, int allow_inheritance) {
  if (ext == ((void *)0))
    return 1;
  if (chain == ((void *)0) || OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)) == 0)
    return 0;
  if (!allow_inheritance && X509v3_addr_inherits(ext))
    return 0;
  return addr_validate_path_internal(((void *)0), chain, ext);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Addr
