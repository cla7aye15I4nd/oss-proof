import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCmp.CmpAsn

open C99

c_tu_begin sourceTU "crypto/cmp/cmp_asn.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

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

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto OPENSSL_STACK * OPENSSL_sk_deep_copy(const OPENSSL_STACK * arg0, OPENSSL_sk_copyfunc c, OPENSSL_sk_freefunc f);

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

c_fwd struct DIST_POINT_st;

c_typedef struct DIST_POINT_st DIST_POINT;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct stack_st_X509_ALGOR;

c_typedef void (*sk_X509_ALGOR_freefunc)(X509_ALGOR *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_ALGOR_sk_type(struct stack_st_X509_ALGOR * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_ALGOR_freefunc_type(sk_X509_ALGOR_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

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

c_proto extern void ASN1_TYPE_free(ASN1_TYPE * a);

c_proto extern const ASN1_ITEM * ASN1_ANY_it(void);

c_fwd struct stack_st_ASN1_OBJECT;

c_typedef void (*sk_ASN1_OBJECT_freefunc)(ASN1_OBJECT *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_OBJECT_sk_type(struct stack_st_ASN1_OBJECT * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_ASN1_OBJECT_freefunc_type(sk_ASN1_OBJECT_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_fwd struct stack_st_ASN1_INTEGER;

c_proto extern ASN1_INTEGER * ASN1_INTEGER_new(void);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_fwd struct stack_st_ASN1_UTF8STRING;

c_typedef void (*sk_ASN1_UTF8STRING_freefunc)(ASN1_UTF8STRING *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_UTF8STRING_sk_type(struct stack_st_ASN1_UTF8STRING * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_ASN1_UTF8STRING_freefunc_type(sk_ASN1_UTF8STRING_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto extern void ASN1_UTF8STRING_free(ASN1_UTF8STRING * a);

c_proto extern const ASN1_ITEM * ASN1_UTF8STRING_it(void);

c_proto extern void ASN1_NULL_free(ASN1_NULL * a);

c_proto extern const ASN1_ITEM * ASN1_NULL_it(void);

c_proto extern void ASN1_GENERALIZEDTIME_free(ASN1_GENERALIZEDTIME * a);

c_proto extern const ASN1_ITEM * ASN1_GENERALIZEDTIME_it(void);

c_proto extern const ASN1_ITEM * ASN1_TIME_it(void);

c_proto extern ASN1_TIME * ASN1_TIME_dup(const ASN1_TIME * a);

c_proto int ASN1_INTEGER_get_int64(int64_t * pr, const ASN1_INTEGER * a);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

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

c_fwd struct ASN1_ADB_TABLE_st;

c_typedef struct ASN1_ADB_TABLE_st ASN1_ADB_TABLE;

c_fwd struct ASN1_ADB_st;

c_typedef struct ASN1_ADB_st ASN1_ADB;

c_struct ASN1_ADB_st {
  unsigned long flags;
  unsigned long offset;
  int (*adb_cb)(long *);
  const ASN1_ADB_TABLE * tbl;
  long tblcount;
  const ASN1_TEMPLATE * default_tt;
  const ASN1_TEMPLATE * null_tt;
};

c_struct ASN1_ADB_TABLE_st {
  long value;
  const ASN1_TEMPLATE tt;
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

c_typedef_fn int ASN1_aux_cb(int, ASN1_VALUE * *, const ASN1_ITEM *, void *);

c_typedef_fn int ASN1_aux_const_cb(int, const ASN1_VALUE * *, const ASN1_ITEM *, void *);

c_struct ASN1_AUX_st {
  void * app_data;
  int flags;
  int ref_offset;
  int ref_lock;
  ASN1_aux_cb * asn1_cb;
  int enc_offset;
  ASN1_aux_const_cb * asn1_const_cb;
};

c_typedef struct ASN1_AUX_st ASN1_AUX;

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2ln(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_fwd struct stack_st_X509;

c_typedef void (*sk_X509_freefunc)(X509 *);

c_typedef X509 * (*sk_X509_copyfunc)(const X509 *);

c_fn static inline void sk_X509_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_freefunc freefunc = (sk_X509_freefunc)freefunc_arg;
  freefunc((X509 *)ptr);
}

c_fn static inline void * sk_X509_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_copyfunc copyfunc = (sk_X509_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509 *)ptr);
}

c_fn static inline int sk_X509_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509 *const *, const X509 *const *) = (int (*)(const X509 *const *, const X509 *const *))(cmp);
  const X509 *const * at = (const X509 *const *)a;
  const X509 *const * bt = (const X509 *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_sk_type(struct stack_st_X509 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_copyfunc ossl_check_X509_copyfunc_type(sk_X509_copyfunc cpy) {
  return (OPENSSL_sk_copyfunc)cpy;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_freefunc_type(sk_X509_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_fwd struct stack_st_X509_REVOKED;

c_fwd struct stack_st_X509_CRL;

c_typedef int (*sk_X509_CRL_compfunc)(const X509_CRL *const *, const X509_CRL *const *);

c_typedef void (*sk_X509_CRL_freefunc)(X509_CRL *);

c_typedef X509_CRL * (*sk_X509_CRL_copyfunc)(const X509_CRL *);

c_fn static inline void sk_X509_CRL_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_CRL_freefunc freefunc = (sk_X509_CRL_freefunc)freefunc_arg;
  freefunc((X509_CRL *)ptr);
}

c_fn static inline void * sk_X509_CRL_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_CRL_copyfunc copyfunc = (sk_X509_CRL_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_CRL *)ptr);
}

c_fn static inline int sk_X509_CRL_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_CRL *const *, const X509_CRL *const *) = (int (*)(const X509_CRL *const *, const X509_CRL *const *))(cmp);
  const X509_CRL *const * at = (const X509_CRL *const *)a;
  const X509_CRL *const * bt = (const X509_CRL *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_CRL * ossl_check_X509_CRL_type(X509_CRL * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_CRL_sk_type(struct stack_st_X509_CRL * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_X509_CRL_compfunc_type(sk_X509_CRL_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_CRL_freefunc_type(sk_X509_CRL_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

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

c_proto extern X509 * X509_dup(const X509 * a);

c_proto extern X509_ALGOR * X509_ALGOR_dup(const X509_ALGOR * a);

c_proto extern X509_CRL * X509_CRL_dup(const X509_CRL * a);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern void X509_PUBKEY_free(X509_PUBKEY * a);

c_proto extern const ASN1_ITEM * X509_REQ_it(void);

c_proto extern const ASN1_ITEM * X509_EXTENSIONS_it(void);

c_proto extern void X509_free(X509 * a);

c_proto extern const ASN1_ITEM * X509_it(void);

c_proto extern void X509_CRL_free(X509_CRL * a);

c_proto extern const ASN1_ITEM * X509_CRL_it(void);

c_proto const X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto const ASN1_TIME * X509_CRL_get0_lastUpdate(const X509_CRL * crl);

c_proto const X509_NAME * X509_CRL_get_issuer(const X509_CRL * crl);

c_proto void * X509_get_ext_d2i(const X509 * x, int nid, int * crit, int * idx);

c_proto void * X509_CRL_get_ext_d2i(const X509_CRL * x, int nid, int * crit, int * idx);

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

c_proto int GENERAL_NAME_set1_X509_NAME(GENERAL_NAME * * tgt, const X509_NAME * src);

c_fwd struct stack_st_GENERAL_NAME;

c_typedef int (*sk_GENERAL_NAME_compfunc)(const GENERAL_NAME *const *, const GENERAL_NAME *const *);

c_typedef void (*sk_GENERAL_NAME_freefunc)(GENERAL_NAME *);

c_typedef GENERAL_NAME * (*sk_GENERAL_NAME_copyfunc)(const GENERAL_NAME *);

c_fn static inline void sk_GENERAL_NAME_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_GENERAL_NAME_freefunc freefunc = (sk_GENERAL_NAME_freefunc)freefunc_arg;
  freefunc((GENERAL_NAME *)ptr);
}

c_fn static inline void * sk_GENERAL_NAME_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_GENERAL_NAME_copyfunc copyfunc = (sk_GENERAL_NAME_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const GENERAL_NAME *)ptr);
}

c_fn static inline int sk_GENERAL_NAME_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const GENERAL_NAME *const *, const GENERAL_NAME *const *) = (int (*)(const GENERAL_NAME *const *, const GENERAL_NAME *const *))(cmp);
  const GENERAL_NAME *const * at = (const GENERAL_NAME *const *)a;
  const GENERAL_NAME *const * bt = (const GENERAL_NAME *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline GENERAL_NAME * ossl_check_GENERAL_NAME_type(GENERAL_NAME * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_GENERAL_NAME_sk_type(const struct stack_st_GENERAL_NAME * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_GENERAL_NAME_sk_type(struct stack_st_GENERAL_NAME * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_GENERAL_NAME_compfunc_type(sk_GENERAL_NAME_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_copyfunc ossl_check_GENERAL_NAME_copyfunc_type(sk_GENERAL_NAME_copyfunc cpy) {
  return (OPENSSL_sk_copyfunc)cpy;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_GENERAL_NAME_freefunc_type(sk_GENERAL_NAME_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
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

c_proto extern DIST_POINT_NAME * DIST_POINT_NAME_dup(const DIST_POINT_NAME * a);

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

c_proto extern void AUTHORITY_KEYID_free(AUTHORITY_KEYID * a);

c_proto extern void GENERAL_NAME_free(GENERAL_NAME * a);

c_proto extern const ASN1_ITEM * GENERAL_NAME_it(void);

c_proto extern GENERAL_NAME * GENERAL_NAME_dup(const GENERAL_NAME * a);

c_proto extern const ASN1_ITEM * GENERAL_NAMES_it(void);

c_proto extern void DIST_POINT_free(DIST_POINT * a);

c_proto extern const ASN1_ITEM * DIST_POINT_NAME_it(void);

c_proto extern void ISSUING_DIST_POINT_free(ISSUING_DIST_POINT * a);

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

c_proto extern void OSSL_CRMF_ENCRYPTEDVALUE_free(OSSL_CRMF_ENCRYPTEDVALUE * a);

c_proto extern const ASN1_ITEM * OSSL_CRMF_ENCRYPTEDVALUE_it(void);

c_fwd struct ossl_crmf_encryptedkey_st;

c_typedef struct ossl_crmf_encryptedkey_st OSSL_CRMF_ENCRYPTEDKEY;

c_proto extern const ASN1_ITEM * OSSL_CRMF_ENCRYPTEDKEY_it(void);

c_fwd struct stack_st_OSSL_CRMF_MSG;

c_fwd struct ossl_crmf_attributetypeandvalue_st;

c_typedef struct ossl_crmf_attributetypeandvalue_st OSSL_CRMF_ATTRIBUTETYPEANDVALUE;

c_proto void OSSL_CRMF_ATTRIBUTETYPEANDVALUE_free(OSSL_CRMF_ATTRIBUTETYPEANDVALUE * v);

c_proto extern OSSL_CRMF_ATTRIBUTETYPEANDVALUE * OSSL_CRMF_ATTRIBUTETYPEANDVALUE_dup(const OSSL_CRMF_ATTRIBUTETYPEANDVALUE * a);

c_fwd struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE;

c_typedef int (*sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_compfunc)(const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const *, const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const *);

c_typedef void (*sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc)(OSSL_CRMF_ATTRIBUTETYPEANDVALUE *);

c_typedef OSSL_CRMF_ATTRIBUTETYPEANDVALUE * (*sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_copyfunc)(const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *);

c_fn static inline void sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc freefunc = (sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc)freefunc_arg;
  freefunc((OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)ptr);
}

c_fn static inline void * sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_copyfunc copyfunc = (sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)ptr);
}

c_fn static inline int sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const *, const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const *) = (int (*)(const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const *, const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const *))(cmp);
  const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const * at = (const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const *)a;
  const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const * bt = (const OSSL_CRMF_ATTRIBUTETYPEANDVALUE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_CRMF_ATTRIBUTETYPEANDVALUE * ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_type(OSSL_CRMF_ATTRIBUTETYPEANDVALUE * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(const struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_compfunc_type(sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_type(sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_fwd struct ossl_crmf_certrequest_st;

c_typedef struct ossl_crmf_certrequest_st OSSL_CRMF_CERTREQUEST;

c_fwd struct ossl_crmf_certid_st;

c_typedef struct ossl_crmf_certid_st OSSL_CRMF_CERTID;

c_proto extern void OSSL_CRMF_CERTID_free(OSSL_CRMF_CERTID * a);

c_proto extern const ASN1_ITEM * OSSL_CRMF_CERTID_it(void);

c_fwd struct stack_st_OSSL_CRMF_CERTID;

c_fwd struct ossl_crmf_pkipublicationinfo_st;

c_typedef struct ossl_crmf_pkipublicationinfo_st OSSL_CRMF_PKIPUBLICATIONINFO;

c_proto extern void OSSL_CRMF_PKIPUBLICATIONINFO_free(OSSL_CRMF_PKIPUBLICATIONINFO * a);

c_proto extern const ASN1_ITEM * OSSL_CRMF_PKIPUBLICATIONINFO_it(void);

c_fwd struct ossl_crmf_certtemplate_st;

c_typedef struct ossl_crmf_certtemplate_st OSSL_CRMF_CERTTEMPLATE;

c_proto extern void OSSL_CRMF_CERTTEMPLATE_free(OSSL_CRMF_CERTTEMPLATE * a);

c_proto extern const ASN1_ITEM * OSSL_CRMF_CERTTEMPLATE_it(void);

c_proto extern OSSL_CRMF_CERTTEMPLATE * OSSL_CRMF_CERTTEMPLATE_dup(const OSSL_CRMF_CERTTEMPLATE * a);

c_typedef struct stack_st_OSSL_CRMF_MSG OSSL_CRMF_MSGS;

c_proto extern const ASN1_ITEM * OSSL_CRMF_MSGS_it(void);

c_typedef ASN1_BIT_STRING OSSL_CMP_PKIFAILUREINFO;

c_typedef ASN1_INTEGER OSSL_CMP_PKISTATUS;

c_proto extern const ASN1_ITEM * OSSL_CMP_PKISTATUS_it(void);

c_fwd struct ossl_cmp_pkiheader_st;

c_typedef struct ossl_cmp_pkiheader_st OSSL_CMP_PKIHEADER;

c_proto extern const ASN1_ITEM * OSSL_CMP_PKIHEADER_it(void);

c_fwd struct ossl_cmp_msg_st;

c_typedef struct ossl_cmp_msg_st OSSL_CMP_MSG;

c_proto extern const ASN1_ITEM * OSSL_CMP_MSG_it(void);

c_fwd struct ossl_cmp_certstatus_st;

c_typedef struct ossl_cmp_certstatus_st OSSL_CMP_CERTSTATUS;

c_fwd struct stack_st_OSSL_CMP_CERTSTATUS;

c_fwd struct ossl_cmp_itav_st;

c_typedef struct ossl_cmp_itav_st OSSL_CMP_ITAV;

c_fwd struct stack_st_OSSL_CMP_ITAV;

c_typedef void (*sk_OSSL_CMP_ITAV_freefunc)(OSSL_CMP_ITAV *);

c_typedef OSSL_CMP_ITAV * (*sk_OSSL_CMP_ITAV_copyfunc)(const OSSL_CMP_ITAV *);

c_fn static inline void sk_OSSL_CMP_ITAV_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_CMP_ITAV_freefunc freefunc = (sk_OSSL_CMP_ITAV_freefunc)freefunc_arg;
  freefunc((OSSL_CMP_ITAV *)ptr);
}

c_fn static inline void * sk_OSSL_CMP_ITAV_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_CMP_ITAV_copyfunc copyfunc = (sk_OSSL_CMP_ITAV_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_CMP_ITAV *)ptr);
}

c_fn static inline int sk_OSSL_CMP_ITAV_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_CMP_ITAV *const *, const OSSL_CMP_ITAV *const *) = (int (*)(const OSSL_CMP_ITAV *const *, const OSSL_CMP_ITAV *const *))(cmp);
  const OSSL_CMP_ITAV *const * at = (const OSSL_CMP_ITAV *const *)a;
  const OSSL_CMP_ITAV *const * bt = (const OSSL_CMP_ITAV *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_CMP_ITAV * ossl_check_OSSL_CMP_ITAV_type(OSSL_CMP_ITAV * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OSSL_CMP_ITAV_sk_type(struct stack_st_OSSL_CMP_ITAV * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct ossl_cmp_crlstatus_st;

c_typedef struct ossl_cmp_crlstatus_st OSSL_CMP_CRLSTATUS;

c_fwd struct stack_st_OSSL_CMP_CRLSTATUS;

c_typedef void (*sk_OSSL_CMP_CRLSTATUS_freefunc)(OSSL_CMP_CRLSTATUS *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OSSL_CMP_CRLSTATUS_sk_type(struct stack_st_OSSL_CMP_CRLSTATUS * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_OSSL_CMP_CRLSTATUS_freefunc_type(sk_OSSL_CMP_CRLSTATUS_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_typedef OSSL_CRMF_ATTRIBUTETYPEANDVALUE OSSL_CMP_ATAV;

c_typedef struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE OSSL_CMP_ATAVS;

c_proto extern const ASN1_ITEM * OSSL_CMP_ATAVS_it(void);

c_fwd struct ossl_cmp_revrepcontent_st;

c_typedef struct ossl_cmp_revrepcontent_st OSSL_CMP_REVREPCONTENT;

c_fwd struct ossl_cmp_pkisi_st;

c_typedef struct ossl_cmp_pkisi_st OSSL_CMP_PKISI;

c_proto extern const ASN1_ITEM * OSSL_CMP_PKISI_it(void);

c_fwd struct stack_st_OSSL_CMP_PKISI;

c_fwd struct ossl_cmp_certrepmessage_st;

c_typedef struct ossl_cmp_certrepmessage_st OSSL_CMP_CERTREPMESSAGE;

c_fwd struct ossl_cmp_pollrep_st;

c_typedef struct ossl_cmp_pollrep_st OSSL_CMP_POLLREP;

c_fwd struct stack_st_OSSL_CMP_POLLREP;

c_typedef struct stack_st_OSSL_CMP_POLLREP OSSL_CMP_POLLREPCONTENT;

c_fwd struct ossl_cmp_certresponse_st;

c_typedef struct ossl_cmp_certresponse_st OSSL_CMP_CERTRESPONSE;

c_fwd struct stack_st_OSSL_CMP_CERTRESPONSE;

c_typedef struct stack_st_ASN1_UTF8STRING OSSL_CMP_PKIFREETEXT;

c_proto void OSSL_CMP_ITAV_set0(OSSL_CMP_ITAV * itav, ASN1_OBJECT * type, ASN1_TYPE * value);

c_proto void OSSL_CMP_ITAV_free(OSSL_CMP_ITAV * itav);

c_proto OSSL_CMP_CRLSTATUS * OSSL_CMP_CRLSTATUS_new1(const DIST_POINT_NAME * dpn, const GENERAL_NAMES * issuer, const ASN1_TIME * thisUpdate);

c_proto void OSSL_CMP_CRLSTATUS_free(OSSL_CMP_CRLSTATUS * crlstatus);

c_proto OSSL_CMP_ATAV * OSSL_CMP_ATAV_create(ASN1_OBJECT * type, ASN1_TYPE * value);

c_proto void OSSL_CMP_ATAV_set0(OSSL_CMP_ATAV * itav, ASN1_OBJECT * type, ASN1_TYPE * value);

c_proto ASN1_OBJECT * OSSL_CMP_ATAV_get0_type(const OSSL_CMP_ATAV * itav);

c_proto int OSSL_CMP_ATAV_push1(OSSL_CMP_ATAVS * * sk_p, const OSSL_CMP_ATAV * atav);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_struct ossl_cmp_revanncontent_st {
  ASN1_INTEGER * status;
  OSSL_CRMF_CERTID * certId;
  ASN1_GENERALIZEDTIME * willBeRevokedAt;
  ASN1_GENERALIZEDTIME * badSinceDate;
  X509_EXTENSIONS * crlDetails;
};

c_typedef struct ossl_cmp_revanncontent_st OSSL_CMP_REVANNCONTENT;

c_proto extern const ASN1_ITEM * OSSL_CMP_REVANNCONTENT_it(void);

c_struct ossl_cmp_challenge_st {
  X509_ALGOR * owf;
  ASN1_OCTET_STRING * witness;
  ASN1_OCTET_STRING * challenge;
};

c_typedef struct ossl_cmp_challenge_st OSSL_CMP_CHALLENGE;

c_proto extern const ASN1_ITEM * OSSL_CMP_CHALLENGE_it(void);

c_struct ossl_cmp_cakeyupdanncontent_st {
  X509 * oldWithNew;
  X509 * newWithOld;
  X509 * newWithNew;
};

c_typedef struct ossl_cmp_cakeyupdanncontent_st OSSL_CMP_CAKEYUPDANNCONTENT;

c_proto extern void OSSL_CMP_CAKEYUPDANNCONTENT_free(OSSL_CMP_CAKEYUPDANNCONTENT * a);

c_proto extern const ASN1_ITEM * OSSL_CMP_CAKEYUPDANNCONTENT_it(void);

c_fwd struct ossl_cmp_rootcakeyupdate_st;

c_typedef struct ossl_cmp_rootcakeyupdate_st OSSL_CMP_ROOTCAKEYUPDATE;

c_proto extern OSSL_CMP_ROOTCAKEYUPDATE * OSSL_CMP_ROOTCAKEYUPDATE_new(void);

c_proto extern void OSSL_CMP_ROOTCAKEYUPDATE_free(OSSL_CMP_ROOTCAKEYUPDATE * a);

c_proto extern const ASN1_ITEM * OSSL_CMP_ROOTCAKEYUPDATE_it(void);

c_fwd struct ossl_cmp_certreqtemplate_st;

c_typedef struct ossl_cmp_certreqtemplate_st OSSL_CMP_CERTREQTEMPLATE;

c_proto extern OSSL_CMP_CERTREQTEMPLATE * OSSL_CMP_CERTREQTEMPLATE_new(void);

c_proto extern void OSSL_CMP_CERTREQTEMPLATE_free(OSSL_CMP_CERTREQTEMPLATE * a);

c_proto extern const ASN1_ITEM * OSSL_CMP_CERTREQTEMPLATE_it(void);

c_struct ossl_cmp_crlsource_st {
  int type;
  union {
    DIST_POINT_NAME * dpn;
    GENERAL_NAMES * issuer;
  } value;
};

c_typedef struct ossl_cmp_crlsource_st OSSL_CMP_CRLSOURCE;

c_proto extern const ASN1_ITEM * OSSL_CMP_CRLSOURCE_it(void);

c_struct ossl_cmp_crlstatus_st {
  OSSL_CMP_CRLSOURCE * source;
  ASN1_TIME * thisUpdate;
};

c_proto extern OSSL_CMP_CRLSTATUS * OSSL_CMP_CRLSTATUS_new(void);

c_proto extern const ASN1_ITEM * OSSL_CMP_CRLSTATUS_it(void);

c_fwd struct stack_st_OSSL_CMP_MSG;

c_typedef struct stack_st_OSSL_CMP_MSG OSSL_CMP_MSGS;

c_proto extern const ASN1_ITEM * OSSL_CMP_MSGS_it(void);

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

c_proto extern OSSL_CMP_ITAV * OSSL_CMP_ITAV_new(void);

c_proto extern const ASN1_ITEM * OSSL_CMP_ITAV_it(void);

c_struct ossl_cmp_certorenccert_st {
  int type;
  union {
    X509 * certificate;
    OSSL_CRMF_ENCRYPTEDKEY * encryptedCert;
  } value;
};

c_typedef struct ossl_cmp_certorenccert_st OSSL_CMP_CERTORENCCERT;

c_proto extern const ASN1_ITEM * OSSL_CMP_CERTORENCCERT_it(void);

c_struct ossl_cmp_certifiedkeypair_st {
  OSSL_CMP_CERTORENCCERT * certOrEncCert;
  OSSL_CRMF_ENCRYPTEDKEY * privateKey;
  OSSL_CRMF_PKIPUBLICATIONINFO * publicationInfo;
};

c_typedef struct ossl_cmp_certifiedkeypair_st OSSL_CMP_CERTIFIEDKEYPAIR;

c_proto extern const ASN1_ITEM * OSSL_CMP_CERTIFIEDKEYPAIR_it(void);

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

c_proto extern const ASN1_ITEM * OSSL_CMP_REVDETAILS_it(void);

c_fwd struct stack_st_OSSL_CMP_REVDETAILS;

c_struct ossl_cmp_revrepcontent_st {
  struct stack_st_OSSL_CMP_PKISI * status;
  struct stack_st_OSSL_CRMF_CERTID * revCerts;
  struct stack_st_X509_CRL * crls;
};

c_proto extern const ASN1_ITEM * OSSL_CMP_REVREPCONTENT_it(void);

c_fwd struct stack_st_OSSL_CMP_CERTIFIEDKEYPAIR;

c_struct ossl_cmp_keyrecrepcontent_st {
  OSSL_CMP_PKISI * status;
  X509 * newSigCert;
  struct stack_st_X509 * caCerts;
  struct stack_st_OSSL_CMP_CERTIFIEDKEYPAIR * keyPairHist;
};

c_typedef struct ossl_cmp_keyrecrepcontent_st OSSL_CMP_KEYRECREPCONTENT;

c_proto extern const ASN1_ITEM * OSSL_CMP_KEYRECREPCONTENT_it(void);

c_struct ossl_cmp_errormsgcontent_st {
  OSSL_CMP_PKISI * pKIStatusInfo;
  ASN1_INTEGER * errorCode;
  OSSL_CMP_PKIFREETEXT * errorDetails;
};

c_typedef struct ossl_cmp_errormsgcontent_st OSSL_CMP_ERRORMSGCONTENT;

c_proto extern const ASN1_ITEM * OSSL_CMP_ERRORMSGCONTENT_it(void);

c_struct ossl_cmp_certstatus_st {
  ASN1_OCTET_STRING * certHash;
  ASN1_INTEGER * certReqId;
  OSSL_CMP_PKISI * statusInfo;
  X509_ALGOR * hashAlg;
};

c_proto extern const ASN1_ITEM * OSSL_CMP_CERTSTATUS_it(void);

c_typedef struct stack_st_OSSL_CMP_CERTSTATUS OSSL_CMP_CERTCONFIRMCONTENT;

c_proto extern const ASN1_ITEM * OSSL_CMP_CERTCONFIRMCONTENT_it(void);

c_struct ossl_cmp_certresponse_st {
  ASN1_INTEGER * certReqId;
  OSSL_CMP_PKISI * status;
  OSSL_CMP_CERTIFIEDKEYPAIR * certifiedKeyPair;
  ASN1_OCTET_STRING * rspInfo;
};

c_proto extern const ASN1_ITEM * OSSL_CMP_CERTRESPONSE_it(void);

c_struct ossl_cmp_certrepmessage_st {
  struct stack_st_X509 * caPubs;
  struct stack_st_OSSL_CMP_CERTRESPONSE * response;
};

c_proto extern const ASN1_ITEM * OSSL_CMP_CERTREPMESSAGE_it(void);

c_struct ossl_cmp_pollreq_st {
  ASN1_INTEGER * certReqId;
};

c_typedef struct ossl_cmp_pollreq_st OSSL_CMP_POLLREQ;

c_proto extern const ASN1_ITEM * OSSL_CMP_POLLREQ_it(void);

c_fwd struct stack_st_OSSL_CMP_POLLREQ;

c_typedef struct stack_st_OSSL_CMP_POLLREQ OSSL_CMP_POLLREQCONTENT;

c_proto extern const ASN1_ITEM * OSSL_CMP_POLLREQCONTENT_it(void);

c_struct ossl_cmp_pollrep_st {
  ASN1_INTEGER * certReqId;
  ASN1_INTEGER * checkAfter;
  OSSL_CMP_PKIFREETEXT * reason;
};

c_proto extern const ASN1_ITEM * OSSL_CMP_POLLREP_it(void);

c_proto extern const ASN1_ITEM * OSSL_CMP_POLLREPCONTENT_it(void);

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

c_proto extern const ASN1_ITEM * OSSL_CMP_POPODECKEYCHALLCONTENT_it(void);

c_typedef struct stack_st_ASN1_INTEGER OSSL_CMP_POPODECKEYRESPCONTENT;

c_proto extern const ASN1_ITEM * OSSL_CMP_POPODECKEYRESPCONTENT_it(void);

c_typedef struct stack_st_OSSL_CMP_REVDETAILS OSSL_CMP_REVREQCONTENT;

c_proto extern const ASN1_ITEM * OSSL_CMP_REVREQCONTENT_it(void);

c_typedef struct stack_st_X509_CRL OSSL_CMP_CRLANNCONTENT;

c_proto extern const ASN1_ITEM * OSSL_CMP_CRLANNCONTENT_it(void);

c_typedef struct stack_st_OSSL_CMP_ITAV OSSL_CMP_GENMSGCONTENT;

c_proto extern const ASN1_ITEM * OSSL_CMP_GENMSGCONTENT_it(void);

c_typedef struct stack_st_OSSL_CMP_ITAV OSSL_CMP_GENREPCONTENT;

c_proto extern const ASN1_ITEM * OSSL_CMP_GENREPCONTENT_it(void);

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

c_proto extern const ASN1_ITEM * OSSL_CMP_PKIBODY_it(void);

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

c_struct ossl_cmp_rootcakeyupdate_st {
  X509 * newWithNew;
  X509 * newWithOld;
  X509 * oldWithNew;
};

c_struct ossl_cmp_certreqtemplate_st {
  OSSL_CRMF_CERTTEMPLATE * certTemplate;
  OSSL_CMP_ATAVS * keySpec;
};

c_proto int ossl_cmp_msg_set0_libctx(OSSL_CMP_MSG * msg, OSSL_LIB_CTX * libctx, const char * propq);

c_struct ossl_crmf_attributetypeandvalue_st {
  ASN1_OBJECT * type;
  union {
    ASN1_UTF8STRING * regToken;
    ASN1_UTF8STRING * authenticator;
    OSSL_CRMF_PKIPUBLICATIONINFO * pkiPublicationInfo;
    OSSL_CRMF_CERTID * oldCertID;
    X509_PUBKEY * protocolEncrKey;
    X509_ALGOR * algId;
    ASN1_INTEGER * rsaKeyLen;
    ASN1_UTF8STRING * utf8Pairs;
    OSSL_CRMF_CERTREQUEST * certReq;
    ASN1_TYPE * other;
  } value;
};

c_proto extern OSSL_CRMF_ATTRIBUTETYPEANDVALUE * OSSL_CRMF_ATTRIBUTETYPEANDVALUE_new(void);

c_proto extern const ASN1_ITEM * OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it(void);

c_global static const ASN1_TEMPLATE OSSL_CMP_REVANNCONTENT_seq_tt[5] = { { (0), (0), __builtin_offsetof(OSSL_CMP_REVANNCONTENT, status), "status", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(OSSL_CMP_REVANNCONTENT, certId), "certId", (OSSL_CRMF_CERTID_it) }, { (0), (0), __builtin_offsetof(OSSL_CMP_REVANNCONTENT, willBeRevokedAt), "willBeRevokedAt", (ASN1_GENERALIZEDTIME_it) }, { (0), (0), __builtin_offsetof(OSSL_CMP_REVANNCONTENT, badSinceDate), "badSinceDate", (ASN1_GENERALIZEDTIME_it) }, { ((1)), (0), __builtin_offsetof(OSSL_CMP_REVANNCONTENT, crlDetails), "crlDetails", (X509_EXTENSIONS_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_REVANNCONTENT_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_REVANNCONTENT_seq_tt, (sizeof((OSSL_CMP_REVANNCONTENT_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_REVANNCONTENT)), "OSSL_CMP_REVANNCONTENT" };
  return &local_it;
}

c_fn OSSL_CMP_REVANNCONTENT * d2i_OSSL_CMP_REVANNCONTENT(OSSL_CMP_REVANNCONTENT * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_REVANNCONTENT *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_REVANNCONTENT_it()));
}

c_fn int i2d_OSSL_CMP_REVANNCONTENT(const OSSL_CMP_REVANNCONTENT * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_REVANNCONTENT_it()));
}

c_fn OSSL_CMP_REVANNCONTENT * OSSL_CMP_REVANNCONTENT_new(void) {
  return (OSSL_CMP_REVANNCONTENT *)ASN1_item_new((OSSL_CMP_REVANNCONTENT_it()));
}

c_fn void OSSL_CMP_REVANNCONTENT_free(OSSL_CMP_REVANNCONTENT * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_REVANNCONTENT_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_CHALLENGE_seq_tt[3] = { { ((1)), (0), __builtin_offsetof(OSSL_CMP_CHALLENGE, owf), "owf", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(OSSL_CMP_CHALLENGE, witness), "witness", (ASN1_OCTET_STRING_it) }, { (0), (0), __builtin_offsetof(OSSL_CMP_CHALLENGE, challenge), "challenge", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_CHALLENGE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_CHALLENGE_seq_tt, (sizeof((OSSL_CMP_CHALLENGE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_CHALLENGE)), "OSSL_CMP_CHALLENGE" };
  return &local_it;
}

c_fn OSSL_CMP_CHALLENGE * d2i_OSSL_CMP_CHALLENGE(OSSL_CMP_CHALLENGE * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_CHALLENGE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_CHALLENGE_it()));
}

c_fn int i2d_OSSL_CMP_CHALLENGE(const OSSL_CMP_CHALLENGE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_CHALLENGE_it()));
}

c_fn OSSL_CMP_CHALLENGE * OSSL_CMP_CHALLENGE_new(void) {
  return (OSSL_CMP_CHALLENGE *)ASN1_item_new((OSSL_CMP_CHALLENGE_it()));
}

c_fn void OSSL_CMP_CHALLENGE_free(OSSL_CMP_CHALLENGE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_CHALLENGE_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_POPODECKEYCHALLCONTENT_item_tt = { ((2 << 1)), (0), 0, "OSSL_CMP_POPODECKEYCHALLCONTENT", (OSSL_CMP_CHALLENGE_it) };

c_fn const ASN1_ITEM * OSSL_CMP_POPODECKEYCHALLCONTENT_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &OSSL_CMP_POPODECKEYCHALLCONTENT_item_tt, 0, ((void *)0), 0, "OSSL_CMP_POPODECKEYCHALLCONTENT" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_CMP_POPODECKEYRESPCONTENT_item_tt = { ((2 << 1)), (0), 0, "OSSL_CMP_POPODECKEYRESPCONTENT", (ASN1_INTEGER_it) };

c_fn const ASN1_ITEM * OSSL_CMP_POPODECKEYRESPCONTENT_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &OSSL_CMP_POPODECKEYRESPCONTENT_item_tt, 0, ((void *)0), 0, "OSSL_CMP_POPODECKEYRESPCONTENT" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_CMP_CAKEYUPDANNCONTENT_seq_tt[3] = { { (0), (0), __builtin_offsetof(OSSL_CMP_CAKEYUPDANNCONTENT, oldWithNew), "oldWithNew", (X509_it) }, { (0), (0), __builtin_offsetof(OSSL_CMP_CAKEYUPDANNCONTENT, newWithOld), "newWithOld", (X509_it) }, { (0), (0), __builtin_offsetof(OSSL_CMP_CAKEYUPDANNCONTENT, newWithNew), "newWithNew", (X509_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_CAKEYUPDANNCONTENT_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_CAKEYUPDANNCONTENT_seq_tt, (sizeof((OSSL_CMP_CAKEYUPDANNCONTENT_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_CAKEYUPDANNCONTENT)), "OSSL_CMP_CAKEYUPDANNCONTENT" };
  return &local_it;
}

c_fn OSSL_CMP_CAKEYUPDANNCONTENT * d2i_OSSL_CMP_CAKEYUPDANNCONTENT(OSSL_CMP_CAKEYUPDANNCONTENT * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_CAKEYUPDANNCONTENT *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_CAKEYUPDANNCONTENT_it()));
}

c_fn int i2d_OSSL_CMP_CAKEYUPDANNCONTENT(const OSSL_CMP_CAKEYUPDANNCONTENT * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_CAKEYUPDANNCONTENT_it()));
}

c_fn OSSL_CMP_CAKEYUPDANNCONTENT * OSSL_CMP_CAKEYUPDANNCONTENT_new(void) {
  return (OSSL_CMP_CAKEYUPDANNCONTENT *)ASN1_item_new((OSSL_CMP_CAKEYUPDANNCONTENT_it()));
}

c_fn void OSSL_CMP_CAKEYUPDANNCONTENT_free(OSSL_CMP_CAKEYUPDANNCONTENT * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_CAKEYUPDANNCONTENT_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_ERRORMSGCONTENT_seq_tt[3] = { { (0), (0), __builtin_offsetof(OSSL_CMP_ERRORMSGCONTENT, pKIStatusInfo), "pKIStatusInfo", (OSSL_CMP_PKISI_it) }, { ((1)), (0), __builtin_offsetof(OSSL_CMP_ERRORMSGCONTENT, errorCode), "errorCode", (ASN1_INTEGER_it) }, { ((2 << 1) | (1)), (0), __builtin_offsetof(OSSL_CMP_ERRORMSGCONTENT, errorDetails), "errorDetails", (ASN1_UTF8STRING_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_ERRORMSGCONTENT_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_ERRORMSGCONTENT_seq_tt, (sizeof((OSSL_CMP_ERRORMSGCONTENT_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_ERRORMSGCONTENT)), "OSSL_CMP_ERRORMSGCONTENT" };
  return &local_it;
}

c_fn OSSL_CMP_ERRORMSGCONTENT * d2i_OSSL_CMP_ERRORMSGCONTENT(OSSL_CMP_ERRORMSGCONTENT * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_ERRORMSGCONTENT *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_ERRORMSGCONTENT_it()));
}

c_fn int i2d_OSSL_CMP_ERRORMSGCONTENT(const OSSL_CMP_ERRORMSGCONTENT * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_ERRORMSGCONTENT_it()));
}

c_fn OSSL_CMP_ERRORMSGCONTENT * OSSL_CMP_ERRORMSGCONTENT_new(void) {
  return (OSSL_CMP_ERRORMSGCONTENT *)ASN1_item_new((OSSL_CMP_ERRORMSGCONTENT_it()));
}

c_fn void OSSL_CMP_ERRORMSGCONTENT_free(OSSL_CMP_ERRORMSGCONTENT * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_ERRORMSGCONTENT_it()));
}

c_global static const ASN1_TEMPLATE infotypeandvalue_default_tt = { ((1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.other), "infoValue.other", (ASN1_ANY_it) };

c_global static const ASN1_ADB_TABLE OSSL_CMP_ITAV_adbtbl[21] = {
  { 298, { ((1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.caProtEncCert), "infoValue.caProtEncCert", (X509_it) } }, { 299, { ((2 << 1) | (1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.signKeyPairTypes), "infoValue.signKeyPairTypes", (X509_ALGOR_it) } }, { 300, { ((2 << 1) | (1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.encKeyPairTypes), "infoValue.encKeyPairTypes", (X509_ALGOR_it) } }, { 301, { ((1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.preferredSymmAlg), "infoValue.preferredSymmAlg", (X509_ALGOR_it) } }, { 302, { ((1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.caKeyUpdateInfo), "infoValue.caKeyUpdateInfo", (OSSL_CMP_CAKEYUPDANNCONTENT_it) } }, { 303, { ((1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.currentCRL), "infoValue.currentCRL", (X509_CRL_it) } }, { 304, { ((2 << 1) | (1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.unsupportedOIDs), "infoValue.unsupportedOIDs", (ASN1_OBJECT_it) } }, { 307, { ((1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.keyPairParamReq), "infoValue.keyPairParamReq", (ASN1_OBJECT_it) } },
  { 308, { ((1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.keyPairParamRep), "infoValue.keyPairParamRep", (X509_ALGOR_it) } }, { 309, { ((1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.revPassphrase), "infoValue.revPassphrase", (OSSL_CRMF_ENCRYPTEDVALUE_it) } }, { 310, { ((1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.implicitConfirm), "infoValue.implicitConfirm", (ASN1_NULL_it) } }, { 311, { ((1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.confirmWaitTime), "infoValue.confirmWaitTime", (ASN1_GENERALIZEDTIME_it) } }, { 312, { ((1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.origPKIMessage), "infoValue.origPKIMessage", (OSSL_CMP_MSGS_it) } }, { 784, { ((2 << 1) | (1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.suppLangTagsValue), "infoValue.suppLangTagsValue", (ASN1_UTF8STRING_it) } }, { 1223, { ((2 << 1) | (1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.caCerts), "infoValue.caCerts", (X509_it) } }, { 1254, { ((1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.rootCaCert), "infoValue.rootCaCert", (X509_it) } },
  { 1224, { ((1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.rootCaKeyUpdate), "infoValue.rootCaKeyUpdate", (OSSL_CMP_ROOTCAKEYUPDATE_it) } }, { 1225, { ((1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.certReqTemplate), "infoValue.certReqTemplate", (OSSL_CMP_CERTREQTEMPLATE_it) } }, { 1255, { ((2 << 1) | (1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.certProfile), "infoValue.certProfile", (ASN1_UTF8STRING_it) } }, { 1256, { ((2 << 1) | (1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.crlStatusList), "infoValue.crlStatusList", (OSSL_CMP_CRLSTATUS_it) } }, { 1257, { ((2 << 1) | (1)), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoValue.crls), "infoValue.crls", (X509_CRL_it) } }
};

c_fn static const ASN1_ITEM * OSSL_CMP_ITAV_adb(void) {
  static const ASN1_ADB internal_adb = { 0, __builtin_offsetof(OSSL_CMP_ITAV, infoType), 0, OSSL_CMP_ITAV_adbtbl, (sizeof((OSSL_CMP_ITAV_adbtbl))) / (sizeof(ASN1_ADB_TABLE)), &infotypeandvalue_default_tt, ((void *)0) };
  return (const ASN1_ITEM *)&internal_adb;
}

c_proto void dummy_function(void);

c_global static const ASN1_TEMPLATE OSSL_CMP_ITAV_seq_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_CMP_ITAV, infoType), "infoType", (ASN1_OBJECT_it) }, { (1 << 8), -1, 0, "OSSL_CMP_ITAV", OSSL_CMP_ITAV_adb } };

c_fn const ASN1_ITEM * OSSL_CMP_ITAV_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_ITAV_seq_tt, (sizeof((OSSL_CMP_ITAV_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_ITAV)), "OSSL_CMP_ITAV" };
  return &local_it;
}

c_fn OSSL_CMP_ITAV * d2i_OSSL_CMP_ITAV(OSSL_CMP_ITAV * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_ITAV *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_ITAV_it()));
}

c_fn int i2d_OSSL_CMP_ITAV(const OSSL_CMP_ITAV * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_ITAV_it()));
}

c_fn OSSL_CMP_ITAV * OSSL_CMP_ITAV_new(void) {
  return (OSSL_CMP_ITAV *)ASN1_item_new((OSSL_CMP_ITAV_it()));
}

c_fn void OSSL_CMP_ITAV_free(OSSL_CMP_ITAV * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_ITAV_it()));
}

c_fn OSSL_CMP_ITAV * OSSL_CMP_ITAV_dup(const OSSL_CMP_ITAV * x) {
  return ASN1_item_dup((OSSL_CMP_ITAV_it()), x);
}

c_global static const ASN1_TEMPLATE OSSL_CMP_ROOTCAKEYUPDATE_seq_tt[3] = { { (0), (0), __builtin_offsetof(OSSL_CMP_ROOTCAKEYUPDATE, newWithNew), "newWithNew", (X509_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OSSL_CMP_ROOTCAKEYUPDATE, newWithOld), "newWithOld", (X509_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(OSSL_CMP_ROOTCAKEYUPDATE, oldWithNew), "oldWithNew", (X509_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_ROOTCAKEYUPDATE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_ROOTCAKEYUPDATE_seq_tt, (sizeof((OSSL_CMP_ROOTCAKEYUPDATE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_ROOTCAKEYUPDATE)), "OSSL_CMP_ROOTCAKEYUPDATE" };
  return &local_it;
}

c_fn OSSL_CMP_ROOTCAKEYUPDATE * d2i_OSSL_CMP_ROOTCAKEYUPDATE(OSSL_CMP_ROOTCAKEYUPDATE * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_ROOTCAKEYUPDATE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_ROOTCAKEYUPDATE_it()));
}

c_fn int i2d_OSSL_CMP_ROOTCAKEYUPDATE(const OSSL_CMP_ROOTCAKEYUPDATE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_ROOTCAKEYUPDATE_it()));
}

c_fn OSSL_CMP_ROOTCAKEYUPDATE * OSSL_CMP_ROOTCAKEYUPDATE_new(void) {
  return (OSSL_CMP_ROOTCAKEYUPDATE *)ASN1_item_new((OSSL_CMP_ROOTCAKEYUPDATE_it()));
}

c_fn void OSSL_CMP_ROOTCAKEYUPDATE_free(OSSL_CMP_ROOTCAKEYUPDATE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_ROOTCAKEYUPDATE_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_ATAVS_item_tt = { ((2 << 1)), (0), 0, "OSSL_CMP_ATAVS", (OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it) };

c_fn const ASN1_ITEM * OSSL_CMP_ATAVS_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &OSSL_CMP_ATAVS_item_tt, 0, ((void *)0), 0, "OSSL_CMP_ATAVS" };
  return &local_it;
}

c_fn OSSL_CMP_ATAVS * d2i_OSSL_CMP_ATAVS(OSSL_CMP_ATAVS * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_ATAVS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_ATAVS_it()));
}

c_fn int i2d_OSSL_CMP_ATAVS(const OSSL_CMP_ATAVS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_ATAVS_it()));
}

c_fn OSSL_CMP_ATAVS * OSSL_CMP_ATAVS_new(void) {
  return (OSSL_CMP_ATAVS *)ASN1_item_new((OSSL_CMP_ATAVS_it()));
}

c_fn void OSSL_CMP_ATAVS_free(OSSL_CMP_ATAVS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_ATAVS_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_CERTREQTEMPLATE_seq_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_CMP_CERTREQTEMPLATE, certTemplate), "certTemplate", (OSSL_CRMF_CERTTEMPLATE_it) }, { ((2 << 1) | (1)), (0), __builtin_offsetof(OSSL_CMP_CERTREQTEMPLATE, keySpec), "keySpec", (OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_CERTREQTEMPLATE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_CERTREQTEMPLATE_seq_tt, (sizeof((OSSL_CMP_CERTREQTEMPLATE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_CERTREQTEMPLATE)), "OSSL_CMP_CERTREQTEMPLATE" };
  return &local_it;
}

c_fn OSSL_CMP_CERTREQTEMPLATE * d2i_OSSL_CMP_CERTREQTEMPLATE(OSSL_CMP_CERTREQTEMPLATE * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_CERTREQTEMPLATE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_CERTREQTEMPLATE_it()));
}

c_fn int i2d_OSSL_CMP_CERTREQTEMPLATE(const OSSL_CMP_CERTREQTEMPLATE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_CERTREQTEMPLATE_it()));
}

c_fn OSSL_CMP_CERTREQTEMPLATE * OSSL_CMP_CERTREQTEMPLATE_new(void) {
  return (OSSL_CMP_CERTREQTEMPLATE *)ASN1_item_new((OSSL_CMP_CERTREQTEMPLATE_it()));
}

c_fn void OSSL_CMP_CERTREQTEMPLATE_free(OSSL_CMP_CERTREQTEMPLATE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_CERTREQTEMPLATE_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_CRLSOURCE_ch_tt[2] = { { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(OSSL_CMP_CRLSOURCE, value.dpn), "value.dpn", (DIST_POINT_NAME_it) }, { (((2 << 3) | (2 << 6)) | (0)), (1), __builtin_offsetof(OSSL_CMP_CRLSOURCE, value.issuer), "value.issuer", (GENERAL_NAMES_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_CRLSOURCE_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OSSL_CMP_CRLSOURCE, type), OSSL_CMP_CRLSOURCE_ch_tt, (sizeof((OSSL_CMP_CRLSOURCE_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_CRLSOURCE)), "OSSL_CMP_CRLSOURCE" };
  return &local_it;
}

c_fn OSSL_CMP_CRLSOURCE * d2i_OSSL_CMP_CRLSOURCE(OSSL_CMP_CRLSOURCE * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_CRLSOURCE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_CRLSOURCE_it()));
}

c_fn int i2d_OSSL_CMP_CRLSOURCE(const OSSL_CMP_CRLSOURCE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_CRLSOURCE_it()));
}

c_fn OSSL_CMP_CRLSOURCE * OSSL_CMP_CRLSOURCE_new(void) {
  return (OSSL_CMP_CRLSOURCE *)ASN1_item_new((OSSL_CMP_CRLSOURCE_it()));
}

c_fn void OSSL_CMP_CRLSOURCE_free(OSSL_CMP_CRLSOURCE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_CRLSOURCE_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_CRLSTATUS_seq_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_CMP_CRLSTATUS, source), "source", (OSSL_CMP_CRLSOURCE_it) }, { ((1)), (0), __builtin_offsetof(OSSL_CMP_CRLSTATUS, thisUpdate), "thisUpdate", (ASN1_TIME_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_CRLSTATUS_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_CRLSTATUS_seq_tt, (sizeof((OSSL_CMP_CRLSTATUS_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_CRLSTATUS)), "OSSL_CMP_CRLSTATUS" };
  return &local_it;
}

c_fn OSSL_CMP_CRLSTATUS * d2i_OSSL_CMP_CRLSTATUS(OSSL_CMP_CRLSTATUS * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_CRLSTATUS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_CRLSTATUS_it()));
}

c_fn int i2d_OSSL_CMP_CRLSTATUS(const OSSL_CMP_CRLSTATUS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_CRLSTATUS_it()));
}

c_fn OSSL_CMP_CRLSTATUS * OSSL_CMP_CRLSTATUS_new(void) {
  return (OSSL_CMP_CRLSTATUS *)ASN1_item_new((OSSL_CMP_CRLSTATUS_it()));
}

c_fn void OSSL_CMP_CRLSTATUS_free(OSSL_CMP_CRLSTATUS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_CRLSTATUS_it()));
}

c_fn OSSL_CMP_ITAV * OSSL_CMP_ITAV_create(ASN1_OBJECT * type, ASN1_TYPE * value) {
  OSSL_CMP_ITAV * itav;
  if (type == ((void *)0) || (itav = OSSL_CMP_ITAV_new()) == ((void *)0))
    return ((void *)0);
  OSSL_CMP_ITAV_set0(itav, type, value);
  return itav;
}

c_fn static int cmp_itav_is_typed(const ASN1_OBJECT * obj) {
  switch (OBJ_obj2nid(obj)) {
  case 298:
  case 299:
  case 300:
  case 301:
  case 302:
  case 303:
  case 304:
  case 307:
  case 308:
  case 309:
  case 310:
  case 311:
  case 312:
  case 784:
  case 1223:
  case 1254:
  case 1224:
  case 1225:
  case 1255:
  case 1256:
  case 1257:
    return 1;
  default:
    return 0;
  }
}

c_fn static void cmp_itav_free_value(OSSL_CMP_ITAV * itav) {
  if (itav->infoValue.other == ((void *)0))
    return;
  switch (OBJ_obj2nid(itav->infoType)) {
  case 298:
  case 1254:
    X509_free(itav->infoValue.rootCaCert);
  break;
  case 299:
  case 300:
    OPENSSL_sk_pop_free(ossl_check_X509_ALGOR_sk_type(itav->infoValue.signKeyPairTypes), ossl_check_X509_ALGOR_freefunc_type(X509_ALGOR_free));
  break;
  case 301:
  case 308:
    X509_ALGOR_free(itav->infoValue.preferredSymmAlg);
  break;
  case 302:
    OSSL_CMP_CAKEYUPDANNCONTENT_free(itav->infoValue.caKeyUpdateInfo);
  break;
  case 303:
    X509_CRL_free(itav->infoValue.currentCRL);
  break;
  case 304:
    OPENSSL_sk_pop_free(ossl_check_ASN1_OBJECT_sk_type(itav->infoValue.unsupportedOIDs), ossl_check_ASN1_OBJECT_freefunc_type(ASN1_OBJECT_free));
  break;
  case 307:
    ASN1_OBJECT_free(itav->infoValue.keyPairParamReq);
  break;
  case 309:
    OSSL_CRMF_ENCRYPTEDVALUE_free(itav->infoValue.revPassphrase);
  break;
  case 310:
    ASN1_NULL_free(itav->infoValue.implicitConfirm);
  break;
  case 311:
    ASN1_GENERALIZEDTIME_free(itav->infoValue.confirmWaitTime);
  break;
  case 312:
    ASN1_item_free((ASN1_VALUE *)itav->infoValue.origPKIMessage, (OSSL_CMP_MSGS_it()));
  break;
  case 784:
  case 1255:
    OPENSSL_sk_pop_free(ossl_check_ASN1_UTF8STRING_sk_type(itav->infoValue.certProfile), ossl_check_ASN1_UTF8STRING_freefunc_type(ASN1_UTF8STRING_free));
  break;
  case 1223:
    OPENSSL_sk_pop_free(ossl_check_X509_sk_type(itav->infoValue.caCerts), ossl_check_X509_freefunc_type(X509_free));
  break;
  case 1224:
    OSSL_CMP_ROOTCAKEYUPDATE_free(itav->infoValue.rootCaKeyUpdate);
  break;
  case 1225:
    OSSL_CMP_CERTREQTEMPLATE_free(itav->infoValue.certReqTemplate);
  break;
  case 1256:
    OPENSSL_sk_pop_free(ossl_check_OSSL_CMP_CRLSTATUS_sk_type(itav->infoValue.crlStatusList), ossl_check_OSSL_CMP_CRLSTATUS_freefunc_type(OSSL_CMP_CRLSTATUS_free));
  break;
  case 1257:
    OPENSSL_sk_pop_free(ossl_check_X509_CRL_sk_type(itav->infoValue.crls), ossl_check_X509_CRL_freefunc_type(X509_CRL_free));
  break;
  default:
    ASN1_TYPE_free(itav->infoValue.other);
  break;
  }
  itav->infoValue.other = ((void *)0);
}

c_fn void OSSL_CMP_ITAV_set0(OSSL_CMP_ITAV * itav, ASN1_OBJECT * type, ASN1_TYPE * value) {
  if (itav == ((void *)0))
    return;
  if (itav->infoValue.other != value)
    cmp_itav_free_value(itav);
  if (itav->infoType != type)
    ASN1_OBJECT_free(itav->infoType);
  itav->infoType = type;
  itav->infoValue.other = value;
}

c_fn ASN1_OBJECT * OSSL_CMP_ITAV_get0_type(const OSSL_CMP_ITAV * itav) {
  if (itav == ((void *)0))
    return ((void *)0);
  return itav->infoType;
}

c_fn ASN1_TYPE * OSSL_CMP_ITAV_get0_value(const OSSL_CMP_ITAV * itav) {
  if (itav == ((void *)0) || cmp_itav_is_typed(itav->infoType))
    return ((void *)0);
  return itav->infoValue.other;
}

c_fn int OSSL_CMP_ITAV_push0_stack_item(struct stack_st_OSSL_CMP_ITAV * * itav_sk_p, OSSL_CMP_ITAV * itav) {
  int created = 0;
  if (itav_sk_p == ((void *)0) || itav == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 316, __func__), ERR_set_error)((58), (103), ((void *)0));
    goto err;
  }
  if (*itav_sk_p == ((void *)0)) {
    if ((*itav_sk_p = ((struct stack_st_OSSL_CMP_ITAV *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_OSSL_CMP_ITAV_cmpfunc_thunk), sk_OSSL_CMP_ITAV_copyfunc_thunk), sk_OSSL_CMP_ITAV_freefunc_thunk))) == ((void *)0))
      goto err;
    created = 1;
  }
  if (!OPENSSL_sk_push(ossl_check_OSSL_CMP_ITAV_sk_type(*itav_sk_p), ossl_check_OSSL_CMP_ITAV_type(itav)))
    goto err;
  return 1;
  err:
  if (created) {
    OPENSSL_sk_free(ossl_check_OSSL_CMP_ITAV_sk_type(*itav_sk_p));
    *itav_sk_p = ((void *)0);
  }
  return 0;
}

c_fn OSSL_CMP_ITAV * OSSL_CMP_ITAV_new0_certProfile(struct stack_st_ASN1_UTF8STRING * certProfile) {
  OSSL_CMP_ITAV * itav;
  if ((itav = OSSL_CMP_ITAV_new()) == ((void *)0))
    return ((void *)0);
  itav->infoType = OBJ_nid2obj(1255);
  itav->infoValue.certProfile = certProfile;
  return itav;
}

c_fn int OSSL_CMP_ITAV_get0_certProfile(const OSSL_CMP_ITAV * itav, struct stack_st_ASN1_UTF8STRING * * out) {
  if (itav == ((void *)0) || out == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 353, __func__), ERR_set_error)((58), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (OBJ_obj2nid(itav->infoType) != 1255) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 357, __func__), ERR_set_error)((58), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  *out = itav->infoValue.certProfile;
  return 1;
}

c_fn OSSL_CMP_ITAV * OSSL_CMP_ITAV_new_caCerts(const struct stack_st_X509 * caCerts) {
  OSSL_CMP_ITAV * itav = OSSL_CMP_ITAV_new();
  if (itav == ((void *)0))
    return ((void *)0);
  if (OPENSSL_sk_num(ossl_check_const_X509_sk_type(caCerts)) > 0 && (itav->infoValue.caCerts = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_deep_copy(ossl_check_const_X509_sk_type(caCerts), ossl_check_X509_copyfunc_type(X509_dup), ossl_check_X509_freefunc_type(X509_free)), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk))) == ((void *)0)) {
    OSSL_CMP_ITAV_free(itav);
    return ((void *)0);
  }
  itav->infoType = OBJ_nid2obj(1223);
  return itav;
}

c_fn int OSSL_CMP_ITAV_get0_caCerts(const OSSL_CMP_ITAV * itav, struct stack_st_X509 * * out) {
  if (itav == ((void *)0) || out == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 382, __func__), ERR_set_error)((58), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (OBJ_obj2nid(itav->infoType) != 1223) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 386, __func__), ERR_set_error)((58), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  *out = OPENSSL_sk_num(ossl_check_const_X509_sk_type(itav->infoValue.caCerts)) > 0 ? itav->infoValue.caCerts : ((void *)0);
  return 1;
}

c_fn OSSL_CMP_ITAV * OSSL_CMP_ITAV_new_rootCaCert(const X509 * rootCaCert) {
  OSSL_CMP_ITAV * itav = OSSL_CMP_ITAV_new();
  if (itav == ((void *)0))
    return ((void *)0);
  if (rootCaCert != ((void *)0) && (itav->infoValue.rootCaCert = X509_dup(rootCaCert)) == ((void *)0)) {
    OSSL_CMP_ITAV_free(itav);
    return ((void *)0);
  }
  itav->infoType = OBJ_nid2obj(1254);
  return itav;
}

c_fn int OSSL_CMP_ITAV_get0_rootCaCert(const OSSL_CMP_ITAV * itav, X509 * * out) {
  if (itav == ((void *)0) || out == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 413, __func__), ERR_set_error)((58), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (OBJ_obj2nid(itav->infoType) != 1254) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 417, __func__), ERR_set_error)((58), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  *out = itav->infoValue.rootCaCert;
  return 1;
}

c_fn OSSL_CMP_ITAV * OSSL_CMP_ITAV_new_rootCaKeyUpdate(const X509 * newWithNew, const X509 * newWithOld, const X509 * oldWithNew) {
  OSSL_CMP_ITAV * itav;
  OSSL_CMP_ROOTCAKEYUPDATE * upd = ((void *)0);
  if (newWithNew != ((void *)0)) {
    X509 * dup;
    upd = OSSL_CMP_ROOTCAKEYUPDATE_new();
    if (upd == ((void *)0))
      return ((void *)0);
    if ((dup = X509_dup(newWithNew)) == ((void *)0))
      goto err;
    X509_free(upd->newWithNew);
    upd->newWithNew = dup;
    if (newWithOld != ((void *)0) && (upd->newWithOld = X509_dup(newWithOld)) == ((void *)0))
      goto err;
    if (oldWithNew != ((void *)0) && (upd->oldWithNew = X509_dup(oldWithNew)) == ((void *)0))
      goto err;
  }
  if ((itav = OSSL_CMP_ITAV_new()) == ((void *)0))
    goto err;
  itav->infoType = OBJ_nid2obj(1224);
  itav->infoValue.rootCaKeyUpdate = upd;
  return itav;
  err:
  OSSL_CMP_ROOTCAKEYUPDATE_free(upd);
  return ((void *)0);
}

c_fn int OSSL_CMP_ITAV_get0_rootCaKeyUpdate(const OSSL_CMP_ITAV * itav, X509 * * newWithNew, X509 * * newWithOld, X509 * * oldWithNew) {
  OSSL_CMP_ROOTCAKEYUPDATE * upd;
  if (itav == ((void *)0) || newWithNew == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 468, __func__), ERR_set_error)((58), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (OBJ_obj2nid(itav->infoType) != 1224) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 472, __func__), ERR_set_error)((58), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  upd = itav->infoValue.rootCaKeyUpdate;
  *newWithNew = upd != ((void *)0) ? upd->newWithNew : ((void *)0);
  if (newWithOld != ((void *)0))
    *newWithOld = upd != ((void *)0) ? upd->newWithOld : ((void *)0);
  if (oldWithNew != ((void *)0))
    *oldWithNew = upd != ((void *)0) ? upd->oldWithNew : ((void *)0);
  return 1;
}

c_fn OSSL_CMP_ITAV * OSSL_CMP_ITAV_new0_certReqTemplate(OSSL_CRMF_CERTTEMPLATE * certTemplate, OSSL_CMP_ATAVS * keySpec) {
  OSSL_CMP_ITAV * itav;
  OSSL_CMP_CERTREQTEMPLATE * tmpl;
  if (certTemplate == ((void *)0) && keySpec != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 492, __func__), ERR_set_error)((58), ((262 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if ((itav = OSSL_CMP_ITAV_new()) == ((void *)0))
    return ((void *)0);
  itav->infoType = OBJ_nid2obj(1225);
  if (certTemplate == ((void *)0))
    return itav;
  if ((tmpl = OSSL_CMP_CERTREQTEMPLATE_new()) == ((void *)0)) {
    OSSL_CMP_ITAV_free(itav);
    return ((void *)0);
  }
  itav->infoValue.certReqTemplate = tmpl;
  OSSL_CRMF_CERTTEMPLATE_free(tmpl->certTemplate);
  tmpl->certTemplate = certTemplate;
  tmpl->keySpec = keySpec;
  return itav;
}

c_fn int OSSL_CMP_ITAV_get1_certReqTemplate(const OSSL_CMP_ITAV * itav, OSSL_CRMF_CERTTEMPLATE * * certTemplate, OSSL_CMP_ATAVS * * keySpec) {
  OSSL_CMP_CERTREQTEMPLATE * tpl;
  if (itav == ((void *)0) || certTemplate == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 519, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  *certTemplate = ((void *)0);
  if (keySpec != ((void *)0))
    *keySpec = ((void *)0);
  if (OBJ_obj2nid(itav->infoType) != 1225) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 528, __func__), ERR_set_error)((58), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  tpl = itav->infoValue.certReqTemplate;
  if (tpl == ((void *)0))
    return 1;
  if ((*certTemplate = OSSL_CRMF_CERTTEMPLATE_dup(tpl->certTemplate)) == ((void *)0))
    return 0;
  if (keySpec != ((void *)0) && tpl->keySpec != ((void *)0)) {
    int i;
    int n = OPENSSL_sk_num(ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(tpl->keySpec));
    *keySpec = ((struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_compfunc_type(((void *)0)), (n)), sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_cmpfunc_thunk), sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_copyfunc_thunk), sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_thunk));
    if (*keySpec == ((void *)0))
      goto err;
    for (i = 0; i < n; i++) {
      OSSL_CMP_ATAV * atav = ((OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)OPENSSL_sk_value(ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(tpl->keySpec), (i)));
      ASN1_OBJECT * type = OSSL_CMP_ATAV_get0_type(atav);
      int nid;
      const char * name;
      if (type == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 550, __func__), ERR_set_error)(58, 202, "keySpec with index %d in certReqTemplate does not exist", i);
        goto err;
      }
      nid = OBJ_obj2nid(type);
      if (nid != 1259 && nid != 1260) {
        name = OBJ_nid2ln(nid);
        if (name == ((void *)0))
          name = OBJ_nid2sn(nid);
        if (name == ((void *)0))
          name = "<undef>";
        (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 564, __func__), ERR_set_error)(58, 202, "keySpec with index %d in certReqTemplate has invalid type %s", i, name);
        goto err;
      }
      OSSL_CMP_ATAV_push1(keySpec, atav);
    }
  }
  return 1;
  err:
  OSSL_CRMF_CERTTEMPLATE_free(*certTemplate);
  *certTemplate = ((void *)0);
  if (keySpec != ((void *)0)) {
    OPENSSL_sk_pop_free(ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(*keySpec), ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_type(OSSL_CRMF_ATTRIBUTETYPEANDVALUE_free));
    *keySpec = ((void *)0);
  }
  return 0;
}

c_fn OSSL_CMP_ATAV * OSSL_CMP_ATAV_create(ASN1_OBJECT * type, ASN1_TYPE * value) {
  OSSL_CMP_ATAV * atav;
  if ((atav = OSSL_CRMF_ATTRIBUTETYPEANDVALUE_new()) == ((void *)0))
    return ((void *)0);
  OSSL_CMP_ATAV_set0(atav, type, value);
  return atav;
}

c_proto extern void OSSL_CRMF_CERTREQUEST_free(OSSL_CRMF_CERTREQUEST * a);

c_fn static int cmp_atav_is_typed(const ASN1_OBJECT * obj) {
  switch (OBJ_obj2nid(obj)) {
  case 315:
  case 316:
  case 317:
  case 319:
  case 320:
  case 1259:
  case 1260:
  case 321:
  case 322:
    return 1;
  default:
    return 0;
  }
}

c_fn static void cmp_atav_free_value(OSSL_CMP_ATAV * atav) {
  if (atav->value.other == ((void *)0))
    return;
  switch (OBJ_obj2nid(atav->type)) {
  case 315:
  case 316:
  case 321:
    ASN1_UTF8STRING_free(atav->value.regToken);
  break;
  case 317:
    OSSL_CRMF_PKIPUBLICATIONINFO_free(atav->value.pkiPublicationInfo);
  break;
  case 319:
    OSSL_CRMF_CERTID_free(atav->value.oldCertID);
  break;
  case 320:
    X509_PUBKEY_free(atav->value.protocolEncrKey);
  break;
  case 1259:
    X509_ALGOR_free(atav->value.algId);
  break;
  case 1260:
    ASN1_INTEGER_free(atav->value.rsaKeyLen);
  break;
  case 322:
    OSSL_CRMF_CERTREQUEST_free(atav->value.certReq);
  break;
  default:
    ASN1_TYPE_free(atav->value.other);
  break;
  }
  atav->value.other = ((void *)0);
}

c_fn void OSSL_CMP_ATAV_set0(OSSL_CMP_ATAV * atav, ASN1_OBJECT * type, ASN1_TYPE * value) {
  if (atav == ((void *)0))
    return;
  if (atav->value.other != value)
    cmp_atav_free_value(atav);
  if (atav->type != type)
    ASN1_OBJECT_free(atav->type);
  atav->type = type;
  atav->value.other = value;
}

c_fn ASN1_OBJECT * OSSL_CMP_ATAV_get0_type(const OSSL_CMP_ATAV * atav) {
  if (atav == ((void *)0))
    return ((void *)0);
  return atav->type;
}

c_fn OSSL_CMP_ATAV * OSSL_CMP_ATAV_new_algId(const X509_ALGOR * alg) {
  X509_ALGOR * dup;
  OSSL_CMP_ATAV * res;
  if (alg == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 675, __func__), ERR_set_error)((58), (103), ((void *)0));
    return ((void *)0);
  }
  if ((dup = X509_ALGOR_dup(alg)) == ((void *)0))
    return ((void *)0);
  res = OSSL_CMP_ATAV_create(OBJ_nid2obj(1259), (ASN1_TYPE *)dup);
  if (res == ((void *)0))
    X509_ALGOR_free(dup);
  return res;
}

c_fn X509_ALGOR * OSSL_CMP_ATAV_get0_algId(const OSSL_CMP_ATAV * atav) {
  if (atav == ((void *)0) || OBJ_obj2nid(atav->type) != 1259)
    return ((void *)0);
  return atav->value.algId;
}

c_fn OSSL_CMP_ATAV * OSSL_CMP_ATAV_new_rsaKeyLen(int len) {
  ASN1_INTEGER * aint;
  OSSL_CMP_ATAV * res = ((void *)0);
  if (len <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 700, __func__), ERR_set_error)((58), ((262 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if ((aint = ASN1_INTEGER_new()) == ((void *)0))
    return ((void *)0);
  if (!ASN1_INTEGER_set(aint, len) || (res = OSSL_CMP_ATAV_create(OBJ_nid2obj(1260), (ASN1_TYPE *)aint)) == ((void *)0))
    ASN1_INTEGER_free(aint);
  return res;
}

c_fn int OSSL_CMP_ATAV_get_rsaKeyLen(const OSSL_CMP_ATAV * atav) {
  int64_t val;
  if (atav == ((void *)0) || OBJ_obj2nid(atav->type) != 1260 || !ASN1_INTEGER_get_int64(&val, atav->value.rsaKeyLen))
    return -1;
  if (val <= 0 || val > 2147483647)
    return -2;
  return (int)val;
}

c_fn ASN1_TYPE * OSSL_CMP_ATAV_get0_value(const OSSL_CMP_ATAV * atav) {
  if (atav == ((void *)0) || cmp_atav_is_typed(atav->type))
    return ((void *)0);
  return atav->value.other;
}

c_fn int OSSL_CMP_ATAV_push1(OSSL_CMP_ATAVS * * sk_p, const OSSL_CMP_ATAV * atav) {
  int created = 0;
  OSSL_CMP_ATAV * dup;
  if (sk_p == ((void *)0) || atav == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 738, __func__), ERR_set_error)((58), (103), ((void *)0));
    goto err;
  }
  if (*sk_p == ((void *)0)) {
    if ((*sk_p = ((struct stack_st_OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_cmpfunc_thunk), sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_copyfunc_thunk), sk_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_thunk))) == ((void *)0))
      goto err;
    created = 1;
  }
  if ((dup = OSSL_CRMF_ATTRIBUTETYPEANDVALUE_dup((OSSL_CRMF_ATTRIBUTETYPEANDVALUE *)atav)) == ((void *)0))
    goto err;
  if (OPENSSL_sk_push(ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(*sk_p), ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_type(dup)))
    return 1;
  OSSL_CRMF_ATTRIBUTETYPEANDVALUE_free(dup);
  err:
  if (created) {
    OPENSSL_sk_free(ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type(*sk_p));
    *sk_p = ((void *)0);
  }
  return 0;
}

c_fn OSSL_CMP_ITAV * OSSL_CMP_ITAV_new0_crlStatusList(struct stack_st_OSSL_CMP_CRLSTATUS * crlStatusList) {
  OSSL_CMP_ITAV * itav;
  if ((itav = OSSL_CMP_ITAV_new()) == ((void *)0))
    return ((void *)0);
  itav->infoType = OBJ_nid2obj(1256);
  itav->infoValue.crlStatusList = crlStatusList;
  return itav;
}

c_fn int OSSL_CMP_ITAV_get0_crlStatusList(const OSSL_CMP_ITAV * itav, struct stack_st_OSSL_CMP_CRLSTATUS * * out) {
  if (itav == ((void *)0) || out == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 778, __func__), ERR_set_error)((58), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (OBJ_obj2nid(itav->infoType) != 1256) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 782, __func__), ERR_set_error)((58), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  *out = itav->infoValue.crlStatusList;
  return 1;
}

c_fn OSSL_CMP_CRLSTATUS * OSSL_CMP_CRLSTATUS_new1(const DIST_POINT_NAME * dpn, const GENERAL_NAMES * issuer, const ASN1_TIME * thisUpdate) {
  OSSL_CMP_CRLSOURCE * crlsource;
  OSSL_CMP_CRLSTATUS * crlstatus;
  if (dpn == ((void *)0) && issuer == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 797, __func__), ERR_set_error)((58), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (dpn != ((void *)0) && issuer != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 801, __func__), ERR_set_error)((58), ((262 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if ((crlstatus = OSSL_CMP_CRLSTATUS_new()) == ((void *)0))
    return ((void *)0);
  crlsource = crlstatus->source;
  if (dpn != ((void *)0)) {
    crlsource->type = 0;
    if ((crlsource->value.dpn = DIST_POINT_NAME_dup(dpn)) == ((void *)0))
      goto err;
  } else {
    crlsource->type = 1;
    if ((crlsource->value.issuer = ((struct stack_st_GENERAL_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_deep_copy(ossl_check_const_GENERAL_NAME_sk_type(issuer), ossl_check_GENERAL_NAME_copyfunc_type(GENERAL_NAME_dup), ossl_check_GENERAL_NAME_freefunc_type(GENERAL_NAME_free)), sk_GENERAL_NAME_cmpfunc_thunk), sk_GENERAL_NAME_copyfunc_thunk), sk_GENERAL_NAME_freefunc_thunk))) == ((void *)0))
      goto err;
  }
  if (thisUpdate != ((void *)0) && (crlstatus->thisUpdate = ASN1_TIME_dup(thisUpdate)) == ((void *)0))
    goto err;
  return crlstatus;
  err:
  OSSL_CMP_CRLSTATUS_free(crlstatus);
  return ((void *)0);
}

c_fn static GENERAL_NAMES * gennames_new(const X509_NAME * nm) {
  GENERAL_NAMES * names;
  GENERAL_NAME * name = ((void *)0);
  if ((names = ((struct stack_st_GENERAL_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_GENERAL_NAME_compfunc_type(((void *)0)), (1)), sk_GENERAL_NAME_cmpfunc_thunk), sk_GENERAL_NAME_copyfunc_thunk), sk_GENERAL_NAME_freefunc_thunk))) == ((void *)0))
    return ((void *)0);
  if (!GENERAL_NAME_set1_X509_NAME(&name, nm)) {
    OPENSSL_sk_free(ossl_check_GENERAL_NAME_sk_type(names));
    return ((void *)0);
  }
  (void)OPENSSL_sk_push(ossl_check_GENERAL_NAME_sk_type(names), ossl_check_GENERAL_NAME_type(name));
  return names;
}

c_fn static int gennames_allowed(GENERAL_NAMES * names, int only_DN) {
  if (names == ((void *)0))
    return 0;
  if (!only_DN)
    return 1;
  return OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(names)) == 1 && ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(names), (0)))->type == 4;
}

c_fn OSSL_CMP_CRLSTATUS * OSSL_CMP_CRLSTATUS_create(const X509_CRL * crl, const X509 * cert, int only_DN) {
  struct stack_st_DIST_POINT * crldps = ((void *)0);
  ISSUING_DIST_POINT * idp = ((void *)0);
  DIST_POINT_NAME * dpn = ((void *)0);
  AUTHORITY_KEYID * akid = ((void *)0);
  GENERAL_NAMES * issuers = ((void *)0);
  const GENERAL_NAMES * CRLissuer = ((void *)0);
  const ASN1_TIME * last = crl == ((void *)0) ? ((void *)0) : X509_CRL_get0_lastUpdate(crl);
  OSSL_CMP_CRLSTATUS * status = ((void *)0);
  int i;
  int NID_akid = 90;
  if (cert != ((void *)0)) {
    crldps = X509_get_ext_d2i(cert, 103, ((void *)0), ((void *)0));
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_DIST_POINT_sk_type(crldps)); i++) {
      DIST_POINT * dp = ((DIST_POINT *)OPENSSL_sk_value(ossl_check_const_DIST_POINT_sk_type(crldps), (i)));
      if (dp == ((void *)0))
        continue;
      if ((dpn = dp->distpoint) != ((void *)0)) {
        CRLissuer = ((void *)0);
        break;
      }
      if (gennames_allowed(dp->CRLissuer, only_DN) && CRLissuer == ((void *)0))
        CRLissuer = dp->CRLissuer;
    }
  } else {
    if (crl == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 892, __func__), ERR_set_error)((58), (103), ((void *)0));
      return ((void *)0);
    }
    idp = X509_CRL_get_ext_d2i(crl, 770, ((void *)0), ((void *)0));
    if (idp != ((void *)0) && idp->distpoint != ((void *)0))
      dpn = idp->distpoint;
  }
  if (dpn == ((void *)0) && CRLissuer == ((void *)0)) {
    if (cert != ((void *)0)) {
      akid = X509_get_ext_d2i(cert, NID_akid, ((void *)0), ((void *)0));
      if (akid != ((void *)0) && gennames_allowed(akid->issuer, only_DN))
        CRLissuer = akid->issuer;
      else
        CRLissuer = issuers = gennames_new(X509_get_issuer_name(cert));
    }
    if (CRLissuer == ((void *)0) && crl != ((void *)0)) {
      akid = X509_CRL_get_ext_d2i(crl, NID_akid, ((void *)0), ((void *)0));
      if (akid != ((void *)0) && gennames_allowed(akid->issuer, only_DN))
        CRLissuer = akid->issuer;
      else
        CRLissuer = issuers = gennames_new(X509_CRL_get_issuer(crl));
    }
    if (CRLissuer == ((void *)0))
      goto end;
  }
  status = OSSL_CMP_CRLSTATUS_new1(dpn, CRLissuer, last);
  end:
  OPENSSL_sk_pop_free(ossl_check_DIST_POINT_sk_type(crldps), ossl_check_DIST_POINT_freefunc_type(DIST_POINT_free));
  ISSUING_DIST_POINT_free(idp);
  AUTHORITY_KEYID_free(akid);
  OPENSSL_sk_pop_free(ossl_check_GENERAL_NAME_sk_type(issuers), ossl_check_GENERAL_NAME_freefunc_type(GENERAL_NAME_free));
  return status;
}

c_fn int OSSL_CMP_CRLSTATUS_get0(const OSSL_CMP_CRLSTATUS * crlstatus, DIST_POINT_NAME * * dpn, GENERAL_NAMES * * issuer, ASN1_TIME * * thisUpdate) {
  OSSL_CMP_CRLSOURCE * crlsource;
  if (crlstatus == ((void *)0) || dpn == ((void *)0) || issuer == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 936, __func__), ERR_set_error)((58), (103), ((void *)0));
    return 0;
  }
  if ((crlsource = crlstatus->source) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 940, __func__), ERR_set_error)((58), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (crlsource->type == 0) {
    *dpn = crlsource->value.dpn;
    *issuer = ((void *)0);
  } else
    if (crlsource->type == 1) {
      *dpn = ((void *)0);
      *issuer = crlsource->value.issuer;
    } else {
      (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 951, __func__), ERR_set_error)((58), ((262 | (2 << 18L))), ((void *)0));
      return 0;
    }
  if (thisUpdate != ((void *)0))
    *thisUpdate = crlstatus->thisUpdate;
  return 1;
}

c_fn OSSL_CMP_ITAV * OSSL_CMP_ITAV_new_crls(const X509_CRL * crl) {
  OSSL_CMP_ITAV * itav;
  X509_CRL * crl_copy = ((void *)0);
  struct stack_st_X509_CRL * crls = ((void *)0);
  if ((itav = OSSL_CMP_ITAV_new()) == ((void *)0))
    return ((void *)0);
  if (crl != ((void *)0)) {
    if ((crls = ((struct stack_st_X509_CRL *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_X509_CRL_compfunc_type(((void *)0)), (1)), sk_X509_CRL_cmpfunc_thunk), sk_X509_CRL_copyfunc_thunk), sk_X509_CRL_freefunc_thunk))) == ((void *)0) || (crl_copy = X509_CRL_dup(crl)) == ((void *)0) || !OPENSSL_sk_push(ossl_check_X509_CRL_sk_type(crls), ossl_check_X509_CRL_type(crl_copy)))
      goto err;
    crl_copy = ((void *)0);
  }
  itav->infoType = OBJ_nid2obj(1257);
  itav->infoValue.crls = crls;
  return itav;
  err:
  X509_CRL_free(crl_copy);
  OPENSSL_sk_free(ossl_check_X509_CRL_sk_type(crls));
  OSSL_CMP_ITAV_free(itav);
  return ((void *)0);
}

c_fn int OSSL_CMP_ITAV_get0_crls(const OSSL_CMP_ITAV * itav, struct stack_st_X509_CRL * * out) {
  if (itav == ((void *)0) || out == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 990, __func__), ERR_set_error)((58), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (OBJ_obj2nid(itav->infoType) != 1257) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 994, __func__), ERR_set_error)((58), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  *out = itav->infoValue.crls;
  return 1;
}

c_fn int ossl_cmp_asn1_get_int(const ASN1_INTEGER * a) {
  int64_t res;
  if (!ASN1_INTEGER_get_int64(&res, a)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 1007, __func__), ERR_set_error)((58), (187), ((void *)0));
    return -2;
  }
  if (res < (-2147483647 - 1)) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 1011, __func__), ERR_set_error)((58), (224), ((void *)0));
    return -2;
  }
  if (res > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/cmp/cmp_asn.c", 1015, __func__), ERR_set_error)((58), (223), ((void *)0));
    return -2;
  }
  return (int)res;
}

c_fn static int ossl_cmp_msg_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  OSSL_CMP_MSG * msg = (OSSL_CMP_MSG *)*pval;
  switch (operation) {
  case 3:
    CRYPTO_free(msg->propq, "crypto/cmp/cmp_asn.c", 1028);
  break;
  case 15:
    {
      OSSL_CMP_MSG * old = exarg;
      if (!ossl_cmp_msg_set0_libctx(msg, old->libctx, old->propq))
        return 0;
    }
  break;
  case 16:
    {
      OSSL_LIB_CTX * * libctx = exarg;
      *libctx = msg->libctx;
    }
  break;
  case 17:
    {
      const char * * propq = exarg;
      *propq = msg->propq;
    }
  break;
  default:
    break;
  }
  return 1;
}

c_global static const ASN1_TEMPLATE OSSL_CMP_CERTORENCCERT_ch_tt[2] = { { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(OSSL_CMP_CERTORENCCERT, value.certificate), "value.certificate", (X509_it) }, { (((2 << 3) | (2 << 6)) | (0)), (1), __builtin_offsetof(OSSL_CMP_CERTORENCCERT, value.encryptedCert), "value.encryptedCert", (OSSL_CRMF_ENCRYPTEDKEY_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_CERTORENCCERT_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OSSL_CMP_CERTORENCCERT, type), OSSL_CMP_CERTORENCCERT_ch_tt, (sizeof((OSSL_CMP_CERTORENCCERT_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_CERTORENCCERT)), "OSSL_CMP_CERTORENCCERT" };
  return &local_it;
}

c_fn OSSL_CMP_CERTORENCCERT * d2i_OSSL_CMP_CERTORENCCERT(OSSL_CMP_CERTORENCCERT * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_CERTORENCCERT *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_CERTORENCCERT_it()));
}

c_fn int i2d_OSSL_CMP_CERTORENCCERT(const OSSL_CMP_CERTORENCCERT * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_CERTORENCCERT_it()));
}

c_fn OSSL_CMP_CERTORENCCERT * OSSL_CMP_CERTORENCCERT_new(void) {
  return (OSSL_CMP_CERTORENCCERT *)ASN1_item_new((OSSL_CMP_CERTORENCCERT_it()));
}

c_fn void OSSL_CMP_CERTORENCCERT_free(OSSL_CMP_CERTORENCCERT * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_CERTORENCCERT_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_CERTIFIEDKEYPAIR_seq_tt[3] = { { (0), (0), __builtin_offsetof(OSSL_CMP_CERTIFIEDKEYPAIR, certOrEncCert), "certOrEncCert", (OSSL_CMP_CERTORENCCERT_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OSSL_CMP_CERTIFIEDKEYPAIR, privateKey), "privateKey", (OSSL_CRMF_ENCRYPTEDKEY_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(OSSL_CMP_CERTIFIEDKEYPAIR, publicationInfo), "publicationInfo", (OSSL_CRMF_PKIPUBLICATIONINFO_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_CERTIFIEDKEYPAIR_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_CERTIFIEDKEYPAIR_seq_tt, (sizeof((OSSL_CMP_CERTIFIEDKEYPAIR_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_CERTIFIEDKEYPAIR)), "OSSL_CMP_CERTIFIEDKEYPAIR" };
  return &local_it;
}

c_fn OSSL_CMP_CERTIFIEDKEYPAIR * d2i_OSSL_CMP_CERTIFIEDKEYPAIR(OSSL_CMP_CERTIFIEDKEYPAIR * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_CERTIFIEDKEYPAIR *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_CERTIFIEDKEYPAIR_it()));
}

c_fn int i2d_OSSL_CMP_CERTIFIEDKEYPAIR(const OSSL_CMP_CERTIFIEDKEYPAIR * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_CERTIFIEDKEYPAIR_it()));
}

c_fn OSSL_CMP_CERTIFIEDKEYPAIR * OSSL_CMP_CERTIFIEDKEYPAIR_new(void) {
  return (OSSL_CMP_CERTIFIEDKEYPAIR *)ASN1_item_new((OSSL_CMP_CERTIFIEDKEYPAIR_it()));
}

c_fn void OSSL_CMP_CERTIFIEDKEYPAIR_free(OSSL_CMP_CERTIFIEDKEYPAIR * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_CERTIFIEDKEYPAIR_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_REVDETAILS_seq_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_CMP_REVDETAILS, certDetails), "certDetails", (OSSL_CRMF_CERTTEMPLATE_it) }, { ((1)), (0), __builtin_offsetof(OSSL_CMP_REVDETAILS, crlEntryDetails), "crlEntryDetails", (X509_EXTENSIONS_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_REVDETAILS_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_REVDETAILS_seq_tt, (sizeof((OSSL_CMP_REVDETAILS_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_REVDETAILS)), "OSSL_CMP_REVDETAILS" };
  return &local_it;
}

c_fn OSSL_CMP_REVDETAILS * d2i_OSSL_CMP_REVDETAILS(OSSL_CMP_REVDETAILS * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_REVDETAILS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_REVDETAILS_it()));
}

c_fn int i2d_OSSL_CMP_REVDETAILS(const OSSL_CMP_REVDETAILS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_REVDETAILS_it()));
}

c_fn OSSL_CMP_REVDETAILS * OSSL_CMP_REVDETAILS_new(void) {
  return (OSSL_CMP_REVDETAILS *)ASN1_item_new((OSSL_CMP_REVDETAILS_it()));
}

c_fn void OSSL_CMP_REVDETAILS_free(OSSL_CMP_REVDETAILS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_REVDETAILS_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_REVREQCONTENT_item_tt = { ((2 << 1)), (0), 0, "OSSL_CMP_REVREQCONTENT", (OSSL_CMP_REVDETAILS_it) };

c_fn const ASN1_ITEM * OSSL_CMP_REVREQCONTENT_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &OSSL_CMP_REVREQCONTENT_item_tt, 0, ((void *)0), 0, "OSSL_CMP_REVREQCONTENT" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_CMP_REVREPCONTENT_seq_tt[3] = { { ((2 << 1)), (0), __builtin_offsetof(OSSL_CMP_REVREPCONTENT, status), "status", (OSSL_CMP_PKISI_it) }, { (((2 << 3) | (2 << 6)) | ((2 << 1) | (1))), (0), __builtin_offsetof(OSSL_CMP_REVREPCONTENT, revCerts), "revCerts", (OSSL_CRMF_CERTID_it) }, { (((2 << 3) | (2 << 6)) | ((2 << 1) | (1))), (1), __builtin_offsetof(OSSL_CMP_REVREPCONTENT, crls), "crls", (X509_CRL_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_REVREPCONTENT_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_REVREPCONTENT_seq_tt, (sizeof((OSSL_CMP_REVREPCONTENT_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_REVREPCONTENT)), "OSSL_CMP_REVREPCONTENT" };
  return &local_it;
}

c_fn OSSL_CMP_REVREPCONTENT * d2i_OSSL_CMP_REVREPCONTENT(OSSL_CMP_REVREPCONTENT * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_REVREPCONTENT *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_REVREPCONTENT_it()));
}

c_fn int i2d_OSSL_CMP_REVREPCONTENT(const OSSL_CMP_REVREPCONTENT * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_REVREPCONTENT_it()));
}

c_fn OSSL_CMP_REVREPCONTENT * OSSL_CMP_REVREPCONTENT_new(void) {
  return (OSSL_CMP_REVREPCONTENT *)ASN1_item_new((OSSL_CMP_REVREPCONTENT_it()));
}

c_fn void OSSL_CMP_REVREPCONTENT_free(OSSL_CMP_REVREPCONTENT * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_REVREPCONTENT_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_KEYRECREPCONTENT_seq_tt[4] = { { (0), (0), __builtin_offsetof(OSSL_CMP_KEYRECREPCONTENT, status), "status", (OSSL_CMP_PKISI_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OSSL_CMP_KEYRECREPCONTENT, newSigCert), "newSigCert", (X509_it) }, { (((2 << 3) | (2 << 6)) | ((2 << 1) | (1))), (1), __builtin_offsetof(OSSL_CMP_KEYRECREPCONTENT, caCerts), "caCerts", (X509_it) }, { (((2 << 3) | (2 << 6)) | ((2 << 1) | (1))), (2), __builtin_offsetof(OSSL_CMP_KEYRECREPCONTENT, keyPairHist), "keyPairHist", (OSSL_CMP_CERTIFIEDKEYPAIR_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_KEYRECREPCONTENT_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_KEYRECREPCONTENT_seq_tt, (sizeof((OSSL_CMP_KEYRECREPCONTENT_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_KEYRECREPCONTENT)), "OSSL_CMP_KEYRECREPCONTENT" };
  return &local_it;
}

c_fn OSSL_CMP_KEYRECREPCONTENT * d2i_OSSL_CMP_KEYRECREPCONTENT(OSSL_CMP_KEYRECREPCONTENT * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_KEYRECREPCONTENT *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_KEYRECREPCONTENT_it()));
}

c_fn int i2d_OSSL_CMP_KEYRECREPCONTENT(const OSSL_CMP_KEYRECREPCONTENT * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_KEYRECREPCONTENT_it()));
}

c_fn OSSL_CMP_KEYRECREPCONTENT * OSSL_CMP_KEYRECREPCONTENT_new(void) {
  return (OSSL_CMP_KEYRECREPCONTENT *)ASN1_item_new((OSSL_CMP_KEYRECREPCONTENT_it()));
}

c_fn void OSSL_CMP_KEYRECREPCONTENT_free(OSSL_CMP_KEYRECREPCONTENT * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_KEYRECREPCONTENT_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_PKISTATUS_item_tt = { ((0 << 6)), (0), 0, "status", (ASN1_INTEGER_it) };

c_fn const ASN1_ITEM * OSSL_CMP_PKISTATUS_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &OSSL_CMP_PKISTATUS_item_tt, 0, ((void *)0), 0, "OSSL_CMP_PKISTATUS" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_CMP_PKISI_seq_tt[3] = { { (0), (0), __builtin_offsetof(OSSL_CMP_PKISI, status), "status", (OSSL_CMP_PKISTATUS_it) }, { ((2 << 1) | (1)), (0), __builtin_offsetof(OSSL_CMP_PKISI, statusString), "statusString", (ASN1_UTF8STRING_it) }, { ((1)), (0), __builtin_offsetof(OSSL_CMP_PKISI, failInfo), "failInfo", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_PKISI_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_PKISI_seq_tt, (sizeof((OSSL_CMP_PKISI_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_PKISI)), "OSSL_CMP_PKISI" };
  return &local_it;
}

c_fn OSSL_CMP_PKISI * d2i_OSSL_CMP_PKISI(OSSL_CMP_PKISI * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_PKISI *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_PKISI_it()));
}

c_fn int i2d_OSSL_CMP_PKISI(const OSSL_CMP_PKISI * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_PKISI_it()));
}

c_fn OSSL_CMP_PKISI * OSSL_CMP_PKISI_new(void) {
  return (OSSL_CMP_PKISI *)ASN1_item_new((OSSL_CMP_PKISI_it()));
}

c_fn void OSSL_CMP_PKISI_free(OSSL_CMP_PKISI * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_PKISI_it()));
}

c_fn OSSL_CMP_PKISI * OSSL_CMP_PKISI_dup(const OSSL_CMP_PKISI * x) {
  return ASN1_item_dup((OSSL_CMP_PKISI_it()), x);
}

c_global static const ASN1_TEMPLATE OSSL_CMP_CERTSTATUS_seq_tt[4] = { { (0), (0), __builtin_offsetof(OSSL_CMP_CERTSTATUS, certHash), "certHash", (ASN1_OCTET_STRING_it) }, { (0), (0), __builtin_offsetof(OSSL_CMP_CERTSTATUS, certReqId), "certReqId", (ASN1_INTEGER_it) }, { ((1)), (0), __builtin_offsetof(OSSL_CMP_CERTSTATUS, statusInfo), "statusInfo", (OSSL_CMP_PKISI_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OSSL_CMP_CERTSTATUS, hashAlg), "hashAlg", (X509_ALGOR_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_CERTSTATUS_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_CERTSTATUS_seq_tt, (sizeof((OSSL_CMP_CERTSTATUS_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_CERTSTATUS)), "OSSL_CMP_CERTSTATUS" };
  return &local_it;
}

c_fn OSSL_CMP_CERTSTATUS * d2i_OSSL_CMP_CERTSTATUS(OSSL_CMP_CERTSTATUS * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_CERTSTATUS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_CERTSTATUS_it()));
}

c_fn int i2d_OSSL_CMP_CERTSTATUS(const OSSL_CMP_CERTSTATUS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_CERTSTATUS_it()));
}

c_fn OSSL_CMP_CERTSTATUS * OSSL_CMP_CERTSTATUS_new(void) {
  return (OSSL_CMP_CERTSTATUS *)ASN1_item_new((OSSL_CMP_CERTSTATUS_it()));
}

c_fn void OSSL_CMP_CERTSTATUS_free(OSSL_CMP_CERTSTATUS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_CERTSTATUS_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_CERTCONFIRMCONTENT_item_tt = { ((2 << 1)), (0), 0, "OSSL_CMP_CERTCONFIRMCONTENT", (OSSL_CMP_CERTSTATUS_it) };

c_fn const ASN1_ITEM * OSSL_CMP_CERTCONFIRMCONTENT_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &OSSL_CMP_CERTCONFIRMCONTENT_item_tt, 0, ((void *)0), 0, "OSSL_CMP_CERTCONFIRMCONTENT" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_CMP_CERTRESPONSE_seq_tt[4] = { { (0), (0), __builtin_offsetof(OSSL_CMP_CERTRESPONSE, certReqId), "certReqId", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(OSSL_CMP_CERTRESPONSE, status), "status", (OSSL_CMP_PKISI_it) }, { ((1)), (0), __builtin_offsetof(OSSL_CMP_CERTRESPONSE, certifiedKeyPair), "certifiedKeyPair", (OSSL_CMP_CERTIFIEDKEYPAIR_it) }, { ((1)), (0), __builtin_offsetof(OSSL_CMP_CERTRESPONSE, rspInfo), "rspInfo", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_CERTRESPONSE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_CERTRESPONSE_seq_tt, (sizeof((OSSL_CMP_CERTRESPONSE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_CERTRESPONSE)), "OSSL_CMP_CERTRESPONSE" };
  return &local_it;
}

c_fn OSSL_CMP_CERTRESPONSE * d2i_OSSL_CMP_CERTRESPONSE(OSSL_CMP_CERTRESPONSE * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_CERTRESPONSE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_CERTRESPONSE_it()));
}

c_fn int i2d_OSSL_CMP_CERTRESPONSE(const OSSL_CMP_CERTRESPONSE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_CERTRESPONSE_it()));
}

c_fn OSSL_CMP_CERTRESPONSE * OSSL_CMP_CERTRESPONSE_new(void) {
  return (OSSL_CMP_CERTRESPONSE *)ASN1_item_new((OSSL_CMP_CERTRESPONSE_it()));
}

c_fn void OSSL_CMP_CERTRESPONSE_free(OSSL_CMP_CERTRESPONSE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_CERTRESPONSE_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_POLLREQ_seq_tt[1] = { { (0), (0), __builtin_offsetof(OSSL_CMP_POLLREQ, certReqId), "certReqId", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_POLLREQ_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_POLLREQ_seq_tt, (sizeof((OSSL_CMP_POLLREQ_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_POLLREQ)), "OSSL_CMP_POLLREQ" };
  return &local_it;
}

c_fn OSSL_CMP_POLLREQ * d2i_OSSL_CMP_POLLREQ(OSSL_CMP_POLLREQ * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_POLLREQ *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_POLLREQ_it()));
}

c_fn int i2d_OSSL_CMP_POLLREQ(const OSSL_CMP_POLLREQ * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_POLLREQ_it()));
}

c_fn OSSL_CMP_POLLREQ * OSSL_CMP_POLLREQ_new(void) {
  return (OSSL_CMP_POLLREQ *)ASN1_item_new((OSSL_CMP_POLLREQ_it()));
}

c_fn void OSSL_CMP_POLLREQ_free(OSSL_CMP_POLLREQ * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_POLLREQ_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_POLLREQCONTENT_item_tt = { ((2 << 1)), (0), 0, "OSSL_CMP_POLLREQCONTENT", (OSSL_CMP_POLLREQ_it) };

c_fn const ASN1_ITEM * OSSL_CMP_POLLREQCONTENT_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &OSSL_CMP_POLLREQCONTENT_item_tt, 0, ((void *)0), 0, "OSSL_CMP_POLLREQCONTENT" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_CMP_POLLREP_seq_tt[3] = { { (0), (0), __builtin_offsetof(OSSL_CMP_POLLREP, certReqId), "certReqId", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(OSSL_CMP_POLLREP, checkAfter), "checkAfter", (ASN1_INTEGER_it) }, { ((2 << 1) | (1)), (0), __builtin_offsetof(OSSL_CMP_POLLREP, reason), "reason", (ASN1_UTF8STRING_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_POLLREP_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_POLLREP_seq_tt, (sizeof((OSSL_CMP_POLLREP_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_POLLREP)), "OSSL_CMP_POLLREP" };
  return &local_it;
}

c_fn OSSL_CMP_POLLREP * d2i_OSSL_CMP_POLLREP(OSSL_CMP_POLLREP * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_POLLREP *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_POLLREP_it()));
}

c_fn int i2d_OSSL_CMP_POLLREP(const OSSL_CMP_POLLREP * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_POLLREP_it()));
}

c_fn OSSL_CMP_POLLREP * OSSL_CMP_POLLREP_new(void) {
  return (OSSL_CMP_POLLREP *)ASN1_item_new((OSSL_CMP_POLLREP_it()));
}

c_fn void OSSL_CMP_POLLREP_free(OSSL_CMP_POLLREP * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_POLLREP_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_POLLREPCONTENT_item_tt = { ((2 << 1)), (0), 0, "OSSL_CMP_POLLREPCONTENT", (OSSL_CMP_POLLREP_it) };

c_fn const ASN1_ITEM * OSSL_CMP_POLLREPCONTENT_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &OSSL_CMP_POLLREPCONTENT_item_tt, 0, ((void *)0), 0, "OSSL_CMP_POLLREPCONTENT" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_CMP_CERTREPMESSAGE_seq_tt[2] = { { (((2 << 3) | (2 << 6)) | ((2 << 1) | (1))), (1), __builtin_offsetof(OSSL_CMP_CERTREPMESSAGE, caPubs), "caPubs", (X509_it) }, { ((2 << 1)), (0), __builtin_offsetof(OSSL_CMP_CERTREPMESSAGE, response), "response", (OSSL_CMP_CERTRESPONSE_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_CERTREPMESSAGE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_CERTREPMESSAGE_seq_tt, (sizeof((OSSL_CMP_CERTREPMESSAGE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_CERTREPMESSAGE)), "OSSL_CMP_CERTREPMESSAGE" };
  return &local_it;
}

c_fn OSSL_CMP_CERTREPMESSAGE * d2i_OSSL_CMP_CERTREPMESSAGE(OSSL_CMP_CERTREPMESSAGE * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_CERTREPMESSAGE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_CERTREPMESSAGE_it()));
}

c_fn int i2d_OSSL_CMP_CERTREPMESSAGE(const OSSL_CMP_CERTREPMESSAGE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_CERTREPMESSAGE_it()));
}

c_fn OSSL_CMP_CERTREPMESSAGE * OSSL_CMP_CERTREPMESSAGE_new(void) {
  return (OSSL_CMP_CERTREPMESSAGE *)ASN1_item_new((OSSL_CMP_CERTREPMESSAGE_it()));
}

c_fn void OSSL_CMP_CERTREPMESSAGE_free(OSSL_CMP_CERTREPMESSAGE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_CERTREPMESSAGE_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_GENMSGCONTENT_item_tt = { ((2 << 1)), (0), 0, "OSSL_CMP_GENMSGCONTENT", (OSSL_CMP_ITAV_it) };

c_fn const ASN1_ITEM * OSSL_CMP_GENMSGCONTENT_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &OSSL_CMP_GENMSGCONTENT_item_tt, 0, ((void *)0), 0, "OSSL_CMP_GENMSGCONTENT" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_CMP_GENREPCONTENT_item_tt = { ((2 << 1)), (0), 0, "OSSL_CMP_GENREPCONTENT", (OSSL_CMP_ITAV_it) };

c_fn const ASN1_ITEM * OSSL_CMP_GENREPCONTENT_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &OSSL_CMP_GENREPCONTENT_item_tt, 0, ((void *)0), 0, "OSSL_CMP_GENREPCONTENT" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_CMP_CRLANNCONTENT_item_tt = { ((2 << 1)), (0), 0, "OSSL_CMP_CRLANNCONTENT", (X509_CRL_it) };

c_fn const ASN1_ITEM * OSSL_CMP_CRLANNCONTENT_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &OSSL_CMP_CRLANNCONTENT_item_tt, 0, ((void *)0), 0, "OSSL_CMP_CRLANNCONTENT" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE OSSL_CMP_PKIBODY_ch_tt[27] = {
  { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(OSSL_CMP_PKIBODY, value.ir), "value.ir", (OSSL_CRMF_MSGS_it) }, { (((2 << 3) | (2 << 6)) | (0)), (1), __builtin_offsetof(OSSL_CMP_PKIBODY, value.ip), "value.ip", (OSSL_CMP_CERTREPMESSAGE_it) }, { (((2 << 3) | (2 << 6)) | (0)), (2), __builtin_offsetof(OSSL_CMP_PKIBODY, value.cr), "value.cr", (OSSL_CRMF_MSGS_it) }, { (((2 << 3) | (2 << 6)) | (0)), (3), __builtin_offsetof(OSSL_CMP_PKIBODY, value.cp), "value.cp", (OSSL_CMP_CERTREPMESSAGE_it) }, { (((2 << 3) | (2 << 6)) | (0)), (4), __builtin_offsetof(OSSL_CMP_PKIBODY, value.p10cr), "value.p10cr", (X509_REQ_it) }, { (((2 << 3) | (2 << 6)) | (0)), (5), __builtin_offsetof(OSSL_CMP_PKIBODY, value.popdecc), "value.popdecc", (OSSL_CMP_POPODECKEYCHALLCONTENT_it) }, { (((2 << 3) | (2 << 6)) | (0)), (6), __builtin_offsetof(OSSL_CMP_PKIBODY, value.popdecr), "value.popdecr", (OSSL_CMP_POPODECKEYRESPCONTENT_it) }, { (((2 << 3) | (2 << 6)) | (0)), (7), __builtin_offsetof(OSSL_CMP_PKIBODY, value.kur), "value.kur", (OSSL_CRMF_MSGS_it) },
  { (((2 << 3) | (2 << 6)) | (0)), (8), __builtin_offsetof(OSSL_CMP_PKIBODY, value.kup), "value.kup", (OSSL_CMP_CERTREPMESSAGE_it) }, { (((2 << 3) | (2 << 6)) | (0)), (9), __builtin_offsetof(OSSL_CMP_PKIBODY, value.krr), "value.krr", (OSSL_CRMF_MSGS_it) }, { (((2 << 3) | (2 << 6)) | (0)), (10), __builtin_offsetof(OSSL_CMP_PKIBODY, value.krp), "value.krp", (OSSL_CMP_KEYRECREPCONTENT_it) }, { (((2 << 3) | (2 << 6)) | (0)), (11), __builtin_offsetof(OSSL_CMP_PKIBODY, value.rr), "value.rr", (OSSL_CMP_REVREQCONTENT_it) }, { (((2 << 3) | (2 << 6)) | (0)), (12), __builtin_offsetof(OSSL_CMP_PKIBODY, value.rp), "value.rp", (OSSL_CMP_REVREPCONTENT_it) }, { (((2 << 3) | (2 << 6)) | (0)), (13), __builtin_offsetof(OSSL_CMP_PKIBODY, value.ccr), "value.ccr", (OSSL_CRMF_MSGS_it) }, { (((2 << 3) | (2 << 6)) | (0)), (14), __builtin_offsetof(OSSL_CMP_PKIBODY, value.ccp), "value.ccp", (OSSL_CMP_CERTREPMESSAGE_it) }, { (((2 << 3) | (2 << 6)) | (0)), (15), __builtin_offsetof(OSSL_CMP_PKIBODY, value.ckuann), "value.ckuann", (OSSL_CMP_CAKEYUPDANNCONTENT_it) },
  { (((2 << 3) | (2 << 6)) | (0)), (16), __builtin_offsetof(OSSL_CMP_PKIBODY, value.cann), "value.cann", (X509_it) }, { (((2 << 3) | (2 << 6)) | (0)), (17), __builtin_offsetof(OSSL_CMP_PKIBODY, value.rann), "value.rann", (OSSL_CMP_REVANNCONTENT_it) }, { (((2 << 3) | (2 << 6)) | (0)), (18), __builtin_offsetof(OSSL_CMP_PKIBODY, value.crlann), "value.crlann", (OSSL_CMP_CRLANNCONTENT_it) }, { (((2 << 3) | (2 << 6)) | (0)), (19), __builtin_offsetof(OSSL_CMP_PKIBODY, value.pkiconf), "value.pkiconf", (ASN1_ANY_it) }, { (((2 << 3) | (2 << 6)) | (0)), (20), __builtin_offsetof(OSSL_CMP_PKIBODY, value.nested), "value.nested", (OSSL_CMP_MSGS_it) }, { (((2 << 3) | (2 << 6)) | (0)), (21), __builtin_offsetof(OSSL_CMP_PKIBODY, value.genm), "value.genm", (OSSL_CMP_GENMSGCONTENT_it) }, { (((2 << 3) | (2 << 6)) | (0)), (22), __builtin_offsetof(OSSL_CMP_PKIBODY, value.genp), "value.genp", (OSSL_CMP_GENREPCONTENT_it) }, { (((2 << 3) | (2 << 6)) | (0)), (23), __builtin_offsetof(OSSL_CMP_PKIBODY, value.error), "value.error", (OSSL_CMP_ERRORMSGCONTENT_it) },
  { (((2 << 3) | (2 << 6)) | (0)), (24), __builtin_offsetof(OSSL_CMP_PKIBODY, value.certConf), "value.certConf", (OSSL_CMP_CERTCONFIRMCONTENT_it) }, { (((2 << 3) | (2 << 6)) | (0)), (25), __builtin_offsetof(OSSL_CMP_PKIBODY, value.pollReq), "value.pollReq", (OSSL_CMP_POLLREQCONTENT_it) }, { (((2 << 3) | (2 << 6)) | (0)), (26), __builtin_offsetof(OSSL_CMP_PKIBODY, value.pollRep), "value.pollRep", (OSSL_CMP_POLLREPCONTENT_it) }
};

c_fn const ASN1_ITEM * OSSL_CMP_PKIBODY_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(OSSL_CMP_PKIBODY, type), OSSL_CMP_PKIBODY_ch_tt, (sizeof((OSSL_CMP_PKIBODY_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_PKIBODY)), "OSSL_CMP_PKIBODY" };
  return &local_it;
}

c_fn OSSL_CMP_PKIBODY * d2i_OSSL_CMP_PKIBODY(OSSL_CMP_PKIBODY * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_PKIBODY *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_PKIBODY_it()));
}

c_fn int i2d_OSSL_CMP_PKIBODY(const OSSL_CMP_PKIBODY * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_PKIBODY_it()));
}

c_fn OSSL_CMP_PKIBODY * OSSL_CMP_PKIBODY_new(void) {
  return (OSSL_CMP_PKIBODY *)ASN1_item_new((OSSL_CMP_PKIBODY_it()));
}

c_fn void OSSL_CMP_PKIBODY_free(OSSL_CMP_PKIBODY * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_PKIBODY_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_PKIHEADER_seq_tt[12] = {
  { (0), (0), __builtin_offsetof(OSSL_CMP_PKIHEADER, pvno), "pvno", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(OSSL_CMP_PKIHEADER, sender), "sender", (GENERAL_NAME_it) }, { (0), (0), __builtin_offsetof(OSSL_CMP_PKIHEADER, recipient), "recipient", (GENERAL_NAME_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OSSL_CMP_PKIHEADER, messageTime), "messageTime", (ASN1_GENERALIZEDTIME_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(OSSL_CMP_PKIHEADER, protectionAlg), "protectionAlg", (X509_ALGOR_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (2), __builtin_offsetof(OSSL_CMP_PKIHEADER, senderKID), "senderKID", (ASN1_OCTET_STRING_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (3), __builtin_offsetof(OSSL_CMP_PKIHEADER, recipKID), "recipKID", (ASN1_OCTET_STRING_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (4), __builtin_offsetof(OSSL_CMP_PKIHEADER, transactionID), "transactionID", (ASN1_OCTET_STRING_it) },
  { (((2 << 3) | (2 << 6)) | ((1))), (5), __builtin_offsetof(OSSL_CMP_PKIHEADER, senderNonce), "senderNonce", (ASN1_OCTET_STRING_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (6), __builtin_offsetof(OSSL_CMP_PKIHEADER, recipNonce), "recipNonce", (ASN1_OCTET_STRING_it) }, { (((2 << 3) | (2 << 6)) | ((2 << 1) | (1))), (7), __builtin_offsetof(OSSL_CMP_PKIHEADER, freeText), "freeText", (ASN1_UTF8STRING_it) }, { (((2 << 3) | (2 << 6)) | ((2 << 1) | (1))), (8), __builtin_offsetof(OSSL_CMP_PKIHEADER, generalInfo), "generalInfo", (OSSL_CMP_ITAV_it) }
};

c_fn const ASN1_ITEM * OSSL_CMP_PKIHEADER_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_PKIHEADER_seq_tt, (sizeof((OSSL_CMP_PKIHEADER_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_PKIHEADER)), "OSSL_CMP_PKIHEADER" };
  return &local_it;
}

c_fn OSSL_CMP_PKIHEADER * d2i_OSSL_CMP_PKIHEADER(OSSL_CMP_PKIHEADER * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_PKIHEADER *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_PKIHEADER_it()));
}

c_fn int i2d_OSSL_CMP_PKIHEADER(const OSSL_CMP_PKIHEADER * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_PKIHEADER_it()));
}

c_fn OSSL_CMP_PKIHEADER * OSSL_CMP_PKIHEADER_new(void) {
  return (OSSL_CMP_PKIHEADER *)ASN1_item_new((OSSL_CMP_PKIHEADER_it()));
}

c_fn void OSSL_CMP_PKIHEADER_free(OSSL_CMP_PKIHEADER * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_PKIHEADER_it()));
}

c_global static const ASN1_TEMPLATE OSSL_CMP_PROTECTEDPART_seq_tt[2] = { { (0), (0), __builtin_offsetof(OSSL_CMP_MSG, header), "header", (OSSL_CMP_PKIHEADER_it) }, { (0), (0), __builtin_offsetof(OSSL_CMP_MSG, body), "body", (OSSL_CMP_PKIBODY_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_PROTECTEDPART_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_PROTECTEDPART_seq_tt, (sizeof((OSSL_CMP_PROTECTEDPART_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_CMP_PROTECTEDPART)), "OSSL_CMP_PROTECTEDPART" };
  return &local_it;
}

c_fn OSSL_CMP_PROTECTEDPART * d2i_OSSL_CMP_PROTECTEDPART(OSSL_CMP_PROTECTEDPART * * a, const unsigned char * * in, long len) {
  return (OSSL_CMP_PROTECTEDPART *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_CMP_PROTECTEDPART_it()));
}

c_fn int i2d_OSSL_CMP_PROTECTEDPART(const OSSL_CMP_PROTECTEDPART * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_CMP_PROTECTEDPART_it()));
}

c_fn OSSL_CMP_PROTECTEDPART * OSSL_CMP_PROTECTEDPART_new(void) {
  return (OSSL_CMP_PROTECTEDPART *)ASN1_item_new((OSSL_CMP_PROTECTEDPART_it()));
}

c_fn void OSSL_CMP_PROTECTEDPART_free(OSSL_CMP_PROTECTEDPART * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_CMP_PROTECTEDPART_it()));
}

c_global static const ASN1_AUX OSSL_CMP_MSG_aux = { ((void *)0), 0, 0, 0, ossl_cmp_msg_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE OSSL_CMP_MSG_seq_tt[4] = { { (0), (0), __builtin_offsetof(OSSL_CMP_MSG, header), "header", (OSSL_CMP_PKIHEADER_it) }, { (0), (0), __builtin_offsetof(OSSL_CMP_MSG, body), "body", (OSSL_CMP_PKIBODY_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OSSL_CMP_MSG, protection), "protection", (ASN1_BIT_STRING_it) }, { (((2 << 3) | (2 << 6)) | ((2 << 1) | (1))), (1), __builtin_offsetof(OSSL_CMP_MSG, extraCerts), "extraCerts", (X509_it) } };

c_fn const ASN1_ITEM * OSSL_CMP_MSG_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_CMP_MSG_seq_tt, (sizeof((OSSL_CMP_MSG_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &OSSL_CMP_MSG_aux, (sizeof(OSSL_CMP_MSG)), "OSSL_CMP_MSG" };
  return &local_it;
}

c_fn OSSL_CMP_MSG * OSSL_CMP_MSG_dup(const OSSL_CMP_MSG * x) {
  return ASN1_item_dup((OSSL_CMP_MSG_it()), x);
}

c_global static const ASN1_TEMPLATE OSSL_CMP_MSGS_item_tt = { ((2 << 1)), (0), 0, "OSSL_CMP_MSGS", (OSSL_CMP_MSG_it) };

c_fn const ASN1_ITEM * OSSL_CMP_MSGS_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &OSSL_CMP_MSGS_item_tt, 0, ((void *)0), 0, "OSSL_CMP_MSGS" };
  return &local_it;
}

c_tu_end sourceTU

end OpenSSL.CryptoCmp.CmpAsn
