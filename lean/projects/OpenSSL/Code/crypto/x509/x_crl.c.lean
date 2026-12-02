import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.XCrl

open C99

c_tu_begin sourceTU "crypto/x509/x_crl.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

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

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto OPENSSL_sk_compfunc OPENSSL_sk_set_cmp_func(OPENSSL_STACK * sk, OPENSSL_sk_compfunc cmp);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

c_proto int OPENSSL_sk_is_sorted(const OPENSSL_STACK * st);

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

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_proto int ASN1_STRING_cmp(const ASN1_STRING * a, const ASN1_STRING * b);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto int ASN1_INTEGER_cmp(const ASN1_INTEGER * x, const ASN1_INTEGER * y);

c_proto extern void ASN1_ENUMERATED_free(ASN1_ENUMERATED * a);

c_proto extern void ASN1_GENERALIZEDTIME_free(ASN1_GENERALIZEDTIME * a);

c_proto extern const ASN1_ITEM * ASN1_TIME_it(void);

c_proto long ASN1_ENUMERATED_get(const ASN1_ENUMERATED * a);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto int ASN1_item_verify_ex(const ASN1_ITEM * it, const X509_ALGOR * alg, const ASN1_BIT_STRING * signature, const void * data, const ASN1_OCTET_STRING * id, EVP_PKEY * pkey, OSSL_LIB_CTX * libctx, const char * propq);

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

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_fwd struct stack_st_X509_REVOKED;

c_typedef int (*sk_X509_REVOKED_compfunc)(const X509_REVOKED *const *, const X509_REVOKED *const *);

c_typedef void (*sk_X509_REVOKED_freefunc)(X509_REVOKED *);

c_typedef X509_REVOKED * (*sk_X509_REVOKED_copyfunc)(const X509_REVOKED *);

c_fn static inline void sk_X509_REVOKED_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_REVOKED_freefunc freefunc = (sk_X509_REVOKED_freefunc)freefunc_arg;
  freefunc((X509_REVOKED *)ptr);
}

c_fn static inline void * sk_X509_REVOKED_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_REVOKED_copyfunc copyfunc = (sk_X509_REVOKED_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_REVOKED *)ptr);
}

c_fn static inline int sk_X509_REVOKED_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_REVOKED *const *, const X509_REVOKED *const *) = (int (*)(const X509_REVOKED *const *, const X509_REVOKED *const *))(cmp);
  const X509_REVOKED *const * at = (const X509_REVOKED *const *)a;
  const X509_REVOKED *const * bt = (const X509_REVOKED *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_REVOKED * ossl_check_X509_REVOKED_type(X509_REVOKED * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_REVOKED_sk_type(const struct stack_st_X509_REVOKED * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_REVOKED_sk_type(struct stack_st_X509_REVOKED * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_X509_REVOKED_compfunc_type(sk_X509_REVOKED_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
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

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_EXTENSION_sk_type(const struct stack_st_X509_EXTENSION * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_fwd struct X509_crl_info_st;

c_typedef struct X509_crl_info_st X509_CRL_INFO;

c_proto int X509_CRL_verify(X509_CRL * a, EVP_PKEY * r);

c_proto int X509_ALGOR_cmp(const X509_ALGOR * a, const X509_ALGOR * b);

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern const ASN1_ITEM * X509_EXTENSION_it(void);

c_proto extern const ASN1_ITEM * X509_NAME_it(void);

c_proto extern const ASN1_ITEM * X509_REVOKED_it(void);

c_proto extern const ASN1_ITEM * X509_CRL_INFO_it(void);

c_proto extern void X509_CRL_free(X509_CRL * a);

c_proto extern const ASN1_ITEM * X509_CRL_it(void);

c_proto const ASN1_INTEGER * X509_get0_serialNumber(const X509 * x);

c_proto const X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto const X509_NAME * X509_CRL_get_issuer(const X509_CRL * crl);

c_proto struct stack_st_X509_REVOKED * X509_CRL_get_REVOKED(const X509_CRL * crl);

c_proto const ASN1_TIME * X509_REVOKED_get0_revocationDate(const X509_REVOKED * x);

c_proto int X509_NAME_cmp(const X509_NAME * a, const X509_NAME * b);

c_proto void * X509_CRL_get_ext_d2i(const X509_CRL * x, int nid, int * crit, int * idx);

c_proto void * X509_REVOKED_get_ext_d2i(const X509_REVOKED * x, int nid, int * crit, int * idx);

c_proto const ASN1_OBJECT * X509_EXTENSION_get_object(const X509_EXTENSION * ex);

c_proto int X509_EXTENSION_get_critical(const X509_EXTENSION * ex);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_typedef void (*sk_GENERAL_NAMES_freefunc)(GENERAL_NAMES *);

c_typedef GENERAL_NAMES * (*sk_GENERAL_NAMES_copyfunc)(const GENERAL_NAMES *);

c_fn static inline void sk_GENERAL_NAMES_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_GENERAL_NAMES_freefunc freefunc = (sk_GENERAL_NAMES_freefunc)freefunc_arg;
  freefunc((GENERAL_NAMES *)ptr);
}

c_fn static inline void * sk_GENERAL_NAMES_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_GENERAL_NAMES_copyfunc copyfunc = (sk_GENERAL_NAMES_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const GENERAL_NAMES *)ptr);
}

c_fn static inline int sk_GENERAL_NAMES_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const GENERAL_NAMES *const *, const GENERAL_NAMES *const *) = (int (*)(const GENERAL_NAMES *const *, const GENERAL_NAMES *const *))(cmp);
  const GENERAL_NAMES *const * at = (const GENERAL_NAMES *const *)a;
  const GENERAL_NAMES *const * bt = (const GENERAL_NAMES *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline GENERAL_NAMES * ossl_check_GENERAL_NAMES_type(GENERAL_NAMES * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_GENERAL_NAMES_sk_type(struct stack_st_GENERAL_NAMES * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_GENERAL_NAMES_freefunc_type(sk_GENERAL_NAMES_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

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

c_proto extern void AUTHORITY_KEYID_free(AUTHORITY_KEYID * a);

c_proto extern void GENERAL_NAMES_free(GENERAL_NAMES * a);

c_proto extern void ISSUING_DIST_POINT_free(ISSUING_DIST_POINT * a);

c_proto int DIST_POINT_set_dpname(DIST_POINT_NAME * dpn, const X509_NAME * iname);

c_proto void * X509V3_EXT_d2i(const X509_EXTENSION * ext);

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

c_proto int ossl_x509_internal_fingerprint(const ASN1_ITEM * it, const void * val, unsigned char * hash);

c_proto int ossl_x509_crl_set0_libctx(X509_CRL * x, OSSL_LIB_CTX * libctx, const char * propq);

c_struct X509_extension_st {
  ASN1_OBJECT * object;
  ASN1_BOOLEAN critical;
  ASN1_OCTET_STRING value;
};

c_struct x509_crl_method_st {
  int flags;
  int (*crl_init)(X509_CRL *);
  int (*crl_free)(X509_CRL *);
  int (*crl_lookup)(X509_CRL *, X509_REVOKED * *, const ASN1_INTEGER *, const X509_NAME *);
  int (*crl_verify)(X509_CRL *, EVP_PKEY *);
};

c_proto static int X509_REVOKED_cmp(const X509_REVOKED *const * a, const X509_REVOKED *const * b);

c_proto static int setup_idp(X509_CRL * crl, ISSUING_DIST_POINT * idp);

c_global static const ASN1_TEMPLATE X509_REVOKED_seq_tt[3] = { { ((1 << 12)), (0), __builtin_offsetof(X509_REVOKED, serialNumber), "serialNumber", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(X509_REVOKED, revocationDate), "revocationDate", (ASN1_TIME_it) }, { ((2 << 1) | (1)), (0), __builtin_offsetof(X509_REVOKED, extensions), "extensions", (X509_EXTENSION_it) } };

c_fn const ASN1_ITEM * X509_REVOKED_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_REVOKED_seq_tt, (sizeof((X509_REVOKED_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X509_REVOKED)), "X509_REVOKED" };
  return &local_it;
}

c_proto static int def_crl_verify(X509_CRL * crl, EVP_PKEY * r);

c_proto static int def_crl_lookup(X509_CRL * crl, X509_REVOKED * * ret, const ASN1_INTEGER * serial, const X509_NAME * issuer);

c_global static X509_CRL_METHOD int_crl_meth = { 0, 0, 0, def_crl_lookup, def_crl_verify };

c_global static const X509_CRL_METHOD * default_crl_method = &int_crl_meth;

c_fn static int crl_inf_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  X509_CRL_INFO * a = (X509_CRL_INFO *)*pval;
  if (!a || !a->revoked)
    return 1;
  switch (operation) {
  case 5:
    (void)((sk_X509_REVOKED_compfunc)OPENSSL_sk_set_cmp_func(ossl_check_X509_REVOKED_sk_type(a->revoked), ossl_check_X509_REVOKED_compfunc_type(X509_REVOKED_cmp)));
  break;
  }
  return 1;
}

c_global static const ASN1_AUX X509_CRL_INFO_aux = { ((void *)0), 2, 0, 0, crl_inf_cb, __builtin_offsetof(X509_CRL_INFO, enc), ((void *)0) };

c_global static const ASN1_TEMPLATE X509_CRL_INFO_seq_tt[7] = { { ((1)), (0), __builtin_offsetof(X509_CRL_INFO, version), "version", (ASN1_INTEGER_it) }, { ((1 << 12)), (0), __builtin_offsetof(X509_CRL_INFO, sig_alg), "sig_alg", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(X509_CRL_INFO, issuer), "issuer", (X509_NAME_it) }, { (0), (0), __builtin_offsetof(X509_CRL_INFO, lastUpdate), "lastUpdate", (ASN1_TIME_it) }, { ((1)), (0), __builtin_offsetof(X509_CRL_INFO, nextUpdate), "nextUpdate", (ASN1_TIME_it) }, { ((2 << 1) | (1)), (0), __builtin_offsetof(X509_CRL_INFO, revoked), "revoked", (X509_REVOKED_it) }, { (((2 << 3) | (2 << 6)) | ((2 << 1) | (1))), (0), __builtin_offsetof(X509_CRL_INFO, extensions), "extensions", (X509_EXTENSION_it) } };

c_fn const ASN1_ITEM * X509_CRL_INFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_CRL_INFO_seq_tt, (sizeof((X509_CRL_INFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &X509_CRL_INFO_aux, (sizeof(X509_CRL_INFO)), "X509_CRL_INFO" };
  return &local_it;
}

c_fn static int crl_set_issuers(X509_CRL * crl) {
  int i;
  int j;
  GENERAL_NAMES * most_recent_issuer;
  GENERAL_NAMES * gtmp;
  struct stack_st_X509_REVOKED * revoked;
  if (crl->crl.lastUpdate == ((void *)0)) {
    crl->flags |= 128;
    (ERR_new(), ERR_set_debug("crypto/x509/x_crl.c", 92, __func__), ERR_set_error)(13, 184, "lastUpdate in CRL is not well-formed");
    return 0;
  }
  revoked = X509_CRL_get_REVOKED(crl);
  most_recent_issuer = ((void *)0);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_REVOKED_sk_type(revoked)); i++) {
    X509_REVOKED * rev = ((X509_REVOKED *)OPENSSL_sk_value(ossl_check_const_X509_REVOKED_sk_type(revoked), (i)));
    struct stack_st_X509_EXTENSION * exts;
    ASN1_ENUMERATED * reason;
    X509_EXTENSION * ext;
    const ASN1_TIME * rev_date;
    ASN1_GENERALIZEDTIME * inv_date;
    int nid;
    if ((rev_date = X509_REVOKED_get0_revocationDate(rev)) == ((void *)0)) {
      crl->flags |= 128;
      (ERR_new(), ERR_set_debug("crypto/x509/x_crl.c", 124, __func__), ERR_set_error)(13, 184, "revocationDate in CRL is not well-formed");
      return 0;
    }
    gtmp = X509_REVOKED_get_ext_d2i(rev, 771, &j, ((void *)0));
    if (gtmp == ((void *)0) && j != -1) {
      crl->flags |= 128;
      return 1;
    }
    if (gtmp != ((void *)0)) {
      if (crl->idp == ((void *)0) || !crl->idp->indirectCRL) {
        crl->flags |= 128;
        (ERR_new(), ERR_set_debug("crypto/x509/x_crl.c", 144, __func__), ERR_set_error)(13, 219, "CRL Certificate Issuer extension requires Indirect CRL flag to be set");
        GENERAL_NAMES_free(gtmp);
        return 0;
      }
      if (crl->issuers == ((void *)0)) {
        crl->issuers = ((struct stack_st_GENERAL_NAMES *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_GENERAL_NAMES_cmpfunc_thunk), sk_GENERAL_NAMES_copyfunc_thunk), sk_GENERAL_NAMES_freefunc_thunk));
        if (crl->issuers == ((void *)0)) {
          GENERAL_NAMES_free(gtmp);
          return 0;
        }
      }
      if (!OPENSSL_sk_push(ossl_check_GENERAL_NAMES_sk_type(crl->issuers), ossl_check_GENERAL_NAMES_type(gtmp))) {
        GENERAL_NAMES_free(gtmp);
        return 0;
      }
      most_recent_issuer = gtmp;
    }
    rev->issuer = most_recent_issuer;
    reason = X509_REVOKED_get_ext_d2i(rev, 141, &j, ((void *)0));
    if (reason == ((void *)0) && j != -1) {
      crl->flags |= 128;
      return 1;
    }
    if (reason != ((void *)0)) {
      rev->reason = ASN1_ENUMERATED_get(reason);
      ASN1_ENUMERATED_free(reason);
    } else
      rev->reason = -1;
    exts = rev->extensions;
    for (j = 0; j < OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts)); j++) {
      ext = ((X509_EXTENSION *)OPENSSL_sk_value(ossl_check_const_X509_EXTENSION_sk_type(exts), (j)));
      nid = OBJ_obj2nid(X509_EXTENSION_get_object(ext));
      if (nid == 142) {
        if ((inv_date = X509V3_EXT_d2i(ext)) == ((void *)0)) {
          crl->flags |= 128;
          (ERR_new(), ERR_set_debug("crypto/x509/x_crl.c", 192, __func__), ERR_set_error)(13, 184, "invalidityDate in CRL is not well-formed");
          return 0;
        }
        ASN1_GENERALIZEDTIME_free(inv_date);
      }
      if (X509_EXTENSION_get_critical(ext)) {
        if (nid == 771)
          continue;
        crl->flags |= 512;
      }
    }
  }
  return 1;
}

c_fn static int crl_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  X509_CRL * crl = (X509_CRL *)*pval;
  struct stack_st_X509_EXTENSION * exts;
  X509_EXTENSION * ext;
  int idx;
  int i;
  switch (operation) {
  case 4:
    if (crl->meth->crl_free) {
      if (!crl->meth->crl_free(crl))
        return 0;
    }
  AUTHORITY_KEYID_free(crl->akid);
  ISSUING_DIST_POINT_free(crl->idp);
  ASN1_INTEGER_free(crl->crl_number);
  ASN1_INTEGER_free(crl->base_crl_number);
  OPENSSL_sk_pop_free(ossl_check_GENERAL_NAMES_sk_type(crl->issuers), ossl_check_GENERAL_NAMES_freefunc_type(GENERAL_NAMES_free));
  case 1:
    crl->idp = ((void *)0);
  crl->akid = ((void *)0);
  crl->flags = 0;
  crl->idp_flags = 0;
  crl->idp_reasons = 32895;
  crl->meth = default_crl_method;
  crl->meth_data = ((void *)0);
  crl->issuers = ((void *)0);
  crl->crl_number = ((void *)0);
  crl->base_crl_number = ((void *)0);
  break;
  case 5:
    if (!ossl_x509_internal_fingerprint((X509_CRL_it()), crl, crl->fingerprint))
      crl->flags |= 1048576;
  crl->idp = X509_CRL_get_ext_d2i(crl, 770, &i, ((void *)0));
  if (crl->idp == ((void *)0) && i != -1) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_crl.c", 254, __func__), ERR_set_error)(13, 183, "CRL: malformed CRL issuing distribution point");
    return 0;
  }
  if (crl->idp != ((void *)0)) {
    if (!setup_idp(crl, crl->idp))
      crl->flags |= 128;
  } else
    if (i != -1) {
      crl->flags |= 128;
    }
  crl->akid = X509_CRL_get_ext_d2i(crl, 90, &i, ((void *)0));
  if (crl->akid == ((void *)0) && i != -1)
    crl->flags |= 128;
  crl->crl_number = X509_CRL_get_ext_d2i(crl, 88, &i, ((void *)0));
  if (crl->crl_number == ((void *)0) && i != -1) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_crl.c", 273, __func__), ERR_set_error)(13, 183, "CRL: malformed CRL number extension");
    return 0;
  }
  crl->base_crl_number = X509_CRL_get_ext_d2i(crl, 140, &i, ((void *)0));
  if (crl->base_crl_number == ((void *)0) && i != -1) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_crl.c", 279, __func__), ERR_set_error)(13, 183, "CRL: malformed Delta CRL Indicator");
    return 0;
  }
  if (crl->base_crl_number && !crl->crl_number)
    crl->flags |= 128;
  exts = crl->crl.extensions;
  for (idx = 0; idx < OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts)); idx++) {
    int nid;
    ext = ((X509_EXTENSION *)OPENSSL_sk_value(ossl_check_const_X509_EXTENSION_sk_type(exts), (idx)));
    nid = OBJ_obj2nid(X509_EXTENSION_get_object(ext));
    if (nid == 857)
      crl->flags |= 4096;
    if (X509_EXTENSION_get_critical(ext)) {
      if ((nid == 770) || (nid == 90) || (nid == 140))
        continue;
      crl->flags |= 512;
      break;
    }
  }
  if (!crl_set_issuers(crl))
    return 0;
  if (crl->meth->crl_init) {
    if (crl->meth->crl_init(crl) == 0)
      return 0;
  }
  crl->flags |= 256;
  break;
  case 3:
    if (crl->meth != ((void *)0) && crl->meth->crl_free != ((void *)0)) {
      if (!crl->meth->crl_free(crl))
        return 0;
    }
  AUTHORITY_KEYID_free(crl->akid);
  ISSUING_DIST_POINT_free(crl->idp);
  ASN1_INTEGER_free(crl->crl_number);
  ASN1_INTEGER_free(crl->base_crl_number);
  OPENSSL_sk_pop_free(ossl_check_GENERAL_NAMES_sk_type(crl->issuers), ossl_check_GENERAL_NAMES_freefunc_type(GENERAL_NAMES_free));
  CRYPTO_free(crl->propq, "crypto/x509/x_crl.c", 333);
  break;
  case 15:
    {
      X509_CRL * old = exarg;
      if (!ossl_x509_crl_set0_libctx(crl, old->libctx, old->propq))
        return 0;
    }
  break;
  }
  return 1;
}

c_fn static int setup_idp(X509_CRL * crl, ISSUING_DIST_POINT * idp) {
  int idp_only = 0;
  int ret = 0;
  crl->idp_flags |= 1;
  if (idp->onlyuser > 0) {
    idp_only++;
    crl->idp_flags |= 4;
  }
  if (idp->onlyCA > 0) {
    idp_only++;
    crl->idp_flags |= 8;
  }
  if (idp->onlyattr > 0) {
    idp_only++;
    crl->idp_flags |= 16;
  }
  if (idp_only > 1)
    crl->idp_flags |= 2;
  if (idp->indirectCRL > 0)
    crl->idp_flags |= 32;
  if (idp->onlysomereasons) {
    crl->idp_flags |= 64;
    if (idp->onlysomereasons->length > 0)
      crl->idp_reasons = idp->onlysomereasons->data[0];
    if (idp->onlysomereasons->length > 1)
      crl->idp_reasons |= (idp->onlysomereasons->data[1] << 8);
    crl->idp_reasons &= 32895;
  }
  ret = DIST_POINT_set_dpname(idp->distpoint, X509_CRL_get_issuer(crl));
  if (crl->idp_flags == 1 && idp->distpoint == ((void *)0))
    crl->idp_flags |= 2;
  return ret;
}

c_global static const ASN1_AUX X509_CRL_aux = { ((void *)0), 1, __builtin_offsetof(X509_CRL, references), __builtin_offsetof(X509_CRL, lock), crl_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE X509_CRL_seq_tt[3] = { { ((1 << 12)), (0), __builtin_offsetof(X509_CRL, crl), "crl", (X509_CRL_INFO_it) }, { ((1 << 12)), (0), __builtin_offsetof(X509_CRL, sig_alg), "sig_alg", (X509_ALGOR_it) }, { ((1 << 12)), (0), __builtin_offsetof(X509_CRL, signature), "signature", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * X509_CRL_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_CRL_seq_tt, (sizeof((X509_CRL_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &X509_CRL_aux, (sizeof(X509_CRL)), "X509_CRL" };
  return &local_it;
}

c_fn X509_REVOKED * d2i_X509_REVOKED(X509_REVOKED * * a, const unsigned char * * in, long len) {
  return (X509_REVOKED *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_REVOKED_it()));
}

c_fn int i2d_X509_REVOKED(const X509_REVOKED * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_REVOKED_it()));
}

c_fn X509_REVOKED * X509_REVOKED_new(void) {
  return (X509_REVOKED *)ASN1_item_new((X509_REVOKED_it()));
}

c_fn void X509_REVOKED_free(X509_REVOKED * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_REVOKED_it()));
}

c_fn X509_REVOKED * X509_REVOKED_dup(const X509_REVOKED * x) {
  return ASN1_item_dup((X509_REVOKED_it()), x);
}

c_fn X509_CRL_INFO * d2i_X509_CRL_INFO(X509_CRL_INFO * * a, const unsigned char * * in, long len) {
  return (X509_CRL_INFO *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_CRL_INFO_it()));
}

c_fn int i2d_X509_CRL_INFO(const X509_CRL_INFO * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_CRL_INFO_it()));
}

c_fn X509_CRL_INFO * X509_CRL_INFO_new(void) {
  return (X509_CRL_INFO *)ASN1_item_new((X509_CRL_INFO_it()));
}

c_fn void X509_CRL_INFO_free(X509_CRL_INFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_CRL_INFO_it()));
}

c_fn X509_CRL * d2i_X509_CRL(X509_CRL * * a, const unsigned char * * in, long len) {
  return (X509_CRL *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_CRL_it()));
}

c_fn int i2d_X509_CRL(const X509_CRL * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_CRL_it()));
}

c_fn X509_CRL * X509_CRL_new(void) {
  return (X509_CRL *)ASN1_item_new((X509_CRL_it()));
}

c_fn void X509_CRL_free(X509_CRL * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_CRL_it()));
}

c_fn X509_CRL * X509_CRL_dup(const X509_CRL * x) {
  return ASN1_item_dup((X509_CRL_it()), x);
}

c_fn static int X509_REVOKED_cmp(const X509_REVOKED *const * a, const X509_REVOKED *const * b) {
  return (ASN1_STRING_cmp((ASN1_STRING *)&(*a)->serialNumber, (ASN1_STRING *)&(*b)->serialNumber));
}

c_fn X509_CRL * X509_CRL_new_ex(OSSL_LIB_CTX * libctx, const char * propq) {
  X509_CRL * crl = ((void *)0);
  crl = (X509_CRL *)ASN1_item_new((X509_CRL_it()));
  if (!ossl_x509_crl_set0_libctx(crl, libctx, propq)) {
    X509_CRL_free(crl);
    crl = ((void *)0);
  }
  return crl;
}

c_fn int X509_CRL_add0_revoked(X509_CRL * crl, X509_REVOKED * rev) {
  X509_CRL_INFO * inf;
  inf = &crl->crl;
  if (inf->revoked == ((void *)0))
    inf->revoked = ((struct stack_st_X509_REVOKED *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new(ossl_check_X509_REVOKED_compfunc_type(X509_REVOKED_cmp)), sk_X509_REVOKED_cmpfunc_thunk), sk_X509_REVOKED_copyfunc_thunk), sk_X509_REVOKED_freefunc_thunk));
  if (inf->revoked == ((void *)0) || !OPENSSL_sk_push(ossl_check_X509_REVOKED_sk_type(inf->revoked), ossl_check_X509_REVOKED_type(rev))) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_crl.c", 438, __func__), ERR_set_error)((13), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  inf->enc.modified = 1;
  return 1;
}

c_fn int X509_CRL_verify(X509_CRL * crl, EVP_PKEY * r) {
  if (crl->meth->crl_verify)
    return crl->meth->crl_verify(crl, r);
  return 0;
}

c_fn int X509_CRL_get0_by_serial(X509_CRL * crl, X509_REVOKED * * ret, const ASN1_INTEGER * serial) {
  if (crl->meth->crl_lookup)
    return crl->meth->crl_lookup(crl, ret, serial, ((void *)0));
  return 0;
}

c_fn int X509_CRL_get0_by_cert(X509_CRL * crl, X509_REVOKED * * ret, const X509 * x) {
  if (crl->meth->crl_lookup)
    return crl->meth->crl_lookup(crl, ret, X509_get0_serialNumber(x), X509_get_issuer_name(x));
  return 0;
}

c_fn static int def_crl_verify_ex(X509_CRL * crl, EVP_PKEY * r, OSSL_LIB_CTX * libctx, const char * propq) {
  if (X509_ALGOR_cmp(&crl->sig_alg, &crl->crl.sig_alg) != 0) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_crl.c", 473, __func__), ERR_set_error)((11), (147), ((void *)0));
    return 0;
  }
  return ASN1_item_verify_ex((X509_CRL_INFO_it()), &crl->sig_alg, &crl->signature, &crl->crl, ((void *)0), r, libctx, propq);
}

c_fn static int def_crl_verify(X509_CRL * crl, EVP_PKEY * r) {
  return def_crl_verify_ex(crl, r, crl->libctx, crl->propq);
}

c_fn int ossl_x509_crl_verify_ex(X509_CRL * crl, EVP_PKEY * r, OSSL_LIB_CTX * libctx, const char * propq) {
  if (crl->meth->crl_verify != def_crl_verify)
    return X509_CRL_verify(crl, r);
  return def_crl_verify_ex(crl, r, libctx, propq);
}

c_fn static int crl_revoked_issuer_match(X509_CRL * crl, const X509_NAME * nm, X509_REVOKED * rev) {
  int i;
  if (!rev->issuer) {
    if (!nm)
      return 1;
    if (!X509_NAME_cmp(nm, X509_CRL_get_issuer(crl)))
      return 1;
    return 0;
  }
  if (!nm)
    nm = X509_CRL_get_issuer(crl);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(rev->issuer)); i++) {
    GENERAL_NAME * gen = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(rev->issuer), (i)));
    if (gen->type != 4)
      continue;
    if (!X509_NAME_cmp(nm, gen->d.directoryName))
      return 1;
  }
  return 0;
}

c_fn static int def_crl_lookup(X509_CRL * crl, X509_REVOKED * * ret, const ASN1_INTEGER * serial, const X509_NAME * issuer) {
  X509_REVOKED rtmp;
  X509_REVOKED * rev;
  int idx;
  int num;
  if (crl->crl.revoked == ((void *)0))
    return 0;
  if (!OPENSSL_sk_is_sorted(ossl_check_const_X509_REVOKED_sk_type(crl->crl.revoked))) {
    if (!CRYPTO_THREAD_write_lock(crl->lock))
      return 0;
    OPENSSL_sk_sort(ossl_check_X509_REVOKED_sk_type(crl->crl.revoked));
    CRYPTO_THREAD_unlock(crl->lock);
  }
  rtmp.serialNumber = *serial;
  idx = OPENSSL_sk_find(ossl_check_X509_REVOKED_sk_type(crl->crl.revoked), ossl_check_X509_REVOKED_type(&rtmp));
  if (idx < 0)
    return 0;
  for (num = OPENSSL_sk_num(ossl_check_const_X509_REVOKED_sk_type(crl->crl.revoked)); idx < num; idx++) {
    rev = ((X509_REVOKED *)OPENSSL_sk_value(ossl_check_const_X509_REVOKED_sk_type(crl->crl.revoked), (idx)));
    if (ASN1_INTEGER_cmp(&rev->serialNumber, serial))
      return 0;
    if (crl_revoked_issuer_match(crl, issuer, rev)) {
      if (ret)
        *ret = rev;
      if (rev->reason == 8)
        return 2;
      return 1;
    }
  }
  return 0;
}

c_fn void X509_CRL_set_default_method(const X509_CRL_METHOD * meth) {
  if (meth == ((void *)0))
    default_crl_method = &int_crl_meth;
  else
    default_crl_method = meth;
}

c_fn X509_CRL_METHOD * X509_CRL_METHOD_new(int (*crl_init)(X509_CRL *), int (*crl_free)(X509_CRL *), int (*crl_lookup)(X509_CRL *, X509_REVOKED * *, const ASN1_INTEGER *, const X509_NAME *), int (*crl_verify)(X509_CRL *, EVP_PKEY *)) {
  X509_CRL_METHOD * m = CRYPTO_malloc((sizeof((*m))), "crypto/x509/x_crl.c", 578);
  if (m == ((void *)0))
    return ((void *)0);
  m->crl_init = crl_init;
  m->crl_free = crl_free;
  m->crl_lookup = crl_lookup;
  m->crl_verify = crl_verify;
  m->flags = 1;
  return m;
}

c_fn void X509_CRL_METHOD_free(X509_CRL_METHOD * m) {
  if (m == ((void *)0) || !(m->flags & 1))
    return;
  CRYPTO_free(m, "crypto/x509/x_crl.c", 594);
}

c_fn void X509_CRL_set_meth_data(X509_CRL * crl, void * dat) {
  crl->meth_data = dat;
}

c_fn void * X509_CRL_get_meth_data(X509_CRL * crl) {
  return crl->meth_data;
}

c_fn int ossl_x509_crl_set0_libctx(X509_CRL * x, OSSL_LIB_CTX * libctx, const char * propq) {
  if (x != ((void *)0)) {
    x->libctx = libctx;
    CRYPTO_free(x->propq, "crypto/x509/x_crl.c", 612);
    x->propq = ((void *)0);
    if (propq != ((void *)0)) {
      x->propq = CRYPTO_strdup(propq, "crypto/x509/x_crl.c", 615);
      if (x->propq == ((void *)0))
        return 0;
    }
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.XCrl
