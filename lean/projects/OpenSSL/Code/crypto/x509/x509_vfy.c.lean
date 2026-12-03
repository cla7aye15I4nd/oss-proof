import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509Vfy

open C99

c_tu_begin sourceTU "crypto/x509/x509_vfy.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef __time_t time_t;

c_struct tm {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
  int tm_wday;
  int tm_yday;
  int tm_isdst;
  long tm_gmtoff;
  const char * tm_zone;
};

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_proto int ossl_ascii_isdigit(int c);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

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

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto void * OPENSSL_sk_delete_ptr(OPENSSL_STACK * st, const void * p);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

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

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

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

c_fwd struct X509_VERIFY_PARAM_st;

c_typedef struct X509_VERIFY_PARAM_st X509_VERIFY_PARAM;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct X509_POLICY_TREE_st;

c_typedef struct X509_POLICY_TREE_st X509_POLICY_TREE;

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

c_fwd struct ocsp_response_st;

c_typedef struct ocsp_response_st OCSP_RESPONSE;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto int CRYPTO_new_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto void CRYPTO_free_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto int CRYPTO_set_ex_data(CRYPTO_EX_DATA * ad, int idx, void * val);

c_proto void * CRYPTO_get_ex_data(const CRYPTO_EX_DATA * ad, int idx);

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

c_proto int ASN1_INTEGER_cmp(const ASN1_INTEGER * x, const ASN1_INTEGER * y);

c_proto ASN1_UTCTIME * ASN1_UTCTIME_adj(ASN1_UTCTIME * s, time_t t, int offset_day, long offset_sec);

c_proto ASN1_GENERALIZEDTIME * ASN1_GENERALIZEDTIME_adj(ASN1_GENERALIZEDTIME * s, time_t t, int offset_day, long offset_sec);

c_proto int ASN1_TIME_diff(int * pday, int * psec, const ASN1_TIME * from, const ASN1_TIME * to);

c_proto int ASN1_OCTET_STRING_cmp(const ASN1_OCTET_STRING * a, const ASN1_OCTET_STRING * b);

c_proto ASN1_TIME * ASN1_TIME_adj(ASN1_TIME * s, time_t t, int offset_day, long offset_sec);

c_proto int ASN1_TIME_to_tm(const ASN1_TIME * s, struct tm * tm);

c_proto int ASN1_TIME_compare(const ASN1_TIME * a, const ASN1_TIME * b);

c_proto int i2t_ASN1_OBJECT(char * buf, int buf_len, const ASN1_OBJECT * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int EVP_Digest(const void * data, size_t count, unsigned char * md, unsigned int * size, const EVP_MD * type, ENGINE * impl);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_PKEY_get_id(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_get_security_bits(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_copy_parameters(EVP_PKEY * to, const EVP_PKEY * from);

c_proto int EVP_PKEY_missing_parameters(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_get_int_param(const EVP_PKEY * pkey, const char * key_name, int * out);

c_fwd struct stack_st_X509_NAME;

c_typedef int (*sk_X509_NAME_compfunc)(const X509_NAME *const *, const X509_NAME *const *);

c_typedef void (*sk_X509_NAME_freefunc)(X509_NAME *);

c_typedef X509_NAME * (*sk_X509_NAME_copyfunc)(const X509_NAME *);

c_fn static inline void sk_X509_NAME_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_NAME_freefunc freefunc = (sk_X509_NAME_freefunc)freefunc_arg;
  freefunc((X509_NAME *)ptr);
}

c_fn static inline void * sk_X509_NAME_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_NAME_copyfunc copyfunc = (sk_X509_NAME_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_NAME *)ptr);
}

c_fn static inline int sk_X509_NAME_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_NAME *const *, const X509_NAME *const *) = (int (*)(const X509_NAME *const *, const X509_NAME *const *))(cmp);
  const X509_NAME *const * at = (const X509_NAME *const *)a;
  const X509_NAME *const * bt = (const X509_NAME *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_NAME * ossl_check_X509_NAME_type(X509_NAME * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_NAME_sk_type(const struct stack_st_X509_NAME * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_NAME_sk_type(struct stack_st_X509_NAME * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_X509_NAME_compfunc_type(sk_X509_NAME_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_NAME_freefunc_type(sk_X509_NAME_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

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
c_fn static inline X509 * ossl_check_X509_type(X509 * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_sk_type(struct stack_st_X509 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_X509_REVOKED;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_REVOKED_sk_type(const struct stack_st_X509_REVOKED * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_X509_CRL;

c_typedef void (*sk_X509_CRL_freefunc)(X509_CRL *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_CRL_sk_type(const struct stack_st_X509_CRL * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_CRL_sk_type(struct stack_st_X509_CRL * sk) {
  return (OPENSSL_STACK *)sk;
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

c_fwd struct X509_name_entry_st;

c_typedef struct X509_name_entry_st X509_NAME_ENTRY;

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

c_fwd struct stack_st_OCSP_RESPONSE;

c_pp "__attribute__((unused))"
c_fn static inline int sk_OCSP_RESPONSE_num(const struct stack_st_OCSP_RESPONSE * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OCSP_RESPONSE * sk_OCSP_RESPONSE_value(const struct stack_st_OCSP_RESPONSE * sk, int idx) {
  return (OCSP_RESPONSE *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_typedef enum { X509_LU_NONE = 0, X509_LU_X509, X509_LU_CRL } X509_LOOKUP_TYPE;

c_fwd struct stack_st_X509_LOOKUP;

c_fwd struct stack_st_X509_OBJECT;

c_proto int X509_TRUST_get_by_id(int id);

c_proto int X509_check_trust(const X509 * x, int id, int flags);

c_proto int X509_verify_cert(X509_STORE_CTX * ctx);

c_typedef int (*X509_STORE_CTX_verify_cb)(int, X509_STORE_CTX *);

c_typedef int (*X509_STORE_CTX_verify_fn)(X509_STORE_CTX *);

c_typedef int (*X509_STORE_CTX_get_issuer_fn)(X509 * *, X509_STORE_CTX *, const X509 *);

c_typedef int (*X509_STORE_CTX_check_issued_fn)(X509_STORE_CTX *, const X509 *, const X509 *);

c_typedef int (*X509_STORE_CTX_check_revocation_fn)(X509_STORE_CTX *);

c_typedef int (*X509_STORE_CTX_get_crl_fn)(X509_STORE_CTX *, X509_CRL * *, X509 *);

c_typedef int (*X509_STORE_CTX_check_crl_fn)(X509_STORE_CTX *, X509_CRL *);

c_typedef int (*X509_STORE_CTX_cert_crl_fn)(X509_STORE_CTX *, X509_CRL *, X509 *);

c_typedef int (*X509_STORE_CTX_check_policy_fn)(X509_STORE_CTX *);

c_typedef struct stack_st_X509 * (*X509_STORE_CTX_lookup_certs_fn)(const X509_STORE_CTX *, const X509_NAME *);

c_typedef struct stack_st_X509_CRL * (*X509_STORE_CTX_lookup_crls_fn)(const X509_STORE_CTX *, const X509_NAME *);

c_typedef int (*X509_STORE_CTX_cleanup_fn)(X509_STORE_CTX *);

c_proto X509_OBJECT * X509_OBJECT_new(void);

c_proto void X509_OBJECT_free(X509_OBJECT * a);

c_proto struct stack_st_X509 * X509_STORE_CTX_get1_certs(const X509_STORE_CTX * xs, const X509_NAME * nm);

c_proto struct stack_st_X509_CRL * X509_STORE_CTX_get1_crls(const X509_STORE_CTX * st, const X509_NAME * nm);

c_proto X509_STORE_CTX * X509_STORE_CTX_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto int X509_STORE_CTX_get1_issuer(X509 * * issuer, X509_STORE_CTX * ctx, const X509 * x);

c_proto void X509_STORE_CTX_free(X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_init(X509_STORE_CTX * ctx, X509_STORE * trust_store, const X509 * target, struct stack_st_X509 * untrusted);

c_proto void X509_STORE_CTX_set0_trusted_stack(X509_STORE_CTX * ctx, struct stack_st_X509 * sk);

c_proto void X509_STORE_CTX_cleanup(X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_purpose_inherit(X509_STORE_CTX * ctx, int def_purpose, int purpose, int trust);

c_proto void X509_STORE_CTX_set0_param(X509_STORE_CTX * ctx, X509_VERIFY_PARAM * param);

c_proto int X509_STORE_CTX_set_default(X509_STORE_CTX * ctx, const char * name);

c_proto X509_VERIFY_PARAM * X509_VERIFY_PARAM_new(void);

c_proto void X509_VERIFY_PARAM_free(X509_VERIFY_PARAM * param);

c_proto int X509_VERIFY_PARAM_inherit(X509_VERIFY_PARAM * to, const X509_VERIFY_PARAM * from);

c_proto int X509_VERIFY_PARAM_set_flags(X509_VERIFY_PARAM * param, unsigned long flags);

c_proto unsigned long X509_VERIFY_PARAM_get_flags(const X509_VERIFY_PARAM * param);

c_proto void X509_VERIFY_PARAM_set_depth(X509_VERIFY_PARAM * param, int depth);

c_proto time_t X509_VERIFY_PARAM_get_time(const X509_VERIFY_PARAM * param);

c_proto void X509_VERIFY_PARAM_set_time(X509_VERIFY_PARAM * param, time_t t);

c_proto const X509_VERIFY_PARAM * X509_VERIFY_PARAM_lookup(const char * name);

c_proto int X509_policy_check(X509_POLICY_TREE * * ptree, int * pexplicit_policy, struct stack_st_X509 * certs, struct stack_st_ASN1_OBJECT * policy_oids, unsigned int flags);

c_proto void X509_policy_tree_free(X509_POLICY_TREE * tree);

c_proto int X509_verify(const X509 * a, EVP_PKEY * r);

c_proto int X509_self_signed(const X509 * cert, int verify_signature);

c_proto int X509_CRL_verify(X509_CRL * a, EVP_PKEY * r);

c_proto int X509_CRL_sign(X509_CRL * x, EVP_PKEY * pkey, const EVP_MD * md);

c_proto extern X509_REVOKED * X509_REVOKED_dup(const X509_REVOKED * a);

c_proto int X509_ALGOR_cmp(const X509_ALGOR * a, const X509_ALGOR * b);

c_proto extern X509_NAME * X509_NAME_dup(const X509_NAME * a);

c_proto extern int X509_cmp_time(const ASN1_TIME * s, const time_t * t);

c_proto ASN1_TIME * X509_time_adj(ASN1_TIME * s, long adj, const time_t * t);

c_proto ASN1_TIME * X509_time_adj_ex(ASN1_TIME * s, int offset_day, long offset_sec, const time_t * t);

c_proto extern int i2d_X509_PUBKEY(const X509_PUBKEY * a, unsigned char * * out);

c_proto int X509_get_pubkey_parameters(EVP_PKEY * pkey, const struct stack_st_X509 * chain);

c_proto extern int i2d_PUBKEY(const EVP_PKEY * a, unsigned char * * out);

c_proto extern void X509_NAME_ENTRY_free(X509_NAME_ENTRY * a);

c_proto extern void X509_NAME_free(X509_NAME * a);

c_proto extern void X509_free(X509 * a);

c_proto extern int i2d_X509(const X509 * a, unsigned char * * out);

c_proto extern void X509_REVOKED_free(X509_REVOKED * a);

c_proto extern void X509_CRL_free(X509_CRL * a);

c_proto X509_CRL * X509_CRL_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto int X509_CRL_add0_revoked(X509_CRL * crl, X509_REVOKED * rev);

c_proto int X509_CRL_get0_by_serial(X509_CRL * crl, X509_REVOKED * * ret, const ASN1_INTEGER * serial);

c_proto int X509_CRL_get0_by_cert(X509_CRL * crl, X509_REVOKED * * ret, const X509 * x);

c_proto long X509_get_version(const X509 * x);

c_proto const X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto const ASN1_TIME * X509_get0_notBefore(const X509 * x);

c_proto const ASN1_TIME * X509_get0_notAfter(const X509 * x);

c_proto int X509_up_ref(X509 * x);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_proto const X509_PUBKEY * X509_get_X509_PUBKEY(const X509 * x);

c_proto const struct stack_st_X509_EXTENSION * X509_get0_extensions(const X509 * x);

c_proto int X509_CRL_set_version(X509_CRL * x, long version);

c_proto int X509_CRL_set_issuer_name(X509_CRL * x, const X509_NAME * name);

c_proto int X509_CRL_set1_lastUpdate(X509_CRL * x, const ASN1_TIME * tm);

c_proto int X509_CRL_set1_nextUpdate(X509_CRL * x, const ASN1_TIME * tm);

c_proto int X509_CRL_up_ref(X509_CRL * crl);

c_proto const ASN1_TIME * X509_CRL_get0_lastUpdate(const X509_CRL * crl);

c_proto const ASN1_TIME * X509_CRL_get0_nextUpdate(const X509_CRL * crl);

c_proto const X509_NAME * X509_CRL_get_issuer(const X509_CRL * crl);

c_proto struct stack_st_X509_REVOKED * X509_CRL_get_REVOKED(const X509_CRL * crl);

c_proto int X509_chain_check_suiteb(int * perror_depth, const X509 * x, struct stack_st_X509 * chain, unsigned long flags);

c_proto int X509_CRL_check_suiteb(X509_CRL * crl, EVP_PKEY * pk, unsigned long flags);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

c_proto struct stack_st_X509 * X509_chain_up_ref(struct stack_st_X509 * chain);

c_proto int X509_add_cert(struct stack_st_X509 * sk, const X509 * cert, int flags);

c_proto int X509_add_certs(struct stack_st_X509 * sk, const struct stack_st_X509 * certs, int flags);

c_proto int X509_cmp(const X509 * a, const X509 * b);

c_proto int X509_NAME_cmp(const X509_NAME * a, const X509_NAME * b);

c_proto int X509_NAME_entry_count(const X509_NAME * name);

c_proto const X509_NAME_ENTRY * X509_NAME_get_entry(const X509_NAME * name, int loc);

c_proto X509_NAME_ENTRY * X509_NAME_delete_entry(X509_NAME * name, int loc);

c_proto const ASN1_OBJECT * X509_NAME_ENTRY_get_object(const X509_NAME_ENTRY * ne);

c_proto int X509_NAME_ENTRY_set(const X509_NAME_ENTRY * ne);

c_proto void * X509_get_ext_d2i(const X509 * x, int nid, int * crit, int * idx);

c_proto int X509_CRL_get_ext_count(const X509_CRL * x);

c_proto int X509_CRL_get_ext_by_NID(const X509_CRL * x, int nid, int lastpos);

c_proto const X509_EXTENSION * X509_CRL_get_ext(const X509_CRL * x, int loc);

c_proto int X509_CRL_add_ext(X509_CRL * x, const X509_EXTENSION * ex, int loc);

c_proto int X509_CRL_add1_ext_i2d(X509_CRL * x, int nid, void * value, int crit, unsigned long flags);

c_proto const ASN1_OCTET_STRING * X509_EXTENSION_get_data(const X509_EXTENSION * ne);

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

c_struct DIST_POINT_st {
  DIST_POINT_NAME * distpoint;
  ASN1_BIT_STRING * reasons;
  GENERAL_NAMES * CRLissuer;
  int dp_reasons;
};

c_fwd struct stack_st_DIST_POINT;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_DIST_POINT_sk_type(const struct stack_st_DIST_POINT * sk) {
  return (const OPENSSL_STACK *)sk;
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

c_proto extern GENERAL_NAME * GENERAL_NAME_new(void);

c_proto extern void GENERAL_NAME_free(GENERAL_NAME * a);

c_proto int GENERAL_NAME_cmp(GENERAL_NAME * a, GENERAL_NAME * b);

c_proto extern void GENERAL_NAMES_free(GENERAL_NAMES * a);

c_proto void GENERAL_NAME_set0_value(GENERAL_NAME * a, int type, void * value);

c_proto int NAME_CONSTRAINTS_check(const X509 * x, NAME_CONSTRAINTS * nc);

c_proto int NAME_CONSTRAINTS_check_CN(const X509 * x, NAME_CONSTRAINTS * nc);

c_proto int X509_check_ca(const X509 * x);

c_proto int X509_check_purpose(const X509 * x, int id, int ca);

c_proto int X509_check_akid(const X509 * issuer, const AUTHORITY_KEYID * akid);

c_proto int X509_PURPOSE_get_by_id(int id);

c_proto X509_PURPOSE * X509_PURPOSE_get0(int idx);

c_proto int X509_PURPOSE_get_trust(const X509_PURPOSE * xp);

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

c_proto int X509v3_asid_validate_path(X509_STORE_CTX * arg0);

c_proto int X509v3_addr_validate_path(X509_STORE_CTX * arg0);

c_fwd struct ocsp_cert_id_st;

c_typedef struct ocsp_cert_id_st OCSP_CERTID;

c_fwd struct ocsp_single_response_st;

c_typedef struct ocsp_single_response_st OCSP_SINGLERESP;

c_fwd struct ocsp_basic_response_st;

c_typedef struct ocsp_basic_response_st OCSP_BASICRESP;

c_proto OCSP_CERTID * OCSP_cert_to_id(const EVP_MD * dgst, const X509 * subject, const X509 * issuer);

c_proto int OCSP_response_status(OCSP_RESPONSE * resp);

c_proto OCSP_BASICRESP * OCSP_response_get1_basic(OCSP_RESPONSE * resp);

c_proto int OCSP_resp_count(OCSP_BASICRESP * bs);

c_proto OCSP_SINGLERESP * OCSP_resp_get0(OCSP_BASICRESP * bs, int idx);

c_proto int OCSP_resp_find_status(OCSP_BASICRESP * bs, OCSP_CERTID * id, int * status, int * reason, ASN1_GENERALIZEDTIME * * revtime, ASN1_GENERALIZEDTIME * * thisupd, ASN1_GENERALIZEDTIME * * nextupd);

c_proto int OCSP_check_validity(ASN1_GENERALIZEDTIME * thisupd, ASN1_GENERALIZEDTIME * nextupd, long sec, long maxsec);

c_proto int OCSP_id_cmp(const OCSP_CERTID * a, const OCSP_CERTID * b);

c_proto int OCSP_id_get0_info(ASN1_OCTET_STRING * * piNameHash, ASN1_OBJECT * * pmd, ASN1_OCTET_STRING * * pikeyHash, ASN1_INTEGER * * pserial, OCSP_CERTID * cid);

c_proto const OCSP_CERTID * OCSP_SINGLERESP_get0_id(const OCSP_SINGLERESP * x);

c_proto extern void OCSP_BASICRESP_free(OCSP_BASICRESP * a);

c_proto extern void OCSP_CERTID_free(OCSP_CERTID * a);

c_proto int OCSP_basic_verify(OCSP_BASICRESP * bs, const struct stack_st_X509 * certs, X509_STORE * st, unsigned long flags);

c_proto int OPENSSL_tm_to_posix(const struct tm * tm, int64_t * out);

c_global extern const char *const OSSL_PKEY_PARAM_ec_decoded_from_explicit_params;

c_struct danetls_record_st {
  uint8_t usage;
  uint8_t selector;
  uint8_t mtype;
  unsigned char * data;
  size_t dlen;
  EVP_PKEY * spki;
};

c_typedef struct danetls_record_st danetls_record;

c_fwd struct stack_st_danetls_record;

c_pp "__attribute__((unused))"
c_fn static inline int sk_danetls_record_num(const struct stack_st_danetls_record * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline danetls_record * sk_danetls_record_value(const struct stack_st_danetls_record * sk, int idx) {
  return (danetls_record *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_struct dane_ctx_st {
  const EVP_MD * * mdevp;
  uint8_t * mdord;
  uint8_t mdmax;
  unsigned long flags;
};

c_struct ssl_dane_st {
  struct dane_ctx_st * dctx;
  struct stack_st_danetls_record * trecs;
  struct stack_st_X509 * certs;
  danetls_record * mtlsa;
  X509 * mcert;
  uint32_t umask;
  int mdpth;
  int pdpth;
  unsigned long flags;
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

c_proto int ossl_x509v3_cache_extensions(const X509 * x);

c_proto X509_NAME * ossl_dist_point_name_full(const struct DIST_POINT_NAME_st * dpn, const X509_NAME * iname);

c_proto int ossl_x509_verify_ex(const X509 * a, EVP_PKEY * r, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_x509_crl_verify_ex(X509_CRL * crl, EVP_PKEY * r, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_x509_get_signature_info_ex(const X509 * x, int * mdnid, int * pknid, int * secbits, uint32_t * flags, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_x509_add_cert_new(struct stack_st_X509 * * sk, const X509 * cert, int flags);

c_proto int ossl_x509_add_certs_new(struct stack_st_X509 * * p_sk, const struct stack_st_X509 * certs, int flags);

c_proto int ossl_x509_check_cert_time(X509_STORE_CTX * ctx, X509 * x, int depth);

c_proto int ossl_x509_check_crl_time(X509_STORE_CTX * ctx, X509_CRL * crl, int notify);

c_proto int ossl_x509_check_host(const X509 * x, const char * chk, size_t chklen, unsigned int flags, char * * peername);

c_proto int ossl_x509_check_ip(const X509 * x, const unsigned char * chk, size_t chklen, unsigned int flags);

c_struct ossl_x509_buffer_st {
  const uint8_t * data;
  size_t len;
};

c_typedef struct ossl_x509_buffer_st X509_BUFFER;

c_fwd struct stack_st_X509_BUFFER;

c_pp "__attribute__((unused))"
c_fn static inline int sk_X509_BUFFER_num(const struct stack_st_X509_BUFFER * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_BUFFER * sk_X509_BUFFER_value(const struct stack_st_X509_BUFFER * sk, int idx) {
  return (X509_BUFFER *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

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

c_proto int ossl_x509_likely_issued(const X509 * issuer, const X509 * subject);

c_proto int ossl_x509_signing_allowed(const X509 * issuer, const X509 * subject);

c_proto int ossl_x509_store_ctx_get_by_subject(const X509_STORE_CTX * ctx, X509_LOOKUP_TYPE type, const X509_NAME * name, X509_OBJECT * ret);

c_proto int ossl_x509_check_rfc822(X509 * x, const char * chk, size_t chklen, unsigned int flags);

c_proto int ossl_x509_check_smtputf8(X509 * x, const char * chk, size_t chklen, unsigned int flags);

c_proto static int x509_verify_x509(X509_STORE_CTX * ctx);

c_proto static int x509_verify_rpk(X509_STORE_CTX * ctx);

c_proto static int build_chain(X509_STORE_CTX * ctx);

c_proto static int verify_chain(X509_STORE_CTX * ctx);

c_proto static int verify_rpk(X509_STORE_CTX * ctx);

c_proto static int dane_verify(X509_STORE_CTX * ctx);

c_proto static int dane_verify_rpk(X509_STORE_CTX * ctx);

c_proto static int null_callback(int ok, X509_STORE_CTX * e);

c_proto static int check_issued(X509_STORE_CTX * ctx, const X509 * x, const X509 * issuer);

c_proto static int check_extensions(X509_STORE_CTX * ctx);

c_proto static int check_name_constraints(X509_STORE_CTX * ctx);

c_proto static int check_id(X509_STORE_CTX * ctx);

c_proto static int check_trust(X509_STORE_CTX * ctx, int num_untrusted);

c_proto static int check_revocation(X509_STORE_CTX * ctx);

c_proto static int revocation_check_end(X509_STORE_CTX * ctx, int check_all);

c_proto static int check_cert_ocsp_resp(X509_STORE_CTX * ctx);

c_proto static int check_cert_crl(X509_STORE_CTX * ctx);

c_proto static int check_policy(X509_STORE_CTX * ctx);

c_proto static int check_dane_issuer(X509_STORE_CTX * ctx, int depth);

c_proto static int check_cert_key_level(X509_STORE_CTX * ctx, X509 * cert);

c_proto static int check_key_level(X509_STORE_CTX * ctx, EVP_PKEY * pkey);

c_proto static int check_sig_level(X509_STORE_CTX * ctx, X509 * cert);

c_proto static int check_curve(X509 * cert);

c_proto static int get_crl_score(X509_STORE_CTX * ctx, X509 * * pissuer, unsigned int * preasons, X509_CRL * crl, X509 * x, struct stack_st_X509_NAME * * crldp_names, int * vfy_cb_err);

c_proto static int get_crl_delta(X509_STORE_CTX * ctx, X509_CRL * * pcrl, X509_CRL * * pdcrl, X509 * x, int * vfy_cb_err);

c_proto static void get_delta_sk(X509_STORE_CTX * ctx, X509_CRL * * dcrl, int * pcrl_score, X509_CRL * base, struct stack_st_X509_CRL * crls);

c_proto static void crl_akid_check(X509_STORE_CTX * ctx, X509_CRL * crl, X509 * * pissuer, int * pcrl_score);

c_proto static int matching_crl_issuer_and_akid(const X509_CRL * crl, const X509 * issuer, const X509_NAME * crl_issuer_name);

c_proto static int crl_crldp_check(X509 * x, X509_CRL * crl, int crl_score, unsigned int * preasons, struct stack_st_X509_NAME * * crldp_names, int * vfy_cb_err);

c_proto static int check_crl_path(X509_STORE_CTX * ctx, X509 * x);

c_proto static int check_crl_chain(X509_STORE_CTX * ctx, struct stack_st_X509 * cert_path, struct stack_st_X509 * crl_path);

c_proto static int internal_verify(X509_STORE_CTX * ctx);

c_proto static X509_NAME * crldp_full_name(const X509 * x, const DIST_POINT * dp);

c_fn static int null_callback(int ok, X509_STORE_CTX * e) {
  return ok;
}

c_fn int X509_self_signed(const X509 * cert, int verify_signature) {
  EVP_PKEY * pkey;
  if ((pkey = X509_get0_pubkey(cert)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 118, __func__), ERR_set_error)((11), (108), ((void *)0));
    return -1;
  }
  if (!ossl_x509v3_cache_extensions((X509 *)cert))
    return -1;
  if ((cert->ex_flags & 8192) == 0)
    return 0;
  if (!verify_signature)
    return 1;
  return X509_verify(cert, pkey);
}

c_fn static int lookup_cert_match(X509 * * result, X509_STORE_CTX * ctx, X509 * x) {
  struct stack_st_X509 * certs;
  X509 * xtmp = ((void *)0);
  int i;
  int ret;
  *result = ((void *)0);
  ERR_set_mark();
  certs = ctx->lookup_certs(ctx, X509_get_subject_name(x));
  ERR_pop_to_mark();
  if (certs == ((void *)0))
    return -1;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(certs)); i++) {
    xtmp = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(certs), (i)));
    if (X509_cmp(xtmp, x) == 0)
      break;
    xtmp = ((void *)0);
  }
  ret = xtmp != ((void *)0);
  if (ret) {
    if (!X509_up_ref(xtmp))
      ret = -1;
    else
      *result = xtmp;
  }
  OSSL_STACK_OF_X509_free(certs);
  return ret;
}

c_fn static int verify_cb_cert(X509_STORE_CTX * ctx, const X509 * x, int depth, int err) {
  if (depth < 0)
    depth = ctx->error_depth;
  else
    ctx->error_depth = depth;
  ctx->current_cert = x != ((void *)0) ? (X509 *)x : ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (depth)));
  if (err != 0)
    ctx->error = err;
  return ctx->verify_cb(0, ctx);
}

c_fn static int verify_cb_crl(X509_STORE_CTX * ctx, int err) {
  ctx->error = err;
  return ctx->verify_cb(0, ctx);
}

c_fn static int verify_cb_ocsp(X509_STORE_CTX * ctx, int err) {
  ctx->error = err;
  return ctx->verify_cb(0, ctx);
}

c_fn static int check_auth_level(X509_STORE_CTX * ctx) {
  int i;
  int num = OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain));
  if (ctx->param->auth_level <= 0)
    return 1;
  for (i = 0; i < num; ++i) {
    X509 * cert = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (i)));
    if ((i > 0 && !check_cert_key_level(ctx, cert)) && verify_cb_cert(ctx, cert, i, 67) == 0)
      return 0;
    if ((i < num - 1 && !check_sig_level(ctx, cert)) && verify_cb_cert(ctx, cert, i, 68) == 0)
      return 0;
  }
  return 1;
}

c_fn static int verify_rpk(X509_STORE_CTX * ctx) {
  if (ctx->verify != ((void *)0))
    return ctx->verify(ctx);
  return !!ctx->verify_cb(ctx->error == 0, ctx);
}

c_fn static int verify_chain(X509_STORE_CTX * ctx) {
  int err;
  int ok;
  if ((ok = build_chain(ctx)) <= 0 || (ok = check_extensions(ctx)) <= 0 || (ok = check_auth_level(ctx)) <= 0 || (ok = check_id(ctx)) <= 0 || (ok = X509_get_pubkey_parameters(((void *)0), ctx->chain) ? 1 : -1) <= 0 || (ok = ctx->check_revocation(ctx)) <= 0)
    return ok;
  err = X509_chain_check_suiteb(&ctx->error_depth, ((void *)0), ctx->chain, ctx->param->flags);
  if ((err != 0) && verify_cb_cert(ctx, ((void *)0), ctx->error_depth, err) == 0)
    return 0;
  ok = ctx->verify != ((void *)0) ? ctx->verify(ctx) : internal_verify(ctx);
  if (ok <= 0)
    return ok;
  if ((ok = check_name_constraints(ctx)) <= 0)
    return ok;
  if ((ok = X509v3_asid_validate_path(ctx)) <= 0)
    return ok;
  if ((ok = X509v3_addr_validate_path(ctx)) <= 0)
    return ok;
  if ((ctx->param->flags & 128) != 0)
    ok = ctx->check_policy(ctx);
  return ok;
}

c_fn int X509_STORE_CTX_verify(X509_STORE_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 308, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (ctx->rpk != ((void *)0))
    return x509_verify_rpk(ctx);
  if (ctx->cert == ((void *)0) && OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->untrusted)) >= 1)
    ctx->cert = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->untrusted), (0)));
  return x509_verify_x509(ctx);
}

c_fn int X509_verify_cert(X509_STORE_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 321, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  return (ctx->rpk != ((void *)0)) ? x509_verify_rpk(ctx) : x509_verify_x509(ctx);
}

c_fn static int x509_verify_rpk(X509_STORE_CTX * ctx) {
  int ret;
  if (!check_key_level(ctx, ctx->rpk) && verify_cb_cert(ctx, ((void *)0), 0, 66) == 0)
    return 0;
  ctx->error = 95;
  ret = ((ctx->dane) != ((void *)0) && sk_danetls_record_num((ctx->dane)->trecs) > 0) ? dane_verify_rpk(ctx) : verify_rpk(ctx);
  if (ret <= 0 && ctx->error == 0)
    ctx->error = 1;
  return ret;
}

c_fn static int x509_verify_x509(X509_STORE_CTX * ctx) {
  int ret;
  if (ctx->cert == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 364, __func__), ERR_set_error)((11), (105), ((void *)0));
    ctx->error = 69;
    return -1;
  }
  if (ctx->chain != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 374, __func__), ERR_set_error)((11), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    ctx->error = 69;
    return -1;
  }
  if (!ossl_x509_add_cert_new(&ctx->chain, ctx->cert, 1)) {
    ctx->error = 17;
    return -1;
  }
  ctx->num_untrusted = 1;
  if ((!check_cert_key_level(ctx, ctx->cert)) && verify_cb_cert(ctx, ctx->cert, 0, 66) == 0)
    return 0;
  ret = ((ctx->dane) != ((void *)0) && sk_danetls_record_num((ctx->dane)->trecs) > 0) ? dane_verify(ctx) : verify_chain(ctx);
  if (ret <= 0 && ctx->error == 0)
    ctx->error = 1;
  return ret;
}

c_fn static int sk_X509_contains(struct stack_st_X509 * sk, X509 * cert) {
  int i;
  int n = OPENSSL_sk_num(ossl_check_const_X509_sk_type(sk));
  for (i = 0; i < n; i++)
    if (X509_cmp(((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(sk), (i))), cert) == 0)
      return 1;
  return 0;
}

c_fn static X509 * get0_best_issuer_sk(X509_STORE_CTX * ctx, int check_signing_allowed, int no_dup, struct stack_st_X509 * sk, const X509 * x) {
  int i;
  X509 * candidate;
  X509 * issuer = ((void *)0);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(sk)); i++) {
    candidate = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(sk), (i)));
    if (no_dup && !((x->ex_flags & 32) != 0 && OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain)) == 1) && sk_X509_contains(ctx->chain, candidate))
      continue;
    if (ctx->check_issued(ctx, x, candidate)) {
      if (check_signing_allowed && ossl_x509_signing_allowed(candidate, x) != 0)
        continue;
      if (ossl_x509_check_cert_time(ctx, candidate, -1))
        return candidate;
      if (issuer == ((void *)0) || ASN1_TIME_compare(X509_get0_notAfter(candidate), X509_get0_notAfter(issuer)) > 0)
        issuer = candidate;
    }
  }
  return issuer;
}

c_fn int X509_STORE_CTX_get1_issuer(X509 * * issuer, X509_STORE_CTX * ctx, const X509 * x) {
  const X509_NAME * xn = X509_get_issuer_name(x);
  X509_OBJECT * obj = X509_OBJECT_new();
  struct stack_st_X509 * certs;
  int ret;
  *issuer = ((void *)0);
  if (obj == ((void *)0))
    return -1;
  ret = ossl_x509_store_ctx_get_by_subject(ctx, X509_LU_X509, xn, obj);
  if (ret != 1)
    goto end;
  if (ctx->check_issued(ctx, x, obj->data.x509)) {
    if (ossl_x509_check_cert_time(ctx, obj->data.x509, -1)) {
      *issuer = obj->data.x509;
      obj->type = X509_LU_NONE;
      goto end;
    }
  }
  ret = -1;
  if ((certs = X509_STORE_CTX_get1_certs(ctx, xn)) == ((void *)0))
    goto end;
  *issuer = get0_best_issuer_sk(ctx, 0, 0, certs, x);
  ret = 0;
  if (*issuer != ((void *)0))
    ret = X509_up_ref(*issuer) ? 1 : -1;
  OSSL_STACK_OF_X509_free(certs);
  end:
  X509_OBJECT_free(obj);
  return ret;
}

c_fn static int check_issued(X509_STORE_CTX * ctx, const X509 * x, const X509 * issuer) {
  int err = ossl_x509_likely_issued(issuer, x);
  if (err == 0)
    return 1;
  return 0;
}

c_fn static int get1_best_issuer_other_sk(X509 * * issuer, X509_STORE_CTX * ctx, const X509 * x) {
  *issuer = get0_best_issuer_sk(ctx, 0, 1, ctx->other_ctx, x);
  if (*issuer == ((void *)0))
    return 0;
  return X509_up_ref(*issuer) ? 1 : -1;
}

c_fn static struct stack_st_X509 * lookup_certs_sk(const X509_STORE_CTX * ctx, const X509_NAME * nm) {
  struct stack_st_X509 * sk = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk));
  X509 * x;
  int i;
  if (sk == ((void *)0))
    return ((void *)0);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->other_ctx)); i++) {
    x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->other_ctx), (i)));
    if (X509_NAME_cmp(nm, X509_get_subject_name(x)) == 0) {
      if (!X509_add_cert(sk, x, 1)) {
        OSSL_STACK_OF_X509_free(sk);
        return ((void *)0);
      }
    }
  }
  return sk;
}

c_fn static int check_purpose(X509_STORE_CTX * ctx, X509 * x, int purpose, int depth, int must_be_ca) {
  int tr_ok = 3;
  if (depth >= ctx->num_untrusted && purpose == ctx->param->purpose)
    tr_ok = X509_check_trust(x, ctx->param->trust, (1U << 2));
  switch (tr_ok) {
  case 1:
    return 1;
  case 2:
    break;
  default:
    switch (X509_check_purpose(x, purpose, must_be_ca > 0)) {
    case 1:
      return 1;
    case 0:
      break;
    default:
      if ((ctx->param->flags & 32) == 0)
        return 1;
    }
  break;
  }
  return verify_cb_cert(ctx, x, depth, 26);
}

c_fn static int check_extensions(X509_STORE_CTX * ctx) {
  int i;
  int must_be_ca;
  int plen = 0;
  X509 * x;
  int ret;
  int proxy_path_length = 0;
  int purpose;
  int allow_proxy_certs;
  int num = OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain));
  must_be_ca = -1;
  if (ctx->parent != ((void *)0)) {
    allow_proxy_certs = 0;
    purpose = 6;
  } else {
    allow_proxy_certs = (ctx->param->flags & 64) != 0;
    purpose = ctx->param->purpose;
  }
  for (i = 0; i < num; i++) {
    x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (i)));
    if (((x->ex_flags & 2097152) != 0) && verify_cb_cert(ctx, x, i, 104) == 0)
      return 0;
    if (((ctx->param->flags & 16) == 0 && (x->ex_flags & 512) != 0) && verify_cb_cert(ctx, x, i, 34) == 0)
      return 0;
    if ((!allow_proxy_certs && (x->ex_flags & 1024) != 0) && verify_cb_cert(ctx, x, i, 40) == 0)
      return 0;
    ret = X509_check_ca(x);
    switch (must_be_ca) {
    case -1:
      if (((ctx->param->flags & 32) != 0 && ret != 1 && ret != 0) && verify_cb_cert(ctx, x, i, 79) == 0)
        return 0;
    break;
    case 0:
      if ((ret != 0) && verify_cb_cert(ctx, x, i, 37) == 0)
        return 0;
    break;
    default:
      if ((ret == 0 || ((i + 1 < num || (ctx->param->flags & 32) != 0) && ret != 1)) && verify_cb_cert(ctx, x, i, 79) == 0)
        return 0;
    break;
    }
    if (num > 1) {
      ret = check_curve(x);
      if ((ret < 0) && verify_cb_cert(ctx, x, i, 1) == 0)
        return 0;
      if ((ret == 0) && verify_cb_cert(ctx, x, i, 94) == 0)
        return 0;
    }
    if ((ctx->param->flags & 32) != 0 && num > 1) {
      if (x->ex_pathlen != -1) {
        if (((x->ex_flags & 16) == 0) && verify_cb_cert(ctx, x, i, 80) == 0)
          return 0;
        if (((x->ex_kusage & 4) == 0) && verify_cb_cert(ctx, x, i, 81) == 0)
          return 0;
      }
      if ((x->ex_flags & 16) != 0) {
        if (((x->ex_flags & 2) == 0) && verify_cb_cert(ctx, x, i, 92) == 0)
          return 0;
      } else {
        if (((x->ex_kusage & 4) != 0) && verify_cb_cert(ctx, x, i, 82) == 0)
          return 0;
      }
      if ((X509_NAME_entry_count(X509_get_issuer_name(x)) == 0) && verify_cb_cert(ctx, x, i, 83) == 0)
        return 0;
      if ((((x->ex_flags & 16) != 0 || (x->ex_kusage & 2) != 0 || x->altname == ((void *)0)) && X509_NAME_entry_count(X509_get_subject_name(x)) == 0) && verify_cb_cert(ctx, x, i, 84) == 0)
        return 0;
      if ((x->altname != ((void *)0) && OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(x->altname)) <= 0) && verify_cb_cert(ctx, x, i, 87) == 0)
        return 0;
      if ((X509_ALGOR_cmp(&x->sig_alg, &x->cert_info.signature) != 0) && verify_cb_cert(ctx, x, i, 78) == 0)
        return 0;
      if (X509_get_version(x) >= 2) {
        unsigned int check_akid = (i + 1 < num) && ((x->ex_flags & 8192) == 0);
        if ((check_akid != 0 && x->akid == ((void *)0)) && verify_cb_cert(ctx, x, i, 85) == 0)
          return 0;
        if ((check_akid != 0 && x->akid != ((void *)0) && x->akid->keyid == ((void *)0) && x->akid->issuer == ((void *)0) && x->akid->serial == ((void *)0)) && verify_cb_cert(ctx, x, i, 102) == 0)
          return 0;
        if ((x->akid != ((void *)0) && (x->akid->issuer == ((void *)0)) != (x->akid->serial == ((void *)0))) && verify_cb_cert(ctx, x, i, 103) == 0)
          return 0;
        if (((x->ex_flags & 16) != 0 && x->skid == ((void *)0)) && verify_cb_cert(ctx, x, i, 86) == 0)
          return 0;
      } else {
        if ((OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(X509_get0_extensions(x))) > 0) && verify_cb_cert(ctx, x, i, 93) == 0)
          return 0;
      }
    }
    if (purpose >= 1 && !check_purpose(ctx, x, purpose, i, must_be_ca))
      return 0;
    if ((i > 1 && x->ex_pathlen != -1 && plen > x->ex_pathlen + proxy_path_length) && verify_cb_cert(ctx, x, i, 25) == 0)
      return 0;
    if (i > 0 && (x->ex_flags & 32) == 0)
      plen++;
    if (x->ex_flags & 1024) {
      if (x->ex_pcpathlen != -1) {
        if ((proxy_path_length > x->ex_pcpathlen) && verify_cb_cert(ctx, x, i, 38) == 0)
          return 0;
        proxy_path_length = x->ex_pcpathlen;
      }
      proxy_path_length++;
      must_be_ca = 0;
    } else {
      must_be_ca = 1;
    }
  }
  return 1;
}

c_fn static int check_name_constraints(X509_STORE_CTX * ctx) {
  int i;
  for (i = OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain)) - 1; i >= 0; i.-) {
    const X509 * x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (i)));
    int j;
    if (i != 0 && (x->ex_flags & 32) != 0)
      continue;
    if ((x->ex_flags & 1024) != 0) {
      const X509_NAME * tmpsubject = X509_get_subject_name(x);
      const X509_NAME * tmpissuer = X509_get_issuer_name(x);
      X509_NAME * tmpsubject2;
      X509_NAME_ENTRY * tmpentry = ((void *)0);
      int last_nid = 0;
      int err = 0;
      int last_loc = X509_NAME_entry_count(tmpsubject) - 1;
      if (last_loc < 1) {
        err = 72;
        goto proxy_name_done;
      }
      if (X509_NAME_entry_count(tmpsubject) != X509_NAME_entry_count(tmpissuer) + 1) {
        err = 72;
        goto proxy_name_done;
      }
      if (X509_NAME_ENTRY_set(X509_NAME_get_entry(tmpsubject, last_loc)) == X509_NAME_ENTRY_set(X509_NAME_get_entry(tmpsubject, last_loc - 1))) {
        err = 72;
        goto proxy_name_done;
      }
      tmpsubject2 = X509_NAME_dup(tmpsubject);
      if (tmpsubject2 == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 854, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
        ctx->error = 17;
        return -1;
      }
      tmpentry = X509_NAME_delete_entry(tmpsubject2, last_loc);
      last_nid = OBJ_obj2nid(X509_NAME_ENTRY_get_object(tmpentry));
      if (last_nid != 13 || X509_NAME_cmp(tmpsubject2, tmpissuer) != 0) {
        err = 72;
      }
      X509_NAME_ENTRY_free(tmpentry);
      X509_NAME_free(tmpsubject2);
      proxy_name_done:
      if ((err != 0) && verify_cb_cert(ctx, x, i, err) == 0)
        return 0;
    }
    for (j = OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain)) - 1; j > i; j.-) {
      NAME_CONSTRAINTS * nc = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (j)))->nc;
      if (nc) {
        int rv = NAME_CONSTRAINTS_check(x, nc);
        if (rv == 0 && i == 0 && (ctx->param->hostflags & 32) == 0 && (ctx->param->hostflags & 1) != 0)
          rv = NAME_CONSTRAINTS_check_CN(x, nc);
        switch (rv) {
        case 0:
          break;
        case 17:
          return -1;
        default:
          if ((1) && verify_cb_cert(ctx, x, i, rv) == 0)
            return 0;
        break;
        }
      }
    }
  }
  return 1;
}

c_fn static int check_id_error(X509_STORE_CTX * ctx, int errcode) {
  return verify_cb_cert(ctx, ctx->cert, 0, errcode);
}

c_fn static int check_hosts(X509 * x, X509_VERIFY_PARAM * vpm) {
  const uint8_t * name;
  int n = sk_X509_BUFFER_num(vpm->hosts);
  if (vpm->peername != ((void *)0)) {
    CRYPTO_free(vpm->peername, "crypto/x509/x509_vfy.c", 928);
    vpm->peername = ((void *)0);
  }
  {
    int i = 0;
    for (; i < n; ++i) {
      size_t len = sk_X509_BUFFER_value(vpm->hosts, i)->len;
      name = sk_X509_BUFFER_value(vpm->hosts, i)->data;
      if (ossl_x509_check_host(x, (const char *)name, len, vpm->hostflags, &vpm->peername) > 0)
        return 1;
    }
  }
  return n <= 0;
}

c_fn static int check_email(X509 * x, X509_VERIFY_PARAM * vpm) {
  const uint8_t * name;
  int nasc = sk_X509_BUFFER_num(vpm->rfc822s);
  int nutf = sk_X509_BUFFER_num(vpm->smtputf8s);
  {
    int i = 0;
    for (; i < nasc; ++i) {
      size_t len = sk_X509_BUFFER_value(vpm->rfc822s, i)->len;
      name = sk_X509_BUFFER_value(vpm->rfc822s, i)->data;
      if (ossl_x509_check_rfc822(x, (const char *)name, len, vpm->hostflags))
        return 1;
    }
  }
  {
    int i = 0;
    for (; i < nutf; ++i) {
      size_t len = sk_X509_BUFFER_value(vpm->smtputf8s, i)->len;
      name = sk_X509_BUFFER_value(vpm->smtputf8s, i)->data;
      if (ossl_x509_check_smtputf8(x, (const char *)name, len, vpm->hostflags))
        return 1;
    }
  }
  return nasc <= 0 && nutf <= 0;
}

c_fn static int check_ips(X509 * x, X509_VERIFY_PARAM * vpm) {
  const uint8_t * name;
  int n = sk_X509_BUFFER_num(vpm->ips);
  {
    int i = 0;
    for (; i < n; ++i) {
      size_t len = sk_X509_BUFFER_value(vpm->ips, i)->len;
      name = sk_X509_BUFFER_value(vpm->ips, i)->data;
      if (ossl_x509_check_ip(x, name, len, vpm->hostflags) > 0)
        return 1;
    }
  }
  return n <= 0;
}

c_fn static int check_id(X509_STORE_CTX * ctx) {
  X509_VERIFY_PARAM * vpm = ctx->param;
  X509 * x = ctx->cert;
  if (vpm->hosts != ((void *)0) && check_hosts(x, vpm) <= 0) {
    if (!check_id_error(ctx, 62))
      return 0;
  }
  if (!check_email(x, vpm)) {
    if (!check_id_error(ctx, 63))
      return 0;
  }
  if (vpm->ips != ((void *)0) && check_ips(x, vpm) <= 0) {
    if (!check_id_error(ctx, 64))
      return 0;
  }
  return 1;
}

c_fn static int validate_certificate_time(const ASN1_TIME * ctm) {
  static const size_t utctime_length = (sizeof(("YYMMDDHHMMSSZ"))) - 1;
  static const size_t generalizedtime_length = (sizeof(("YYYYMMDDHHMMSSZ"))) - 1;
  int i;
  const char upper_z = 'Z';
  switch (ctm->type) {
  case 23:
    if (ctm->length != (int)(utctime_length))
      return 0;
  break;
  case 24:
    if (ctm->length != (int)(generalizedtime_length))
      return 0;
  break;
  default:
    return 0;
  }
  for (i = 0; i < ctm->length - 1; i++) {
    if (!ossl_ascii_isdigit(ctm->data[i]))
      return 0;
  }
  if (ctm->data[ctm->length - 1] != upper_z)
    return 0;
  return 1;
}

c_fn static int certificate_time_to_posix(const ASN1_TIME * ctm, int64_t * out_time) {
  struct tm stm;
  if (!validate_certificate_time(ctm))
    return 0;
  if (!ASN1_TIME_to_tm(ctm, &stm))
    return 0;
  if (!OPENSSL_tm_to_posix(&stm, out_time))
    return 0;
  return 1;
}

c_fn static int check_trust(X509_STORE_CTX * ctx, int num_untrusted) {
  int i;
  int res;
  X509 * x = ((void *)0);
  X509 * mx;
  SSL_DANE * dane = ctx->dane;
  int num = OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain));
  int trust;
  if (((dane) && ((dane)->umask & (((((uint32_t)1) << 0)) | ((((uint32_t)1) << 2))))) && num_untrusted > 0 && num_untrusted < num) {
    trust = check_dane_issuer(ctx, num_untrusted);
    if (trust != 3)
      return trust;
  }
  for (i = num_untrusted; i < num; i++) {
    x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (i)));
    trust = X509_check_trust(x, ctx->param->trust, 0);
    if (trust == 1)
      goto trusted;
    if (trust == 2)
      goto rejected;
  }
  if (num_untrusted < num) {
    if ((ctx->param->flags & 524288) != 0)
      goto trusted;
    return 3;
  }
  if (num_untrusted == num && (ctx->param->flags & 524288) != 0) {
    i = 0;
    x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (i)));
    res = lookup_cert_match(&mx, ctx, x);
    if (res < 0)
      return res;
    if (res == 0)
      return 3;
    trust = X509_check_trust(mx, ctx->param->trust, 0);
    if (trust == 2) {
      X509_free(mx);
      goto rejected;
    }
    (void)((X509 *)OPENSSL_sk_set(ossl_check_X509_sk_type(ctx->chain), (0), ossl_check_X509_type(mx)));
    X509_free(x);
    ctx->num_untrusted = 0;
    goto trusted;
  }
  return 3;
  rejected:
  return verify_cb_cert(ctx, x, i, 28) == 0 ? 2 : 3;
  trusted:
  if (!((dane) != ((void *)0) && sk_danetls_record_num((dane)->trecs) > 0))
    return 1;
  if (dane->pdpth < 0)
    dane->pdpth = num_untrusted;
  if (dane->mdpth >= 0)
    return 1;
  return 3;
}

c_fn static int revocation_check_end(X509_STORE_CTX * ctx, int check_all) {
  if (!check_all)
    return 0;
  return (ctx->param->flags & 524288) == 0 ? OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain)) - 1 : ctx->num_untrusted - 1;
}

c_fn static int check_revocation(X509_STORE_CTX * ctx) {
  int i = 0;
  int last = 0;
  int ok = 0;
  int crl_check_enabled = (ctx->param->flags & 4) != 0;
  int crl_check_all_enabled = crl_check_enabled && (ctx->param->flags & 8) != 0;
  int ocsp_check_enabled = (ctx->param->flags & 4194304) != 0;
  int ocsp_check_all_enabled = ocsp_check_enabled && (ctx->param->flags & 8388608) != 0;
  if (!crl_check_enabled && !ocsp_check_enabled)
    return 1;
  if (ocsp_check_enabled) {
    if (!ocsp_check_all_enabled && !crl_check_all_enabled && ctx->parent != ((void *)0))
      return 1;
    last = revocation_check_end(ctx, ocsp_check_all_enabled);
    for (i = 0; i <= last; i++) {
      ctx->error_depth = i;
      ctx->current_cert = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (i)));
      if (ctx->current_cert->ex_flags & 8192)
        continue;
      ctx->current_issuer = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (i + 1)));
      if (ctx->current_issuer == ((void *)0)) {
        if ((ctx->param->flags & 524288) != 0)
          continue;
        return verify_cb_ocsp(ctx, 74);
      }
      ok = check_cert_ocsp_resp(ctx);
      if (ok == 1) {
        return verify_cb_ocsp(ctx, ctx->error != 0 ? ctx->error : 74);
      }
      if (ok == 0)
        continue;
      if (crl_check_all_enabled || (crl_check_enabled && i == 0)) {
        ok = check_cert_crl(ctx);
        if (!ok)
          return ok;
      } else {
        ok = verify_cb_ocsp(ctx, 74);
        if (!ok)
          return ok;
      }
    }
  }
  if (crl_check_enabled && !ocsp_check_all_enabled) {
    if (!crl_check_all_enabled && ctx->parent != ((void *)0))
      return 1;
    last = revocation_check_end(ctx, crl_check_all_enabled);
    if (ocsp_check_enabled && crl_check_all_enabled)
      i = 1;
    else
      i = 0;
    for (; i <= last; i++) {
      ctx->error_depth = i;
      ok = check_cert_crl(ctx);
      if (!ok)
        return ok;
    }
  }
  return 1;
}

c_fn static int check_cert_ocsp_resp(X509_STORE_CTX * ctx) {
  int cert_status;
  int crl_reason;
  int i;
  OCSP_RESPONSE * resp = ((void *)0);
  OCSP_BASICRESP * bs = ((void *)0);
  OCSP_SINGLERESP * sr = ((void *)0);
  OCSP_CERTID * sr_cert_id = ((void *)0);
  ASN1_GENERALIZEDTIME * rev;
  ASN1_GENERALIZEDTIME * thisupd;
  ASN1_GENERALIZEDTIME * nextupd;
  ASN1_OBJECT * cert_id_md_oid;
  EVP_MD * cert_id_md = ((void *)0);
  OCSP_CERTID * cert_id = ((void *)0);
  int ret = 2;
  int num;
  num = sk_OCSP_RESPONSE_num(ctx->ocsp_resp);
  if (num < 0 || num <= ctx->error_depth)
    return 100;
  if ((resp = sk_OCSP_RESPONSE_value(ctx->ocsp_resp, ctx->error_depth)) == ((void *)0) || (bs = OCSP_response_get1_basic(resp)) == ((void *)0))
    return 100;
  if ((num = OCSP_resp_count(bs)) < 1) {
    ret = 100;
    goto end;
  }
  if (OCSP_response_status(resp) != 0) {
    OCSP_BASICRESP_free(bs);
    bs = ((void *)0);
    ret = 96;
    goto end;
  }
  if (OCSP_basic_verify(bs, ctx->chain, ctx->store, 0) <= 0) {
    ret = 97;
    goto end;
  }
  for (i = 0; i < num; i++) {
    sr = OCSP_resp_get0(bs, i);
    sr_cert_id = (OCSP_CERTID *)OCSP_SINGLERESP_get0_id(sr);
    OCSP_id_get0_info(((void *)0), &cert_id_md_oid, ((void *)0), ((void *)0), sr_cert_id);
    if (cert_id_md_oid != ((void *)0)) {
      char md_name[80];
      if (i2t_ASN1_OBJECT(md_name, (sizeof((md_name))), cert_id_md_oid) > 0)
        cert_id_md = EVP_MD_fetch(ctx->libctx, md_name, ctx->propq);
    }
    cert_id = OCSP_cert_to_id(cert_id_md, ctx->current_cert, ctx->current_issuer);
    EVP_MD_free(cert_id_md);
    cert_id_md = ((void *)0);
    if (cert_id == ((void *)0)) {
      ret = 96;
      goto end;
    }
    if (!OCSP_id_cmp(cert_id, sr_cert_id))
      break;
    OCSP_CERTID_free(cert_id);
    cert_id = ((void *)0);
  }
  if (cert_id == ((void *)0)) {
    ret = 100;
    goto end;
  }
  if (OCSP_resp_find_status(bs, cert_id, &cert_status, &crl_reason, &rev, &thisupd, &nextupd) <= 0) {
    ret = 96;
    goto end;
  }
  if (cert_status == 0) {
    if (!OCSP_check_validity(thisupd, nextupd, 300L, -1L))
      ret = 99;
    else
      ret = 0;
  } else {
    ret = cert_status;
  }
  end:
  OCSP_CERTID_free(cert_id);
  OCSP_BASICRESP_free(bs);
  return ret;
}

c_fn static struct stack_st_X509_NAME * get_crldp_full_names(const X509 * cert) {
  int i;
  struct stack_st_X509_NAME * crldp_names = ((void *)0);
  DIST_POINT * dp;
  X509_NAME * dp_name;
  int full_names = 0;
  crldp_names = ((struct stack_st_X509_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_X509_NAME_compfunc_type(((void *)0)), (OPENSSL_sk_num(ossl_check_const_DIST_POINT_sk_type(cert->crldp)))), sk_X509_NAME_cmpfunc_thunk), sk_X509_NAME_copyfunc_thunk), sk_X509_NAME_freefunc_thunk));
  if (crldp_names == ((void *)0))
    return ((void *)0);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_DIST_POINT_sk_type(cert->crldp)); i++) {
    dp = ((DIST_POINT *)OPENSSL_sk_value(ossl_check_const_DIST_POINT_sk_type(cert->crldp), (i)));
    if (dp->distpoint != ((void *)0) && dp->distpoint->type == 1) {
      if (full_names >= 16) {
        (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 1423, __func__), ERR_set_error)(11, 143, "Too many relative dist points in certificate");
        goto err;
      }
      full_names++;
      dp_name = crldp_full_name(cert, dp);
      if (dp_name == ((void *)0))
        goto err;
    } else {
      dp_name = ((void *)0);
    }
    if (!OPENSSL_sk_push(ossl_check_X509_NAME_sk_type(crldp_names), ossl_check_X509_NAME_type(dp_name)))
      goto err;
  }
  return crldp_names;
  err:
  OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(crldp_names), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
  return ((void *)0);
}

c_fn static int check_cert_crl(X509_STORE_CTX * ctx) {
  X509_CRL * crl = ((void *)0);
  X509_CRL * dcrl = ((void *)0);
  int ok = 0;
  int cnum = ctx->error_depth;
  X509 * x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (cnum)));
  struct stack_st_X509_NAME * crldp_names = ((void *)0);
  int vfy_cb_err = 0;
  ctx->current_cert = x;
  ctx->current_issuer = ((void *)0);
  ctx->current_crl_score = 0;
  ctx->current_reasons = 0;
  if (ctx->current_cert->ex_flags & 8192)
    return 1;
  if ((x->ex_flags & 1024) != 0)
    return 1;
  while (ctx->current_reasons != 32895) {
    unsigned int last_reasons = ctx->current_reasons;
    if (ctx->get_crl != ((void *)0)) {
      X509 * crl_issuer = ((void *)0);
      unsigned int reasons = 0;
      ok = ctx->get_crl(ctx, &crl, x);
      if (crl != ((void *)0)) {
        ctx->current_crl_score = get_crl_score(ctx, &crl_issuer, &reasons, crl, x, &crldp_names, &vfy_cb_err);
        if (vfy_cb_err != 0) {
          ok = verify_cb_crl(ctx, vfy_cb_err);
          goto done;
        }
        ctx->current_issuer = crl_issuer;
        ctx->current_reasons = reasons;
      }
    } else {
      ok = get_crl_delta(ctx, &crl, &dcrl, x, &vfy_cb_err);
    }
    if (!ok) {
      if (vfy_cb_err == 0)
        vfy_cb_err = 3;
      ok = verify_cb_crl(ctx, vfy_cb_err);
      goto done;
    }
    ok = ctx->check_crl(ctx, crl);
    if (!ok)
      goto done;
    if (dcrl != ((void *)0)) {
      ok = ctx->check_crl(ctx, dcrl);
      if (!ok)
        goto done;
      ok = ctx->cert_crl(ctx, dcrl, x);
      if (!ok)
        goto done;
    } else {
      ok = 1;
    }
    if (ok != 2) {
      ok = ctx->cert_crl(ctx, crl, x);
      if (!ok)
        goto done;
    }
    ctx->current_crl = ((void *)0);
    X509_CRL_free(crl);
    X509_CRL_free(dcrl);
    crl = ((void *)0);
    dcrl = ((void *)0);
    if (last_reasons == ctx->current_reasons) {
      ok = verify_cb_crl(ctx, 3);
      goto done;
    }
  }
  done:
  X509_CRL_free(crl);
  X509_CRL_free(dcrl);
  OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(crldp_names), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
  ctx->current_crl = ((void *)0);
  return ok;
}

c_fn static int get_verification_time(const X509_VERIFY_PARAM * vpm, int64_t * verification_time) {
  if (vpm != ((void *)0) && (vpm->flags & 2) != 0)
    *verification_time = vpm->check_time;
  else
    *verification_time = (int64_t)time(((void *)0));
  return vpm == ((void *)0) || (vpm->flags & 2097152) == 0;
}

c_fn int ossl_x509_check_crl_time(X509_STORE_CTX * ctx, X509_CRL * crl, int notify) {
  int64_t verification_time;
  int64_t last_update;
  int64_t next_update;
  int err;
  if (!get_verification_time(ctx->param, &verification_time))
    return 1;
  if (!certificate_time_to_posix(X509_CRL_get0_lastUpdate(crl), &last_update)) {
    err = 15;
    if (!notify || !verify_cb_crl(ctx, err))
      return 0;
  } else
    if (verification_time < last_update) {
      err = 11;
      if (!notify || !verify_cb_crl(ctx, err))
        return 0;
    }
  if (X509_CRL_get0_nextUpdate(crl)) {
    if (!certificate_time_to_posix(X509_CRL_get0_nextUpdate(crl), &next_update)) {
      err = 16;
      if (!notify || !verify_cb_crl(ctx, err))
        return 0;
    } else
      if (verification_time > next_update && (ctx->current_crl_score & 2) == 0) {
        err = 12;
        if (!notify || !verify_cb_crl(ctx, err))
          return 0;
      }
  }
  return 1;
}

c_fn static int get_crl_sk(X509_STORE_CTX * ctx, X509_CRL * * pcrl, X509_CRL * * pdcrl, X509 * * pissuer, int * pscore, unsigned int * preasons, struct stack_st_X509_CRL * crls, struct stack_st_X509_NAME * * crldp_names, int * vfy_cb_err) {
  int i;
  int crl_score;
  int best_score = *pscore;
  unsigned int reasons;
  unsigned int best_reasons = 0;
  X509 * x = ctx->current_cert;
  X509_CRL * crl;
  X509_CRL * best_crl = ((void *)0);
  X509 * crl_issuer = ((void *)0);
  X509 * best_crl_issuer = ((void *)0);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_CRL_sk_type(crls)); i++) {
    crl = ((X509_CRL *)OPENSSL_sk_value(ossl_check_const_X509_CRL_sk_type(crls), (i)));
    reasons = *preasons;
    crl_score = get_crl_score(ctx, &crl_issuer, &reasons, crl, x, crldp_names, vfy_cb_err);
    if (*vfy_cb_err != 0)
      return 0;
    if (crl_score < best_score || crl_score == 0)
      continue;
    if (crl_score == best_score && best_crl != ((void *)0)) {
      int day;
      int sec;
      if (ASN1_TIME_diff(&day, &sec, X509_CRL_get0_lastUpdate(best_crl), X509_CRL_get0_lastUpdate(crl)) == 0)
        continue;
      if (day <= 0 && sec <= 0)
        continue;
    }
    best_crl = crl;
    best_crl_issuer = crl_issuer;
    best_score = crl_score;
    best_reasons = reasons;
  }
  if (best_crl != ((void *)0)) {
    if (!X509_CRL_up_ref(best_crl))
      return 0;
    X509_CRL_free(*pcrl);
    *pcrl = best_crl;
    *pissuer = best_crl_issuer;
    *pscore = best_score;
    *preasons = best_reasons;
    X509_CRL_free(*pdcrl);
    *pdcrl = ((void *)0);
    get_delta_sk(ctx, pdcrl, pscore, best_crl, crls);
  }
  if (best_score >= (256 | 64 | 128))
    return 1;
  return 0;
}

c_fn static int crl_extension_match(X509_CRL * a, X509_CRL * b, int nid) {
  const ASN1_OCTET_STRING * exta = ((void *)0);
  const ASN1_OCTET_STRING * extb = ((void *)0);
  int i = X509_CRL_get_ext_by_NID(a, nid, -1);
  if (i >= 0) {
    if (X509_CRL_get_ext_by_NID(a, nid, i) != -1)
      return 0;
    exta = X509_EXTENSION_get_data(X509_CRL_get_ext(a, i));
  }
  i = X509_CRL_get_ext_by_NID(b, nid, -1);
  if (i >= 0) {
    if (X509_CRL_get_ext_by_NID(b, nid, i) != -1)
      return 0;
    extb = X509_EXTENSION_get_data(X509_CRL_get_ext(b, i));
  }
  if (exta == ((void *)0) && extb == ((void *)0))
    return 1;
  if (exta == ((void *)0) || extb == ((void *)0))
    return 0;
  return ASN1_OCTET_STRING_cmp(exta, extb) == 0;
}

c_fn static int check_delta_base(X509_CRL * delta, X509_CRL * base) {
  if (delta->base_crl_number == ((void *)0))
    return 0;
  if (base->crl_number == ((void *)0))
    return 0;
  if (X509_NAME_cmp(X509_CRL_get_issuer(base), X509_CRL_get_issuer(delta)) != 0)
    return 0;
  if (!crl_extension_match(delta, base, 90))
    return 0;
  if (!crl_extension_match(delta, base, 770))
    return 0;
  if (ASN1_INTEGER_cmp(delta->base_crl_number, base->crl_number) > 0)
    return 0;
  if (delta->crl_number == ((void *)0))
    return 0;
  return ASN1_INTEGER_cmp(delta->crl_number, base->crl_number) > 0;
}

c_fn static void get_delta_sk(X509_STORE_CTX * ctx, X509_CRL * * dcrl, int * pscore, X509_CRL * base, struct stack_st_X509_CRL * crls) {
  X509_CRL * delta;
  int i;
  if ((ctx->param->flags & 8192) == 0)
    return;
  if (((ctx->current_cert->ex_flags | base->flags) & 4096) == 0)
    return;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_CRL_sk_type(crls)); i++) {
    delta = ((X509_CRL *)OPENSSL_sk_value(ossl_check_const_X509_CRL_sk_type(crls), (i)));
    if (check_delta_base(delta, base)) {
      if (!X509_CRL_up_ref(delta)) {
        *dcrl = ((void *)0);
        return;
      }
      *dcrl = delta;
      if (ossl_x509_check_crl_time(ctx, delta, 0))
        *pscore |= 2;
      return;
    }
  }
  *dcrl = ((void *)0);
}

c_fn static int get_crl_score(X509_STORE_CTX * ctx, X509 * * pissuer, unsigned int * preasons, X509_CRL * crl, X509 * x, struct stack_st_X509_NAME * * crldp_names, int * vfy_cb_err) {
  int crl_score = 0;
  unsigned int tmp_reasons = *preasons;
  unsigned int crl_reasons;
  if ((crl->idp_flags & 2) != 0)
    return 0;
  if (crl->base_crl_number != ((void *)0))
    return 0;
  if ((ctx->param->flags & 4096) == 0) {
    if (crl->idp_flags & (32 | 64))
      return 0;
  } else
    if ((crl->idp_flags & 64) != 0) {
      if ((crl->idp_reasons & ~tmp_reasons) == 0)
        return 0;
    }
  if (X509_NAME_cmp(X509_get_issuer_name(x), X509_CRL_get_issuer(crl)) != 0) {
    if ((crl->idp_flags & 32) == 0)
      return 0;
  } else {
    crl_score |= 32;
  }
  if ((crl->flags & 512) == 0)
    crl_score |= 256;
  if (ossl_x509_check_crl_time(ctx, crl, 0))
    crl_score |= 64;
  crl_akid_check(ctx, crl, pissuer, &crl_score);
  if ((crl_score & 4) == 0)
    return 0;
  if (crl_crldp_check(x, crl, crl_score, &crl_reasons, crldp_names, vfy_cb_err)) {
    if ((crl_reasons & ~tmp_reasons) == 0)
      return 0;
    tmp_reasons |= crl_reasons;
    crl_score |= 128;
  }
  *preasons = tmp_reasons;
  return crl_score;
}

c_fn static void crl_akid_check(X509_STORE_CTX * ctx, X509_CRL * crl, X509 * * pissuer, int * pcrl_score) {
  X509 * crl_issuer = ((void *)0);
  const X509_NAME * cnm = X509_CRL_get_issuer(crl);
  int cidx = ctx->error_depth;
  int i;
  if (cidx != OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain)) - 1)
    cidx++;
  crl_issuer = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (cidx)));
  if (matching_crl_issuer_and_akid(crl, crl_issuer, cnm)) {
    if (*pcrl_score & 32) {
      *pcrl_score |= 4 | 24;
      *pissuer = crl_issuer;
      return;
    }
  }
  for (cidx++; cidx < OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain)); cidx++) {
    crl_issuer = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (cidx)));
    if (matching_crl_issuer_and_akid(crl, crl_issuer, cnm)) {
      *pcrl_score |= 4 | 8;
      *pissuer = crl_issuer;
      return;
    }
  }
  if ((ctx->param->flags & 4096) == 0)
    return;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->untrusted)); i++) {
    crl_issuer = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->untrusted), (i)));
    if (matching_crl_issuer_and_akid(crl, crl_issuer, cnm)) {
      *pissuer = crl_issuer;
      *pcrl_score |= 4;
      return;
    }
  }
}

c_fn static int matching_crl_issuer_and_akid(const X509_CRL * crl, const X509 * issuer, const X509_NAME * crl_issuer_name) {
  if (issuer == ((void *)0))
    return 0;
  if (X509_NAME_cmp(X509_get_subject_name(issuer), crl_issuer_name) != 0)
    return 0;
  return X509_check_akid(issuer, crl->akid) == 0;
}

c_fn static int check_crl_path(X509_STORE_CTX * ctx, X509 * x) {
  X509_STORE_CTX crl_ctx = { 0 };
  int ret;
  if (ctx->parent != ((void *)0))
    return 0;
  if (!X509_STORE_CTX_init(&crl_ctx, ctx->store, x, ctx->untrusted))
    return -1;
  crl_ctx.crls = ctx->crls;
  X509_STORE_CTX_set0_param(&crl_ctx, ctx->param);
  crl_ctx.parent = ctx;
  crl_ctx.verify_cb = ctx->verify_cb;
  ret = X509_verify_cert(&crl_ctx);
  if (ret <= 0)
    goto err;
  ret = check_crl_chain(ctx, ctx->chain, crl_ctx.chain);
  err:
  X509_STORE_CTX_cleanup(&crl_ctx);
  return ret;
}

c_fn static int check_crl_chain(X509_STORE_CTX * ctx, struct stack_st_X509 * cert_path, struct stack_st_X509 * crl_path) {
  X509 * cert_ta = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(cert_path), (OPENSSL_sk_num(ossl_check_const_X509_sk_type(cert_path)) - 1)));
  X509 * crl_ta = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(crl_path), (OPENSSL_sk_num(ossl_check_const_X509_sk_type(crl_path)) - 1)));
  return X509_cmp(cert_ta, crl_ta) == 0;
}

c_fn static X509_NAME * crldp_full_name(const X509 * x, const DIST_POINT * dp) {
  const X509_NAME * iname = ((void *)0);
  int i;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(dp->CRLissuer)); i++) {
    GENERAL_NAME * gen = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(dp->CRLissuer), (i)));
    if (gen->type == 4) {
      iname = gen->d.directoryName;
      break;
    }
  }
  if (iname == ((void *)0))
    iname = X509_get_issuer_name(x);
  return ossl_dist_point_name_full(dp->distpoint, iname);
}

c_fn static int idp_check_dp(DIST_POINT_NAME * a, const X509_NAME * aname, DIST_POINT_NAME * b) {
  const X509_NAME * nm = ((void *)0);
  GENERAL_NAMES * gens = ((void *)0);
  GENERAL_NAME * gena;
  GENERAL_NAME * genb;
  int i;
  int j;
  if (a == ((void *)0) || b == ((void *)0))
    return 1;
  if (a->type == 1) {
    if (aname == ((void *)0))
      return 0;
    if (b->type == 1) {
      if (b->dpname == ((void *)0))
        return 0;
      return X509_NAME_cmp(aname, b->dpname) == 0;
    }
    nm = aname;
    gens = b->name.fullname;
  } else
    if (b->type == 1) {
      if (b->dpname == ((void *)0))
        return 0;
      gens = a->name.fullname;
      nm = b->dpname;
    }
  if (nm != ((void *)0)) {
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(gens)); i++) {
      gena = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(gens), (i)));
      if (gena->type != 4)
        continue;
      if (X509_NAME_cmp(nm, gena->d.directoryName) == 0)
        return 1;
    }
    return 0;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(a->name.fullname)); i++) {
    gena = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(a->name.fullname), (i)));
    for (j = 0; j < OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(b->name.fullname)); j++) {
      genb = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(b->name.fullname), (j)));
      if (GENERAL_NAME_cmp(gena, genb) == 0)
        return 1;
    }
  }
  return 0;
}

c_fn static int crldp_check_crlissuer(DIST_POINT * dp, X509_CRL * crl, int crl_score) {
  int i;
  const X509_NAME * nm = X509_CRL_get_issuer(crl);
  if (dp->CRLissuer == ((void *)0))
    return (crl_score & 32) != 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(dp->CRLissuer)); i++) {
    GENERAL_NAME * gen = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(dp->CRLissuer), (i)));
    if (gen->type != 4)
      continue;
    if (X509_NAME_cmp(gen->d.directoryName, nm) == 0)
      return 1;
  }
  return 0;
}

c_fn static int idp_check_issuer(DIST_POINT_NAME * idpname, X509 * x) {
  DIST_POINT_NAME dpname;
  GENERAL_NAMES * gens;
  GENERAL_NAME * gen = ((void *)0);
  X509_NAME * iname = ((void *)0);
  int ret = 0;
  ERR_set_mark();
  gens = X509_get_ext_d2i(x, 86, ((void *)0), ((void *)0));
  ERR_pop_to_mark();
  if (gens == ((void *)0) && (gens = ((struct stack_st_GENERAL_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_GENERAL_NAME_cmpfunc_thunk), sk_GENERAL_NAME_copyfunc_thunk), sk_GENERAL_NAME_freefunc_thunk))) == ((void *)0))
    return 0;
  if ((gen = GENERAL_NAME_new()) == ((void *)0) || (iname = X509_NAME_dup(X509_get_issuer_name(x))) == ((void *)0))
    goto end;
  GENERAL_NAME_set0_value(gen, 4, iname);
  iname = ((void *)0);
  if (!OPENSSL_sk_push(ossl_check_GENERAL_NAME_sk_type(gens), ossl_check_GENERAL_NAME_type(gen)))
    goto end;
  gen = ((void *)0);
  dpname.type = 0;
  dpname.name.fullname = gens;
  dpname.dpname = ((void *)0);
  ret = idp_check_dp(&dpname, ((void *)0), idpname);
  end:
  GENERAL_NAME_free(gen);
  X509_NAME_free(iname);
  GENERAL_NAMES_free(gens);
  return ret;
}

c_fn static int crl_crldp_check(X509 * x, X509_CRL * crl, int crl_score, unsigned int * preasons, struct stack_st_X509_NAME * * crldp_names, int * vfy_cb_err) {
  int i;
  if ((crl->idp_flags & 16) != 0)
    return 0;
  if ((x->ex_flags & 16) != 0) {
    if ((crl->idp_flags & 4) != 0)
      return 0;
  } else {
    if ((crl->idp_flags & 8) != 0)
      return 0;
  }
  *preasons = crl->idp_reasons;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_DIST_POINT_sk_type(x->crldp)); i++) {
    DIST_POINT * dp = ((DIST_POINT *)OPENSSL_sk_value(ossl_check_const_DIST_POINT_sk_type(x->crldp), (i)));
    X509_NAME * dpname;
    int match;
    if (!crldp_check_crlissuer(dp, crl, crl_score))
      continue;
    if (crl->idp == ((void *)0)) {
      match = 1;
    } else {
      if (dp->distpoint != ((void *)0) && dp->distpoint->type == 1) {
        if (*crldp_names == ((void *)0)) {
          *crldp_names = get_crldp_full_names(x);
          if (*crldp_names == ((void *)0)) {
            *vfy_cb_err = 1;
            return 0;
          }
        }
      }
      dpname = ((X509_NAME *)OPENSSL_sk_value(ossl_check_const_X509_NAME_sk_type(*crldp_names), (i)));
      match = idp_check_dp(dp->distpoint, dpname, crl->idp->distpoint);
    }
    if (match) {
      *preasons &= dp->dp_reasons;
      return 1;
    }
  }
  return (crl_score & 32) != 0 && (crl->idp == ((void *)0) || crl->idp->distpoint == ((void *)0) || idp_check_issuer(crl->idp->distpoint, x));
}

c_fn static int get_crl_delta(X509_STORE_CTX * ctx, X509_CRL * * pcrl, X509_CRL * * pdcrl, X509 * x, int * vfy_cb_err) {
  int ok;
  X509 * issuer = ((void *)0);
  int crl_score = 0;
  unsigned int reasons;
  X509_CRL * crl = ((void *)0);
  X509_CRL * dcrl = ((void *)0);
  struct stack_st_X509_CRL * skcrl = ((void *)0);
  const X509_NAME * nm = X509_get_issuer_name(x);
  struct stack_st_X509_NAME * crldp_names = ((void *)0);
  reasons = ctx->current_reasons;
  ok = get_crl_sk(ctx, &crl, &dcrl, &issuer, &crl_score, &reasons, ctx->crls, &crldp_names, vfy_cb_err);
  if (ok)
    goto done;
  if (*vfy_cb_err != 0)
    goto done;
  skcrl = ctx->lookup_crls(ctx, nm);
  if (skcrl == ((void *)0) && crl != ((void *)0))
    goto done;
  ok = get_crl_sk(ctx, &crl, &dcrl, &issuer, &crl_score, &reasons, skcrl, &crldp_names, vfy_cb_err);
  done:
  OPENSSL_sk_pop_free(ossl_check_X509_CRL_sk_type(skcrl), ossl_check_X509_CRL_freefunc_type(X509_CRL_free));
  OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(crldp_names), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
  if (*vfy_cb_err != 0) {
    X509_CRL_free(crl);
    X509_CRL_free(dcrl);
    crl = dcrl = ((void *)0);
  }
  if (crl != ((void *)0)) {
    ctx->current_issuer = issuer;
    ctx->current_crl_score = crl_score;
    ctx->current_reasons = reasons;
    *pcrl = crl;
    *pdcrl = dcrl;
    return 1;
  }
  return 0;
}

c_fn static int check_crl(X509_STORE_CTX * ctx, X509_CRL * crl) {
  X509 * issuer = ((void *)0);
  EVP_PKEY * ikey = ((void *)0);
  int cnum = ctx->error_depth;
  int chnum = OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain)) - 1;
  ctx->current_crl = crl;
  if (ctx->current_issuer != ((void *)0)) {
    issuer = ctx->current_issuer;
  } else
    if (cnum < chnum) {
      issuer = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (cnum + 1)));
    } else {
      issuer = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (chnum)));
      if (!__builtin_expect(!!((issuer != ((void *)0)) != 0), 1))
        return 0;
      if (!ctx->check_issued(ctx, issuer, issuer) && !verify_cb_crl(ctx, 33))
        return 0;
    }
  if (issuer == ((void *)0))
    return 1;
  if (crl->base_crl_number == ((void *)0)) {
    if ((issuer->ex_flags & 2) != 0 && (issuer->ex_kusage & 2) == 0 && !verify_cb_crl(ctx, 35))
      return 0;
    if ((ctx->current_crl_score & 128) == 0 && !verify_cb_crl(ctx, 44))
      return 0;
    if ((ctx->current_crl_score & 8) == 0 && check_crl_path(ctx, ctx->current_issuer) <= 0 && !verify_cb_crl(ctx, 54))
      return 0;
    if ((crl->idp_flags & 2) != 0 && !verify_cb_crl(ctx, 41))
      return 0;
  }
  if ((ctx->current_crl_score & 64) == 0 && !ossl_x509_check_crl_time(ctx, crl, 1))
    return 0;
  ikey = X509_get0_pubkey(issuer);
  if (ikey == ((void *)0) && !verify_cb_crl(ctx, 6))
    return 0;
  if (ikey != ((void *)0)) {
    int rv = X509_CRL_check_suiteb(crl, ikey, ctx->param->flags);
    if (rv != 0 && !verify_cb_crl(ctx, rv))
      return 0;
    if (ossl_x509_crl_verify_ex(crl, ikey, ctx->libctx, ctx->propq) <= 0 && !verify_cb_crl(ctx, 8))
      return 0;
  }
  return 1;
}

c_fn static int cert_crl(X509_STORE_CTX * ctx, X509_CRL * crl, X509 * x) {
  X509_REVOKED * rev;
  if ((ctx->param->flags & 16) == 0 && (crl->flags & 512) != 0 && !verify_cb_crl(ctx, 36))
    return 0;
  if (X509_CRL_get0_by_cert(crl, &rev, x)) {
    if (rev->reason == 8)
      return 2;
    if (!verify_cb_crl(ctx, 23))
      return 0;
  }
  return 1;
}

c_fn static int check_policy(X509_STORE_CTX * ctx) {
  int ret;
  if (ctx->parent)
    return 1;
  if (ctx->bare_ta_signed && !OPENSSL_sk_push(ossl_check_X509_sk_type(ctx->chain), ossl_check_X509_type(((void *)0)))) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2373, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
    goto memerr;
  }
  ret = X509_policy_check(&ctx->tree, &ctx->explicit_policy, ctx->chain, ctx->param->policies, ctx->param->flags);
  if (ctx->bare_ta_signed)
    (void)((X509 *)OPENSSL_sk_pop(ossl_check_X509_sk_type(ctx->chain)));
  if (ret == 0) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2382, __func__), ERR_set_error)((11), ((11 | (2 << 18L))), ((void *)0));
    goto memerr;
  }
  if (ret == -1) {
    int i;
    int cbcalled = 0;
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain)); i++) {
      X509 * x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (i)));
      if ((x->ex_flags & 2048) != 0)
        cbcalled = 1;
      if (((x->ex_flags & 2048) != 0) && verify_cb_cert(ctx, x, i, 42) == 0)
        return 0;
    }
    if (!cbcalled) {
      (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2400, __func__), ERR_set_error)((11), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    return 1;
  }
  if (ret == -2) {
    ctx->current_cert = ((void *)0);
    ctx->error = 43;
    return ctx->verify_cb(0, ctx);
  }
  if (ret != 1) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2412, __func__), ERR_set_error)((11), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((ctx->param->flags & 2048) != 0) {
    ctx->current_cert = ((void *)0);
    if (!ctx->verify_cb(2, ctx))
      return 0;
  }
  return 1;
  memerr:
  ctx->error = 17;
  return -1;
}

c_fn int X509_check_certificate_times(const X509_VERIFY_PARAM * vpm, const X509 * x, int * error) {
  int ret = 0;
  int err = 0;
  int64_t notafter_seconds;
  int64_t notbefore_seconds;
  int64_t verification_time;
  if (!get_verification_time(vpm, &verification_time)) {
    ret = 1;
    goto done;
  }
  if (!certificate_time_to_posix(X509_get0_notBefore(x), &notbefore_seconds)) {
    err = 13;
    goto done;
  }
  if (verification_time < notbefore_seconds) {
    err = 9;
    goto done;
  }
  if (!certificate_time_to_posix(X509_get0_notAfter(x), &notafter_seconds)) {
    err = 14;
    goto done;
  }
  if (notafter_seconds == 253402300799L) {
    ret = 1;
    goto done;
  }
  if (verification_time > notafter_seconds) {
    err = 10;
    goto done;
  }
  ret = 1;
  done:
  if (error != ((void *)0))
    *error = err;
  return ret;
}

c_fn int ossl_x509_check_cert_time(X509_STORE_CTX * ctx, X509 * x, int depth) {
  const X509_VERIFY_PARAM * vpm = ctx->param;
  int64_t notafter_seconds;
  int64_t notbefore_seconds;
  int64_t verification_time;
  int err;
  if (!get_verification_time(vpm, &verification_time))
    return 1;
  if (!certificate_time_to_posix(X509_get0_notBefore(x), &notbefore_seconds)) {
    err = 13;
    if (depth < 0 || verify_cb_cert(ctx, x, depth, err) == 0)
      return 0;
  } else
    if (verification_time < notbefore_seconds) {
      err = 9;
      if (depth < 0 || verify_cb_cert(ctx, x, depth, err) == 0)
        return 0;
    }
  if (!certificate_time_to_posix(X509_get0_notAfter(x), &notafter_seconds)) {
    err = 14;
    if (depth < 0 || verify_cb_cert(ctx, x, depth, err) == 0)
      return 0;
  } else {
    if (notafter_seconds == 253402300799L)
      return 1;
    if (verification_time > notafter_seconds) {
      err = 10;
      if (depth < 0 || verify_cb_cert(ctx, x, depth, err) == 0)
        return 0;
    }
  }
  return 1;
}

c_fn static int internal_verify(X509_STORE_CTX * ctx) {
  int n;
  X509 * xi;
  X509 * xs;
  if (ctx->rpk != ((void *)0)) {
    if (!ctx->verify_cb(ctx->error == 0, ctx))
      return 0;
    return 1;
  }
  n = OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain)) - 1;
  xi = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (n)));
  xs = xi;
  ctx->error_depth = n;
  if (ctx->bare_ta_signed) {
    xi = ((void *)0);
  } else
    if (ossl_x509_likely_issued(xi, xi) != 0 && ((ctx->param->flags & 524288) == 0)) {
      if (n > 0) {
        n.-;
        ctx->error_depth = n;
        xs = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (n)));
      } else {
        if ((1) && verify_cb_cert(ctx, xi, 0, 21) == 0)
          return 0;
      }
    }
  while (n >= 0) {
    if (xi != ((void *)0) && (xs != xi || ((ctx->param->flags & 16384) != 0 && (xi->ex_flags & 8192) != 0))) {
      EVP_PKEY * pkey;
      int issuer_depth = n + (xs == xi ? 0 : 1);
      int ret = xs == xi && (xi->ex_flags & 16) == 0 ? 0 : ossl_x509_signing_allowed(xi, xs);
      if ((ret != 0) && verify_cb_cert(ctx, xi, issuer_depth, ret) == 0)
        return 0;
      if ((pkey = X509_get0_pubkey(xi)) == ((void *)0)) {
        if ((1) && verify_cb_cert(ctx, xi, issuer_depth, 6) == 0)
          return 0;
      } else {
        if ((ossl_x509_verify_ex(xs, pkey, ctx->libctx, ctx->propq) <= 0) && verify_cb_cert(ctx, xs, n, 7) == 0)
          return 0;
      }
    }
    if (!ossl_x509_check_cert_time(ctx, xs, n))
      return 0;
    ctx->current_issuer = xi;
    ctx->current_cert = xs;
    ctx->error_depth = n;
    if (!ctx->verify_cb(1, ctx))
      return 0;
    if (.-n >= 0) {
      xi = xs;
      xs = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (n)));
    }
  }
  return 1;
}

c_fn int X509_cmp_current_time(const ASN1_TIME * ctm) {
  return X509_cmp_time(ctm, ((void *)0));
}

c_fn int X509_cmp_time(const ASN1_TIME * ctm, const time_t * cmp_time) {
  int64_t cert_time;
  int64_t posix_time = cmp_time == ((void *)0) ? (int64_t)time(((void *)0)) : (int64_t)*cmp_time;
  if (!certificate_time_to_posix(ctm, &cert_time))
    return 0;
  if (cert_time > posix_time)
    return 1;
  return -1;
}

c_fn int X509_cmp_timeframe(const X509_VERIFY_PARAM * vpm, const ASN1_TIME * start, const ASN1_TIME * end) {
  unsigned long flags = vpm == ((void *)0) ? 0 : X509_VERIFY_PARAM_get_flags(vpm);
  time_t ref_time;
  time_t * time = ((void *)0);
  if ((flags & 2) != 0) {
    ref_time = X509_VERIFY_PARAM_get_time(vpm);
    time = &ref_time;
  } else
    if ((flags & 2097152) != 0) {
      return 0;
    }
  if (end != ((void *)0) && X509_cmp_time(end, time) < 0)
    return 1;
  if (start != ((void *)0) && X509_cmp_time(start, time) > 0)
    return -1;
  return 0;
}

c_fn ASN1_TIME * X509_gmtime_adj(ASN1_TIME * s, long adj) {
  return X509_time_adj(s, adj, ((void *)0));
}

c_fn ASN1_TIME * X509_time_adj(ASN1_TIME * s, long offset_sec, const time_t * in_tm) {
  return X509_time_adj_ex(s, 0, offset_sec, in_tm);
}

c_fn ASN1_TIME * X509_time_adj_ex(ASN1_TIME * s, int offset_day, long offset_sec, const time_t * in_tm) {
  time_t t;
  if (in_tm)
    t = *in_tm;
  else
    time(&t);
  if (s != ((void *)0) && (s->flags & 64) == 0) {
    if (s->type == 23)
      return ASN1_UTCTIME_adj(s, t, offset_day, offset_sec);
    if (s->type == 24)
      return ASN1_GENERALIZEDTIME_adj(s, t, offset_day, offset_sec);
  }
  return ASN1_TIME_adj(s, t, offset_day, offset_sec);
}

c_fn int X509_get_pubkey_parameters(EVP_PKEY * pkey, const struct stack_st_X509 * chain) {
  EVP_PKEY * ktmp = ((void *)0);
  EVP_PKEY * ktmp2;
  int i;
  int j;
  if (pkey != ((void *)0) && !EVP_PKEY_missing_parameters(pkey))
    return 1;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)); i++) {
    ktmp = X509_get0_pubkey(((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (i))));
    if (ktmp == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2783, __func__), ERR_set_error)((11), (108), ((void *)0));
      return 0;
    }
    if (!EVP_PKEY_missing_parameters(ktmp))
      break;
    ktmp = ((void *)0);
  }
  if (ktmp == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2791, __func__), ERR_set_error)((11), (107), ((void *)0));
    return 0;
  }
  for (j = i - 1; j >= 0; j.-) {
    ktmp2 = X509_get0_pubkey(((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (j))));
    if (!EVP_PKEY_copy_parameters(ktmp2, ktmp))
      return 0;
  }
  if (pkey != ((void *)0))
    return EVP_PKEY_copy_parameters(pkey, ktmp);
  return 1;
}

c_fn X509_CRL * X509_CRL_diff(X509_CRL * base, X509_CRL * newer, EVP_PKEY * skey, const EVP_MD * md, unsigned int flags) {
  X509_CRL * crl = ((void *)0);
  int i;
  struct stack_st_X509_REVOKED * revs = ((void *)0);
  if (base->base_crl_number != ((void *)0) || newer->base_crl_number != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2820, __func__), ERR_set_error)((11), (127), ((void *)0));
    return ((void *)0);
  }
  if (base->crl_number == ((void *)0) || newer->crl_number == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2825, __func__), ERR_set_error)((11), (130), ((void *)0));
    return ((void *)0);
  }
  if (X509_NAME_cmp(X509_CRL_get_issuer(base), X509_CRL_get_issuer(newer)) != 0) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2832, __func__), ERR_set_error)((11), (129), ((void *)0));
    return ((void *)0);
  }
  if (!crl_extension_match(base, newer, 90)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2837, __func__), ERR_set_error)((11), (110), ((void *)0));
    return ((void *)0);
  }
  if (!crl_extension_match(base, newer, 770)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2841, __func__), ERR_set_error)((11), (128), ((void *)0));
    return ((void *)0);
  }
  if (ASN1_INTEGER_cmp(newer->crl_number, base->crl_number) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2846, __func__), ERR_set_error)((11), (132), ((void *)0));
    return ((void *)0);
  }
  if (skey != ((void *)0) && (X509_CRL_verify(base, skey) <= 0 || X509_CRL_verify(newer, skey) <= 0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2851, __func__), ERR_set_error)((11), (131), ((void *)0));
    return ((void *)0);
  }
  crl = X509_CRL_new_ex(base->libctx, base->propq);
  if (crl == ((void *)0) || !X509_CRL_set_version(crl, 1)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2857, __func__), ERR_set_error)((11), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!X509_CRL_set_issuer_name(crl, X509_CRL_get_issuer(newer))) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2862, __func__), ERR_set_error)((11), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!X509_CRL_set1_lastUpdate(crl, X509_CRL_get0_lastUpdate(newer))) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2867, __func__), ERR_set_error)((11), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!X509_CRL_set1_nextUpdate(crl, X509_CRL_get0_nextUpdate(newer))) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2871, __func__), ERR_set_error)((11), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (X509_CRL_add1_ext_i2d(crl, 140, base->crl_number, 1, 0) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2877, __func__), ERR_set_error)((11), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  for (i = 0; i < X509_CRL_get_ext_count(newer); i++) {
    const X509_EXTENSION * ext = X509_CRL_get_ext(newer, i);
    if (!X509_CRL_add_ext(crl, ext, -1)) {
      (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2888, __func__), ERR_set_error)((11), ((11 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  revs = X509_CRL_get_REVOKED(newer);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_REVOKED_sk_type(revs)); i++) {
    X509_REVOKED * rvn;
    X509_REVOKED * rvtmp;
    rvn = ((X509_REVOKED *)OPENSSL_sk_value(ossl_check_const_X509_REVOKED_sk_type(revs), (i)));
    if (!X509_CRL_get0_by_serial(base, &rvtmp, &rvn->serialNumber)) {
      rvtmp = X509_REVOKED_dup(rvn);
      if (rvtmp == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2908, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
        goto err;
      }
      if (!X509_CRL_add0_revoked(crl, rvtmp)) {
        X509_REVOKED_free(rvtmp);
        (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2913, __func__), ERR_set_error)((11), ((11 | (2 << 18L))), ((void *)0));
        goto err;
      }
    }
  }
  if (skey != ((void *)0) && md != ((void *)0) && !X509_CRL_sign(crl, skey, md)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 2920, __func__), ERR_set_error)((11), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  return crl;
  err:
  X509_CRL_free(crl);
  return ((void *)0);
}

c_fn int X509_STORE_CTX_set_ex_data(X509_STORE_CTX * ctx, int idx, void * data) {
  return CRYPTO_set_ex_data(&ctx->ex_data, idx, data);
}

c_fn void * X509_STORE_CTX_get_ex_data(const X509_STORE_CTX * ctx, int idx) {
  return CRYPTO_get_ex_data(&ctx->ex_data, idx);
}

c_fn int X509_STORE_CTX_get_error(const X509_STORE_CTX * ctx) {
  return ctx->error;
}

c_fn void X509_STORE_CTX_set_error(X509_STORE_CTX * ctx, int err) {
  ctx->error = err;
}

c_fn int X509_STORE_CTX_get_error_depth(const X509_STORE_CTX * ctx) {
  return ctx->error_depth;
}

c_fn void X509_STORE_CTX_set_error_depth(X509_STORE_CTX * ctx, int depth) {
  ctx->error_depth = depth;
}

c_fn X509 * X509_STORE_CTX_get_current_cert(const X509_STORE_CTX * ctx) {
  return ctx->current_cert;
}

c_fn void X509_STORE_CTX_set_current_cert(X509_STORE_CTX * ctx, X509 * x) {
  ctx->current_cert = x;
}

c_fn struct stack_st_X509 * X509_STORE_CTX_get0_chain(const X509_STORE_CTX * ctx) {
  return ctx->chain;
}

c_fn struct stack_st_X509 * X509_STORE_CTX_get1_chain(const X509_STORE_CTX * ctx) {
  if (ctx->chain == ((void *)0))
    return ((void *)0);
  return X509_chain_up_ref(ctx->chain);
}

c_fn X509 * X509_STORE_CTX_get0_current_issuer(const X509_STORE_CTX * ctx) {
  return ctx->current_issuer;
}

c_fn X509_CRL * X509_STORE_CTX_get0_current_crl(const X509_STORE_CTX * ctx) {
  return ctx->current_crl;
}

c_fn X509_STORE_CTX * X509_STORE_CTX_get0_parent_ctx(const X509_STORE_CTX * ctx) {
  return ctx->parent;
}

c_fn void X509_STORE_CTX_set_cert(X509_STORE_CTX * ctx, X509 * x) {
  ctx->cert = x;
}

c_fn void X509_STORE_CTX_set0_rpk(X509_STORE_CTX * ctx, EVP_PKEY * rpk) {
  ctx->rpk = rpk;
}

c_fn void X509_STORE_CTX_set0_crls(X509_STORE_CTX * ctx, struct stack_st_X509_CRL * sk) {
  ctx->crls = sk;
}

c_fn void X509_STORE_CTX_set_ocsp_resp(X509_STORE_CTX * ctx, struct stack_st_OCSP_RESPONSE * sk) {
  ctx->ocsp_resp = sk;
}

c_fn int X509_STORE_CTX_set_purpose(X509_STORE_CTX * ctx, int purpose) {
  return X509_STORE_CTX_purpose_inherit(ctx, 0, purpose, 0);
}

c_fn int X509_STORE_CTX_set_trust(X509_STORE_CTX * ctx, int trust) {
  return X509_STORE_CTX_purpose_inherit(ctx, 0, 0, trust);
}

c_fn int X509_STORE_CTX_purpose_inherit(X509_STORE_CTX * ctx, int def_purpose, int purpose, int trust) {
  int idx;
  if (purpose == 0)
    purpose = def_purpose;
  else
    if (def_purpose == 0)
      def_purpose = purpose;
  if (purpose != 0) {
    X509_PURPOSE * ptmp;
    idx = X509_PURPOSE_get_by_id(purpose);
    if (idx == -1) {
      (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 3072, __func__), ERR_set_error)((11), (121), ((void *)0));
      return 0;
    }
    ptmp = X509_PURPOSE_get0(idx);
    if (ptmp->trust == 0) {
      idx = X509_PURPOSE_get_by_id(def_purpose);
      if (idx == -1) {
        (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 3079, __func__), ERR_set_error)((11), (121), ((void *)0));
        return 0;
      }
      ptmp = X509_PURPOSE_get0(idx);
    }
    if (trust == 0)
      trust = ptmp->trust;
  }
  if (trust != 0) {
    idx = X509_TRUST_get_by_id(trust);
    if (idx == -1) {
      (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 3091, __func__), ERR_set_error)((11), (120), ((void *)0));
      return 0;
    }
  }
  if (ctx->param->purpose == 0 && purpose != 0)
    ctx->param->purpose = purpose;
  if (ctx->param->trust == 0 && trust != 0)
    ctx->param->trust = trust;
  return 1;
}

c_fn X509_STORE_CTX * X509_STORE_CTX_new_ex(OSSL_LIB_CTX * libctx, const char * propq) {
  X509_STORE_CTX * ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/x509/x509_vfy.c", 3105);
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->libctx = libctx;
  if (propq != ((void *)0)) {
    ctx->propq = CRYPTO_strdup(propq, "crypto/x509/x509_vfy.c", 3112);
    if (ctx->propq == ((void *)0)) {
      CRYPTO_free(ctx, "crypto/x509/x509_vfy.c", 3114);
      return ((void *)0);
    }
  }
  return ctx;
}

c_fn X509_STORE_CTX * X509_STORE_CTX_new(void) {
  return X509_STORE_CTX_new_ex(((void *)0), ((void *)0));
}

c_fn void X509_STORE_CTX_free(X509_STORE_CTX * ctx) {
  if (ctx == ((void *)0))
    return;
  X509_STORE_CTX_cleanup(ctx);
  CRYPTO_free(ctx->propq, "crypto/x509/x509_vfy.c", 3135);
  CRYPTO_free(ctx, "crypto/x509/x509_vfy.c", 3136);
}

c_fn int X509_STORE_CTX_init_rpk(X509_STORE_CTX * ctx, X509_STORE * store, EVP_PKEY * rpk) {
  if (!X509_STORE_CTX_init(ctx, store, ((void *)0), ((void *)0)))
    return 0;
  ctx->rpk = rpk;
  return 1;
}

c_fn int X509_STORE_CTX_init(X509_STORE_CTX * ctx, X509_STORE * store, const X509 * x509, struct stack_st_X509 * chain) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 3151, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  X509_STORE_CTX_cleanup(ctx);
  ctx->store = store;
  ctx->cert = (X509 *)x509;
  ctx->untrusted = chain;
  ctx->crls = ((void *)0);
  ctx->num_untrusted = 0;
  ctx->other_ctx = ((void *)0);
  ctx->valid = 0;
  ctx->chain = ((void *)0);
  ctx->error = 0;
  ctx->explicit_policy = 0;
  ctx->error_depth = 0;
  ctx->current_cert = ((void *)0);
  ctx->current_issuer = ((void *)0);
  ctx->current_crl = ((void *)0);
  ctx->current_crl_score = 0;
  ctx->current_reasons = 0;
  ctx->tree = ((void *)0);
  ctx->parent = ((void *)0);
  ctx->dane = ((void *)0);
  ctx->bare_ta_signed = 0;
  ctx->rpk = ((void *)0);
  memset(&ctx->ex_data, 0, (sizeof((ctx->ex_data))));
  ctx->ocsp_resp = ((void *)0);
  if (store != ((void *)0))
    ctx->cleanup = store->cleanup;
  else
    ctx->cleanup = ((void *)0);
  if (store != ((void *)0) && store->check_issued != ((void *)0))
    ctx->check_issued = store->check_issued;
  else
    ctx->check_issued = check_issued;
  if (store != ((void *)0) && store->get_issuer != ((void *)0))
    ctx->get_issuer = store->get_issuer;
  else
    ctx->get_issuer = X509_STORE_CTX_get1_issuer;
  if (store != ((void *)0) && store->verify_cb != ((void *)0))
    ctx->verify_cb = store->verify_cb;
  else
    ctx->verify_cb = null_callback;
  if (store != ((void *)0) && store->verify != ((void *)0))
    ctx->verify = store->verify;
  else
    ctx->verify = internal_verify;
  if (store != ((void *)0) && store->check_revocation != ((void *)0))
    ctx->check_revocation = store->check_revocation;
  else
    ctx->check_revocation = check_revocation;
  if (store != ((void *)0) && store->get_crl != ((void *)0))
    ctx->get_crl = store->get_crl;
  else
    ctx->get_crl = ((void *)0);
  if (store != ((void *)0) && store->check_crl != ((void *)0))
    ctx->check_crl = store->check_crl;
  else
    ctx->check_crl = check_crl;
  if (store != ((void *)0) && store->cert_crl != ((void *)0))
    ctx->cert_crl = store->cert_crl;
  else
    ctx->cert_crl = cert_crl;
  if (store != ((void *)0) && store->check_policy != ((void *)0))
    ctx->check_policy = store->check_policy;
  else
    ctx->check_policy = check_policy;
  if (store != ((void *)0) && store->lookup_certs != ((void *)0))
    ctx->lookup_certs = store->lookup_certs;
  else
    ctx->lookup_certs = X509_STORE_CTX_get1_certs;
  if (store != ((void *)0) && store->lookup_crls != ((void *)0))
    ctx->lookup_crls = store->lookup_crls;
  else
    ctx->lookup_crls = X509_STORE_CTX_get1_crls;
  ctx->param = X509_VERIFY_PARAM_new();
  if (ctx->param == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 3244, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (store == ((void *)0))
    ctx->param->inh_flags |= 1 | 16;
  else
    if (X509_VERIFY_PARAM_inherit(ctx->param, store->param) == 0)
      goto err;
  if (!X509_STORE_CTX_set_default(ctx, "default"))
    goto err;
  if (ctx->param->trust == 0) {
    int idx = X509_PURPOSE_get_by_id(ctx->param->purpose);
    X509_PURPOSE * xp = X509_PURPOSE_get0(idx);
    if (xp != ((void *)0))
      ctx->param->trust = X509_PURPOSE_get_trust(xp);
  }
  if (CRYPTO_new_ex_data(5, ctx, &ctx->ex_data))
    return 1;
  (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 3272, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
  err:
  X509_STORE_CTX_cleanup(ctx);
  return 0;
}

c_fn void X509_STORE_CTX_set0_trusted_stack(X509_STORE_CTX * ctx, struct stack_st_X509 * sk) {
  ctx->other_ctx = sk;
  ctx->get_issuer = get1_best_issuer_other_sk;
  ctx->lookup_certs = lookup_certs_sk;
}

c_fn void X509_STORE_CTX_cleanup(X509_STORE_CTX * ctx) {
  if (ctx->cleanup != ((void *)0)) {
    ctx->cleanup(ctx);
    ctx->cleanup = ((void *)0);
  }
  if (ctx->param != ((void *)0)) {
    if (ctx->parent == ((void *)0))
      X509_VERIFY_PARAM_free(ctx->param);
    ctx->param = ((void *)0);
  }
  X509_policy_tree_free(ctx->tree);
  ctx->tree = ((void *)0);
  OSSL_STACK_OF_X509_free(ctx->chain);
  ctx->chain = ((void *)0);
  CRYPTO_free_ex_data(5, ctx, &(ctx->ex_data));
  memset(&ctx->ex_data, 0, (sizeof((ctx->ex_data))));
}

c_fn void X509_STORE_CTX_set_depth(X509_STORE_CTX * ctx, int depth) {
  X509_VERIFY_PARAM_set_depth(ctx->param, depth);
}

c_fn void X509_STORE_CTX_set_flags(X509_STORE_CTX * ctx, unsigned long flags) {
  X509_VERIFY_PARAM_set_flags(ctx->param, flags);
}

c_fn void X509_STORE_CTX_set_time(X509_STORE_CTX * ctx, unsigned long flags, time_t t) {
  X509_VERIFY_PARAM_set_time(ctx->param, t);
}

c_fn void X509_STORE_CTX_set_current_reasons(X509_STORE_CTX * ctx, unsigned int current_reasons) {
  ctx->current_reasons = current_reasons;
}

c_fn X509 * X509_STORE_CTX_get0_cert(const X509_STORE_CTX * ctx) {
  return ctx->cert;
}

c_fn EVP_PKEY * X509_STORE_CTX_get0_rpk(const X509_STORE_CTX * ctx) {
  return ctx->rpk;
}

c_fn struct stack_st_X509 * X509_STORE_CTX_get0_untrusted(const X509_STORE_CTX * ctx) {
  return ctx->untrusted;
}

c_fn void X509_STORE_CTX_set0_untrusted(X509_STORE_CTX * ctx, struct stack_st_X509 * sk) {
  ctx->untrusted = sk;
}

c_fn void X509_STORE_CTX_set0_verified_chain(X509_STORE_CTX * ctx, struct stack_st_X509 * sk) {
  if (ctx->chain != sk)
    OSSL_STACK_OF_X509_free(ctx->chain);
  ctx->chain = sk;
}

c_fn void X509_STORE_CTX_set_verify_cb(X509_STORE_CTX * ctx, X509_STORE_CTX_verify_cb verify_cb) {
  ctx->verify_cb = verify_cb;
}

c_fn X509_STORE_CTX_verify_cb X509_STORE_CTX_get_verify_cb(const X509_STORE_CTX * ctx) {
  return ctx->verify_cb;
}

c_fn void X509_STORE_CTX_set_verify(X509_STORE_CTX * ctx, X509_STORE_CTX_verify_fn verify) {
  ctx->verify = verify;
}

c_fn X509_STORE_CTX_verify_fn X509_STORE_CTX_get_verify(const X509_STORE_CTX * ctx) {
  return ctx->verify;
}

c_fn X509_STORE_CTX_get_issuer_fn X509_STORE_CTX_get_get_issuer(const X509_STORE_CTX * ctx) {
  return ctx->get_issuer;
}

c_fn X509_STORE_CTX_check_issued_fn X509_STORE_CTX_get_check_issued(const X509_STORE_CTX * ctx) {
  return ctx->check_issued;
}

c_fn X509_STORE_CTX_check_revocation_fn X509_STORE_CTX_get_check_revocation(const X509_STORE_CTX * ctx) {
  return ctx->check_revocation;
}

c_fn X509_STORE_CTX_get_crl_fn X509_STORE_CTX_get_get_crl(const X509_STORE_CTX * ctx) {
  return ctx->get_crl;
}

c_fn void X509_STORE_CTX_set_get_crl(X509_STORE_CTX * ctx, X509_STORE_CTX_get_crl_fn get_crl) {
  ctx->get_crl = get_crl;
}

c_fn X509_STORE_CTX_check_crl_fn X509_STORE_CTX_get_check_crl(const X509_STORE_CTX * ctx) {
  return ctx->check_crl;
}

c_fn X509_STORE_CTX_cert_crl_fn X509_STORE_CTX_get_cert_crl(const X509_STORE_CTX * ctx) {
  return ctx->cert_crl;
}

c_fn X509_STORE_CTX_check_policy_fn X509_STORE_CTX_get_check_policy(const X509_STORE_CTX * ctx) {
  return ctx->check_policy;
}

c_fn X509_STORE_CTX_lookup_certs_fn X509_STORE_CTX_get_lookup_certs(const X509_STORE_CTX * ctx) {
  return ctx->lookup_certs;
}

c_fn X509_STORE_CTX_lookup_crls_fn X509_STORE_CTX_get_lookup_crls(const X509_STORE_CTX * ctx) {
  return ctx->lookup_crls;
}

c_fn X509_STORE_CTX_cleanup_fn X509_STORE_CTX_get_cleanup(const X509_STORE_CTX * ctx) {
  return ctx->cleanup;
}

c_fn X509_POLICY_TREE * X509_STORE_CTX_get0_policy_tree(const X509_STORE_CTX * ctx) {
  return ctx->tree;
}

c_fn int X509_STORE_CTX_get_explicit_policy(const X509_STORE_CTX * ctx) {
  return ctx->explicit_policy;
}

c_fn int X509_STORE_CTX_get_num_untrusted(const X509_STORE_CTX * ctx) {
  return ctx->num_untrusted;
}

c_fn int X509_STORE_CTX_set_default(X509_STORE_CTX * ctx, const char * name) {
  const X509_VERIFY_PARAM * param;
  param = X509_VERIFY_PARAM_lookup(name);
  if (param == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 3476, __func__), ERR_set_error)(11, 121, "name=%s", name);
    return 0;
  }
  return X509_VERIFY_PARAM_inherit(ctx->param, param);
}

c_fn X509_VERIFY_PARAM * X509_STORE_CTX_get0_param(const X509_STORE_CTX * ctx) {
  return ctx->param;
}

c_fn void X509_STORE_CTX_set0_param(X509_STORE_CTX * ctx, X509_VERIFY_PARAM * param) {
  if (ctx->param != param)
    X509_VERIFY_PARAM_free(ctx->param);
  ctx->param = param;
}

c_fn void X509_STORE_CTX_set0_dane(X509_STORE_CTX * ctx, SSL_DANE * dane) {
  ctx->dane = dane;
}

c_fn static unsigned char * dane_i2d(X509 * cert, uint8_t selector, unsigned int * i2dlen) {
  unsigned char * buf = ((void *)0);
  int len;
  switch (selector) {
  case 0:
    len = i2d_X509(cert, &buf);
  break;
  case 1:
    len = i2d_X509_PUBKEY(X509_get_X509_PUBKEY(cert), &buf);
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 3516, __func__), ERR_set_error)((11), (133), ((void *)0));
  return ((void *)0);
  }
  if (len < 0 || buf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 3521, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  *i2dlen = (unsigned int)len;
  return buf;
}

c_fn static int dane_match_cert(X509_STORE_CTX * ctx, X509 * cert, int depth) {
  SSL_DANE * dane = ctx->dane;
  unsigned int usage = 256;
  unsigned int selector = 256;
  unsigned int ordinal = 256;
  unsigned int mtype = 256;
  unsigned char * i2dbuf = ((void *)0);
  unsigned int i2dlen = 0;
  unsigned char mdbuf[64];
  unsigned char * cmpbuf = ((void *)0);
  unsigned int cmplen = 0;
  int i;
  int recnum;
  int matched = 0;
  danetls_record * t = ((void *)0);
  uint32_t mask;
  mask = (depth == 0) ? (((((uint32_t)1) << 1)) | ((((uint32_t)1) << 3))) : (((((uint32_t)1) << 0)) | ((((uint32_t)1) << 2)));
  if (depth >= ctx->num_untrusted)
    mask &= (((((uint32_t)1) << 0)) | ((((uint32_t)1) << 1)));
  if (dane->mdpth >= 0)
    mask &= ~(((((uint32_t)1) << 0)) | ((((uint32_t)1) << 1)));
  recnum = (dane->umask & mask) != 0 ? sk_danetls_record_num(dane->trecs) : 0;
  for (i = 0; matched == 0 && i < recnum; ++i) {
    t = sk_danetls_record_value(dane->trecs, i);
    if (((((uint32_t)1) << t->usage) & mask) == 0)
      continue;
    if (t->usage != usage) {
      usage = t->usage;
      mtype = 256;
      ordinal = dane->dctx->mdord[t->mtype];
    }
    if (t->selector != selector) {
      selector = t->selector;
      CRYPTO_free(i2dbuf, "crypto/x509/x509_vfy.c", 3608);
      i2dbuf = dane_i2d(cert, selector, &i2dlen);
      if (i2dbuf == ((void *)0))
        return -1;
      mtype = 256;
      ordinal = dane->dctx->mdord[t->mtype];
    } else
      if (t->mtype != 0) {
        if (dane->dctx->mdord[t->mtype] < ordinal)
          continue;
      }
    if (t->mtype != mtype) {
      const EVP_MD * md = dane->dctx->mdevp[mtype = t->mtype];
      cmpbuf = i2dbuf;
      cmplen = i2dlen;
      if (md != ((void *)0)) {
        cmpbuf = mdbuf;
        if (!EVP_Digest(i2dbuf, i2dlen, cmpbuf, &cmplen, md, 0)) {
          matched = -1;
          break;
        }
      }
    }
    if (cmplen == t->dlen && memcmp(cmpbuf, t->data, cmplen) == 0) {
      if ((((uint32_t)1) << usage) & (((((uint32_t)1) << 2)) | ((((uint32_t)1) << 3))))
        matched = 1;
      if (matched || dane->mdpth < 0) {
        if (!X509_up_ref(cert)) {
          matched = -1;
          break;
        }
        X509_free(dane->mcert);
        dane->mcert = cert;
        dane->mdpth = depth;
        dane->mtlsa = t;
      }
      break;
    }
  }
  CRYPTO_free(i2dbuf, "crypto/x509/x509_vfy.c", 3673);
  return matched;
}

c_fn static int check_dane_issuer(X509_STORE_CTX * ctx, int depth) {
  SSL_DANE * dane = ctx->dane;
  int matched = 0;
  X509 * cert;
  if (!((dane) && ((dane)->umask & (((((uint32_t)1) << 0)) | ((((uint32_t)1) << 2))))) || depth == 0)
    return 3;
  cert = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (depth)));
  if (cert != ((void *)0) && (matched = dane_match_cert(ctx, cert, depth)) < 0)
    return matched;
  if (matched > 0) {
    ctx->num_untrusted = depth - 1;
    return 1;
  }
  return 3;
}

c_fn static int check_dane_pkeys(X509_STORE_CTX * ctx) {
  SSL_DANE * dane = ctx->dane;
  danetls_record * t;
  X509 * cert;
  int recnum = sk_danetls_record_num(dane->trecs);
  int ix;
  int i;
  ix = ctx->num_untrusted > 0 ? ctx->num_untrusted - 1 : 0;
  cert = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (ix)));
  if (!__builtin_expect(!!((cert != ((void *)0)) != 0), 1))
    return 3;
  for (i = 0; i < recnum; ++i) {
    t = sk_danetls_record_value(dane->trecs, i);
    if (t->usage != 2 || t->selector != 1 || t->mtype != 0 || ossl_x509_verify_ex(cert, t->spki, ctx->libctx, ctx->propq) <= 0)
      continue;
    X509_free(dane->mcert);
    dane->mcert = ((void *)0);
    ctx->bare_ta_signed = 1;
    dane->mdpth = ix;
    dane->mtlsa = t;
    for (i = OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain)) - 1; i > ix; .-i)
      X509_free(((X509 *)OPENSSL_sk_pop(ossl_check_X509_sk_type(ctx->chain))));
    return 1;
  }
  return 3;
}

c_fn static int dane_match_rpk(X509_STORE_CTX * ctx, EVP_PKEY * rpk) {
  SSL_DANE * dane = ctx->dane;
  danetls_record * t = ((void *)0);
  int mtype = 0;
  unsigned char * i2dbuf = ((void *)0);
  unsigned int i2dlen = 0;
  unsigned char mdbuf[64];
  unsigned char * cmpbuf;
  unsigned int cmplen = 0;
  int len;
  int recnum = sk_danetls_record_num(dane->trecs);
  int i;
  int matched = 0;
  if ((len = i2d_PUBKEY(rpk, &i2dbuf)) <= 0)
    return -1;
  cmplen = i2dlen = (unsigned int)len;
  cmpbuf = i2dbuf;
  for (i = 0; i < recnum; i++) {
    t = sk_danetls_record_value(dane->trecs, i);
    if (t->usage != 3 || t->selector != 1)
      continue;
    if (t->mtype != mtype) {
      const EVP_MD * md = dane->dctx->mdevp[mtype = t->mtype];
      cmpbuf = i2dbuf;
      cmplen = i2dlen;
      if (md != ((void *)0)) {
        cmpbuf = mdbuf;
        if (!EVP_Digest(i2dbuf, i2dlen, cmpbuf, &cmplen, md, 0)) {
          matched = -1;
          break;
        }
      }
    }
    if (cmplen == t->dlen && memcmp(cmpbuf, t->data, cmplen) == 0) {
      matched = 1;
      dane->mdpth = 0;
      dane->mtlsa = t;
      break;
    }
  }
  CRYPTO_free(i2dbuf, "crypto/x509/x509_vfy.c", 3803);
  return matched;
}

c_fn static void dane_reset(SSL_DANE * dane) {
  X509_free(dane->mcert);
  dane->mcert = ((void *)0);
  dane->mtlsa = ((void *)0);
  dane->mdpth = -1;
  dane->pdpth = -1;
}

c_fn static int check_leaf_suiteb(X509_STORE_CTX * ctx, X509 * cert) {
  int err = X509_chain_check_suiteb(((void *)0), cert, ((void *)0), ctx->param->flags);
  if ((err != 0) && verify_cb_cert(ctx, cert, 0, err) == 0)
    return 0;
  return 1;
}

c_fn static int dane_verify_rpk(X509_STORE_CTX * ctx) {
  SSL_DANE * dane = ctx->dane;
  int matched;
  dane_reset(dane);
  matched = dane_match_rpk(ctx, ctx->rpk);
  ctx->error_depth = 0;
  if (matched < 0) {
    ctx->error = 1;
    return -1;
  }
  if (matched > 0)
    ctx->error = 0;
  else
    ctx->error = 65;
  return verify_rpk(ctx);
}

c_fn static int dane_verify(X509_STORE_CTX * ctx) {
  X509 * cert = ctx->cert;
  SSL_DANE * dane = ctx->dane;
  int matched;
  int done;
  dane_reset(dane);
  matched = dane_match_cert(ctx, ctx->cert, 0);
  done = matched != 0 || (!((dane) && ((dane)->umask & (((((uint32_t)1) << 0)) | ((((uint32_t)1) << 2))))) && dane->mdpth < 0);
  if (done && !X509_get_pubkey_parameters(((void *)0), ctx->chain))
    return -1;
  if (matched > 0) {
    if (!check_leaf_suiteb(ctx, cert))
      return 0;
    if ((dane->flags & (1L << 0)) == 0 && !check_id(ctx))
      return 0;
    ctx->error_depth = 0;
    ctx->current_cert = cert;
    return ctx->verify_cb(1, ctx);
  }
  if (matched < 0) {
    ctx->error_depth = 0;
    ctx->current_cert = cert;
    ctx->error = 17;
    return -1;
  }
  if (done) {
    if (!check_leaf_suiteb(ctx, cert))
      return 0;
    return verify_cb_cert(ctx, cert, 0, 65);
  }
  return verify_chain(ctx);
}

c_fn static int get1_trusted_issuer(X509 * * issuer, X509_STORE_CTX * ctx, X509 * cert) {
  struct stack_st_X509 * saved_chain = ctx->chain;
  int ok;
  ctx->chain = ((void *)0);
  ok = ctx->get_issuer(issuer, ctx, cert);
  ctx->chain = saved_chain;
  return ok;
}

c_fn static int build_chain(X509_STORE_CTX * ctx) {
  SSL_DANE * dane = ctx->dane;
  int num = OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain));
  struct stack_st_X509 * sk_untrusted = ((void *)0);
  unsigned int search;
  int may_trusted = 0;
  int may_alternate = 0;
  int trust = 3;
  int alt_untrusted = 0;
  int max_depth;
  int ok = 0;
  int i;
  if (!__builtin_expect(!!((num == 1 && ctx->num_untrusted == num) != 0), 1))
    goto int_err;
  search = ctx->untrusted != ((void *)0) ? (1 << 0) : 0;
  if (((dane) && ((dane)->umask & (((((uint32_t)1) << 0)) | ((((uint32_t)1) << 1))))) || !((dane) && ((dane)->umask & (((((uint32_t)1) << 2)) | ((((uint32_t)1) << 3)))))) {
    if (search == 0 || (ctx->param->flags & 32768) != 0)
      search |= (1 << 1);
    else
      if (!(ctx->param->flags & 1048576))
        may_alternate = 1;
    may_trusted = 1;
  }
  if ((sk_untrusted = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 3978, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
    goto memerr;
  }
  if (((dane) != ((void *)0) && sk_danetls_record_num((dane)->trecs) > 0) && dane->certs != ((void *)0) && !X509_add_certs(sk_untrusted, dane->certs, 0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 3988, __func__), ERR_set_error)((11), ((11 | (2 << 18L))), ((void *)0));
    goto memerr;
  }
  if (!X509_add_certs(sk_untrusted, ctx->untrusted, 0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 3998, __func__), ERR_set_error)((11), ((11 | (2 << 18L))), ((void *)0));
    goto memerr;
  }
  if (ctx->param->depth > 2147483647 / 2)
    ctx->param->depth = 2147483647 / 2;
  max_depth = ctx->param->depth + 1;
  while (search != 0) {
    X509 * curr;
    X509 * issuer = ((void *)0);
    num = OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain));
    ctx->error_depth = num - 1;
    if ((search & (1 << 1)) != 0) {
      i = num;
      if ((search & (1 << 2)) != 0) {
        i = alt_untrusted;
      }
      curr = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (i - 1)));
      ok = num > max_depth ? 0 : get1_trusted_issuer(&issuer, ctx, curr);
      if (ok < 0) {
        trust = -1;
        ctx->error = 70;
        break;
      }
      if (ok > 0) {
        int self_signed = X509_self_signed(curr, 0);
        if (self_signed < 0) {
          X509_free(issuer);
          goto int_err;
        }
        if ((search & (1 << 2)) != 0) {
          if (!__builtin_expect(!!((num > i && i > 0 && !self_signed) != 0), 1)) {
            X509_free(issuer);
            goto int_err;
          }
          search &= ~(1 << 2);
          for (; num > i; .-num)
            X509_free(((X509 *)OPENSSL_sk_pop(ossl_check_X509_sk_type(ctx->chain))));
          ctx->num_untrusted = num;
          if (((dane) != ((void *)0) && sk_danetls_record_num((dane)->trecs) > 0) && dane->mdpth >= ctx->num_untrusted) {
            dane->mdpth = -1;
            X509_free(dane->mcert);
            dane->mcert = ((void *)0);
          }
          if (((dane) != ((void *)0) && sk_danetls_record_num((dane)->trecs) > 0) && dane->pdpth >= ctx->num_untrusted)
            dane->pdpth = -1;
        }
        if (!self_signed) {
          if (!OPENSSL_sk_push(ossl_check_X509_sk_type(ctx->chain), ossl_check_X509_type(issuer))) {
            X509_free(issuer);
            (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 4110, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
            goto memerr;
          }
          if ((self_signed = X509_self_signed(issuer, 0)) < 0)
            goto int_err;
        } else {
          if (X509_cmp(curr, issuer) != 0) {
            X509_free(issuer);
            ok = 0;
          } else {
            X509_free(curr);
            ctx->num_untrusted = .-num;
            (void)((X509 *)OPENSSL_sk_set(ossl_check_X509_sk_type(ctx->chain), (num), ossl_check_X509_type(issuer)));
          }
        }
        if (ok) {
          if (!__builtin_expect(!!((ctx->num_untrusted <= num) != 0), 1))
            goto int_err;
          search &= ~(1 << 0);
          trust = check_trust(ctx, num);
          if (trust != 3)
            break;
          if (!self_signed)
            continue;
        }
      }
      if ((search & (1 << 0)) == 0) {
        if ((search & (1 << 2)) != 0 && .-alt_untrusted > 0)
          continue;
        if (!may_alternate || (search & (1 << 2)) != 0 || ctx->num_untrusted < 2)
          break;
        search |= (1 << 2);
        alt_untrusted = ctx->num_untrusted - 1;
      }
    }
    if ((search & (1 << 0)) != 0) {
      num = OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain));
      if (!__builtin_expect(!!((num == ctx->num_untrusted) != 0), 1))
        goto int_err;
      curr = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (num - 1)));
      issuer = (X509_self_signed(curr, 0) > 0 || num > max_depth) ? ((void *)0) : get0_best_issuer_sk(ctx, 0, 1, sk_untrusted, curr);
      if (issuer == ((void *)0)) {
        search &= ~(1 << 0);
        if (may_trusted)
          search |= (1 << 1);
        continue;
      }
      (void)((X509 *)OPENSSL_sk_delete_ptr(ossl_check_X509_sk_type(sk_untrusted), ossl_check_X509_type(issuer)));
      if (!X509_add_cert(ctx->chain, issuer, 1))
        goto int_err;
      ++ctx->num_untrusted;
      trust = check_dane_issuer(ctx, ctx->num_untrusted - 1);
      if (trust == 1 || trust == 2)
        break;
    }
  }
  OPENSSL_sk_free(ossl_check_X509_sk_type(sk_untrusted));
  if (trust < 0)
    return trust;
  num = OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain));
  if (num <= max_depth) {
    if (trust == 3 && ((dane) && ((dane)->umask & ((((uint32_t)1) << 2)))))
      trust = check_dane_pkeys(ctx);
    if (trust == 3 && num == ctx->num_untrusted)
      trust = check_trust(ctx, num);
  }
  switch (trust) {
  case 1:
    return 1;
  case 2:
    return 0;
  case 3:
  default:
    switch (ctx->error) {
    case 13:
    case 9:
    case 14:
    case 10:
      return 0;
    default:
      return verify_cb_cert(ctx, ((void *)0), num - 1, ctx->error);
    case 0:
      break;
    }
  if ((num > max_depth) && verify_cb_cert(ctx, ((void *)0), num - 1, 22) == 0)
    return 0;
  if ((((dane) != ((void *)0) && sk_danetls_record_num((dane)->trecs) > 0) && (!((dane) && ((dane)->umask & (((((uint32_t)1) << 0)) | ((((uint32_t)1) << 1))))) || dane->pdpth >= 0)) && verify_cb_cert(ctx, ((void *)0), num - 1, 65) == 0)
    return 0;
  if (X509_self_signed(((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(ctx->chain), (num - 1))), 0) > 0)
    return verify_cb_cert(ctx, ((void *)0), num - 1, num == 1 ? 18 : 19);
  return verify_cb_cert(ctx, ((void *)0), num - 1, ctx->num_untrusted < num ? 2 : 20);
  }
  int_err:
  (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 4270, __func__), ERR_set_error)((11), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  ctx->error = 1;
  OPENSSL_sk_free(ossl_check_X509_sk_type(sk_untrusted));
  return -1;
  memerr:
  ctx->error = 17;
  OPENSSL_sk_free(ossl_check_X509_sk_type(sk_untrusted));
  return -1;
}

c_fn struct stack_st_X509 * X509_build_chain(const X509 * target, struct stack_st_X509 * certs, X509_STORE * store, int with_self_signed, OSSL_LIB_CTX * libctx, const char * propq) {
  int finish_chain = store != ((void *)0);
  X509_STORE_CTX * ctx;
  int flags = 1;
  struct stack_st_X509 * result = ((void *)0);
  if (target == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_vfy.c", 4291, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if ((ctx = X509_STORE_CTX_new_ex(libctx, propq)) == ((void *)0))
    return ((void *)0);
  if (!X509_STORE_CTX_init(ctx, store, target, finish_chain ? certs : ((void *)0)))
    goto err;
  if (!finish_chain)
    X509_STORE_CTX_set0_trusted_stack(ctx, certs);
  if (!ossl_x509_add_cert_new(&ctx->chain, (X509 *)target, 1)) {
    ctx->error = 17;
    goto err;
  }
  ctx->num_untrusted = 1;
  if (!build_chain(ctx) && finish_chain)
    goto err;
  if (OPENSSL_sk_num(ossl_check_const_X509_sk_type(ctx->chain)) > 1 && !with_self_signed)
    flags |= 8;
  if (!ossl_x509_add_certs_new(&result, ctx->chain, flags)) {
    OPENSSL_sk_free(ossl_check_X509_sk_type(result));
    result = ((void *)0);
  }
  err:
  X509_STORE_CTX_free(ctx);
  return result;
}

c_global static const int minbits_table[5] = { 80, 112, 128, 192, 256 };

c_global static const int NUM_AUTH_LEVELS = ((sizeof((minbits_table))) / (sizeof(((minbits_table)[0]))));

c_fn static int check_key_level(X509_STORE_CTX * ctx, EVP_PKEY * pkey) {
  int level = ctx->param->auth_level;
  if (level <= 0)
    return 1;
  if (pkey == ((void *)0))
    return 0;
  if (level > NUM_AUTH_LEVELS)
    level = NUM_AUTH_LEVELS;
  return EVP_PKEY_get_security_bits(pkey) >= minbits_table[level - 1];
}

c_fn static int check_cert_key_level(X509_STORE_CTX * ctx, X509 * cert) {
  return check_key_level(ctx, X509_get0_pubkey(cert));
}

c_fn static int check_curve(X509 * cert) {
  EVP_PKEY * pkey = X509_get0_pubkey(cert);
  int ret;
  int val;
  if (pkey == ((void *)0))
    return -1;
  if (EVP_PKEY_get_id(pkey) != 408)
    return 1;
  ret = EVP_PKEY_get_int_param(pkey, OSSL_PKEY_PARAM_ec_decoded_from_explicit_params, &val);
  return ret == 1 ? !val : -1;
}

c_fn static int check_sig_level(X509_STORE_CTX * ctx, X509 * cert) {
  int secbits = -1;
  int level = ctx->param->auth_level;
  if (level <= 0)
    return 1;
  if (level > NUM_AUTH_LEVELS)
    level = NUM_AUTH_LEVELS;
  if (!ossl_x509_get_signature_info_ex(cert, ((void *)0), ((void *)0), &secbits, ((void *)0), ctx->libctx, ctx->propq))
    return 0;
  return secbits >= minbits_table[level - 1];
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509Vfy
