import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509Lu

open C99

c_tu_begin sourceTU "crypto/x509/x509_lu.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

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

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto OPENSSL_STACK * OPENSSL_sk_deep_copy(const OPENSSL_STACK * arg0, OPENSSL_sk_copyfunc c, OPENSSL_sk_freefunc f);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_find_all(const OPENSSL_STACK * st, const void * data, int * pnum);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void OPENSSL_sk_zero(OPENSSL_STACK * st);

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

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_fn static inline _Bool CRYPTO_UP_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_add(&refcnt->val, 1, memory_order_relaxed) + 1;
  return 1;
}

c_fn static inline int CRYPTO_DOWN_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_sub(&refcnt->val, 1, memory_order_release) - 1;
  if (*ret == 0)
    __c11_atomic_thread_fence(memory_order_acquire);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int CRYPTO_NEW_REF(CRYPTO_REF_COUNT * refcnt, int n) {
  refcnt->val = n;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void CRYPTO_FREE_REF(CRYPTO_REF_COUNT * refcnt) {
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

c_fwd struct stack_st_X509_REVOKED;

c_fwd struct stack_st_X509_CRL;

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

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_fwd struct X509_crl_info_st;

c_typedef struct X509_crl_info_st X509_CRL_INFO;

c_fwd struct stack_st_OCSP_RESPONSE;

c_typedef enum { X509_LU_NONE = 0, X509_LU_X509, X509_LU_CRL } X509_LOOKUP_TYPE;

c_fwd struct stack_st_X509_LOOKUP;

c_typedef void (*sk_X509_LOOKUP_freefunc)(X509_LOOKUP *);

c_typedef X509_LOOKUP * (*sk_X509_LOOKUP_copyfunc)(const X509_LOOKUP *);

c_fn static inline void sk_X509_LOOKUP_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_LOOKUP_freefunc freefunc = (sk_X509_LOOKUP_freefunc)freefunc_arg;
  freefunc((X509_LOOKUP *)ptr);
}

c_fn static inline void * sk_X509_LOOKUP_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_LOOKUP_copyfunc copyfunc = (sk_X509_LOOKUP_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_LOOKUP *)ptr);
}

c_fn static inline int sk_X509_LOOKUP_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_LOOKUP *const *, const X509_LOOKUP *const *) = (int (*)(const X509_LOOKUP *const *, const X509_LOOKUP *const *))(cmp);
  const X509_LOOKUP *const * at = (const X509_LOOKUP *const *)a;
  const X509_LOOKUP *const * bt = (const X509_LOOKUP *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_LOOKUP * ossl_check_X509_LOOKUP_type(X509_LOOKUP * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_LOOKUP_sk_type(const struct stack_st_X509_LOOKUP * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_LOOKUP_sk_type(struct stack_st_X509_LOOKUP * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_X509_OBJECT;

c_typedef int (*sk_X509_OBJECT_compfunc)(const X509_OBJECT *const *, const X509_OBJECT *const *);

c_typedef void (*sk_X509_OBJECT_freefunc)(X509_OBJECT *);

c_typedef X509_OBJECT * (*sk_X509_OBJECT_copyfunc)(const X509_OBJECT *);

c_fn static inline void sk_X509_OBJECT_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_OBJECT_freefunc freefunc = (sk_X509_OBJECT_freefunc)freefunc_arg;
  freefunc((X509_OBJECT *)ptr);
}

c_fn static inline void * sk_X509_OBJECT_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_OBJECT_copyfunc copyfunc = (sk_X509_OBJECT_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_OBJECT *)ptr);
}

c_fn static inline int sk_X509_OBJECT_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_OBJECT *const *, const X509_OBJECT *const *) = (int (*)(const X509_OBJECT *const *, const X509_OBJECT *const *))(cmp);
  const X509_OBJECT *const * at = (const X509_OBJECT *const *)a;
  const X509_OBJECT *const * bt = (const X509_OBJECT *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_OBJECT * ossl_check_X509_OBJECT_type(X509_OBJECT * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_OBJECT_sk_type(const struct stack_st_X509_OBJECT * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_OBJECT_sk_type(struct stack_st_X509_OBJECT * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_X509_OBJECT_compfunc_type(sk_X509_OBJECT_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_copyfunc ossl_check_X509_OBJECT_copyfunc_type(sk_X509_OBJECT_copyfunc cpy) {
  return (OPENSSL_sk_copyfunc)cpy;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_OBJECT_freefunc_type(sk_X509_OBJECT_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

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

c_proto int X509_OBJECT_idx_by_subject(struct stack_st_X509_OBJECT * h, X509_LOOKUP_TYPE type, const X509_NAME * name);

c_proto X509_OBJECT * X509_OBJECT_retrieve_by_subject(struct stack_st_X509_OBJECT * h, X509_LOOKUP_TYPE type, const X509_NAME * name);

c_proto X509_OBJECT * X509_OBJECT_retrieve_match(struct stack_st_X509_OBJECT * h, X509_OBJECT * x);

c_proto X509_OBJECT * X509_OBJECT_new(void);

c_proto void X509_OBJECT_free(X509_OBJECT * a);

c_proto X509 * X509_OBJECT_get0_X509(const X509_OBJECT * a);

c_proto int X509_STORE_lock(X509_STORE * xs);

c_proto int X509_STORE_unlock(X509_STORE * xs);

c_proto int X509_STORE_CTX_get_by_subject(const X509_STORE_CTX * vs, X509_LOOKUP_TYPE type, const X509_NAME * name, X509_OBJECT * ret);

c_proto int X509_LOOKUP_ctrl_ex(X509_LOOKUP * ctx, int cmd, const char * argc, long argl, char * * ret, OSSL_LIB_CTX * libctx, const char * propq);

c_proto X509_LOOKUP * X509_LOOKUP_new(X509_LOOKUP_METHOD * method);

c_proto void X509_LOOKUP_free(X509_LOOKUP * ctx);

c_proto int X509_LOOKUP_by_subject_ex(X509_LOOKUP * ctx, X509_LOOKUP_TYPE type, const X509_NAME * name, X509_OBJECT * ret, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int X509_LOOKUP_shutdown(X509_LOOKUP * ctx);

c_proto X509_VERIFY_PARAM * X509_VERIFY_PARAM_new(void);

c_proto void X509_VERIFY_PARAM_free(X509_VERIFY_PARAM * param);

c_proto int X509_VERIFY_PARAM_set1(X509_VERIFY_PARAM * to, const X509_VERIFY_PARAM * from);

c_proto int X509_VERIFY_PARAM_set_flags(X509_VERIFY_PARAM * param, unsigned long flags);

c_proto int X509_VERIFY_PARAM_set_purpose(X509_VERIFY_PARAM * param, int purpose);

c_proto int X509_VERIFY_PARAM_set_trust(X509_VERIFY_PARAM * param, int trust);

c_proto void X509_VERIFY_PARAM_set_depth(X509_VERIFY_PARAM * param, int depth);

c_proto extern int i2d_X509_NAME(const X509_NAME * a, unsigned char * * out);

c_proto extern void X509_free(X509 * a);

c_proto extern void X509_CRL_free(X509_CRL * a);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto int X509_up_ref(X509 * x);

c_proto int X509_CRL_up_ref(X509_CRL * crl);

c_proto const X509_NAME * X509_CRL_get_issuer(const X509_CRL * crl);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

c_proto int X509_subject_name_cmp(const X509 * a, const X509 * b);

c_proto int X509_add_cert(struct stack_st_X509 * sk, const X509 * cert, int flags);

c_proto int X509_cmp(const X509 * a, const X509 * b);

c_proto int X509_NAME_cmp(const X509_NAME * a, const X509_NAME * b);

c_proto int X509_CRL_cmp(const X509_CRL * a, const X509_CRL * b);

c_proto int X509_CRL_match(const X509_CRL * a, const X509_CRL * b);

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

c_fn static inline void ossl_qnode_init(OSSL_QNODE * n) {
  n->next = ((void *)0);
  n->prev = ((void *)0);
}

c_fn static inline void ossl_queue_init(OSSL_QUEUE * a) {
  a->head = ((void *)0);
}

c_fn static inline void ossl_queue_add_head(OSSL_QUEUE * q, OSSL_QNODE * n) {
  OSSL_QNODE * head = q->head;
  ((void)(0));
  n->next = head;
  if (head != ((void *)0))
    head->prev = &n->next;
  q->head = n;
  n->prev = &q->head;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_htable_init_buckets(OSSL_QUEUE * buckets, size_t n) {
  size_t i;
  for (i = 0; i < n; i++)
    ossl_queue_init(&buckets[i]);
}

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

c_pp "__attribute__((unused))"
c_fn static inline X509_OBJECT * ossl_queue_x509_objs_entry(OSSL_QNODE * n) {
  return ((n) == ((void *)0) ? ((void *)0) : ((X509_OBJECT *)((char *)(n) - __builtin_offsetof(X509_OBJECT, ossl_queue_x509_objs))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_queue_x509_objs_init_elem(X509_OBJECT * e) {
  ossl_qnode_init(&e->ossl_queue_x509_objs);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_OBJECT * ossl_queue_x509_objs_head(const OSSL_QUEUE * l) {
  return ossl_queue_x509_objs_entry(l->head);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_OBJECT * ossl_queue_x509_objs_next(const X509_OBJECT * e) {
  return ossl_queue_x509_objs_entry(e->ossl_queue_x509_objs.next);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_queue_x509_objs_add(OSSL_QUEUE * l, X509_OBJECT * e) {
  ossl_queue_add_head(l, &e->ossl_queue_x509_objs);
}

c_struct ossl_htable_x509_objs_st {
  OSSL_QUEUE * dyn_buckets;
  size_t mask;
  size_t num;
  OSSL_QUEUE inline_buckets[8];
};

c_typedef struct ossl_htable_x509_objs_st OSSL_HTABLE_x509_objs;

c_pp "__attribute__((unused))"
c_fn static inline void ossl_htable_x509_objs_init(OSSL_HTABLE_x509_objs * ht) {
  ht->dyn_buckets = ht->inline_buckets;
  ht->mask = ((sizeof((ht->inline_buckets))) / (sizeof(((ht->inline_buckets)[0])))) - 1;
  ht->num = 0;
  ossl_htable_init_buckets(ht->dyn_buckets, ht->mask + 1);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_htable_x509_objs_cleanup(OSSL_HTABLE_x509_objs * ht) {
  if (ht->dyn_buckets != ht->inline_buckets)
    CRYPTO_free(ht->dyn_buckets, "crypto/x509/x509_local.h", 137);
  ossl_htable_x509_objs_init(ht);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_htable_x509_objs_num_buckets(const OSSL_HTABLE_x509_objs * ht) {
  return ht->mask + 1;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_QUEUE * ossl_htable_x509_objs_bucket(const OSSL_HTABLE_x509_objs * ht, uint64_t hash) {
  return &ht->dyn_buckets[(size_t)hash & ht->mask];
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_htable_x509_objs_hash_eq(const X509_OBJECT * el, uint64_t hash) {
  return el->ossl_htable_hash_x509_objs == hash;
}

c_pp "__attribute__((unused))"
c_fn static int ossl_htable_x509_objs_resize_(OSSL_HTABLE_x509_objs * ht, size_t n) {
  OSSL_QUEUE * nb;
  X509_OBJECT * p;
  X509_OBJECT * pn;
  size_t i;
  nb = CRYPTO_malloc_array(n, (sizeof((*nb))), ((void *)0), 0);
  if (nb == ((void *)0))
    return 0;
  ossl_htable_init_buckets(nb, n);
  for (i = 0; i <= ht->mask; i++)
    for ((p) = ossl_queue_x509_objs_head(&ht->dyn_buckets[i]); (p) != ((void *)0) && (((pn) = ossl_queue_x509_objs_next(p)), 1); (p) = (pn)) {
      ossl_queue_x509_objs_init_elem(p);
      ossl_queue_x509_objs_add(&nb[(size_t)p->ossl_htable_hash_x509_objs & (n - 1)], p);
    }
  if (ht->dyn_buckets != ht->inline_buckets)
    CRYPTO_free(ht->dyn_buckets, "crypto/x509/x509_local.h", 137);
  ht->dyn_buckets = nb;
  ht->mask = n - 1;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_htable_x509_objs_add(OSSL_HTABLE_x509_objs * ht, X509_OBJECT * el, uint64_t hash) {
  el->ossl_htable_hash_x509_objs = hash;
  ossl_queue_x509_objs_add(ossl_htable_x509_objs_bucket(ht, hash), el);
  if (++ht->num > ht->mask + 1 && ht->mask < ((size_t)1 << (24)) - 1)
    (void)ossl_htable_x509_objs_resize_(ht, (ht->mask + 1) * 2);
}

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

c_proto int ossl_x509_store_ctx_get_by_subject(const X509_STORE_CTX * ctx, X509_LOOKUP_TYPE type, const X509_NAME * name, X509_OBJECT * ret);

c_proto int ossl_x509_store_read_lock(X509_STORE * xs);

c_proto X509_OBJECT * ossl_x509_store_ht_get_by_subject(const X509_STORE * store, X509_LOOKUP_TYPE type, const X509_NAME * xn);

c_fn X509_LOOKUP * X509_LOOKUP_new(X509_LOOKUP_METHOD * method) {
  X509_LOOKUP * ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/x509/x509_lu.c", 20);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->method = method;
  if (method->new_item != ((void *)0) && method->new_item(ret) == 0) {
    CRYPTO_free(ret, "crypto/x509/x509_lu.c", 27);
    return ((void *)0);
  }
  return ret;
}

c_fn void X509_LOOKUP_free(X509_LOOKUP * ctx) {
  if (ctx == ((void *)0))
    return;
  if ((ctx->method != ((void *)0)) && (ctx->method->free != ((void *)0)))
    (*ctx->method->free)(ctx);
  CRYPTO_free(ctx, "crypto/x509/x509_lu.c", 39);
}

c_fn int X509_STORE_lock(X509_STORE * xs) {
  return CRYPTO_THREAD_write_lock(xs->lock);
}

c_fn int ossl_x509_store_read_lock(X509_STORE * xs) {
  return CRYPTO_THREAD_read_lock(xs->lock);
}

c_fn int X509_STORE_unlock(X509_STORE * xs) {
  return CRYPTO_THREAD_unlock(xs->lock);
}

c_fn int X509_LOOKUP_init(X509_LOOKUP * ctx) {
  if (ctx->method == ((void *)0))
    return 0;
  if (ctx->method->init != ((void *)0))
    return ctx->method->init(ctx);
  else
    return 1;
}

c_fn int X509_LOOKUP_shutdown(X509_LOOKUP * ctx) {
  if (ctx->method == ((void *)0))
    return 0;
  if (ctx->method->shutdown != ((void *)0))
    return ctx->method->shutdown(ctx);
  else
    return 1;
}

c_fn int X509_LOOKUP_ctrl_ex(X509_LOOKUP * ctx, int cmd, const char * argc, long argl, char * * ret, OSSL_LIB_CTX * libctx, const char * propq) {
  if (ctx->method == ((void *)0))
    return -1;
  if (ctx->method->ctrl_ex != ((void *)0))
    return ctx->method->ctrl_ex(ctx, cmd, argc, argl, ret, libctx, propq);
  if (ctx->method->ctrl != ((void *)0))
    return ctx->method->ctrl(ctx, cmd, argc, argl, ret);
  return 1;
}

c_fn int X509_LOOKUP_ctrl(X509_LOOKUP * ctx, int cmd, const char * argc, long argl, char * * ret) {
  return X509_LOOKUP_ctrl_ex(ctx, cmd, argc, argl, ret, ((void *)0), ((void *)0));
}

c_fn int X509_LOOKUP_by_subject_ex(X509_LOOKUP * ctx, X509_LOOKUP_TYPE type, const X509_NAME * name, X509_OBJECT * ret, OSSL_LIB_CTX * libctx, const char * propq) {
  if (ctx->skip || ctx->method == ((void *)0) || (ctx->method->get_by_subject == ((void *)0) && ctx->method->get_by_subject_ex == ((void *)0)))
    return 0;
  if (ctx->method->get_by_subject_ex != ((void *)0))
    return ctx->method->get_by_subject_ex(ctx, type, name, ret, libctx, propq);
  else
    return ctx->method->get_by_subject(ctx, type, name, ret);
}

c_fn int X509_LOOKUP_by_subject(X509_LOOKUP * ctx, X509_LOOKUP_TYPE type, const X509_NAME * name, X509_OBJECT * ret) {
  return X509_LOOKUP_by_subject_ex(ctx, type, name, ret, ((void *)0), ((void *)0));
}

c_fn int X509_LOOKUP_by_issuer_serial(X509_LOOKUP * ctx, X509_LOOKUP_TYPE type, const X509_NAME * name, const ASN1_INTEGER * serial, X509_OBJECT * ret) {
  if ((ctx->method == ((void *)0)) || (ctx->method->get_by_issuer_serial == ((void *)0)))
    return 0;
  return ctx->method->get_by_issuer_serial(ctx, type, name, serial, ret);
}

c_fn int X509_LOOKUP_by_fingerprint(X509_LOOKUP * ctx, X509_LOOKUP_TYPE type, const unsigned char * bytes, int len, X509_OBJECT * ret) {
  if ((ctx->method == ((void *)0)) || (ctx->method->get_by_fingerprint == ((void *)0)))
    return 0;
  return ctx->method->get_by_fingerprint(ctx, type, bytes, len, ret);
}

c_fn int X509_LOOKUP_by_alias(X509_LOOKUP * ctx, X509_LOOKUP_TYPE type, const char * str, int len, X509_OBJECT * ret) {
  if ((ctx->method == ((void *)0)) || (ctx->method->get_by_alias == ((void *)0)))
    return 0;
  return ctx->method->get_by_alias(ctx, type, str, len, ret);
}

c_fn int X509_LOOKUP_set_method_data(X509_LOOKUP * ctx, void * data) {
  ctx->method_data = data;
  return 1;
}

c_fn void * X509_LOOKUP_get_method_data(const X509_LOOKUP * ctx) {
  return ctx->method_data;
}

c_fn X509_STORE * X509_LOOKUP_get_store(const X509_LOOKUP * ctx) {
  return ctx->store_ctx;
}

c_fn static int x509_object_cmp(const X509_OBJECT *const * a, const X509_OBJECT *const * b) {
  int ret;
  ret = ((*a)->type - (*b)->type);
  if (ret)
    return ret;
  switch ((*a)->type) {
  case X509_LU_X509:
    ret = X509_subject_name_cmp((*a)->data.x509, (*b)->data.x509);
  break;
  case X509_LU_CRL:
    ret = X509_CRL_cmp((*a)->data.crl, (*b)->data.crl);
  break;
  case X509_LU_NONE:
    return 0;
  }
  return ret;
}

c_fn static void objs_ht_free(OSSL_HTABLE_x509_objs * ht, int free_objs) {
  X509_OBJECT * head;
  X509_OBJECT * headn;
  size_t i;
  size_t n;
  if (ht == ((void *)0))
    return;
  n = ossl_htable_x509_objs_num_buckets(ht);
  for (i = 0; i < n; i++)
    for ((head) = ossl_queue_x509_objs_head(ossl_htable_x509_objs_bucket((ht), (i))); (head) != ((void *)0) && (((headn) = ossl_queue_x509_objs_next(head)), 1); (head) = (headn)) {
      if (free_objs) {
        OPENSSL_sk_pop_free(ossl_check_X509_OBJECT_sk_type(head->same), ossl_check_X509_OBJECT_freefunc_type(X509_OBJECT_free));
        X509_OBJECT_free(head);
      } else {
        OPENSSL_sk_free(ossl_check_X509_OBJECT_sk_type(head->same));
        head->same = ((void *)0);
        ossl_queue_x509_objs_init_elem(head);
      }
    }
  ossl_htable_x509_objs_cleanup(ht);
  CRYPTO_free(ht, "crypto/x509/x509_lu.c", 207);
}

c_fn static inline X509_OBJECT * objs_value(X509_OBJECT * head, int i) {
  return i == 0 || head == ((void *)0) ? head : ((X509_OBJECT *)OPENSSL_sk_value(ossl_check_const_X509_OBJECT_sk_type(head->same), (i - 1)));
}

c_fn static void objs_ht_foreach_until(OSSL_HTABLE_x509_objs * ht, int (*cb)(X509_OBJECT *, void *), void * arg) {
  X509_OBJECT * head;
  X509_OBJECT * obj;
  size_t i;
  size_t n = ossl_htable_x509_objs_num_buckets(ht);
  int j;
  for (i = 0; i < n; i++)
    for ((head) = ossl_queue_x509_objs_head(ossl_htable_x509_objs_bucket((ht), (i))); (head) != ((void *)0); (head) = ossl_queue_x509_objs_next(head))
      for (j = 0; (obj = objs_value(head, j)) != ((void *)0); j++)
        if (!cb(obj, arg))
          return;
}

c_fn static const X509_NAME * x509_object_name(const X509_OBJECT * obj) {
  return obj->type == X509_LU_CRL ? obj->data.crl->crl.issuer : obj->data.x509->cert_info.subject;
}

c_fn static X509_OBJECT * objs_first_of_type(X509_OBJECT * head, X509_LOOKUP_TYPE type) {
  X509_OBJECT * obj;
  int i;
  for (i = 0; (obj = objs_value(head, i)) != ((void *)0); i++)
    if (obj->type == type)
      break;
  return obj;
}

c_fn X509_STORE * X509_STORE_new(void) {
  X509_STORE * ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/x509/x509_lu.c", 260);
  if (ret == ((void *)0))
    return ((void *)0);
  if ((ret->objs_ht = CRYPTO_malloc((sizeof((*ret->objs_ht))), "crypto/x509/x509_lu.c", 264)) == ((void *)0))
    goto err;
  ossl_htable_x509_objs_init(ret->objs_ht);
  if ((ret->objs = ((struct stack_st_X509_OBJECT *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new(ossl_check_X509_OBJECT_compfunc_type(x509_object_cmp)), sk_X509_OBJECT_cmpfunc_thunk), sk_X509_OBJECT_copyfunc_thunk), sk_X509_OBJECT_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_lu.c", 268, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ret->cache = 1;
  if ((ret->get_cert_methods = ((struct stack_st_X509_LOOKUP *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_LOOKUP_cmpfunc_thunk), sk_X509_LOOKUP_copyfunc_thunk), sk_X509_LOOKUP_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_lu.c", 273, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((ret->param = X509_VERIFY_PARAM_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_lu.c", 278, __func__), ERR_set_error)((11), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!CRYPTO_new_ex_data(4, ret, &ret->ex_data)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_lu.c", 282, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ret->lock = CRYPTO_THREAD_lock_new();
  if (ret->lock == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_lu.c", 288, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!CRYPTO_NEW_REF(&ret->references, 1))
    goto err;
  return ret;
  err:
  X509_VERIFY_PARAM_free(ret->param);
  OPENSSL_sk_free(ossl_check_X509_OBJECT_sk_type(ret->objs));
  OPENSSL_sk_free(ossl_check_X509_LOOKUP_sk_type(ret->get_cert_methods));
  objs_ht_free(ret->objs_ht, 1);
  CRYPTO_THREAD_lock_free(ret->lock);
  CRYPTO_free(ret, "crypto/x509/x509_lu.c", 302);
  return ((void *)0);
}

c_fn void X509_STORE_free(X509_STORE * xs) {
  int i;
  struct stack_st_X509_LOOKUP * sk;
  X509_LOOKUP * lu;
  if (xs == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&xs->references, &i);
  ((void)0);
  ;
  if (i > 0)
    return;
  ;
  sk = xs->get_cert_methods;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_LOOKUP_sk_type(sk)); i++) {
    lu = ((X509_LOOKUP *)OPENSSL_sk_value(ossl_check_const_X509_LOOKUP_sk_type(sk), (i)));
    X509_LOOKUP_shutdown(lu);
    X509_LOOKUP_free(lu);
  }
  OPENSSL_sk_free(ossl_check_X509_LOOKUP_sk_type(sk));
  OPENSSL_sk_pop_free(ossl_check_X509_OBJECT_sk_type(xs->objs), ossl_check_X509_OBJECT_freefunc_type(X509_OBJECT_free));
  CRYPTO_free_ex_data(4, xs, &xs->ex_data);
  X509_VERIFY_PARAM_free(xs->param);
  CRYPTO_THREAD_lock_free(xs->lock);
  CRYPTO_FREE_REF(&xs->references);
  objs_ht_free(xs->objs_ht, 1);
  CRYPTO_free(xs, "crypto/x509/x509_lu.c", 334);
}

c_fn int X509_STORE_up_ref(X509_STORE * xs) {
  int i;
  if (!CRYPTO_UP_REF(&xs->references, &i))
    return 0;
  ((void)0);
  ;
  ;
  return i > 1 ? 1 : 0;
}

c_fn X509_LOOKUP * X509_STORE_add_lookup(X509_STORE * xs, X509_LOOKUP_METHOD * m) {
  int i;
  struct stack_st_X509_LOOKUP * sk;
  X509_LOOKUP * lu;
  sk = xs->get_cert_methods;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_LOOKUP_sk_type(sk)); i++) {
    lu = ((X509_LOOKUP *)OPENSSL_sk_value(ossl_check_const_X509_LOOKUP_sk_type(sk), (i)));
    if (m == lu->method) {
      return lu;
    }
  }
  lu = X509_LOOKUP_new(m);
  if (lu == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_lu.c", 365, __func__), ERR_set_error)((11), ((11 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  lu->store_ctx = xs;
  if (OPENSSL_sk_push(ossl_check_X509_LOOKUP_sk_type(xs->get_cert_methods), ossl_check_X509_LOOKUP_type(lu)))
    return lu;
  (ERR_new(), ERR_set_debug("crypto/x509/x509_lu.c", 373, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
  X509_LOOKUP_free(lu);
  return ((void *)0);
}

c_fn X509_OBJECT * X509_STORE_CTX_get_obj_by_subject(X509_STORE_CTX * ctx, X509_LOOKUP_TYPE type, const X509_NAME * name) {
  X509_OBJECT * ret = X509_OBJECT_new();
  if (ret == ((void *)0))
    return ((void *)0);
  if (!X509_STORE_CTX_get_by_subject(ctx, type, name, ret)) {
    X509_OBJECT_free(ret);
    return ((void *)0);
  }
  return ret;
}

c_fn static X509_OBJECT * objs_ht_get_by_name(const X509_STORE * store, const X509_NAME * xn) {
  X509_OBJECT * obj;
  if (xn->canon_enc == ((void *)0) || xn->modified) {
    if (i2d_X509_NAME((X509_NAME *)xn, ((void *)0)) < 0)
      return ((void *)0);
  }
  do {
    const uint64_t ossl_htable_find_hash_ = (xn->canon_hash);
    for ((obj) = ossl_queue_x509_objs_head(ossl_htable_x509_objs_bucket((store->objs_ht), (ossl_htable_find_hash_))); (obj) != ((void *)0); (obj) = ossl_queue_x509_objs_next(obj))
      if (ossl_htable_x509_objs_hash_eq(obj, ossl_htable_find_hash_) && (X509_NAME_cmp(x509_object_name(obj), xn) == 0))
        break;
  } while (0);
  return obj;
}

c_fn X509_OBJECT * ossl_x509_store_ht_get_by_subject(const X509_STORE * store, X509_LOOKUP_TYPE type, const X509_NAME * xn) {
  return objs_first_of_type(objs_ht_get_by_name(store, xn), type);
}

c_fn static int x509_object_same(const X509_OBJECT * obj, const X509_OBJECT * x) {
  if (obj->type != x->type)
    return 0;
  return x->type == X509_LU_X509 ? X509_cmp(obj->data.x509, x->data.x509) == 0 : X509_CRL_match(obj->data.crl, x->data.crl) == 0;
}

c_fn static int x509_name_objs_match(const X509_OBJECT * head, const X509_OBJECT * x) {
  int i;
  int num;
  if (head == ((void *)0))
    return 0;
  if (x509_object_same(head, x))
    return 1;
  for (i = 0, num = OPENSSL_sk_num(ossl_check_const_X509_OBJECT_sk_type(head->same)); i < num; i++)
    if (x509_object_same(((X509_OBJECT *)OPENSSL_sk_value(ossl_check_const_X509_OBJECT_sk_type(head->same), (i))), x))
      return 1;
  return 0;
}

c_fn static int x509_name_objs_ht_insert(const X509_STORE * store, const X509_NAME * xn, X509_OBJECT * head, X509_OBJECT * obj) {
  obj->same = ((void *)0);
  if (head != ((void *)0)) {
    if (head->same == ((void *)0) && (head->same = ((struct stack_st_X509_OBJECT *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_OBJECT_cmpfunc_thunk), sk_X509_OBJECT_copyfunc_thunk), sk_X509_OBJECT_freefunc_thunk))) == ((void *)0))
      return 0;
    return OPENSSL_sk_push(ossl_check_X509_OBJECT_sk_type(head->same), ossl_check_X509_OBJECT_type(obj)) != 0;
  }
  if (xn->canon_enc == ((void *)0) || xn->modified) {
    if (i2d_X509_NAME((X509_NAME *)xn, ((void *)0)) < 0)
      return 0;
  }
  ossl_queue_x509_objs_init_elem(obj);
  ossl_htable_x509_objs_add(store->objs_ht, obj, xn->canon_hash);
  return 1;
}

c_fn static int obj_ht_foreach_certs(X509_OBJECT * obj, void * arg) {
  struct stack_st_X509 * * sk = arg;
  X509 * cert = X509_OBJECT_get0_X509(obj);
  if (cert != ((void *)0) && !X509_add_cert(*sk, cert, 1)) {
    OSSL_STACK_OF_X509_free(*sk);
    *sk = ((void *)0);
    return 0;
  }
  return 1;
}

c_fn static int x509_object_up_ref_count(X509_OBJECT * a) {
  switch (a->type) {
  case X509_LU_NONE:
    break;
  case X509_LU_X509:
    return X509_up_ref(a->data.x509);
  case X509_LU_CRL:
    return X509_CRL_up_ref(a->data.crl);
  }
  return 1;
}

c_fn int ossl_x509_store_ctx_get_by_subject(const X509_STORE_CTX * ctx, X509_LOOKUP_TYPE type, const X509_NAME * name, X509_OBJECT * ret) {
  X509_STORE * store = ctx->store;
  X509_LOOKUP * lu;
  X509_OBJECT stmp;
  X509_OBJECT * tmp = ((void *)0);
  int i;
  int j;
  if (store == ((void *)0))
    return 0;
  stmp.type = X509_LU_NONE;
  stmp.data.x509 = ((void *)0);
  if (!ossl_x509_store_read_lock(store))
    return 0;
  if (store->objs_ht != ((void *)0))
    tmp = ossl_x509_store_ht_get_by_subject(store, type, name);
  else
    tmp = X509_OBJECT_retrieve_by_subject(store->objs, type, name);
  X509_STORE_unlock(store);
  if (tmp == ((void *)0) || type == X509_LU_CRL) {
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_LOOKUP_sk_type(store->get_cert_methods)); i++) {
      lu = ((X509_LOOKUP *)OPENSSL_sk_value(ossl_check_const_X509_LOOKUP_sk_type(store->get_cert_methods), (i)));
      if (lu->skip)
        continue;
      if (lu->method == ((void *)0))
        return -1;
      j = X509_LOOKUP_by_subject_ex(lu, type, name, &stmp, ctx->libctx, ctx->propq);
      if (j != 0) {
        tmp = &stmp;
        break;
      }
    }
    if (tmp == ((void *)0))
      return 0;
  }
  if (ret != ((void *)0)) {
    if (!x509_object_up_ref_count(tmp))
      return -1;
    ret->type = tmp->type;
    ret->data = tmp->data;
  }
  return 1;
}

c_fn int X509_STORE_CTX_get_by_subject(const X509_STORE_CTX * ctx, X509_LOOKUP_TYPE type, const X509_NAME * name, X509_OBJECT * ret) {
  return ossl_x509_store_ctx_get_by_subject(ctx, type, name, ret) > 0;
}

c_fn static int x509_store_add_obj(X509_STORE * store, X509_OBJECT * obj) {
  const X509_NAME * xn;
  X509_OBJECT * head;
  int ret = 0;
  int added = 0;
  if (obj->type == X509_LU_CRL)
    xn = obj->data.crl->crl.issuer;
  else
    xn = obj->data.x509->cert_info.subject;
  if (xn == ((void *)0)) {
    obj->type = X509_LU_NONE;
    X509_OBJECT_free(obj);
    return 0;
  }
  if (!x509_object_up_ref_count(obj)) {
    obj->type = X509_LU_NONE;
    X509_OBJECT_free(obj);
    return 0;
  }
  if (!X509_STORE_lock(store)) {
    X509_OBJECT_free(obj);
    return 0;
  }
  if (store->objs_ht != ((void *)0)) {
    head = objs_ht_get_by_name(store, xn);
    if (x509_name_objs_match(head, obj)) {
      ret = 1;
    } else {
      added = x509_name_objs_ht_insert(store, xn, head, obj);
      ret = added != 0;
    }
  } else {
    if (X509_OBJECT_retrieve_match(store->objs, obj)) {
      ret = 1;
    } else {
      added = OPENSSL_sk_push(ossl_check_X509_OBJECT_sk_type(store->objs), ossl_check_X509_OBJECT_type(obj));
      ret = added != 0;
    }
  }
  X509_STORE_unlock(store);
  if (added == 0)
    X509_OBJECT_free(obj);
  return ret;
}

c_fn static int x509_store_add_x509(X509_STORE * store, const X509 * x) {
  X509_OBJECT * obj;
  if (x == ((void *)0))
    return 0;
  obj = X509_OBJECT_new();
  if (obj == ((void *)0))
    return 0;
  obj->type = X509_LU_X509;
  obj->data.x509 = (X509 *)x;
  return x509_store_add_obj(store, obj);
}

c_fn static int x509_store_add_crl(X509_STORE * store, X509_CRL * crl) {
  X509_OBJECT * obj;
  if (crl == ((void *)0))
    return 0;
  obj = X509_OBJECT_new();
  if (obj == ((void *)0))
    return 0;
  obj->type = X509_LU_CRL;
  obj->data.crl = crl;
  return x509_store_add_obj(store, obj);
}

c_fn int X509_STORE_add_cert(X509_STORE * xs, const X509 * x) {
  if (!x509_store_add_x509(xs, x)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_lu.c", 667, __func__), ERR_set_error)((11), ((11 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int X509_STORE_add_crl(X509_STORE * xs, X509_CRL * x) {
  if (!x509_store_add_crl(xs, x)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_lu.c", 676, __func__), ERR_set_error)((11), ((11 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int X509_OBJECT_up_ref_count(X509_OBJECT * a) {
  return x509_object_up_ref_count(a);
}

c_fn X509 * X509_OBJECT_get0_X509(const X509_OBJECT * a) {
  if (a == ((void *)0) || a->type != X509_LU_X509)
    return ((void *)0);
  return a->data.x509;
}

c_fn X509_CRL * X509_OBJECT_get0_X509_CRL(const X509_OBJECT * a) {
  if (a == ((void *)0) || a->type != X509_LU_CRL)
    return ((void *)0);
  return a->data.crl;
}

c_fn X509_LOOKUP_TYPE X509_OBJECT_get_type(const X509_OBJECT * a) {
  return a->type;
}

c_fn X509_OBJECT * X509_OBJECT_new(void) {
  X509_OBJECT * ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/x509/x509_lu.c", 710);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->type = X509_LU_NONE;
  return ret;
}

c_fn static void x509_object_free_internal(X509_OBJECT * a) {
  if (a == ((void *)0))
    return;
  switch (a->type) {
  case X509_LU_NONE:
    break;
  case X509_LU_X509:
    X509_free(a->data.x509);
  break;
  case X509_LU_CRL:
    X509_CRL_free(a->data.crl);
  break;
  }
}

c_fn int X509_OBJECT_set1_X509(X509_OBJECT * a, X509 * obj) {
  if (a == ((void *)0) || !X509_up_ref(obj))
    return 0;
  x509_object_free_internal(a);
  a->type = X509_LU_X509;
  a->data.x509 = obj;
  return 1;
}

c_fn int X509_OBJECT_set1_X509_CRL(X509_OBJECT * a, X509_CRL * obj) {
  if (a == ((void *)0) || !X509_CRL_up_ref(obj))
    return 0;
  x509_object_free_internal(a);
  a->type = X509_LU_CRL;
  a->data.crl = obj;
  return 1;
}

c_fn void X509_OBJECT_free(X509_OBJECT * a) {
  x509_object_free_internal(a);
  CRYPTO_free(a, "crypto/x509/x509_lu.c", 759);
}

c_fn static int x509_object_idx_cnt(struct stack_st_X509_OBJECT * h, X509_LOOKUP_TYPE type, const X509_NAME * name, int * pnmatch) {
  X509_OBJECT stmp;
  X509 x509_s;
  X509_CRL crl_s;
  stmp.type = type;
  switch (type) {
  case X509_LU_X509:
    stmp.data.x509 = &x509_s;
  x509_s.cert_info.subject = (X509_NAME *)name;
  break;
  case X509_LU_CRL:
    stmp.data.crl = &crl_s;
  crl_s.crl.issuer = (X509_NAME *)name;
  break;
  case X509_LU_NONE:
  default:
    return -1;
  }
  return OPENSSL_sk_find_all(ossl_check_X509_OBJECT_sk_type(h), ossl_check_X509_OBJECT_type(&stmp), pnmatch);
}

c_fn int X509_OBJECT_idx_by_subject(struct stack_st_X509_OBJECT * h, X509_LOOKUP_TYPE type, const X509_NAME * name) {
  return x509_object_idx_cnt(h, type, name, ((void *)0));
}

c_fn X509_OBJECT * X509_OBJECT_retrieve_by_subject(struct stack_st_X509_OBJECT * h, X509_LOOKUP_TYPE type, const X509_NAME * name) {
  int idx = X509_OBJECT_idx_by_subject(h, type, name);
  if (idx == -1)
    return ((void *)0);
  return ((X509_OBJECT *)OPENSSL_sk_value(ossl_check_const_X509_OBJECT_sk_type(h), (idx)));
}

c_fn static X509_OBJECT * x509_object_dup(const X509_OBJECT * obj) {
  X509_OBJECT * ret = X509_OBJECT_new();
  if (ret == ((void *)0))
    return ((void *)0);
  ret->type = obj->type;
  ret->data = obj->data;
  if (!x509_object_up_ref_count(ret)) {
    CRYPTO_free(ret, "crypto/x509/x509_lu.c", 819);
    return ((void *)0);
  }
  return ret;
}

c_fn static int obj_ht_to_stack(X509_OBJECT * obj, void * arg) {
  struct stack_st_X509_OBJECT * * sk = arg;
  if (OPENSSL_sk_push(ossl_check_X509_OBJECT_sk_type(*sk), ossl_check_X509_OBJECT_type(obj)) == 0) {
    OPENSSL_sk_zero(ossl_check_X509_OBJECT_sk_type(*sk));
    return 0;
  }
  return 1;
}

c_fn struct stack_st_X509_OBJECT * X509_STORE_get0_objects(const X509_STORE * xs) {
  X509_STORE * store = (X509_STORE *)xs;
  if (xs->objs_ht != ((void *)0)) {
    objs_ht_foreach_until(xs->objs_ht, obj_ht_to_stack, &store->objs);
    if (OPENSSL_sk_num(ossl_check_const_X509_OBJECT_sk_type(store->objs)) > 0 || ((xs->objs_ht)->num == 0)) {
      objs_ht_free(xs->objs_ht, 0);
      store->objs_ht = ((void *)0);
    } else {
      return ((void *)0);
    }
  }
  return xs->objs;
}

c_fn static int obj_ht_foreach_object(X509_OBJECT * obj, void * arg) {
  struct stack_st_X509_OBJECT * * sk = arg;
  X509_OBJECT * dup = x509_object_dup(obj);
  if (dup == ((void *)0) || OPENSSL_sk_push(ossl_check_X509_OBJECT_sk_type(*sk), ossl_check_X509_OBJECT_type(dup)) == 0) {
    X509_OBJECT_free(dup);
    OPENSSL_sk_pop_free(ossl_check_X509_OBJECT_sk_type(*sk), ossl_check_X509_OBJECT_freefunc_type(X509_OBJECT_free));
    *sk = ((void *)0);
    return 0;
  }
  return 1;
}

c_fn struct stack_st_X509_OBJECT * X509_STORE_get1_objects(X509_STORE * store) {
  struct stack_st_X509_OBJECT * objs;
  if (store == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_lu.c", 879, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (!ossl_x509_store_read_lock(store))
    return ((void *)0);
  if (store->objs_ht != ((void *)0)) {
    if ((objs = ((struct stack_st_X509_OBJECT *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new(ossl_check_X509_OBJECT_compfunc_type(x509_object_cmp)), sk_X509_OBJECT_cmpfunc_thunk), sk_X509_OBJECT_copyfunc_thunk), sk_X509_OBJECT_freefunc_thunk))) == ((void *)0)) {
      X509_STORE_unlock(store);
      return ((void *)0);
    }
    objs_ht_foreach_until(store->objs_ht, obj_ht_foreach_object, &objs);
  } else {
    objs = ((struct stack_st_X509_OBJECT *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_deep_copy(ossl_check_const_X509_OBJECT_sk_type(store->objs), ossl_check_X509_OBJECT_copyfunc_type(x509_object_dup), ossl_check_X509_OBJECT_freefunc_type(X509_OBJECT_free)), sk_X509_OBJECT_cmpfunc_thunk), sk_X509_OBJECT_copyfunc_thunk), sk_X509_OBJECT_freefunc_thunk));
  }
  X509_STORE_unlock(store);
  return objs;
}

c_fn struct stack_st_X509 * X509_STORE_get1_all_certs(X509_STORE * store) {
  struct stack_st_X509 * sk = ((void *)0);
  if (store == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_lu.c", 906, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if ((sk = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk))) == ((void *)0))
    return ((void *)0);
  if (!ossl_x509_store_read_lock(store))
    goto out_free;
  if (store->objs_ht != ((void *)0)) {
    objs_ht_foreach_until(store->objs_ht, obj_ht_foreach_certs, &sk);
  } else {
    {
      int i = 0;
      for (; i < OPENSSL_sk_num(ossl_check_const_X509_OBJECT_sk_type(store->objs)); i++) {
        X509 * cert = X509_OBJECT_get0_X509(((X509_OBJECT *)OPENSSL_sk_value(ossl_check_const_X509_OBJECT_sk_type(store->objs), (i))));
        if (cert != ((void *)0) && !X509_add_cert(sk, cert, 1))
          goto err;
      }
    }
  }
  X509_STORE_unlock(store);
  return sk;
  err:
  X509_STORE_unlock(store);
  out_free:
  OSSL_STACK_OF_X509_free(sk);
  return ((void *)0);
}

c_fn struct stack_st_X509 * X509_STORE_CTX_get1_certs(const X509_STORE_CTX * ctx, const X509_NAME * nm) {
  int i;
  int idx = -1;
  int cnt = 0;
  struct stack_st_X509 * sk = ((void *)0);
  X509 * x;
  X509_OBJECT * obj;
  X509_OBJECT * head = ((void *)0);
  X509_STORE * store = ctx->store;
  struct stack_st_X509_OBJECT * objs = ((void *)0);
  if (store == ((void *)0))
    return ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk));
  if (!ossl_x509_store_read_lock(store))
    return ((void *)0);
  if (store->objs_ht != ((void *)0)) {
    head = objs_ht_get_by_name(store, nm);
    if (objs_first_of_type(head, X509_LU_X509) != ((void *)0))
      idx = 0;
  } else {
    objs = store->objs;
    idx = x509_object_idx_cnt(objs, X509_LU_X509, nm, &cnt);
  }
  if (idx < 0) {
    X509_STORE_unlock(store);
    i = ossl_x509_store_ctx_get_by_subject(ctx, X509_LU_X509, nm, ((void *)0));
    if (i <= 0)
      return i < 0 ? ((void *)0) : ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk));
    if (!ossl_x509_store_read_lock(store))
      return ((void *)0);
    if (store->objs_ht != ((void *)0)) {
      head = objs_ht_get_by_name(store, nm);
      if (objs_first_of_type(head, X509_LU_X509) != ((void *)0))
        idx = 0;
    } else {
      objs = store->objs;
      idx = x509_object_idx_cnt(objs, X509_LU_X509, nm, &cnt);
    }
  }
  sk = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk));
  if (idx < 0 || sk == ((void *)0))
    goto end;
  if (store->objs_ht != ((void *)0)) {
    for (i = 0; (obj = objs_value(head, i)) != ((void *)0); i++) {
      if (obj->type != X509_LU_X509)
        continue;
      if (!X509_add_cert(sk, obj->data.x509, 1)) {
        X509_STORE_unlock(store);
        OSSL_STACK_OF_X509_free(sk);
        return ((void *)0);
      }
    }
    goto end;
  }
  for (i = idx; cnt > 0 && i < OPENSSL_sk_num(ossl_check_const_X509_OBJECT_sk_type(objs)); i++) {
    obj = ((X509_OBJECT *)OPENSSL_sk_value(ossl_check_const_X509_OBJECT_sk_type(objs), (i)));
    if (obj->type != X509_LU_X509)
      continue;
    x = obj->data.x509;
    if (X509_NAME_cmp(X509_get_subject_name(x), nm) != 0)
      continue;
    if (X509_add_cert(sk, x, 1) == 0) {
      X509_STORE_unlock(store);
      OSSL_STACK_OF_X509_free(sk);
      return ((void *)0);
    }
    cnt.-;
  }
  end:
  X509_STORE_unlock(store);
  return sk;
}

c_fn struct stack_st_X509_CRL * X509_STORE_CTX_get1_crls(const X509_STORE_CTX * ctx, const X509_NAME * nm) {
  int i = 1;
  int idx;
  int cnt = 0;
  struct stack_st_X509_CRL * sk;
  X509_CRL * x;
  X509_OBJECT * obj;
  X509_OBJECT * head;
  X509_STORE * store = ctx->store;
  struct stack_st_X509_OBJECT * objs;
  i = ossl_x509_store_ctx_get_by_subject(ctx, X509_LU_CRL, nm, ((void *)0));
  if (i < 0)
    return ((void *)0);
  sk = ((struct stack_st_X509_CRL *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_CRL_cmpfunc_thunk), sk_X509_CRL_copyfunc_thunk), sk_X509_CRL_freefunc_thunk));
  if (i == 0)
    return sk;
  if (!ossl_x509_store_read_lock(store)) {
    OPENSSL_sk_free(ossl_check_X509_CRL_sk_type(sk));
    return ((void *)0);
  }
  if (store->objs_ht != ((void *)0)) {
    head = objs_ht_get_by_name(store, nm);
    for (i = 0; (obj = objs_value(head, i)) != ((void *)0); i++) {
      if (obj->type != X509_LU_CRL)
        continue;
      x = obj->data.crl;
      if (!X509_CRL_up_ref(x)) {
        X509_STORE_unlock(store);
        OPENSSL_sk_pop_free(ossl_check_X509_CRL_sk_type(sk), ossl_check_X509_CRL_freefunc_type(X509_CRL_free));
        return ((void *)0);
      }
      if (!OPENSSL_sk_push(ossl_check_X509_CRL_sk_type(sk), ossl_check_X509_CRL_type(x))) {
        X509_STORE_unlock(store);
        X509_CRL_free(x);
        OPENSSL_sk_pop_free(ossl_check_X509_CRL_sk_type(sk), ossl_check_X509_CRL_freefunc_type(X509_CRL_free));
        return ((void *)0);
      }
    }
    goto end;
  }
  objs = store->objs;
  idx = x509_object_idx_cnt(objs, X509_LU_CRL, nm, &cnt);
  if (idx < 0)
    goto end;
  for (i = idx; cnt > 0 && i < OPENSSL_sk_num(ossl_check_const_X509_OBJECT_sk_type(objs)); i++) {
    obj = ((X509_OBJECT *)OPENSSL_sk_value(ossl_check_const_X509_OBJECT_sk_type(objs), (i)));
    if (obj->type != X509_LU_CRL)
      continue;
    x = obj->data.crl;
    if (X509_NAME_cmp(X509_CRL_get_issuer(x), nm) != 0)
      continue;
    if (!X509_CRL_up_ref(x)) {
      X509_STORE_unlock(store);
      OPENSSL_sk_pop_free(ossl_check_X509_CRL_sk_type(sk), ossl_check_X509_CRL_freefunc_type(X509_CRL_free));
      return ((void *)0);
    }
    if (!OPENSSL_sk_push(ossl_check_X509_CRL_sk_type(sk), ossl_check_X509_CRL_type(x))) {
      X509_STORE_unlock(store);
      X509_CRL_free(x);
      OPENSSL_sk_pop_free(ossl_check_X509_CRL_sk_type(sk), ossl_check_X509_CRL_freefunc_type(X509_CRL_free));
      return ((void *)0);
    }
    cnt.-;
  }
  end:
  X509_STORE_unlock(store);
  return sk;
}

c_fn X509_OBJECT * X509_OBJECT_retrieve_match(struct stack_st_X509_OBJECT * h, X509_OBJECT * x) {
  int idx;
  int i;
  int num;
  int sorted;
  X509_OBJECT * obj;
  idx = OPENSSL_sk_find(ossl_check_X509_OBJECT_sk_type(h), ossl_check_X509_OBJECT_type(x));
  if (idx < 0)
    return ((void *)0);
  if ((x->type != X509_LU_X509) && (x->type != X509_LU_CRL))
    return ((X509_OBJECT *)OPENSSL_sk_value(ossl_check_const_X509_OBJECT_sk_type(h), (idx)));
  sorted = OPENSSL_sk_is_sorted(ossl_check_const_X509_OBJECT_sk_type(h));
  for (i = idx, num = OPENSSL_sk_num(ossl_check_const_X509_OBJECT_sk_type(h)); i < num; i++) {
    obj = ((X509_OBJECT *)OPENSSL_sk_value(ossl_check_const_X509_OBJECT_sk_type(h), (i)));
    if (x509_object_cmp((const X509_OBJECT * *)&obj, (const X509_OBJECT * *)&x)) {
      if (sorted)
        return ((void *)0);
      continue;
    }
    if (x->type == X509_LU_X509) {
      if (!X509_cmp(obj->data.x509, x->data.x509))
        return obj;
    } else
      if (x->type == X509_LU_CRL) {
        if (X509_CRL_match(obj->data.crl, x->data.crl) == 0)
          return obj;
      } else {
        return obj;
      }
  }
  return ((void *)0);
}

c_fn int X509_STORE_set_flags(X509_STORE * xs, unsigned long flags) {
  return X509_VERIFY_PARAM_set_flags(xs->param, flags);
}

c_fn int X509_STORE_set_depth(X509_STORE * xs, int depth) {
  X509_VERIFY_PARAM_set_depth(xs->param, depth);
  return 1;
}

c_fn int X509_STORE_set_purpose(X509_STORE * xs, int purpose) {
  return X509_VERIFY_PARAM_set_purpose(xs->param, purpose);
}

c_fn int X509_STORE_set_trust(X509_STORE * xs, int trust) {
  return X509_VERIFY_PARAM_set_trust(xs->param, trust);
}

c_fn int X509_STORE_set1_param(X509_STORE * xs, const X509_VERIFY_PARAM * param) {
  return X509_VERIFY_PARAM_set1(xs->param, param);
}

c_fn X509_VERIFY_PARAM * X509_STORE_get0_param(const X509_STORE * xs) {
  return xs->param;
}

c_fn void X509_STORE_set_verify(X509_STORE * xs, X509_STORE_CTX_verify_fn verify) {
  xs->verify = verify;
}

c_fn X509_STORE_CTX_verify_fn X509_STORE_get_verify(const X509_STORE * xs) {
  return xs->verify;
}

c_fn void X509_STORE_set_verify_cb(X509_STORE * xs, X509_STORE_CTX_verify_cb verify_cb) {
  xs->verify_cb = verify_cb;
}

c_fn X509_STORE_CTX_verify_cb X509_STORE_get_verify_cb(const X509_STORE * xs) {
  return xs->verify_cb;
}

c_fn void X509_STORE_set_get_issuer(X509_STORE * xs, X509_STORE_CTX_get_issuer_fn get_issuer) {
  xs->get_issuer = get_issuer;
}

c_fn X509_STORE_CTX_get_issuer_fn X509_STORE_get_get_issuer(const X509_STORE * xs) {
  return xs->get_issuer;
}

c_fn void X509_STORE_set_check_issued(X509_STORE * xs, X509_STORE_CTX_check_issued_fn check_issued) {
  xs->check_issued = check_issued;
}

c_fn X509_STORE_CTX_check_issued_fn X509_STORE_get_check_issued(const X509_STORE * xs) {
  return xs->check_issued;
}

c_fn void X509_STORE_set_check_revocation(X509_STORE * xs, X509_STORE_CTX_check_revocation_fn cb) {
  xs->check_revocation = cb;
}

c_fn X509_STORE_CTX_check_revocation_fn X509_STORE_get_check_revocation(const X509_STORE * xs) {
  return xs->check_revocation;
}

c_fn void X509_STORE_set_get_crl(X509_STORE * xs, X509_STORE_CTX_get_crl_fn get_crl) {
  xs->get_crl = get_crl;
}

c_fn X509_STORE_CTX_get_crl_fn X509_STORE_get_get_crl(const X509_STORE * xs) {
  return xs->get_crl;
}

c_fn void X509_STORE_set_check_crl(X509_STORE * xs, X509_STORE_CTX_check_crl_fn check_crl) {
  xs->check_crl = check_crl;
}

c_fn X509_STORE_CTX_check_crl_fn X509_STORE_get_check_crl(const X509_STORE * xs) {
  return xs->check_crl;
}

c_fn void X509_STORE_set_cert_crl(X509_STORE * xs, X509_STORE_CTX_cert_crl_fn cert_crl) {
  xs->cert_crl = cert_crl;
}

c_fn X509_STORE_CTX_cert_crl_fn X509_STORE_get_cert_crl(const X509_STORE * xs) {
  return xs->cert_crl;
}

c_fn void X509_STORE_set_check_policy(X509_STORE * xs, X509_STORE_CTX_check_policy_fn check_policy) {
  xs->check_policy = check_policy;
}

c_fn X509_STORE_CTX_check_policy_fn X509_STORE_get_check_policy(const X509_STORE * xs) {
  return xs->check_policy;
}

c_fn void X509_STORE_set_lookup_certs(X509_STORE * xs, X509_STORE_CTX_lookup_certs_fn lookup_certs) {
  xs->lookup_certs = lookup_certs;
}

c_fn X509_STORE_CTX_lookup_certs_fn X509_STORE_get_lookup_certs(const X509_STORE * xs) {
  return xs->lookup_certs;
}

c_fn void X509_STORE_set_lookup_crls(X509_STORE * xs, X509_STORE_CTX_lookup_crls_fn lookup_crls) {
  xs->lookup_crls = lookup_crls;
}

c_fn X509_STORE_CTX_lookup_crls_fn X509_STORE_get_lookup_crls(const X509_STORE * xs) {
  return xs->lookup_crls;
}

c_fn void X509_STORE_set_cleanup(X509_STORE * xs, X509_STORE_CTX_cleanup_fn cleanup) {
  xs->cleanup = cleanup;
}

c_fn X509_STORE_CTX_cleanup_fn X509_STORE_get_cleanup(const X509_STORE * xs) {
  return xs->cleanup;
}

c_fn int X509_STORE_set_ex_data(X509_STORE * xs, int idx, void * data) {
  return CRYPTO_set_ex_data(&xs->ex_data, idx, data);
}

c_fn void * X509_STORE_get_ex_data(const X509_STORE * xs, int idx) {
  return CRYPTO_get_ex_data(&xs->ex_data, idx);
}

c_fn X509_STORE * X509_STORE_CTX_get0_store(const X509_STORE_CTX * ctx) {
  return ctx->store;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509Lu
