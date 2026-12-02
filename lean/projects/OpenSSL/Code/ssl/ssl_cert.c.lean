import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.SslCert

open C99

c_tu_begin sourceTU "ssl/ssl_cert.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __dev_t;

c_typedef unsigned int __uid_t;

c_typedef unsigned int __gid_t;

c_typedef unsigned long __ino_t;

c_typedef unsigned int __mode_t;

c_typedef unsigned long __nlink_t;

c_typedef long __off_t;

c_typedef long __time_t;

c_typedef long __blksize_t;

c_typedef long __blkcnt_t;

c_typedef long __syscall_slong_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

c_typedef int pthread_once_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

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

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_shift(OPENSSL_STACK * st);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_proto OPENSSL_sk_compfunc OPENSSL_sk_set_cmp_func(OPENSSL_STACK * sk, OPENSSL_sk_compfunc cmp);

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_mac_st;

c_typedef struct evp_mac_st EVP_MAC;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_kdf_st;

c_typedef struct evp_kdf_st EVP_KDF;

c_fwd struct hmac_ctx_st;

c_typedef struct hmac_ctx_st HMAC_CTX;

c_fwd struct dh_st;

c_typedef struct dh_st DH;

c_fwd struct ssl_dane_st;

c_typedef struct ssl_dane_st SSL_DANE;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct x509_store_st;

c_typedef struct x509_store_st X509_STORE;

c_fwd struct x509_store_ctx_st;

c_typedef struct x509_store_ctx_st X509_STORE_CTX;

c_fwd struct X509_VERIFY_PARAM_st;

c_typedef struct X509_VERIFY_PARAM_st X509_VERIFY_PARAM;

c_fwd struct ui_method_st;

c_typedef struct ui_method_st UI_METHOD;

c_fwd struct ssl_st;

c_typedef struct ssl_st SSL;

c_fwd struct ssl_ctx_st;

c_typedef struct ssl_ctx_st SSL_CTX;

c_fwd struct comp_method_st;

c_typedef struct comp_method_st COMP_METHOD;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ctlog_store_st;

c_typedef struct ctlog_store_st CTLOG_STORE;

c_fwd struct ct_policy_eval_ctx_st;

c_typedef struct ct_policy_eval_ctx_st CT_POLICY_EVAL_CTX;

c_fwd struct ossl_store_info_st;

c_typedef struct ossl_store_info_st OSSL_STORE_INFO;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_fwd struct ossl_echstore_st;

c_typedef struct ossl_echstore_st OSSL_ECHSTORE;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_typedef_fn void CRYPTO_EX_new(void *, void *, CRYPTO_EX_DATA *, int, long, void *);

c_typedef_fn void CRYPTO_EX_free(void *, void *, CRYPTO_EX_DATA *, int, long, void *);

c_typedef_fn int CRYPTO_EX_dup(CRYPTO_EX_DATA *, const CRYPTO_EX_DATA *, void * *, int, long, void *);

c_proto int CRYPTO_get_ex_new_index(int class_index, long argl, void * argp, CRYPTO_EX_new * new_func, CRYPTO_EX_dup * dup_func, CRYPTO_EX_free * free_func);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef pthread_once_t CRYPTO_ONCE;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

c_proto OSSL_LIB_CTX * OSSL_LIB_CTX_set0_default(OSSL_LIB_CTX * libctx);

c_fwd struct OPENSSL_dir_context_st;

c_typedef struct OPENSSL_dir_context_st OPENSSL_DIR_CTX;

c_proto const char * OPENSSL_DIR_read(OPENSSL_DIR_CTX * * ctx, const char * directory);

c_proto int OPENSSL_DIR_end(OPENSSL_DIR_CTX * * ctx);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_typedef_fn int BIO_info_cb(BIO *, int, int);

c_struct bio_msg_st {
  void * data;
  size_t data_len;
  BIO_ADDR * peer;
  BIO_ADDR * local;
  uint64_t flags;
};

c_typedef struct bio_msg_st BIO_MSG;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_proto const char * OBJ_nid2ln(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int EVP_PKEY_is_a(const EVP_PKEY * pkey, const char * name);

c_proto int EVP_PKEY_up_ref(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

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

c_fwd struct stack_st_X509_EXTENSION;

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_typedef int (*OPENSSL_LH_COMPFUNC)(const void *, const void *);

c_typedef int (*OPENSSL_LH_COMPFUNCTHUNK)(const void *, const void *, OPENSSL_LH_COMPFUNC);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNC)(const void *);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNCTHUNK)(const void *, OPENSSL_LH_HASHFUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNC)(void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNC_THUNK)(void *, OPENSSL_LH_DOALL_FUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG)(void *, void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG_THUNK)(void *, void *, OPENSSL_LH_DOALL_FUNCARG);

c_fwd struct lhash_st;

c_typedef struct lhash_st OPENSSL_LHASH;

c_proto OPENSSL_LHASH * OPENSSL_LH_new(OPENSSL_LH_HASHFUNC h, OPENSSL_LH_COMPFUNC c);

c_proto OPENSSL_LHASH * OPENSSL_LH_set_thunks(OPENSSL_LHASH * lh, OPENSSL_LH_HASHFUNCTHUNK hw, OPENSSL_LH_COMPFUNCTHUNK cw, OPENSSL_LH_DOALL_FUNC_THUNK daw, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw);

c_proto void OPENSSL_LH_free(OPENSSL_LHASH * lh);

c_proto void * OPENSSL_LH_insert(OPENSSL_LHASH * lh, void * data);

c_proto void * OPENSSL_LH_retrieve(OPENSSL_LHASH * lh, const void * data);

c_fwd struct stack_st_OCSP_RESPONSE;

c_proto int X509_verify_cert(X509_STORE_CTX * ctx);

c_typedef int (*X509_STORE_CTX_verify_cb)(int, X509_STORE_CTX *);

c_proto X509_STORE * X509_STORE_new(void);

c_proto void X509_STORE_free(X509_STORE * xs);

c_proto int X509_STORE_up_ref(X509_STORE * xs);

c_proto X509_STORE_CTX * X509_STORE_CTX_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto void X509_STORE_CTX_free(X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_init(X509_STORE_CTX * ctx, X509_STORE * trust_store, const X509 * target, struct stack_st_X509 * untrusted);

c_proto int X509_STORE_CTX_init_rpk(X509_STORE_CTX * ctx, X509_STORE * trust_store, EVP_PKEY * rpk);

c_proto void X509_STORE_CTX_set_verify_cb(X509_STORE_CTX * ctx, X509_STORE_CTX_verify_cb verify);

c_proto int X509_STORE_add_cert(X509_STORE * xs, const X509 * x);

c_proto int X509_STORE_CTX_set_ex_data(X509_STORE_CTX * ctx, int idx, void * data);

c_proto int X509_STORE_CTX_get_error(const X509_STORE_CTX * ctx);

c_proto struct stack_st_X509 * X509_STORE_CTX_get0_chain(const X509_STORE_CTX * ctx);

c_proto struct stack_st_X509 * X509_STORE_CTX_get1_chain(const X509_STORE_CTX * ctx);

c_proto void X509_STORE_CTX_set_ocsp_resp(X509_STORE_CTX * ctx, struct stack_st_OCSP_RESPONSE * sk);

c_proto void X509_STORE_CTX_set_flags(X509_STORE_CTX * ctx, unsigned long flags);

c_proto X509_VERIFY_PARAM * X509_STORE_CTX_get0_param(const X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_set_default(X509_STORE_CTX * ctx, const char * name);

c_proto void X509_STORE_CTX_set0_dane(X509_STORE_CTX * ctx, SSL_DANE * dane);

c_proto int X509_VERIFY_PARAM_set1(X509_VERIFY_PARAM * to, const X509_VERIFY_PARAM * from);

c_proto void X509_VERIFY_PARAM_set_auth_level(X509_VERIFY_PARAM * param, int auth_level);

c_proto void X509_VERIFY_PARAM_move_peername(X509_VERIFY_PARAM * arg0, X509_VERIFY_PARAM * arg1);

c_proto const char * X509_verify_cert_error_string(long n);

c_proto extern X509_NAME * X509_NAME_dup(const X509_NAME * a);

c_proto extern void X509_NAME_free(X509_NAME * a);

c_proto extern int i2d_X509_NAME(const X509_NAME * a, unsigned char * * out);

c_proto extern void X509_free(X509 * a);

c_proto X509 * X509_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto int X509_up_ref(X509 * x);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

c_proto struct stack_st_X509 * X509_chain_up_ref(struct stack_st_X509 * chain);

c_proto int X509_cmp(const X509 * a, const X509 * b);

c_proto unsigned long X509_NAME_hash_ex(const X509_NAME * x, OSSL_LIB_CTX * libctx, const char * propq, int * ok);

c_proto extern X509 * PEM_read_bio_X509(BIO * out, X509 * * x, pem_password_cb * cb, void * u);

c_fwd struct ossl_store_ctx_st;

c_typedef struct ossl_store_ctx_st OSSL_STORE_CTX;

c_typedef OSSL_STORE_INFO * (*OSSL_STORE_post_process_info_fn)(OSSL_STORE_INFO *, void *);

c_proto OSSL_STORE_CTX * OSSL_STORE_open(const char * uri, const UI_METHOD * ui_method, void * ui_data, OSSL_STORE_post_process_info_fn post_process, void * post_process_data);

c_proto OSSL_STORE_INFO * OSSL_STORE_load(OSSL_STORE_CTX * ctx);

c_proto int OSSL_STORE_eof(OSSL_STORE_CTX * ctx);

c_proto int OSSL_STORE_error(OSSL_STORE_CTX * ctx);

c_proto int OSSL_STORE_close(OSSL_STORE_CTX * ctx);

c_proto int OSSL_STORE_INFO_get_type(const OSSL_STORE_INFO * info);

c_proto const char * OSSL_STORE_INFO_get0_NAME(const OSSL_STORE_INFO * info);

c_proto X509 * OSSL_STORE_INFO_get0_CERT(const OSSL_STORE_INFO * info);

c_proto void OSSL_STORE_INFO_free(OSSL_STORE_INFO * info);

c_proto uint32_t X509_get_extension_flags(const X509 * x);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_clear_error(void);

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

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_fwd struct async_job_st;

c_typedef struct async_job_st ASYNC_JOB;

c_fwd struct async_wait_ctx_st;

c_typedef struct async_wait_ctx_st ASYNC_WAIT_CTX;

c_fwd struct stack_st_SCT;

c_fwd struct ossl_hpke_ctx_st;

c_typedef struct ossl_hpke_ctx_st OSSL_HPKE_CTX;

c_typedef unsigned int (*SSL_ech_cb_func)(SSL *, const char *);

c_fwd struct tls_session_ticket_ext_st;

c_typedef struct tls_session_ticket_ext_st TLS_SESSION_TICKET_EXT;

c_fwd struct ssl_method_st;

c_typedef struct ssl_method_st SSL_METHOD;

c_fwd struct ssl_cipher_st;

c_typedef struct ssl_cipher_st SSL_CIPHER;

c_fwd struct ssl_session_st;

c_typedef struct ssl_session_st SSL_SESSION;

c_fwd struct stack_st_SSL_CIPHER;

c_struct srtp_protection_profile_st {
  const char * name;
  unsigned long id;
};

c_typedef struct srtp_protection_profile_st SRTP_PROTECTION_PROFILE;

c_fwd struct stack_st_SRTP_PROTECTION_PROFILE;

c_typedef int (*tls_session_ticket_ext_cb_fn)(SSL *, const unsigned char *, int, void *);

c_typedef int (*tls_session_secret_cb_fn)(SSL *, void *, int *, struct stack_st_SSL_CIPHER *, const SSL_CIPHER * *, void *);

c_typedef int (*SSL_custom_ext_add_cb_ex)(SSL *, unsigned int, unsigned int, const unsigned char * *, size_t *, X509 *, size_t, int *, void *);

c_typedef void (*SSL_custom_ext_free_cb_ex)(SSL *, unsigned int, unsigned int, const unsigned char *, void *);

c_typedef int (*SSL_custom_ext_parse_cb_ex)(SSL *, unsigned int, unsigned int, const unsigned char *, size_t, X509 *, size_t, int *, void *);

c_typedef int (*SSL_async_callback_fn)(SSL *, void *);

c_typedef int (*GEN_SESSION_CB)(SSL *, unsigned char *, unsigned int *);

c_typedef int (*SSL_CTX_npn_advertised_cb_func)(SSL *, const unsigned char * *, unsigned int *, void *);

c_typedef int (*SSL_CTX_npn_select_cb_func)(SSL *, unsigned char * *, unsigned char *, const unsigned char *, unsigned int, void *);

c_typedef unsigned int (*SSL_psk_client_cb_func)(SSL *, const char *, char *, unsigned int, unsigned char *, unsigned int);

c_typedef unsigned int (*SSL_psk_server_cb_func)(SSL *, const char *, unsigned char *, unsigned int);

c_typedef int (*SSL_psk_find_session_cb_func)(SSL *, const unsigned char *, size_t, SSL_SESSION * *);

c_typedef int (*SSL_psk_use_session_cb_func)(SSL *, const EVP_MD *, const unsigned char * *, size_t *, SSL_SESSION * *);

c_typedef void (*SSL_CTX_keylog_cb_func)(const SSL *, const char *);

c_struct tls_session_ticket_ext_st {
  unsigned short length;
  void * data;
};

c_typedef enum { TLS_ST_BEFORE, TLS_ST_OK, DTLS_ST_CR_HELLO_VERIFY_REQUEST, TLS_ST_CR_SRVR_HELLO, TLS_ST_CR_CERT, TLS_ST_CR_COMP_CERT, TLS_ST_CR_CERT_STATUS, TLS_ST_CR_KEY_EXCH, TLS_ST_CR_CERT_REQ, TLS_ST_CR_SRVR_DONE, TLS_ST_CR_SESSION_TICKET, TLS_ST_CR_CHANGE, TLS_ST_CR_FINISHED, TLS_ST_CW_CLNT_HELLO, TLS_ST_CW_CERT, TLS_ST_CW_COMP_CERT, TLS_ST_CW_KEY_EXCH, TLS_ST_CW_CERT_VRFY, TLS_ST_CW_CHANGE, TLS_ST_CW_NEXT_PROTO, TLS_ST_CW_FINISHED, TLS_ST_SW_HELLO_REQ, TLS_ST_SR_CLNT_HELLO, DTLS_ST_SW_HELLO_VERIFY_REQUEST, TLS_ST_SW_SRVR_HELLO, TLS_ST_SW_CERT, TLS_ST_SW_COMP_CERT, TLS_ST_SW_KEY_EXCH, TLS_ST_SW_CERT_REQ, TLS_ST_SW_SRVR_DONE, TLS_ST_SR_CERT, TLS_ST_SR_COMP_CERT, TLS_ST_SR_KEY_EXCH, TLS_ST_SR_CERT_VRFY, TLS_ST_SR_NEXT_PROTO, TLS_ST_SR_CHANGE, TLS_ST_SR_FINISHED, TLS_ST_SW_SESSION_TICKET, TLS_ST_SW_CERT_STATUS, TLS_ST_SW_CHANGE, TLS_ST_SW_FINISHED, TLS_ST_SW_ENCRYPTED_EXTENSIONS, TLS_ST_CR_ENCRYPTED_EXTENSIONS, TLS_ST_CR_CERT_VRFY, TLS_ST_SW_CERT_VRFY, TLS_ST_CR_HELLO_REQ, TLS_ST_SW_KEY_UPDATE, TLS_ST_CW_KEY_UPDATE, TLS_ST_SR_KEY_UPDATE, TLS_ST_CR_KEY_UPDATE, TLS_ST_EARLY_DATA, TLS_ST_PENDING_EARLY_DATA_END, TLS_ST_CW_END_OF_EARLY_DATA, TLS_ST_SR_END_OF_EARLY_DATA, TLS_ST_CR_ACK, TLS_ST_CW_ACK, TLS_ST_SR_ACK, TLS_ST_SW_ACK } OSSL_HANDSHAKE_STATE;

c_proto struct stack_st_X509_NAME * SSL_load_client_CA_file_ex(const char * file, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int SSL_is_dtls(const SSL * s);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_proto long SSL_ctrl(SSL * ssl, int cmd, long larg, void * parg);

c_proto int SSL_version(const SSL * ssl);

c_proto int SSL_get_ex_data_X509_STORE_CTX_idx(void);

c_typedef int (*ssl_ct_validation_cb)(const CT_POLICY_EVAL_CTX *, const struct stack_st_SCT *, void *);

c_proto int SSL_get_security_level(const SSL * s);

c_proto int SSL_CTX_get_security_level(const SSL_CTX * ctx);

c_typedef int SSL_TICKET_STATUS;

c_typedef int SSL_TICKET_RETURN;

c_typedef int (*SSL_CTX_generate_session_ticket_fn)(SSL *, void *);

c_typedef SSL_TICKET_RETURN (*SSL_CTX_decrypt_session_ticket_fn)(SSL *, SSL_SESSION *, const unsigned char *, size_t, SSL_TICKET_STATUS, void *);

c_typedef unsigned int (*DTLS_timer_cb)(SSL *, unsigned int);

c_typedef int (*SSL_allow_early_data_cb_fn)(SSL *, void *);

c_fwd struct ossl_record_method_st;

c_typedef struct ossl_record_method_st OSSL_RECORD_METHOD;

c_fwd struct ossl_record_layer_st;

c_typedef struct ossl_record_layer_st OSSL_RECORD_LAYER;

c_struct ossl_record_template_st {
  unsigned char type;
  unsigned int version;
  uint64_t sequence_number;
  uint64_t epoch;
  const unsigned char * buf;
  size_t buflen;
};

c_typedef struct ossl_record_template_st OSSL_RECORD_TEMPLATE;

c_struct ossl_record_method_st {
  int (*new_record_layer)(OSSL_LIB_CTX *, const char *, int, int, int, int, uint64_t, unsigned char *, size_t, unsigned char *, unsigned char *, size_t, unsigned char *, size_t, unsigned char *, size_t, const EVP_CIPHER *, const EVP_CIPHER *, size_t, int, const EVP_MD *, COMP_METHOD *, const EVP_MD *, BIO *, BIO *, BIO *, int, const OSSL_PARAM *, const OSSL_PARAM *, const OSSL_DISPATCH *, void *, void *, OSSL_RECORD_LAYER * *);
  int (*free)(OSSL_RECORD_LAYER *);
  int (*unprocessed_read_pending)(OSSL_RECORD_LAYER *);
  int (*processed_read_pending)(OSSL_RECORD_LAYER *);
  size_t (*app_data_pending)(OSSL_RECORD_LAYER *);
  size_t (*get_max_records)(OSSL_RECORD_LAYER *, uint8_t, size_t, size_t, size_t *);
  int (*write_records)(OSSL_RECORD_LAYER *, OSSL_RECORD_TEMPLATE *, size_t);
  int (*retry_write_records)(OSSL_RECORD_LAYER *);
  int (*read_record)(OSSL_RECORD_LAYER *, void * *, int *, uint8_t *, const unsigned char * *, size_t *, uint64_t *, uint64_t *);
  int (*release_record)(OSSL_RECORD_LAYER *, void *, size_t);
  int (*get_alert_code)(OSSL_RECORD_LAYER *);
  int (*set1_bio)(OSSL_RECORD_LAYER *, BIO *);
  int (*set1_peer)(OSSL_RECORD_LAYER *, const BIO_ADDR *);
  void (*set_use_urxe)(OSSL_RECORD_LAYER *, int);
  int (*set_protocol_version)(OSSL_RECORD_LAYER *, int);
  void (*set_plain_alerts)(OSSL_RECORD_LAYER *, int);
  void (*set_first_handshake)(OSSL_RECORD_LAYER *, int);
  void (*set_max_pipelines)(OSSL_RECORD_LAYER *, size_t);
  void (*set_in_init)(OSSL_RECORD_LAYER *, int);
  void (*get_state)(OSSL_RECORD_LAYER *, const char * *, const char * *);
  int (*set_options)(OSSL_RECORD_LAYER *, const OSSL_PARAM *);
  const COMP_METHOD * (*get_compression)(OSSL_RECORD_LAYER *);
  void (*set_max_frag_len)(OSSL_RECORD_LAYER *, size_t);
  size_t (*get_max_record_overhead)(OSSL_RECORD_LAYER *);
  int (*increment_sequence_ctr)(OSSL_RECORD_LAYER *);
  int (*get_sequence)(OSSL_RECORD_LAYER *, uint64_t *);
  int (*set_sequence)(OSSL_RECORD_LAYER *, uint64_t);
  int (*get_epoch)(OSSL_RECORD_LAYER *, uint64_t *);
  int (*set_curr_mtu)(OSSL_RECORD_LAYER *, size_t);
  size_t (*unprocessed_records)(OSSL_RECORD_LAYER *);
  int (*alloc_buffers)(OSSL_RECORD_LAYER *);
  int (*free_buffers)(OSSL_RECORD_LAYER *);
  int (*set_prev_epoch_rl)(OSSL_RECORD_LAYER *, OSSL_RECORD_LAYER *);
};

c_typedef enum { WORK_ERROR, WORK_FINISHED_STOP, WORK_FINISHED_CONTINUE, WORK_FINISHED_SWAP, WORK_MORE_A, WORK_MORE_B, WORK_MORE_C } WORK_STATE;

c_typedef enum { MSG_FLOW_UNINITED, MSG_FLOW_ERROR, MSG_FLOW_READING, MSG_FLOW_WRITING, MSG_FLOW_FINISHED } MSG_FLOW_STATE;

c_typedef enum { READ_STATE_HEADER, READ_STATE_BODY, READ_STATE_POST_PROCESS } READ_STATE;

c_typedef enum { WRITE_STATE_TRANSITION, WRITE_STATE_PRE_WORK, WRITE_STATE_SEND, WRITE_STATE_POST_WORK } WRITE_STATE;

c_typedef enum { ERROR_STATE_NOERROR = 0, ERROR_STATE_SSL, ERROR_STATE_SYSCALL } ERROR_STATE;

c_typedef int (*ossl_statem_mutate_handshake_cb)(const unsigned char *, size_t, unsigned char * *, size_t *, void *);

c_typedef void (*ossl_statem_finish_mutate_handshake_cb)(void *);

c_struct ossl_statem_st {
  MSG_FLOW_STATE state;
  WRITE_STATE write_state;
  WORK_STATE write_state_work;
  READ_STATE read_state;
  WORK_STATE read_state_work;
  OSSL_HANDSHAKE_STATE hand_state;
  OSSL_HANDSHAKE_STATE request_state;
  OSSL_HANDSHAKE_STATE deferred_ack_state;
  OSSL_HANDSHAKE_STATE pre_ack_hand_state;
  OSSL_HANDSHAKE_STATE deferred_key_update_state;
  ERROR_STATE error_state;
  int in_init;
  int read_state_first_init;
  int in_handshake;
  int cleanuphand;
  unsigned int no_cert_verify;
  int use_timer;
  ossl_statem_mutate_handshake_cb mutate_handshake_cb;
  ossl_statem_finish_mutate_handshake_cb finish_mutate_handshake_cb;
  void * mutatearg;
  unsigned int write_in_progress : 1;
  unsigned int ack_for_retransmit : 1;
};

c_typedef struct ossl_statem_st OSSL_STATEM;

c_fwd struct ssl_connection_st;

c_typedef struct ssl_connection_st SSL_CONNECTION;

c_fwd struct wpacket_sub;

c_typedef struct wpacket_sub WPACKET_SUB;

c_struct wpacket_sub {
  WPACKET_SUB * parent;
  size_t packet_len;
  size_t lenbytes;
  size_t pwritten;
  unsigned int flags;
};

c_fwd struct wpacket_st;

c_typedef struct wpacket_st WPACKET;

c_struct wpacket_st {
  BUF_MEM * buf;
  unsigned char * staticbuf;
  size_t curr;
  size_t written;
  size_t maxsize;
  WPACKET_SUB * subs;
  WPACKET_SUB inline_subs[6];
  unsigned int nsubs;
  unsigned int endfirst : 1;
};

c_typedef struct {
  const unsigned char * curr;
  const unsigned char * msgstart;
  size_t remaining;
} PACKET;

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

c_struct bio_method_st {
  int type;
  char * name;
  int (*bwrite)(BIO *, const char *, size_t, size_t *);
  int (*bwrite_old)(BIO *, const char *, int);
  int (*bread)(BIO *, char *, size_t, size_t *);
  int (*bread_old)(BIO *, char *, int);
  int (*bputs)(BIO *, const char *);
  int (*bgets)(BIO *, char *, int);
  long (*ctrl)(BIO *, int, long, void *);
  int (*create)(BIO *);
  int (*destroy)(BIO *);
  long (*callback_ctrl)(BIO *, int, BIO_info_cb *);
  int (*bsendmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
  int (*brecvmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
};

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_typedef void (*ossl_msg_cb)(int, int, int, const void *, size_t, SSL *, void *);

c_fwd struct ssl_token_store_st;

c_typedef struct ssl_token_store_st SSL_TOKEN_STORE;

c_fwd struct quic_obj_st;

c_typedef struct quic_obj_st QUIC_OBJ;

c_struct tls_record_st {
  void * rechandle;
  int version;
  uint8_t type;
  const unsigned char * data;
  unsigned char * allocdata;
  size_t length;
  size_t off;
  uint64_t epoch;
  uint64_t seq_num;
};

c_typedef struct tls_record_st TLS_RECORD;

c_fwd struct pqueue_st;

c_struct dtls_record_layer_st {
  uint64_t r_conn_epoch;
  uint64_t w_conn_epoch;
  struct pqueue_st * buffered_app_data;
};

c_typedef struct dtls_record_layer_st DTLS_RECORD_LAYER;

c_struct record_layer_st {
  SSL_CONNECTION * s;
  const OSSL_RECORD_METHOD * custom_rlmethod;
  void * rlarg;
  const OSSL_RECORD_METHOD * rrlmethod;
  const OSSL_RECORD_METHOD * wrlmethod;
  OSSL_RECORD_LAYER * rrl;
  OSSL_RECORD_LAYER * wrl;
  BIO * rrlnext;
  size_t default_read_buf_len;
  int read_ahead;
  size_t wnum;
  unsigned char handshake_fragment[4];
  size_t handshake_fragment_len;
  size_t wpend_tot;
  uint8_t wpend_type;
  const unsigned char * wpend_buf;
  unsigned int alert_count;
  DTLS_RECORD_LAYER * d;
  size_t (*record_padding_cb)(SSL *, int, size_t, void *);
  void * record_padding_arg;
  size_t block_padding;
  size_t hs_padding;
  size_t num_recs;
  size_t curr_rec;
  TLS_RECORD tlsrecs[32];
  uint64_t wlayer_epoch_zero_sequence;
};

c_typedef struct record_layer_st RECORD_LAYER;

c_fwd struct quic_tls_st;

c_typedef struct quic_tls_st QUIC_TLS;

c_fwd struct crypto_mutex_st;

c_typedef struct crypto_mutex_st CRYPTO_MUTEX;

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_typedef uint16_t in_port_t;

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_pp "struct __attribute__((may_alias)) sockaddr_in6;"
c_struct sockaddr_in6 {
  sa_family_t sin6_family;
  in_port_t sin6_port;
  uint32_t sin6_flowinfo;
  struct in6_addr sin6_addr;
  uint32_t sin6_scope_id;
};

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

c_union bio_addr_st {
  struct sockaddr sa;
  struct sockaddr_in6 s_in6;
  struct sockaddr_in s_in;
  struct sockaddr_un s_un;
};

c_fwd struct dgram_demux_st;

c_typedef struct dgram_demux_st DGRAM_DEMUX;

c_fwd struct dgram_urxe_st;

c_typedef struct dgram_urxe_st DGRAM_URXE;

c_struct dgram_urxe_st {
  struct {
    DGRAM_URXE * next;
    DGRAM_URXE * prev;
  } ossl_list_urxe;
  size_t data_len;
  size_t alloc_len;
  uint64_t processed;
  uint64_t hpr_removed;
  uint64_t datagram_id;
  BIO_ADDR peer;
  BIO_ADDR local;
  OSSL_TIME time;
  char deferred;
  char demux_state;
};

c_fwd struct ossl_list_st_urxe;

c_typedef struct ossl_list_st_urxe OSSL_LIST_urxe;

c_struct ossl_list_st_urxe {
  DGRAM_URXE * alpha;
  DGRAM_URXE * omega;
  size_t num_elems;
};

c_typedef OSSL_LIST_urxe DGRAM_URXE_LIST;

c_struct dtls_rx_st {
  DGRAM_DEMUX * demux;
  DGRAM_URXE_LIST urxe_pending;
  CRYPTO_MUTEX * mutex;
};

c_typedef struct dtls_rx_st DTLS_RX;

c_fwd struct stack_st_OSSL_ECHSTORE_ENTRY;

c_struct ossl_echstore_st {
  struct stack_st_OSSL_ECHSTORE_ENTRY * entries;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_struct ossl_ech_ctx_st {
  OSSL_ECHSTORE * es;
  unsigned char * alpn_outer;
  size_t alpn_outer_len;
  SSL_ech_cb_func cb;
};

c_typedef struct ossl_ech_ctx_st OSSL_ECH_CTX;

c_struct ossl_ech_conn_st {
  OSSL_ECHSTORE * es;
  int no_outer;
  char * outer_hostname;
  unsigned char * alpn_outer;
  size_t alpn_outer_len;
  SSL_ech_cb_func cb;
  char * former_inner;
  unsigned char * transbuf;
  size_t transbuf_len;
  unsigned char * innerch;
  size_t innerch_len;
  unsigned char * encoded_inner;
  size_t encoded_inner_len;
  size_t clearlen;
  size_t cipherlen;
  size_t cipher_offset;
  uint16_t outer_only[20];
  size_t n_outer_only;
  int ext_ind;
  int ch_depth;
  int attempted;
  int done;
  uint16_t attempted_type;
  int attempted_cid;
  int backend;
  int tick_identity;
  int success;
  int retry_configs_ok;
  int inner_ech_seen_ok;
  int grease;
  char * grease_suite;
  unsigned char * sent;
  size_t sent_len;
  unsigned char * returned;
  size_t returned_len;
  unsigned char * pub;
  size_t pub_len;
  OSSL_HPKE_CTX * hpke_ctx;
  int ch_offsets_done;
  size_t sessid_off;
  size_t exts_off;
  size_t ech_off;
  size_t sni_off;
  int echtype;
  int inner;
  unsigned char * hrrsignal_p;
  unsigned char hrrsignal[8];
  EVP_PKEY * ks_pkey[4];
  uint16_t ks_group_id[4];
  size_t num_ks_pkey;
  unsigned char client_random[32];
};

c_typedef struct ossl_ech_conn_st OSSL_ECH_CONN;

c_typedef enum { SSL_PHA_NONE = 0, SSL_PHA_EXT_SENT, SSL_PHA_EXT_RECEIVED, SSL_PHA_REQUEST_PENDING, SSL_PHA_REQUESTED } SSL_PHA_STATE;

c_struct ssl_cipher_st {
  uint32_t valid;
  const char * name;
  const char * stdname;
  uint32_t id;
  uint32_t algorithm_mkey;
  uint32_t algorithm_auth;
  uint32_t algorithm_enc;
  uint32_t algorithm_mac;
  int min_tls;
  int max_tls;
  int min_dtls;
  int max_dtls;
  uint32_t algo_strength;
  uint32_t algorithm2;
  int32_t strength_bits;
  uint32_t alg_bits;
};

c_fwd struct ssl3_enc_method;

c_typedef void (*c2lean_fp_2)(void);

c_struct ssl_method_st {
  int version;
  unsigned int flags;
  uint64_t mask;
  SSL * (*ssl_new)(SSL_CTX *);
  void (*ssl_free)(SSL *);
  int (*ssl_reset)(SSL *);
  int (*ssl_init)(SSL *);
  int (*ssl_clear)(SSL *);
  void (*ssl_deinit)(SSL *);
  int (*ssl_accept)(SSL *);
  int (*ssl_connect)(SSL *);
  int (*ssl_read)(SSL *, void *, size_t, size_t *);
  int (*ssl_peek)(SSL *, void *, size_t, size_t *);
  int (*ssl_write)(SSL *, const void *, size_t, size_t *);
  int (*ssl_shutdown)(SSL *);
  int (*ssl_renegotiate)(SSL *);
  int (*ssl_renegotiate_check)(SSL *, int);
  int (*ssl_read_bytes)(SSL *, uint8_t, uint8_t *, unsigned char *, size_t, int, size_t *);
  int (*ssl_write_bytes)(SSL *, uint8_t, const void *, size_t, size_t *);
  int (*ssl_dispatch_alert)(SSL *);
  long (*ssl_ctrl)(SSL *, int, long, void *);
  long (*ssl_ctx_ctrl)(SSL_CTX *, int, long, void *);
  const SSL_CIPHER * (*get_cipher_by_char)(const unsigned char *);
  int (*put_cipher_by_char)(const SSL_CIPHER *, WPACKET *, size_t *);
  size_t (*ssl_pending)(const SSL *);
  int (*num_ciphers)(void);
  const SSL_CIPHER * (*get_cipher)(unsigned int);
  OSSL_TIME (*get_timeout)(void);
  const struct ssl3_enc_method * ssl3_enc;
  int (*ssl_version)(void);
  long (*ssl_callback_ctrl)(SSL *, int, c2lean_fp_2);
  long (*ssl_ctx_callback_ctrl)(SSL_CTX *, int, c2lean_fp_2);
};

c_struct ssl_session_st {
  int ssl_version;
  size_t master_key_length;
  unsigned char early_secret[64];
  unsigned char master_key[512];
  size_t session_id_length;
  unsigned char session_id[32];
  size_t sid_ctx_length;
  unsigned char sid_ctx[32];
  char * psk_identity_hint;
  char * psk_identity;
  int not_resumable;
  int psk_external;
  EVP_PKEY * peer_rpk;
  X509 * peer;
  struct stack_st_X509 * peer_chain;
  long verify_result;
  OSSL_TIME timeout;
  OSSL_TIME time;
  OSSL_TIME calc_timeout;
  unsigned int compress_meth;
  const SSL_CIPHER * cipher;
  unsigned long cipher_id;
  unsigned int kex_group;
  CRYPTO_EX_DATA ex_data;
  struct {
    char * hostname;
    unsigned char * tick;
    size_t ticklen;
    unsigned long tick_lifetime_hint;
    uint32_t tick_age_add;
    uint32_t max_early_data;
    unsigned char * alpn_selected;
    size_t alpn_selected_len;
    uint8_t max_fragment_len_mode;
  } ext;
  char * srp_username;
  unsigned char * ticket_appdata;
  size_t ticket_appdata_len;
  uint32_t flags;
  SSL_CTX * owner;
  struct ssl_session_st * prev;
  struct ssl_session_st * next;
  CRYPTO_REF_COUNT references;
};

c_struct srp_ctx_st {
  void * SRP_cb_arg;
  int (*TLS_ext_srp_username_callback)(SSL *, int *, void *);
  int (*SRP_verify_param_callback)(SSL *, void *);
  char * (*SRP_give_srp_client_pwd_callback)(SSL *, void *);
  char * login;
  BIGNUM * N;
  BIGNUM * g;
  BIGNUM * s;
  BIGNUM * B;
  BIGNUM * A;
  BIGNUM * a;
  BIGNUM * b;
  BIGNUM * v;
  char * info;
  int strength;
  unsigned long srp_Mask;
};

c_typedef struct srp_ctx_st SRP_CTX;

c_typedef enum { SSL_EARLY_DATA_NONE = 0, SSL_EARLY_DATA_CONNECT_RETRY, SSL_EARLY_DATA_CONNECTING, SSL_EARLY_DATA_WRITE_RETRY, SSL_EARLY_DATA_WRITING, SSL_EARLY_DATA_WRITE_FLUSH, SSL_EARLY_DATA_UNAUTH_WRITING, SSL_EARLY_DATA_FINISHED_WRITING, SSL_EARLY_DATA_ACCEPT_RETRY, SSL_EARLY_DATA_ACCEPTING, SSL_EARLY_DATA_READ_RETRY, SSL_EARLY_DATA_READING, SSL_EARLY_DATA_FINISHED_READING } SSL_EARLY_DATA_STATE;

c_struct raw_extension_st {
  PACKET data;
  int present;
  int parsed;
  unsigned int type;
  size_t received_order;
};

c_typedef struct raw_extension_st RAW_EXTENSION;

c_typedef struct {
  unsigned int legacy_version;
  unsigned char random[32];
  size_t session_id_len;
  unsigned char session_id[32];
  size_t dtls_cookie_len;
  unsigned char dtls_cookie[255];
  PACKET ciphersuites;
  size_t compressions_len;
  unsigned char compressions[255];
  PACKET extensions;
  size_t pre_proc_exts_len;
  RAW_EXTENSION * pre_proc_exts;
} CLIENTHELLO_MSG;

c_fwd union lh_SSL_SESSION_dummy;

c_union lh_SSL_SESSION_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_SSL_SESSION {
  union lh_SSL_SESSION_dummy dummy;
};

c_fwd union lh_X509_NAME_dummy;

c_union lh_X509_NAME_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_X509_NAME {
  union lh_X509_NAME_dummy dummy;
};

c_fn static unsigned long lh_X509_NAME_hfn_thunk(const void * data, OPENSSL_LH_HASHFUNC hfn) {
  unsigned long (*hfn_conv)(const X509_NAME *) = (unsigned long (*)(const X509_NAME *))hfn;
  return hfn_conv((const X509_NAME *)data);
}

c_fn static int lh_X509_NAME_cfn_thunk(const void * da, const void * db, OPENSSL_LH_COMPFUNC cfn) {
  int (*cfn_conv)(const X509_NAME *, const X509_NAME *) = (int (*)(const X509_NAME *, const X509_NAME *))cfn;
  return cfn_conv((const X509_NAME *)da, (const X509_NAME *)db);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_X509_NAME_free(struct lhash_st_X509_NAME * lh) {
  OPENSSL_LH_free((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_NAME * lh_X509_NAME_insert(struct lhash_st_X509_NAME * lh, X509_NAME * d) {
  return (X509_NAME *)OPENSSL_LH_insert((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_NAME * lh_X509_NAME_retrieve(struct lhash_st_X509_NAME * lh, const X509_NAME * d) {
  return (X509_NAME *)OPENSSL_LH_retrieve((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_X509_NAME_doall_thunk(void * node, OPENSSL_LH_DOALL_FUNC doall) {
  void (*doall_conv)(X509_NAME *) = (void (*)(X509_NAME *))doall;
  doall_conv((X509_NAME *)node);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_X509_NAME_doall_arg_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG doall) {
  void (*doall_conv)(X509_NAME *, void *) = (void (*)(X509_NAME *, void *))doall;
  doall_conv((X509_NAME *)node, arg);
}

c_pp "__attribute__((unused))"
c_fn static inline struct lhash_st_X509_NAME * lh_X509_NAME_new(unsigned long (*hfn)(const X509_NAME *), int (*cfn)(const X509_NAME *, const X509_NAME *)) {
  return (struct lhash_st_X509_NAME *)OPENSSL_LH_set_thunks(OPENSSL_LH_new((OPENSSL_LH_HASHFUNC)hfn, (OPENSSL_LH_COMPFUNC)cfn), lh_X509_NAME_hfn_thunk, lh_X509_NAME_cfn_thunk, lh_X509_NAME_doall_thunk, lh_X509_NAME_doall_arg_thunk);
}

c_struct ssl_ctx_ext_secure_st {
  unsigned char tick_hmac_key[32];
  unsigned char tick_aes_key[32];
};

c_typedef struct ssl_ctx_ext_secure_st SSL_CTX_EXT_SECURE;

c_struct tls_group_info_st {
  char * tlsname;
  char * realname;
  char * algorithm;
  unsigned int secbits;
  uint16_t group_id;
  int mintls;
  int maxtls;
  int mindtls;
  int maxdtls;
  char is_kem;
};

c_typedef struct tls_group_info_st TLS_GROUP_INFO;

c_struct tls_sigalg_info_st {
  char * name;
  uint16_t code_point;
  char * sigalg_name;
  char * sigalg_oid;
  char * sig_name;
  char * sig_oid;
  char * hash_name;
  char * hash_oid;
  char * keytype;
  char * keytype_oid;
  unsigned int secbits;
  int mintls;
  int maxtls;
  int mindtls;
  int maxdtls;
};

c_typedef struct tls_sigalg_info_st TLS_SIGALG_INFO;

c_typedef struct {
  int pkey_nid;
  uint32_t amask;
} SSL_CERT_LOOKUP;

c_fwd struct stack_st_X509_HS_CACHE_ENT;

c_fwd struct cert_st;

c_fwd struct sigalg_lookup_st;

c_struct ssl_ctx_st {
  OSSL_LIB_CTX * libctx;
  const SSL_METHOD * method;
  struct stack_st_SSL_CIPHER * cipher_list;
  struct stack_st_SSL_CIPHER * cipher_list_by_id;
  struct stack_st_SSL_CIPHER * tls13_ciphersuites;
  struct x509_store_st * cert_store;
  struct lhash_st_SSL_SESSION * sessions;
  struct stack_st_X509_HS_CACHE_ENT * handshake_certs;
  EVP_MAC * hmac;
  EVP_MD * sha256;
  EVP_CIPHER * tktenc;
  EVP_KDF * tls1prf;
  size_t session_cache_size;
  struct ssl_session_st * session_cache_head;
  struct ssl_session_st * session_cache_tail;
  uint32_t session_cache_mode;
  OSSL_TIME session_timeout;
  int (*new_session_cb)(struct ssl_st *, SSL_SESSION *);
  void (*remove_session_cb)(struct ssl_ctx_st *, SSL_SESSION *);
  SSL_SESSION * (*get_session_cb)(struct ssl_st *, const unsigned char *, int, int *);
  struct {
    _Atomic(int) sess_connect;
    _Atomic(int) sess_connect_renegotiate;
    _Atomic(int) sess_connect_good;
    _Atomic(int) sess_accept;
    _Atomic(int) sess_accept_renegotiate;
    _Atomic(int) sess_accept_good;
    _Atomic(int) sess_miss;
    _Atomic(int) sess_timeout;
    _Atomic(int) sess_cache_full;
    _Atomic(int) sess_hit;
    _Atomic(int) sess_cb_hit;
  } stats;
  CRYPTO_REF_COUNT references;
  int (*app_verify_callback)(X509_STORE_CTX *, void *);
  void * app_verify_arg;
  pem_password_cb * default_passwd_callback;
  void * default_passwd_callback_userdata;
  int (*client_cert_cb)(SSL *, X509 * *, EVP_PKEY * *);
  int (*app_gen_cookie_cb)(SSL *, unsigned char *, unsigned int *);
  int (*app_verify_cookie_cb)(SSL *, const unsigned char *, unsigned int);
  int (*gen_stateless_cookie_cb)(SSL *, unsigned char *, size_t *);
  int (*verify_stateless_cookie_cb)(SSL *, const unsigned char *, size_t);
  CRYPTO_EX_DATA ex_data;
  EVP_MD * sha1;
  struct stack_st_X509 * extra_certs;
  struct stack_st_SSL_COMP * comp_methods;
  void (*info_callback)(const SSL *, int, int);
  struct stack_st_X509_NAME * ca_names;
  struct stack_st_X509_NAME * client_ca_names;
  uint64_t options;
  uint32_t mode;
  int min_proto_version;
  int max_proto_version;
  size_t max_cert_list;
  struct cert_st * cert;
  SSL_CERT_LOOKUP * ssl_cert_info;
  int read_ahead;
  ossl_msg_cb msg_callback;
  void * msg_callback_arg;
  uint32_t verify_mode;
  size_t sid_ctx_length;
  unsigned char sid_ctx[32];
  int (*default_verify_callback)(int, X509_STORE_CTX *);
  GEN_SESSION_CB generate_session_id;
  X509_VERIFY_PARAM * param;
  int quiet_shutdown;
  CTLOG_STORE * ctlog_store;
  ssl_ct_validation_cb ct_validation_callback;
  void * ct_validation_callback_arg;
  size_t split_send_fragment;
  size_t max_send_fragment;
  size_t max_pipelines;
  size_t default_read_buf_len;
  SSL_client_hello_cb_fn client_hello_cb;
  void * client_hello_cb_arg;
  SSL_new_pending_conn_cb_fn new_pending_conn_cb;
  void * new_pending_conn_arg;
  struct {
    int (*servername_cb)(SSL *, int *, void *);
    void * servername_arg;
    unsigned char tick_key_name[16];
    SSL_CTX_EXT_SECURE * secure;
    int (*ticket_key_cb)(SSL *, unsigned char *, unsigned char *, EVP_CIPHER_CTX *, HMAC_CTX *, int);
    int (*ticket_key_evp_cb)(SSL *, unsigned char *, unsigned char *, EVP_CIPHER_CTX *, EVP_MAC_CTX *, int);
    int (*status_cb)(SSL *, void *);
    void * status_arg;
    int status_type;
    uint8_t max_fragment_len_mode;
    size_t supportedgroups_len;
    uint16_t * supportedgroups;
    size_t keyshares_len;
    uint16_t * keyshares;
    size_t tuples_len;
    size_t * tuples;
    int (*alpn_select_cb)(SSL *, const unsigned char * *, unsigned char *, const unsigned char *, unsigned int, void *);
    void * alpn_select_cb_arg;
    unsigned char * alpn;
    size_t alpn_len;
    SSL_CTX_npn_advertised_cb_func npn_advertised_cb;
    void * npn_advertised_cb_arg;
    SSL_CTX_npn_select_cb_func npn_select_cb;
    void * npn_select_cb_arg;
    unsigned char cookie_hmac_key[32];
    OSSL_ECH_CTX ech;
  } ext;
  SSL_psk_client_cb_func psk_client_callback;
  SSL_psk_server_cb_func psk_server_callback;
  SSL_psk_find_session_cb_func psk_find_session_cb;
  SSL_psk_use_session_cb_func psk_use_session_cb;
  SRP_CTX srp_ctx;
  struct dane_ctx_st dane;
  struct stack_st_SRTP_PROTECTION_PROFILE * srtp_profiles;
  int (*not_resumable_session_cb)(SSL *, int);
  CRYPTO_RWLOCK * lock;
  SSL_CTX_keylog_cb_func keylog_callback;
  uint32_t max_early_data;
  uint32_t recv_max_early_data;
  size_t (*record_padding_cb)(SSL *, int, size_t, void *);
  void * record_padding_arg;
  size_t block_padding;
  size_t hs_padding;
  SSL_CTX_generate_session_ticket_fn generate_ticket_cb;
  SSL_CTX_decrypt_session_ticket_fn decrypt_ticket_cb;
  void * ticket_cb_data;
  size_t num_tickets;
  SSL_allow_early_data_cb_fn allow_early_data_cb;
  void * allow_early_data_cb_data;
  int pha_enabled;
  SSL_async_callback_fn async_cb;
  void * async_cb_arg;
  char * propq;
  int ssl_mac_pkey_id[15];
  const EVP_CIPHER * ssl_cipher_methods[24];
  const EVP_MD * ssl_digest_methods[15];
  size_t ssl_mac_secret_size[15];
  size_t sigalg_lookup_cache_len;
  size_t tls12_sigalgs_len;
  struct sigalg_lookup_st * sigalg_lookup_cache;
  uint16_t * tls12_sigalgs;
  TLS_GROUP_INFO * group_list;
  size_t group_list_len;
  size_t group_list_max_len;
  TLS_SIGALG_INFO * sigalg_list;
  size_t sigalg_list_len;
  size_t sigalg_list_max_len;
  uint32_t disabled_enc_mask;
  uint32_t disabled_mac_mask;
  uint32_t disabled_mkey_mask;
  uint32_t disabled_auth_mask;
  unsigned char * client_cert_type;
  size_t client_cert_type_len;
  unsigned char * server_cert_type;
  size_t server_cert_type_len;
  uint64_t domain_flags;
  SSL_TOKEN_STORE * tokencache;
  char * qlog_title;
};

c_struct ossl_quic_tls_callbacks_st {
  int (*crypto_send_cb)(SSL *, const unsigned char *, size_t, size_t *, void *);
  int (*crypto_recv_rcd_cb)(SSL *, const unsigned char * *, size_t *, void *);
  int (*crypto_release_rcd_cb)(SSL *, size_t, void *);
  int (*yield_secret_cb)(SSL *, uint32_t, int, const unsigned char *, size_t, void *);
  int (*got_transport_params_cb)(SSL *, const unsigned char *, size_t, void *);
  int (*alert_cb)(SSL *, unsigned char, void *);
};

c_typedef struct ossl_quic_tls_callbacks_st OSSL_QUIC_TLS_CALLBACKS;

c_fwd struct cert_pkey_st;

c_typedef struct cert_pkey_st CERT_PKEY;

c_struct ssl_st {
  int type;
  SSL_CTX * ctx;
  const SSL_METHOD * defltmeth;
  const SSL_METHOD * method;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  CRYPTO_EX_DATA ex_data;
};

c_fwd struct dtls1_state_st;

c_fwd struct stack_st_OCSP_RESPID;

c_enum { SSL_HRR_NONE = 0, SSL_HRR_PENDING, SSL_HRR_COMPLETE };

c_struct ssl_connection_st {
  struct ssl_st ssl;
  SSL * user_ssl;
  int version;
  int negotiated_version;
  BIO * rbio;
  BIO * wbio;
  BIO * bbio;
  int rwstate;
  int (*handshake_func)(SSL *);
  int server;
  int new_session;
  int quiet_shutdown;
  int shutdown;
  OSSL_TIME ts_msg_write;
  OSSL_TIME ts_msg_read;
  OSSL_STATEM statem;
  SSL_EARLY_DATA_STATE early_data_state;
  BUF_MEM * init_buf;
  void * init_msg;
  size_t init_num;
  size_t init_off;
  size_t ssl_pkey_num;
  OSSL_QUIC_TLS_CALLBACKS qtcb;
  void * qtarg;
  QUIC_TLS * qtls;
  struct {
    long flags;
    unsigned char server_random[32];
    unsigned char client_random[32];
    BIO * handshake_buffer;
    EVP_MD_CTX * handshake_dgst;
    int change_cipher_spec;
    int warn_alert;
    int fatal_alert;
    int alert_dispatch;
    unsigned char send_alert[2];
    int app_fatal_alert;
    int renegotiate;
    int total_renegotiations;
    int num_renegotiations;
    int in_read_app_data;
    struct {
      unsigned char finish_md[128];
      size_t finish_md_len;
      unsigned char peer_finish_md[128];
      size_t peer_finish_md_len;
      size_t message_size;
      int message_type;
      uint64_t record_epoch;
      uint64_t record_seq_num;
      const SSL_CIPHER * new_cipher;
      EVP_PKEY * pkey;
      EVP_PKEY * ks_pkey[4];
      uint16_t ks_group_id[4];
      size_t num_ks_pkey;
      int cert_req;
      uint8_t * ctype;
      size_t ctype_len;
      struct stack_st_X509_NAME * peer_ca_names;
      size_t key_block_length;
      unsigned char * key_block;
      const EVP_CIPHER * new_sym_enc;
      const EVP_CIPHER * new_sym_enc_sn;
      const EVP_MD * new_hash;
      int new_mac_pkey_type;
      size_t new_mac_secret_size;
      const SSL_COMP * new_compression;
      int cert_request;
      unsigned char * ciphers_raw;
      size_t ciphers_rawlen;
      unsigned char * pms;
      size_t pmslen;
      unsigned char * psk;
      size_t psklen;
      const struct sigalg_lookup_st * sigalg;
      CERT_PKEY * cert;
      struct stack_st_X509 * pending_peer_chain;
      EVP_PKEY * pending_peer_rpk;
      uint16_t * peer_sigalgs;
      uint16_t * peer_cert_sigalgs;
      size_t peer_sigalgslen;
      size_t peer_cert_sigalgslen;
      const struct sigalg_lookup_st * peer_sigalg;
      uint32_t * valid_flags;
      uint32_t mask_k;
      uint32_t mask_a;
      int min_ver;
      int max_ver;
    } tmp;
    unsigned char previous_client_finished[64];
    size_t previous_client_finished_len;
    unsigned char previous_server_finished[64];
    size_t previous_server_finished_len;
    int send_connection_binding;
    int npn_seen;
    unsigned char * alpn_selected;
    size_t alpn_selected_len;
    unsigned char * alpn_proposed;
    size_t alpn_proposed_len;
    int alpn_sent;
    char is_probably_safari;
    char did_kex;
    uint16_t group_id;
    EVP_PKEY * peer_tmp;
    uint16_t group_id_candidate;
  } s3;
  struct dtls1_state_st * d1;
  DTLS_RX * listener_rx;
  unsigned int listener_being_driven;
  unsigned int listener_force_nonblocking;
  unsigned int listener_idle;
  void (*msg_callback)(int, int, int, const void *, size_t, SSL *, void *);
  void * msg_callback_arg;
  int hit;
  X509_VERIFY_PARAM * param;
  SSL_DANE dane;
  struct stack_st_SSL_CIPHER * peer_ciphers;
  struct stack_st_SSL_CIPHER * cipher_list;
  struct stack_st_SSL_CIPHER * cipher_list_by_id;
  struct stack_st_SSL_CIPHER * tls13_ciphersuites;
  uint32_t mac_flags;
  unsigned char early_secret[64];
  unsigned char handshake_secret[64];
  unsigned char master_secret[64];
  unsigned char resumption_master_secret[64];
  unsigned char client_finished_secret[64];
  unsigned char server_finished_secret[64];
  unsigned char server_finished_hash[64];
  unsigned char handshake_traffic_hash[64];
  unsigned char client_app_traffic_secret[64];
  unsigned char server_app_traffic_secret[64];
  unsigned char exporter_master_secret[64];
  unsigned char early_exporter_master_secret[64];
  struct cert_st * cert;
  unsigned char cert_verify_hash[64];
  size_t cert_verify_hash_len;
  unsigned int hello_retry_request;
  size_t sid_ctx_length;
  unsigned char sid_ctx[32];
  SSL_SESSION * session;
  SSL_SESSION * psksession;
  unsigned char * psksession_id;
  size_t psksession_id_len;
  GEN_SESSION_CB generate_session_id;
  unsigned char tmp_session_id[32];
  size_t tmp_session_id_len;
  uint32_t verify_mode;
  int (*verify_callback)(int, X509_STORE_CTX *);
  void (*info_callback)(const SSL *, int, int);
  int error;
  int error_code;
  SSL_psk_client_cb_func psk_client_callback;
  SSL_psk_server_cb_func psk_server_callback;
  SSL_psk_find_session_cb_func psk_find_session_cb;
  SSL_psk_use_session_cb_func psk_use_session_cb;
  struct stack_st_X509 * verified_chain;
  long verify_result;
  struct stack_st_X509_NAME * ca_names;
  struct stack_st_X509_NAME * client_ca_names;
  uint64_t options;
  uint32_t mode;
  int min_proto_version;
  int max_proto_version;
  size_t max_cert_list;
  int first_packet;
  int client_version;
  size_t split_send_fragment;
  size_t max_send_fragment;
  size_t max_pipelines;
  struct {
    uint8_t extflags[32];
    void (*debug_cb)(SSL *, int, int, const unsigned char *, int, void *);
    void * debug_arg;
    char * hostname;
    int status_type;
    unsigned char * scts;
    uint16_t scts_len;
    struct {
      struct stack_st_OCSP_RESPID * ids;
      X509_EXTENSIONS * exts;
      unsigned char * resp;
      size_t resp_len;
      struct stack_st_OCSP_RESPONSE * resp_ex;
    } ocsp;
    int extra_tickets_expected;
    size_t peer_ecpointformats_len;
    unsigned char * peer_ecpointformats;
    size_t supportedgroups_len;
    uint16_t * supportedgroups;
    size_t peer_supportedgroups_len;
    uint16_t * peer_supportedgroups;
    size_t keyshares_len;
    uint16_t * keyshares;
    size_t tuples_len;
    size_t * tuples;
    TLS_SESSION_TICKET_EXT * session_ticket;
    tls_session_ticket_ext_cb_fn session_ticket_cb;
    void * session_ticket_cb_arg;
    tls_session_secret_cb_fn session_secret_cb;
    void * session_secret_cb_arg;
    unsigned char * alpn;
    size_t alpn_len;
    unsigned char * npn;
    size_t npn_len;
    int psk_kex_mode;
    int early_data;
    unsigned char * tls13_cookie;
    size_t tls13_cookie_len;
    uint8_t max_fragment_len_mode;
    int tick_identity;
    uint32_t tick_age_ms;
    SSL_SESSION * early_data_session;
    int compress_certificate_from_peer[4];
    uint8_t client_cert_type;
    uint8_t client_cert_type_ctos;
    uint8_t server_cert_type;
    uint8_t server_cert_type_ctos;
    OSSL_ECH_CONN ech;
    uint8_t grease_seed[6];
    _Bool grease_seeded;
    _Bool status_expected;
    _Bool ticket_expected;
    _Bool use_etm;
    _Bool early_data_ok;
    _Bool early_data_suppressed;
    _Bool tick_age_checked;
    _Bool tick_age_ok;
    _Bool psk_resumption_offered;
    _Bool early_secret_derived;
    _Bool early_exporter_ready;
    _Bool cookieok;
    _Bool compress_certificate_sent;
  } ext;
  CLIENTHELLO_MSG * clienthello;
  int servername_done;
  ssl_ct_validation_cb ct_validation_callback;
  void * ct_validation_callback_arg;
  struct stack_st_SCT * scts;
  int scts_parsed;
  SSL_CTX * session_ctx;
  struct stack_st_SRTP_PROTECTION_PROFILE * srtp_profiles;
  SRTP_PROTECTION_PROFILE * srtp_profile;
  int renegotiate;
  int key_update;
  SSL_PHA_STATE post_handshake_auth;
  int pha_enabled;
  uint8_t * pha_context;
  size_t pha_context_len;
  int certreqs_sent;
  EVP_MD_CTX * pha_dgst;
  SRP_CTX srp_ctx;
  int (*not_resumable_session_cb)(SSL *, int);
  RECORD_LAYER rlayer;
  pem_password_cb * default_passwd_callback;
  void * default_passwd_callback_userdata;
  ASYNC_JOB * job;
  ASYNC_WAIT_CTX * waitctx;
  size_t asyncrw;
  uint32_t max_early_data;
  uint32_t recv_max_early_data;
  uint32_t early_data_count;
  size_t num_tickets;
  size_t sent_tickets;
  uint64_t next_ticket_nonce;
  SSL_allow_early_data_cb_fn allow_early_data_cb;
  void * allow_early_data_cb_data;
  SSL_async_callback_fn async_cb;
  void * async_cb_arg;
  const struct sigalg_lookup_st * * shared_sigalgs;
  size_t shared_sigalgslen;
  unsigned char * client_cert_type;
  size_t client_cert_type_len;
  unsigned char * server_cert_type;
  size_t server_cert_type_len;
  int dtls13_process_hello;
};

c_struct sigalg_lookup_st {
  const char * name;
  const char * name12;
  uint16_t sigalg;
  int hash;
  int hash_idx;
  int sig;
  int sig_idx;
  int sigandhash;
  int curve;
  int available;
  int advertise;
  int mintls;
  int maxtls;
  int mindtls;
  int maxdtls;
};

c_enum downgrade_en { DOWNGRADE_NONE, DOWNGRADE_TO_1_2, DOWNGRADE_TO_1_1 };

c_typedef enum downgrade_en DOWNGRADE;

c_typedef struct pqueue_st pqueue;

c_fwd struct pitem_st;

c_typedef struct pitem_st pitem;

c_struct pqueue_st {
  pitem * items;
  size_t count;
};

c_struct pitem_st {
  unsigned char priority[8];
  void * data;
  pitem * next;
};

c_struct dtls_msg_info_st {
  unsigned char record_type;
  unsigned char msg_type;
  size_t msg_body_len;
  unsigned short msg_seq;
};

c_typedef struct dtls_msg_info_st dtls_msg_info;

c_fwd struct dtls1_record_number_st;

c_typedef struct dtls1_record_number_st DTLS1_RECORD_NUMBER;

c_struct dtls1_record_number_st {
  uint64_t epoch;
  uint64_t seqnum;
  size_t frag_off;
  size_t frag_len;
  struct {
    DTLS1_RECORD_NUMBER * next;
    DTLS1_RECORD_NUMBER * prev;
  } ossl_list_record_number;
};

c_fwd struct ossl_list_st_record_number;

c_typedef struct ossl_list_st_record_number OSSL_LIST_record_number;

c_struct ossl_list_st_record_number {
  DTLS1_RECORD_NUMBER * alpha;
  DTLS1_RECORD_NUMBER * omega;
  size_t num_elems;
};

c_enum { SSL_HVR_NONE = 0, SSL_HVR_RECEIVED, SSL_HVR_SENT };

c_struct dtls1_state_st {
  unsigned char cookie[255];
  size_t cookie_len;
  unsigned int cookie_verified;
  unsigned short handshake_write_seq;
  unsigned short next_handshake_write_seq;
  unsigned short handshake_read_seq;
  pqueue rcvd_messages;
  pqueue sent_messages;
  unsigned int hello_verify_request;
  DOWNGRADE downgrade_after_hvr;
  size_t link_mtu;
  size_t mtu;
  dtls_msg_info w_msg;
  size_t w_frag_off;
  size_t w_frag_len;
  unsigned short r_msg_seq;
  unsigned int timeout_num_alerts;
  OSSL_TIME next_timeout;
  unsigned int timeout_duration_us;
  unsigned int retransmitting;
  unsigned int has_change_cipher_spec;
  unsigned int key_update_write_pending;
  unsigned int key_update_acked;
  unsigned short key_update_msg_seq;
  OSSL_LIST_record_number ack_rec_num;
  DTLS_timer_cb timer_cb;
  BIO_ADDR peer_addr;
  DTLS_RX * rx;
  SSL * listener;
  OSSL_TIME created_at;
  unsigned int req_blocking_mode : 2;
};

c_struct cert_pkey_st {
  X509 * x509;
  EVP_PKEY * privatekey;
  struct stack_st_X509 * chain;
  unsigned char * serverinfo;
  size_t serverinfo_length;
};

c_typedef enum { ENDPOINT_CLIENT = 0, ENDPOINT_SERVER, ENDPOINT_BOTH } ENDPOINT;

c_typedef struct {
  unsigned short ext_type;
  ENDPOINT role;
  unsigned int context;
  uint32_t ext_flags;
  SSL_custom_ext_add_cb_ex add_cb;
  SSL_custom_ext_free_cb_ex free_cb;
  void * add_arg;
  SSL_custom_ext_parse_cb_ex parse_cb;
  void * parse_arg;
} custom_ext_method;

c_typedef struct {
  custom_ext_method * meths;
  size_t meths_count;
} custom_ext_methods;

c_struct cert_st {
  CERT_PKEY * key;
  EVP_PKEY * dh_tmp;
  DH * (*dh_tmp_cb)(SSL *, int, int);
  int dh_tmp_auto;
  uint32_t cert_flags;
  CERT_PKEY * pkeys;
  size_t ssl_pkey_num;
  uint8_t * ctype;
  size_t ctype_len;
  uint16_t * conf_sigalgs;
  size_t conf_sigalgslen;
  uint16_t * client_sigalgs;
  size_t client_sigalgslen;
  int (*cert_cb)(SSL *, void *);
  void * cert_cb_arg;
  X509_STORE * chain_store;
  X509_STORE * verify_store;
  custom_ext_methods custext;
  int (*sec_cb)(const SSL *, const SSL_CTX *, int, int, int, void *, void *);
  int sec_level;
  void * sec_ex;
  char * psk_identity_hint;
  CRYPTO_REF_COUNT references;
};

c_typedef struct cert_st CERT;

c_struct ssl3_enc_method {
  int (*setup_key_block)(SSL_CONNECTION *);
  int (*generate_master_secret)(SSL_CONNECTION *, unsigned char *, unsigned char *, size_t, size_t *);
  int (*change_cipher_state)(SSL_CONNECTION *, int);
  size_t (*final_finish_mac)(SSL_CONNECTION *, const char *, size_t, unsigned char *);
  const char * client_finished_label;
  size_t client_finished_label_len;
  const char * server_finished_label;
  size_t server_finished_label_len;
  int (*alert_value)(int);
  int (*export_keying_material)(SSL_CONNECTION *, unsigned char *, size_t, const char *, size_t, const unsigned char *, size_t, int);
  uint32_t enc_flags;
  int (*set_handshake_header)(SSL_CONNECTION *, WPACKET *, int);
  int (*close_construct_packet)(SSL_CONNECTION *, WPACKET *, int);
  int (*do_write)(SSL_CONNECTION *);
};

c_proto void ssl_cert_clear_certs(CERT * c);

c_proto void ssl_cert_free(CERT * c);

c_proto int ssl_cert_set0_chain(SSL_CONNECTION * s, SSL_CTX * ctx, struct stack_st_X509 * chain);

c_proto int ssl_cert_add0_chain_cert(SSL_CONNECTION * s, SSL_CTX * ctx, X509 * x);

c_proto int ssl_get_security_level_bits(const SSL * s, const SSL_CTX * ctx, int * levelp);

c_proto int ssl_version_cmp(const SSL_CONNECTION * s, int versiona, int versionb);

c_proto int ssl_security_cert(SSL_CONNECTION * s, SSL_CTX * ctx, X509 * x, int is_ee);

c_proto int custom_exts_copy(custom_ext_methods * dst, const custom_ext_methods * src);

c_proto void custom_exts_free(custom_ext_methods * exts);

c_global static const SSL_CERT_LOOKUP ssl_cert_info[9] = {
  { 6, 1U }, { 912, 1U }, { 116, 2U }, { 408, 8U }, { 811, 32U }, { 979, 128U }, { 980, 128U }, { 1087, 8U },
  { 1088, 8U }
};

c_proto struct ssl_connection_st * ossl_quic_obj_get0_handshake_layer(QUIC_OBJ * obj);

c_struct stat {
  __dev_t st_dev;
  __ino_t st_ino;
  __nlink_t st_nlink;
  __mode_t st_mode;
  __uid_t st_uid;
  __gid_t st_gid;
  int __pad0;
  __dev_t st_rdev;
  __off_t st_size;
  __blksize_t st_blksize;
  __blkcnt_t st_blocks;
  struct timespec st_atim;
  struct timespec st_mtim;
  struct timespec st_ctim;
  __syscall_slong_t __glibc_reserved[3];
};

c_pp "extern int stat(const char *restrict, struct stat *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern int stat(const char * __file, struct stat * __buf);

c_proto static int ssl_security_default_callback(const SSL * s, const SSL_CTX * ctx, int op, int bits, int nid, void * other, void * ex);

c_global static CRYPTO_ONCE ssl_x509_store_ctx_once = 0;

c_global static volatile int ssl_x509_store_ctx_idx = -1;

c_proto static int ssl_x509_store_ctx_init(void);

c_global static int ssl_x509_store_ctx_init_ossl_ret_ = 0;

c_fn static void ssl_x509_store_ctx_init_ossl_(void) {
  ssl_x509_store_ctx_init_ossl_ret_ = ssl_x509_store_ctx_init();
}

c_fn static int ssl_x509_store_ctx_init(void) {
  ssl_x509_store_ctx_idx = CRYPTO_get_ex_new_index(5, 0, "SSL for verify callback", ((void *)0), ((void *)0), ((void *)0));
  return ssl_x509_store_ctx_idx >= 0;
}

c_fn int SSL_get_ex_data_X509_STORE_CTX_idx(void) {
  if (!(CRYPTO_THREAD_run_once(&ssl_x509_store_ctx_once, ssl_x509_store_ctx_init_ossl_) ? ssl_x509_store_ctx_init_ossl_ret_ : 0))
    return -1;
  return ssl_x509_store_ctx_idx;
}

c_fn CERT * ssl_cert_new(size_t ssl_pkey_num) {
  CERT * ret = ((void *)0);
  if (!__builtin_expect(!!((ssl_pkey_num >= 9) != 0), 1))
    return ((void *)0);
  ret = CRYPTO_zalloc((sizeof((*ret))), "ssl/ssl_cert.c", 71);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->ssl_pkey_num = ssl_pkey_num;
  ret->pkeys = CRYPTO_calloc(ret->ssl_pkey_num, (sizeof(CERT_PKEY)), "ssl/ssl_cert.c", 76);
  if (ret->pkeys == ((void *)0)) {
    CRYPTO_free(ret, "ssl/ssl_cert.c", 78);
    return ((void *)0);
  }
  ret->key = &(ret->pkeys[0]);
  ret->sec_cb = ssl_security_default_callback;
  ret->sec_level = 2;
  ret->sec_ex = ((void *)0);
  if (!CRYPTO_NEW_REF(&ret->references, 1)) {
    CRYPTO_free(ret->pkeys, "ssl/ssl_cert.c", 87);
    CRYPTO_free(ret, "ssl/ssl_cert.c", 88);
    return ((void *)0);
  }
  return ret;
}

c_fn CERT * ssl_cert_dup(CERT * cert) {
  CERT * ret = CRYPTO_zalloc((sizeof((*ret))), "ssl/ssl_cert.c", 97);
  size_t i;
  if (ret == ((void *)0))
    return ((void *)0);
  ret->ssl_pkey_num = cert->ssl_pkey_num;
  ret->pkeys = CRYPTO_calloc(ret->ssl_pkey_num, (sizeof(CERT_PKEY)), "ssl/ssl_cert.c", 107);
  if (ret->pkeys == ((void *)0)) {
    CRYPTO_free(ret, "ssl/ssl_cert.c", 109);
    return ((void *)0);
  }
  ret->key = &ret->pkeys[cert->key - cert->pkeys];
  if (!CRYPTO_NEW_REF(&ret->references, 1)) {
    CRYPTO_free(ret->pkeys, "ssl/ssl_cert.c", 115);
    CRYPTO_free(ret, "ssl/ssl_cert.c", 116);
    return ((void *)0);
  }
  if (cert->dh_tmp != ((void *)0)) {
    if (!EVP_PKEY_up_ref(cert->dh_tmp))
      goto err;
    ret->dh_tmp = cert->dh_tmp;
  }
  ret->dh_tmp_cb = cert->dh_tmp_cb;
  ret->dh_tmp_auto = cert->dh_tmp_auto;
  for (i = 0; i < ret->ssl_pkey_num; i++) {
    CERT_PKEY * cpk = cert->pkeys + i;
    CERT_PKEY * rpk = ret->pkeys + i;
    if (cpk->x509 != ((void *)0)) {
      if (!X509_up_ref(cpk->x509))
        goto err;
      rpk->x509 = cpk->x509;
    }
    if (cpk->privatekey != ((void *)0)) {
      if (!EVP_PKEY_up_ref(cpk->privatekey))
        goto err;
      rpk->privatekey = cpk->privatekey;
    }
    if (cpk->chain) {
      rpk->chain = X509_chain_up_ref(cpk->chain);
      if (!rpk->chain) {
        (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 148, __func__), ERR_set_error)((20), ((11 | (2 << 18L))), ((void *)0));
        goto err;
      }
    }
    if (cpk->serverinfo != ((void *)0)) {
      rpk->serverinfo = CRYPTO_memdup((cpk->serverinfo), cpk->serverinfo_length, "ssl/ssl_cert.c", 154);
      if (rpk->serverinfo == ((void *)0))
        goto err;
      rpk->serverinfo_length = cpk->serverinfo_length;
    }
  }
  if (cert->conf_sigalgs) {
    ret->conf_sigalgs = CRYPTO_malloc_array(cert->conf_sigalgslen, (sizeof((*cert->conf_sigalgs))), "ssl/ssl_cert.c", 173);
    if (ret->conf_sigalgs == ((void *)0))
      goto err;
    memcpy(ret->conf_sigalgs, cert->conf_sigalgs, cert->conf_sigalgslen * (sizeof((*cert->conf_sigalgs))));
    ret->conf_sigalgslen = cert->conf_sigalgslen;
  } else
    ret->conf_sigalgs = ((void *)0);
  if (cert->client_sigalgs) {
    ret->client_sigalgs = CRYPTO_malloc_array(cert->client_sigalgslen, (sizeof((*cert->client_sigalgs))), "ssl/ssl_cert.c", 184);
    if (ret->client_sigalgs == ((void *)0))
      goto err;
    memcpy(ret->client_sigalgs, cert->client_sigalgs, cert->client_sigalgslen * (sizeof((*cert->client_sigalgs))));
    ret->client_sigalgslen = cert->client_sigalgslen;
  } else
    ret->client_sigalgs = ((void *)0);
  if (cert->ctype) {
    ret->ctype = CRYPTO_memdup((cert->ctype), cert->ctype_len, "ssl/ssl_cert.c", 194);
    if (ret->ctype == ((void *)0))
      goto err;
    ret->ctype_len = cert->ctype_len;
  }
  ret->cert_flags = cert->cert_flags;
  ret->cert_cb = cert->cert_cb;
  ret->cert_cb_arg = cert->cert_cb_arg;
  if (cert->verify_store) {
    if (!X509_STORE_up_ref(cert->verify_store))
      goto err;
    ret->verify_store = cert->verify_store;
  }
  if (cert->chain_store) {
    if (!X509_STORE_up_ref(cert->chain_store))
      goto err;
    ret->chain_store = cert->chain_store;
  }
  ret->sec_cb = cert->sec_cb;
  ret->sec_level = cert->sec_level;
  ret->sec_ex = cert->sec_ex;
  if (!custom_exts_copy(&ret->custext, &cert->custext))
    goto err;
  if (cert->psk_identity_hint) {
    ret->psk_identity_hint = CRYPTO_strdup(cert->psk_identity_hint, "ssl/ssl_cert.c", 225);
    if (ret->psk_identity_hint == ((void *)0))
      goto err;
  }
  return ret;
  err:
  ssl_cert_free(ret);
  return ((void *)0);
}

c_fn void ssl_cert_clear_certs(CERT * c) {
  size_t i;
  if (c == ((void *)0))
    return;
  for (i = 0; i < c->ssl_pkey_num; i++) {
    CERT_PKEY * cpk = c->pkeys + i;
    X509_free(cpk->x509);
    cpk->x509 = ((void *)0);
    EVP_PKEY_free(cpk->privatekey);
    cpk->privatekey = ((void *)0);
    OSSL_STACK_OF_X509_free(cpk->chain);
    cpk->chain = ((void *)0);
    CRYPTO_free(cpk->serverinfo, "ssl/ssl_cert.c", 257);
    cpk->serverinfo = ((void *)0);
    cpk->serverinfo_length = 0;
  }
}

c_fn void ssl_cert_free(CERT * c) {
  int i;
  if (c == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&c->references, &i);
  ((void)0);
  ;
  if (i > 0)
    return;
  ;
  EVP_PKEY_free(c->dh_tmp);
  ssl_cert_clear_certs(c);
  CRYPTO_free(c->conf_sigalgs, "ssl/ssl_cert.c", 285);
  CRYPTO_free(c->client_sigalgs, "ssl/ssl_cert.c", 286);
  CRYPTO_free(c->ctype, "ssl/ssl_cert.c", 287);
  X509_STORE_free(c->verify_store);
  X509_STORE_free(c->chain_store);
  custom_exts_free(&c->custext);
  CRYPTO_free(c->psk_identity_hint, "ssl/ssl_cert.c", 292);
  CRYPTO_free(c->pkeys, "ssl/ssl_cert.c", 294);
  CRYPTO_FREE_REF(&c->references);
  CRYPTO_free(c, "ssl/ssl_cert.c", 296);
}

c_fn int ssl_cert_set0_chain(SSL_CONNECTION * s, SSL_CTX * ctx, struct stack_st_X509 * chain) {
  int i;
  int r;
  CERT_PKEY * cpk = s != ((void *)0) ? s->cert->key : ctx->cert->key;
  if (!cpk)
    return 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)); i++) {
    X509 * x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (i)));
    r = ssl_security_cert(s, ctx, x, 0);
    if (r != 1) {
      (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 311, __func__), ERR_set_error)((20), (r), ((void *)0));
      return 0;
    }
  }
  OSSL_STACK_OF_X509_free(cpk->chain);
  cpk->chain = chain;
  return 1;
}

c_fn int ssl_cert_set1_chain(SSL_CONNECTION * s, SSL_CTX * ctx, struct stack_st_X509 * chain) {
  struct stack_st_X509 * dchain;
  if (!chain)
    return ssl_cert_set0_chain(s, ctx, ((void *)0));
  dchain = X509_chain_up_ref(chain);
  if (!dchain)
    return 0;
  if (!ssl_cert_set0_chain(s, ctx, dchain)) {
    OSSL_STACK_OF_X509_free(dchain);
    return 0;
  }
  return 1;
}

c_fn int ssl_cert_add0_chain_cert(SSL_CONNECTION * s, SSL_CTX * ctx, X509 * x) {
  int r;
  CERT_PKEY * cpk = s ? s->cert->key : ctx->cert->key;
  if (!cpk)
    return 0;
  r = ssl_security_cert(s, ctx, x, 0);
  if (r != 1) {
    (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 345, __func__), ERR_set_error)((20), (r), ((void *)0));
    return 0;
  }
  if (!cpk->chain)
    cpk->chain = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk));
  if (!cpk->chain || !OPENSSL_sk_push(ossl_check_X509_sk_type(cpk->chain), ossl_check_X509_type(x)))
    return 0;
  return 1;
}

c_fn int ssl_cert_add1_chain_cert(SSL_CONNECTION * s, SSL_CTX * ctx, X509 * x) {
  if (!X509_up_ref(x))
    return 0;
  if (!ssl_cert_add0_chain_cert(s, ctx, x)) {
    X509_free(x);
    return 0;
  }
  return 1;
}

c_fn int ssl_cert_select_current(CERT * c, X509 * x) {
  size_t i;
  if (x == ((void *)0))
    return 0;
  for (i = 0; i < c->ssl_pkey_num; i++) {
    CERT_PKEY * cpk = c->pkeys + i;
    if (cpk->x509 == x && cpk->privatekey) {
      c->key = cpk;
      return 1;
    }
  }
  for (i = 0; i < c->ssl_pkey_num; i++) {
    CERT_PKEY * cpk = c->pkeys + i;
    if (cpk->privatekey && cpk->x509 && !X509_cmp(cpk->x509, x)) {
      c->key = cpk;
      return 1;
    }
  }
  return 0;
}

c_fn int ssl_cert_set_current(CERT * c, long op) {
  size_t i;
  size_t idx;
  if (!c)
    return 0;
  if (op == 1)
    idx = 0;
  else
    if (op == 2) {
      idx = (size_t)(c->key - c->pkeys + 1);
      if (idx >= c->ssl_pkey_num)
        return 0;
    } else
      return 0;
  for (i = idx; i < c->ssl_pkey_num; i++) {
    CERT_PKEY * cpk = c->pkeys + i;
    if (cpk->x509 && cpk->privatekey) {
      c->key = cpk;
      return 1;
    }
  }
  return 0;
}

c_fn void ssl_cert_set_cert_cb(CERT * c, int (*cb)(SSL *, void *), void * arg) {
  c->cert_cb = cb;
  c->cert_cb_arg = arg;
}

c_fn static int ssl_verify_internal(SSL_CONNECTION * s, struct stack_st_X509 * sk, EVP_PKEY * rpk) {
  X509 * x;
  int i = 0;
  X509_STORE * verify_store;
  X509_STORE_CTX * ctx = ((void *)0);
  X509_VERIFY_PARAM * param;
  SSL_CTX * sctx;
  SSL * ssl;
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  if ((sk == ((void *)0) || OPENSSL_sk_num(ossl_check_const_X509_sk_type(sk)) == 0) && rpk == ((void *)0))
    return 0;
  if (sk != ((void *)0) && rpk != ((void *)0))
    return 0;
  sctx = ((s)->ssl.ctx);
  if (s->cert->verify_store)
    verify_store = s->cert->verify_store;
  else
    verify_store = sctx->cert_store;
  ctx = X509_STORE_CTX_new_ex(sctx->libctx, sctx->propq);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 456, __func__), ERR_set_error)((20), ((11 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (sk != ((void *)0)) {
    x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(sk), (0)));
    if (!X509_STORE_CTX_init(ctx, verify_store, x, sk)) {
      (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 463, __func__), ERR_set_error)((20), ((11 | (2 << 18L))), ((void *)0));
      goto end;
    }
  } else {
    if (!X509_STORE_CTX_init_rpk(ctx, verify_store, rpk)) {
      (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 468, __func__), ERR_set_error)((20), ((11 | (2 << 18L))), ((void *)0));
      goto end;
    }
  }
  param = X509_STORE_CTX_get0_param(ctx);
  X509_VERIFY_PARAM_set_auth_level(param, SSL_get_security_level((&(s)->ssl)));
  X509_STORE_CTX_set_flags(ctx, (s->cert->cert_flags & 196608));
  if (!X509_STORE_CTX_set_ex_data(ctx, SSL_get_ex_data_X509_STORE_CTX_idx(), ((s)->user_ssl)))
    goto end;
  if (((&s->dane) != ((void *)0) && sk_danetls_record_num((&s->dane)->trecs) > 0))
    X509_STORE_CTX_set0_dane(ctx, &s->dane);
  ssl = (&(s)->ssl);
  if (ssl_version_cmp(s, SSL_version(ssl), version1_3) >= 0) {
    int status = SSL_ctrl(ssl, 127, 0, ((void *)0));
    if (status == 1)
      X509_STORE_CTX_set_ocsp_resp(ctx, s->ext.ocsp.resp_ex);
  }
  X509_STORE_CTX_set_default(ctx, s->server ? "ssl_client" : "ssl_server");
  X509_VERIFY_PARAM_set1(param, s->param);
  if (s->verify_callback)
    X509_STORE_CTX_set_verify_cb(ctx, s->verify_callback);
  if (sctx->app_verify_callback != ((void *)0)) {
    i = sctx->app_verify_callback(ctx, sctx->app_verify_arg);
  } else {
    i = X509_verify_cert(ctx);
    if (i < 0)
      i = 0;
  }
  s->verify_result = X509_STORE_CTX_get_error(ctx);
  OSSL_STACK_OF_X509_free(s->verified_chain);
  s->verified_chain = ((void *)0);
  if (sk != ((void *)0) && X509_STORE_CTX_get0_chain(ctx) != ((void *)0)) {
    s->verified_chain = X509_STORE_CTX_get1_chain(ctx);
    if (s->verified_chain == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 541, __func__), ERR_set_error)((20), ((11 | (2 << 18L))), ((void *)0));
      i = 0;
    }
  }
  X509_VERIFY_PARAM_move_peername(s->param, param);
  end:
  X509_STORE_CTX_free(ctx);
  return i;
}

c_fn int ssl_verify_rpk(SSL_CONNECTION * s, EVP_PKEY * rpk) {
  return ssl_verify_internal(s, ((void *)0), rpk);
}

c_fn int ssl_verify_cert_chain(SSL_CONNECTION * s, struct stack_st_X509 * sk) {
  return ssl_verify_internal(s, sk, ((void *)0));
}

c_fn static void set0_CA_list(struct stack_st_X509_NAME * * ca_list, struct stack_st_X509_NAME * name_list) {
  OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(*ca_list), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
  *ca_list = name_list;
}

c_fn struct stack_st_X509_NAME * SSL_dup_CA_list(const struct stack_st_X509_NAME * sk) {
  int i;
  const int num = OPENSSL_sk_num(ossl_check_const_X509_NAME_sk_type(sk));
  struct stack_st_X509_NAME * ret;
  X509_NAME * name;
  ret = ((struct stack_st_X509_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_X509_NAME_compfunc_type(((void *)0)), (num)), sk_X509_NAME_cmpfunc_thunk), sk_X509_NAME_copyfunc_thunk), sk_X509_NAME_freefunc_thunk));
  if (ret == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 594, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  for (i = 0; i < num; i++) {
    name = X509_NAME_dup(((X509_NAME *)OPENSSL_sk_value(ossl_check_const_X509_NAME_sk_type(sk), (i))));
    if (name == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 600, __func__), ERR_set_error)((20), ((11 | (2 << 18L))), ((void *)0));
      OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(ret), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
      return ((void *)0);
    }
    OPENSSL_sk_push(ossl_check_X509_NAME_sk_type(ret), ossl_check_X509_NAME_type(name));
  }
  return ret;
}

c_fn void SSL_set0_CA_list(SSL * s, struct stack_st_X509_NAME * name_list) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  set0_CA_list(&sc->ca_names, name_list);
}

c_fn void SSL_CTX_set0_CA_list(SSL_CTX * ctx, struct stack_st_X509_NAME * name_list) {
  set0_CA_list(&ctx->ca_names, name_list);
}

c_fn const struct stack_st_X509_NAME * SSL_CTX_get0_CA_list(const SSL_CTX * ctx) {
  return ctx->ca_names;
}

c_fn const struct stack_st_X509_NAME * SSL_get0_CA_list(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  return sc->ca_names != ((void *)0) ? sc->ca_names : s->ctx->ca_names;
}

c_fn void SSL_CTX_set_client_CA_list(SSL_CTX * ctx, struct stack_st_X509_NAME * name_list) {
  set0_CA_list(&ctx->client_ca_names, name_list);
}

c_fn struct stack_st_X509_NAME * SSL_CTX_get_client_CA_list(const SSL_CTX * ctx) {
  return ctx->client_ca_names;
}

c_fn void SSL_set_client_CA_list(SSL * s, struct stack_st_X509_NAME * name_list) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  set0_CA_list(&sc->client_ca_names, name_list);
}

c_fn const struct stack_st_X509_NAME * SSL_get0_peer_CA_list(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  return sc->s3.tmp.peer_ca_names;
}

c_fn struct stack_st_X509_NAME * SSL_get_client_CA_list(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  if (!sc->server)
    return sc->s3.tmp.peer_ca_names;
  return sc->client_ca_names != ((void *)0) ? sc->client_ca_names : s->ctx->client_ca_names;
}

c_fn static int add_ca_name(struct stack_st_X509_NAME * * sk, const X509 * x) {
  X509_NAME * name;
  if (x == ((void *)0))
    return 0;
  if (*sk == ((void *)0) && ((*sk = ((struct stack_st_X509_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_NAME_cmpfunc_thunk), sk_X509_NAME_copyfunc_thunk), sk_X509_NAME_freefunc_thunk))) == ((void *)0)))
    return 0;
  if ((name = X509_NAME_dup(X509_get_subject_name(x))) == ((void *)0))
    return 0;
  if (!OPENSSL_sk_push(ossl_check_X509_NAME_sk_type(*sk), ossl_check_X509_NAME_type(name))) {
    X509_NAME_free(name);
    return 0;
  }
  return 1;
}

c_fn int SSL_add1_to_CA_list(SSL * ssl, const X509 * x) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return add_ca_name(&sc->ca_names, x);
}

c_fn int SSL_CTX_add1_to_CA_list(SSL_CTX * ctx, const X509 * x) {
  return add_ca_name(&ctx->ca_names, x);
}

c_fn int SSL_add_client_CA(SSL * ssl, X509 * x) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return add_ca_name(&sc->client_ca_names, x);
}

c_fn int SSL_CTX_add_client_CA(SSL_CTX * ctx, X509 * x) {
  return add_ca_name(&ctx->client_ca_names, x);
}

c_fn static int xname_cmp(const X509_NAME * a, const X509_NAME * b) {
  unsigned char * abuf = ((void *)0);
  unsigned char * bbuf = ((void *)0);
  int alen;
  int blen;
  int ret;
  alen = i2d_X509_NAME(a, &abuf);
  blen = i2d_X509_NAME(b, &bbuf);
  if (alen < 0 || blen < 0)
    ret = -2;
  else
    if (alen != blen)
      ret = alen - blen;
    else
      ret = memcmp(abuf, bbuf, alen);
  CRYPTO_free(abuf, "ssl/ssl_cert.c", 753);
  CRYPTO_free(bbuf, "ssl/ssl_cert.c", 754);
  return ret;
}

c_fn static int xname_sk_cmp(const X509_NAME *const * a, const X509_NAME *const * b) {
  return xname_cmp(*a, *b);
}

c_fn static unsigned long xname_hash(const X509_NAME * a) {
  return X509_NAME_hash_ex(a, ((void *)0), ((void *)0), ((void *)0));
}

c_fn struct stack_st_X509_NAME * SSL_load_client_CA_file_ex(const char * file, OSSL_LIB_CTX * libctx, const char * propq) {
  BIO * in = BIO_new(BIO_s_file());
  X509 * x = ((void *)0);
  const X509_NAME * cxn = ((void *)0);
  X509_NAME * xn = ((void *)0);
  struct stack_st_X509_NAME * ret = ((void *)0);
  struct lhash_st_X509_NAME * name_hash = lh_X509_NAME_new(xname_hash, xname_cmp);
  OSSL_LIB_CTX * prev_libctx = ((void *)0);
  if (file == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 783, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (name_hash == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 787, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (in == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 791, __func__), ERR_set_error)((20), ((32 | (2 << 18L))), ((void *)0));
    goto err;
  }
  x = X509_new_ex(libctx, propq);
  if (x == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 797, __func__), ERR_set_error)((20), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((int)BIO_ctrl(in, 108, 1 | 2, (char *)(file)) <= 0)
    goto err;
  prev_libctx = OSSL_LIB_CTX_set0_default(libctx);
  for (; ; ) {
    if (PEM_read_bio_X509(in, &x, ((void *)0), ((void *)0)) == ((void *)0))
      break;
    if (ret == ((void *)0)) {
      ret = ((struct stack_st_X509_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_NAME_cmpfunc_thunk), sk_X509_NAME_copyfunc_thunk), sk_X509_NAME_freefunc_thunk));
      if (ret == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 811, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
        goto err;
      }
    }
    if ((cxn = X509_get_subject_name(x)) == ((void *)0))
      goto err;
    xn = X509_NAME_dup(cxn);
    if (xn == ((void *)0))
      goto err;
    if (lh_X509_NAME_retrieve(name_hash, xn) != ((void *)0)) {
      X509_NAME_free(xn);
      xn = ((void *)0);
    } else {
      lh_X509_NAME_insert(name_hash, xn);
      if (!OPENSSL_sk_push(ossl_check_X509_NAME_sk_type(ret), ossl_check_X509_NAME_type(xn)))
        goto err;
    }
  }
  goto done;
  err:
  X509_NAME_free(xn);
  OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(ret), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
  ret = ((void *)0);
  done:
  OSSL_LIB_CTX_set0_default(prev_libctx);
  BIO_free(in);
  X509_free(x);
  lh_X509_NAME_free(name_hash);
  if (ret != ((void *)0))
    ERR_clear_error();
  return ret;
}

c_fn struct stack_st_X509_NAME * SSL_load_client_CA_file(const char * file) {
  return SSL_load_client_CA_file_ex(file, ((void *)0), ((void *)0));
}

c_fn static int add_file_cert_subjects_to_stack(struct stack_st_X509_NAME * stack, const char * file, struct lhash_st_X509_NAME * name_hash) {
  BIO * in;
  X509 * x = ((void *)0);
  const X509_NAME * cxn = ((void *)0);
  X509_NAME * xn = ((void *)0);
  int ret = 1;
  in = BIO_new(BIO_s_file());
  if (in == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 866, __func__), ERR_set_error)((20), ((32 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((int)BIO_ctrl(in, 108, 1 | 2, (char *)(file)) <= 0)
    goto err;
  for (; ; ) {
    if (PEM_read_bio_X509(in, &x, ((void *)0), ((void *)0)) == ((void *)0))
      break;
    if ((cxn = X509_get_subject_name(x)) == ((void *)0))
      goto err;
    xn = X509_NAME_dup(cxn);
    if (xn == ((void *)0))
      goto err;
    if (lh_X509_NAME_retrieve(name_hash, xn) != ((void *)0)) {
      X509_NAME_free(xn);
    } else
      if (!OPENSSL_sk_push(ossl_check_X509_NAME_sk_type(stack), ossl_check_X509_NAME_type(xn))) {
        X509_NAME_free(xn);
        goto err;
      } else {
        lh_X509_NAME_insert(name_hash, xn);
      }
  }
  ERR_clear_error();
  goto done;
  err:
  ret = 0;
  done:
  BIO_free(in);
  X509_free(x);
  return ret;
}

c_fn int SSL_add_file_cert_subjects_to_stack(struct stack_st_X509_NAME * stack, const char * file) {
  X509_NAME * xn = ((void *)0);
  int ret = 1;
  int idx = 0;
  int num = 0;
  struct lhash_st_X509_NAME * name_hash = lh_X509_NAME_new(xname_hash, xname_cmp);
  if (file == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 914, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (name_hash == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 919, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  num = OPENSSL_sk_num(ossl_check_const_X509_NAME_sk_type(stack));
  for (idx = 0; idx < num; idx++) {
    xn = ((X509_NAME *)OPENSSL_sk_value(ossl_check_const_X509_NAME_sk_type(stack), (idx)));
    lh_X509_NAME_insert(name_hash, xn);
  }
  ret = add_file_cert_subjects_to_stack(stack, file, name_hash);
  goto done;
  err:
  ret = 0;
  done:
  lh_X509_NAME_free(name_hash);
  return ret;
}

c_fn int SSL_add_dir_cert_subjects_to_stack(struct stack_st_X509_NAME * stack, const char * dir) {
  OPENSSL_DIR_CTX * d = ((void *)0);
  const char * filename;
  int ret = 0;
  X509_NAME * xn = ((void *)0);
  int idx = 0;
  int num = 0;
  struct lhash_st_X509_NAME * name_hash = lh_X509_NAME_new(xname_hash, xname_cmp);
  if (name_hash == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 957, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  num = OPENSSL_sk_num(ossl_check_const_X509_NAME_sk_type(stack));
  for (idx = 0; idx < num; idx++) {
    xn = ((X509_NAME *)OPENSSL_sk_value(ossl_check_const_X509_NAME_sk_type(stack), (idx)));
    lh_X509_NAME_insert(name_hash, xn);
  }
  while ((filename = OPENSSL_DIR_read(&d, dir))) {
    char buf[1024];
    int r;
    struct stat st;
    r = snprintf(buf, (sizeof((buf))), "%s/%s", dir, filename);
    if (r < 0 || (size_t)r >= (sizeof((buf)))) {
      (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 990, __func__), ERR_set_error)((20), (270), ((void *)0));
      goto err;
    }
    if (!stat(buf, &st) && ((((st.st_mode)) & 61440) == (16384)))
      continue;
    if (!add_file_cert_subjects_to_stack(stack, buf, name_hash))
      goto err;
  }
  if ((*__errno_location())) {
    (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 1003, __func__), ERR_set_error)(2, (*__errno_location()), "calling OPENSSL_dir_read(%s)", dir);
    (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 1005, __func__), ERR_set_error)((20), ((2 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ret = 1;
  err:
  if (d)
    OPENSSL_DIR_end(&d);
  lh_X509_NAME_free(name_hash);
  return ret;
}

c_fn static int add_uris_recursive(struct stack_st_X509_NAME * stack, const char * uri, int depth) {
  int ok = 1;
  OSSL_STORE_CTX * ctx = ((void *)0);
  X509 * x = ((void *)0);
  const X509_NAME * cxn = ((void *)0);
  X509_NAME * xn = ((void *)0);
  OSSL_STORE_INFO * info = ((void *)0);
  if ((ctx = OSSL_STORE_open(uri, ((void *)0), ((void *)0), ((void *)0), ((void *)0))) == ((void *)0))
    goto err;
  while (!OSSL_STORE_eof(ctx) && !OSSL_STORE_error(ctx)) {
    int infotype;
    if ((info = OSSL_STORE_load(ctx)) == ((void *)0))
      continue;
    infotype = OSSL_STORE_INFO_get_type(info);
    if (infotype == 1) {
      if (depth > 0)
        ok = add_uris_recursive(stack, OSSL_STORE_INFO_get0_NAME(info), depth - 1);
    } else
      if (infotype == 5) {
        if ((x = OSSL_STORE_INFO_get0_CERT(info)) == ((void *)0) || (cxn = X509_get_subject_name(x)) == ((void *)0) || (xn = X509_NAME_dup(cxn)) == ((void *)0))
          goto err;
        if (OPENSSL_sk_find(ossl_check_X509_NAME_sk_type(stack), ossl_check_X509_NAME_type(xn)) >= 0) {
          X509_NAME_free(xn);
        } else
          if (!OPENSSL_sk_push(ossl_check_X509_NAME_sk_type(stack), ossl_check_X509_NAME_type(xn))) {
            X509_NAME_free(xn);
            goto err;
          }
      }
    OSSL_STORE_INFO_free(info);
    info = ((void *)0);
  }
  ERR_clear_error();
  goto done;
  err:
  ok = 0;
  OSSL_STORE_INFO_free(info);
  done:
  OSSL_STORE_close(ctx);
  return ok;
}

c_fn int SSL_add_store_cert_subjects_to_stack(struct stack_st_X509_NAME * stack, const char * store) {
  int (*oldcmp)(const X509_NAME *const *, const X509_NAME *const *) = ((sk_X509_NAME_compfunc)OPENSSL_sk_set_cmp_func(ossl_check_X509_NAME_sk_type(stack), ossl_check_X509_NAME_compfunc_type(xname_sk_cmp)));
  int ret = add_uris_recursive(stack, store, 1);
  (void)((sk_X509_NAME_compfunc)OPENSSL_sk_set_cmp_func(ossl_check_X509_NAME_sk_type(stack), ossl_check_X509_NAME_compfunc_type(oldcmp)));
  return ret;
}

c_fn int ssl_build_cert_chain(SSL_CONNECTION * s, SSL_CTX * ctx, int flags) {
  CERT * c = s != ((void *)0) ? s->cert : ctx->cert;
  CERT_PKEY * cpk = c->key;
  X509_STORE * chain_store = ((void *)0);
  X509_STORE_CTX * xs_ctx = ((void *)0);
  struct stack_st_X509 * chain = ((void *)0);
  struct stack_st_X509 * untrusted = ((void *)0);
  X509 * x;
  SSL_CTX * real_ctx = (s == ((void *)0)) ? ctx : ((s)->ssl.ctx);
  int i;
  int rv = 0;
  if (cpk->x509 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 1101, __func__), ERR_set_error)((20), (179), ((void *)0));
    goto err;
  }
  if (flags & 4) {
    chain_store = X509_STORE_new();
    if (chain_store == ((void *)0))
      goto err;
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(cpk->chain)); i++) {
      x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(cpk->chain), (i)));
      if (!X509_STORE_add_cert(chain_store, x))
        goto err;
    }
    if (!X509_STORE_add_cert(chain_store, cpk->x509))
      goto err;
  } else {
    if (c->chain_store != ((void *)0))
      chain_store = c->chain_store;
    else
      chain_store = real_ctx->cert_store;
    if (flags & 1)
      untrusted = cpk->chain;
  }
  xs_ctx = X509_STORE_CTX_new_ex(real_ctx->libctx, real_ctx->propq);
  if (xs_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 1129, __func__), ERR_set_error)((20), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!X509_STORE_CTX_init(xs_ctx, chain_store, cpk->x509, untrusted)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 1133, __func__), ERR_set_error)((20), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  X509_STORE_CTX_set_flags(xs_ctx, c->cert_flags & 196608);
  i = X509_verify_cert(xs_ctx);
  if (i <= 0 && flags & 8) {
    if (flags & 16)
      ERR_clear_error();
    i = 1;
    rv = 2;
  }
  if (i > 0)
    chain = X509_STORE_CTX_get1_chain(xs_ctx);
  if (i <= 0) {
    i = X509_STORE_CTX_get_error(xs_ctx);
    (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 1151, __func__), ERR_set_error)(20, 134, "Verify error:%s", X509_verify_cert_error_string(i));
    goto err;
  }
  x = ((X509 *)OPENSSL_sk_shift(ossl_check_X509_sk_type(chain)));
  X509_free(x);
  if (flags & 2) {
    if (OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)) > 0) {
      x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)) - 1)));
      if (X509_get_extension_flags(x) & 8192) {
        x = ((X509 *)OPENSSL_sk_pop(ossl_check_X509_sk_type(chain)));
        X509_free(x);
      }
    }
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)); i++) {
    x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (i)));
    rv = ssl_security_cert(s, ctx, x, 0);
    if (rv != 1) {
      (ERR_new(), ERR_set_debug("ssl/ssl_cert.c", 1177, __func__), ERR_set_error)((20), (rv), ((void *)0));
      OSSL_STACK_OF_X509_free(chain);
      rv = 0;
      goto err;
    }
  }
  OSSL_STACK_OF_X509_free(cpk->chain);
  cpk->chain = chain;
  if (rv == 0)
    rv = 1;
  err:
  if (flags & 4)
    X509_STORE_free(chain_store);
  X509_STORE_CTX_free(xs_ctx);
  return rv;
}

c_fn int ssl_cert_set_cert_store(CERT * c, X509_STORE * store, int chain, int ref) {
  X509_STORE * * pstore;
  if (ref && store && !X509_STORE_up_ref(store))
    return 0;
  if (chain)
    pstore = &c->chain_store;
  else
    pstore = &c->verify_store;
  X509_STORE_free(*pstore);
  *pstore = store;
  return 1;
}

c_fn int ssl_cert_get_cert_store(CERT * c, X509_STORE * * pstore, int chain) {
  *pstore = (chain ? c->chain_store : c->verify_store);
  return 1;
}

c_fn int ssl_get_security_level_bits(const SSL * s, const SSL_CTX * ctx, int * levelp) {
  int level;
  static const int minbits_table[6] = { 0, 80, 112, 128, 192, 256 };
  if (ctx != ((void *)0))
    level = SSL_CTX_get_security_level(ctx);
  else
    level = SSL_get_security_level(s);
  if (level > 5)
    level = 5;
  else
    if (level < 0)
      level = 0;
  if (levelp != ((void *)0))
    *levelp = level;
  return minbits_table[level];
}

c_fn static int ssl_security_default_callback(const SSL * s, const SSL_CTX * ctx, int op, int bits, int nid, void * other, void * ex) {
  int level;
  int minbits;
  int pfs_mask;
  int minversion;
  const SSL_CONNECTION * sc;
  const int version1_3 = SSL_is_dtls(s) ? 65276 : 772;
  const int version1_2 = SSL_is_dtls(s) ? 65277 : 771;
  minbits = ssl_get_security_level_bits(s, ctx, &level);
  if (level == 0) {
    if (op == (7 | (4 << 16)) && bits < 80)
      return 0;
    return 1;
  }
  switch (op) {
  case (1 | (1 << 16)):
  case (2 | (1 << 16)):
  case (3 | (1 << 16)):
    {
      const SSL_CIPHER * c = other;
      if (bits < minbits)
        return 0;
      if (c->algorithm_auth & 4U)
        return 0;
      if (c->algorithm_mac & 1U)
        return 0;
      if (minbits > 160 && c->algorithm_mac & 2U)
        return 0;
      pfs_mask = 2U | 4U | 256U | 128U;
      minversion = SSL_is_dtls(s) ? c->min_dtls : c->min_tls;
      if (level >= 3 && minversion != version1_3 && !(c->algorithm_mkey & pfs_mask))
        return 0;
      break;
    }
  case (9 | 0):
    if ((sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))))) == ((void *)0))
      return 0;
  if (ssl_version_cmp(sc, nid, version1_2) < 0 && level > 0)
    return 0;
  break;
  case (15 | 0):
    if (level >= 2)
      return 0;
  break;
  case (10 | 0):
    if (level >= 3)
      return 0;
  break;
  default:
    if (bits < minbits)
      return 0;
  }
  return 1;
}

c_fn int ssl_security(const SSL_CONNECTION * s, int op, int bits, int nid, void * other) {
  return s->cert->sec_cb(((s)->user_ssl), ((void *)0), op, bits, nid, other, s->cert->sec_ex);
}

c_fn int ssl_ctx_security(const SSL_CTX * ctx, int op, int bits, int nid, void * other) {
  return ctx->cert->sec_cb(((void *)0), ctx, op, bits, nid, other, ctx->cert->sec_ex);
}

c_fn int ssl_cert_lookup_by_nid(int nid, size_t * pidx, SSL_CTX * ctx) {
  size_t i;
  for (i = 0; i < ((sizeof((ssl_cert_info))) / (sizeof(((ssl_cert_info)[0])))); i++) {
    if (ssl_cert_info[i].pkey_nid == nid) {
      *pidx = i;
      return 1;
    }
  }
  for (i = 0; i < ctx->sigalg_list_len; i++) {
    if (ctx->ssl_cert_info[i].pkey_nid == nid) {
      *pidx = 9 + i;
      return 1;
    }
  }
  return 0;
}

c_fn const SSL_CERT_LOOKUP * ssl_cert_lookup_by_pkey(const EVP_PKEY * pk, size_t * pidx, SSL_CTX * ctx) {
  size_t i;
  for (i = 0; i < ((sizeof((ssl_cert_info))) / (sizeof(((ssl_cert_info)[0])))); i++) {
    const SSL_CERT_LOOKUP * tmp_lu = &ssl_cert_info[i];
    if (EVP_PKEY_is_a(pk, OBJ_nid2sn(tmp_lu->pkey_nid)) || EVP_PKEY_is_a(pk, OBJ_nid2ln(tmp_lu->pkey_nid))) {
      if (pidx != ((void *)0))
        *pidx = i;
      return tmp_lu;
    }
  }
  for (i = 0; i < ctx->sigalg_list_len; i++) {
    SSL_CERT_LOOKUP * tmp_lu = &(ctx->ssl_cert_info[i]);
    if (EVP_PKEY_is_a(pk, OBJ_nid2sn(tmp_lu->pkey_nid)) || EVP_PKEY_is_a(pk, OBJ_nid2ln(tmp_lu->pkey_nid))) {
      if (pidx != ((void *)0))
        *pidx = 9 + i;
      return &ctx->ssl_cert_info[i];
    }
  }
  return ((void *)0);
}

c_fn const SSL_CERT_LOOKUP * ssl_cert_lookup_by_idx(size_t idx, SSL_CTX * ctx) {
  if (idx >= (((sizeof((ssl_cert_info))) / (sizeof(((ssl_cert_info)[0])))) + ctx->sigalg_list_len))
    return ((void *)0);
  else
    if (idx >= (((sizeof((ssl_cert_info))) / (sizeof(((ssl_cert_info)[0]))))))
      return &(ctx->ssl_cert_info[idx - 9]);
  return &ssl_cert_info[idx];
}

c_tu_end sourceTU

end OpenSSL.Ssl.SslCert
