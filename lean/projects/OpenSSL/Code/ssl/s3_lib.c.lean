import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.S3Lib

open C99

c_tu_begin sourceTU "ssl/s3_lib.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_typedef int (*__compar_fn_t)(const void *, const void *);

c_pp "extern void qsort(void *, size_t, size_t, __compar_fn_t) __attribute__((nonnull(1, 4)));"
c_proto extern void qsort(void * __base, size_t __nmemb, size_t __size, __compar_fn_t __compar);

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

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

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_fwd struct stack_st_OPENSSL_CSTRING;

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

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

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

c_fwd struct ssl_st;

c_typedef struct ssl_st SSL;

c_fwd struct ssl_ctx_st;

c_typedef struct ssl_ctx_st SSL_CTX;

c_fwd struct comp_method_st;

c_typedef struct comp_method_st COMP_METHOD;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ocsp_response_st;

c_typedef struct ocsp_response_st OCSP_RESPONSE;

c_fwd struct ctlog_store_st;

c_typedef struct ctlog_store_st CTLOG_STORE;

c_fwd struct ct_policy_eval_ctx_st;

c_typedef struct ct_policy_eval_ctx_st CT_POLICY_EVAL_CTX;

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

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_proto int EVP_PKEY_CTX_set_dh_pad(EVP_PKEY_CTX * ctx, int pad);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int EVP_MD_is_a(const EVP_MD * md, const char * name);

c_proto int EVP_PKEY_is_a(const EVP_PKEY * pkey, const char * name);

c_proto int EVP_PKEY_up_ref(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_name(OSSL_LIB_CTX * libctx, const char * name, const char * propquery);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_derive_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_derive_set_peer(EVP_PKEY_CTX * ctx, EVP_PKEY * peer);

c_proto int EVP_PKEY_derive(EVP_PKEY_CTX * ctx, unsigned char * key, size_t * keylen);

c_proto int EVP_PKEY_encapsulate_init(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params);

c_proto int EVP_PKEY_encapsulate(EVP_PKEY_CTX * ctx, unsigned char * wrappedkey, size_t * wrappedkeylen, unsigned char * genkey, size_t * genkeylen);

c_proto int EVP_PKEY_decapsulate_init(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params);

c_proto int EVP_PKEY_decapsulate(EVP_PKEY_CTX * ctx, unsigned char * unwrapped, size_t * unwrappedlen, const unsigned char * wrapped, size_t wrappedlen);

c_proto int EVP_PKEY_paramgen_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_paramgen(EVP_PKEY_CTX * ctx, EVP_PKEY * * ppkey);

c_proto int EVP_PKEY_keygen_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_keygen(EVP_PKEY_CTX * ctx, EVP_PKEY * * ppkey);

c_proto int EVP_PKEY_CTX_set_group_name(EVP_PKEY_CTX * ctx, const char * name);

c_fwd struct stack_st_X509_NAME;

c_typedef void (*sk_X509_NAME_freefunc)(X509_NAME *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_NAME_sk_type(struct stack_st_X509_NAME * sk) {
  return (OPENSSL_STACK *)sk;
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
c_fn static inline OPENSSL_STACK * ossl_check_X509_sk_type(struct stack_st_X509 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_X509_EXTENSION;

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_fwd struct stack_st_OCSP_RESPONSE;

c_typedef int (*sk_OCSP_RESPONSE_compfunc)(const OCSP_RESPONSE *const *, const OCSP_RESPONSE *const *);

c_typedef void (*sk_OCSP_RESPONSE_freefunc)(OCSP_RESPONSE *);

c_typedef OCSP_RESPONSE * (*sk_OCSP_RESPONSE_copyfunc)(const OCSP_RESPONSE *);

c_fn static inline void sk_OCSP_RESPONSE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OCSP_RESPONSE_freefunc freefunc = (sk_OCSP_RESPONSE_freefunc)freefunc_arg;
  freefunc((OCSP_RESPONSE *)ptr);
}

c_fn static inline void * sk_OCSP_RESPONSE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OCSP_RESPONSE_copyfunc copyfunc = (sk_OCSP_RESPONSE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OCSP_RESPONSE *)ptr);
}

c_fn static inline int sk_OCSP_RESPONSE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OCSP_RESPONSE *const *, const OCSP_RESPONSE *const *) = (int (*)(const OCSP_RESPONSE *const *, const OCSP_RESPONSE *const *))(cmp);
  const OCSP_RESPONSE *const * at = (const OCSP_RESPONSE *const *)a;
  const OCSP_RESPONSE *const * bt = (const OCSP_RESPONSE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OCSP_RESPONSE_num(const struct stack_st_OCSP_RESPONSE * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OCSP_RESPONSE * sk_OCSP_RESPONSE_value(const struct stack_st_OCSP_RESPONSE * sk, int idx) {
  return (OCSP_RESPONSE *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OCSP_RESPONSE * sk_OCSP_RESPONSE_new_reserve(sk_OCSP_RESPONSE_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OCSP_RESPONSE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OCSP_RESPONSE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OCSP_RESPONSE_copyfunc_thunk);
  return (struct stack_st_OCSP_RESPONSE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OCSP_RESPONSE_push(struct stack_st_OCSP_RESPONSE * sk, OCSP_RESPONSE * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OCSP_RESPONSE_pop_free(struct stack_st_OCSP_RESPONSE * sk, sk_OCSP_RESPONSE_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OCSP_RESPONSE_freefunc_thunk;
  sk = (struct stack_st_OCSP_RESPONSE *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_proto extern void X509_NAME_free(X509_NAME * a);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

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

c_typedef int (*sk_SSL_CIPHER_compfunc)(const SSL_CIPHER *const *, const SSL_CIPHER *const *);

c_typedef void (*sk_SSL_CIPHER_freefunc)(SSL_CIPHER *);

c_typedef SSL_CIPHER * (*sk_SSL_CIPHER_copyfunc)(const SSL_CIPHER *);

c_fn static inline void sk_SSL_CIPHER_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_SSL_CIPHER_freefunc freefunc = (sk_SSL_CIPHER_freefunc)freefunc_arg;
  freefunc((SSL_CIPHER *)ptr);
}

c_fn static inline void * sk_SSL_CIPHER_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_SSL_CIPHER_copyfunc copyfunc = (sk_SSL_CIPHER_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const SSL_CIPHER *)ptr);
}

c_fn static inline int sk_SSL_CIPHER_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const SSL_CIPHER *const *, const SSL_CIPHER *const *) = (int (*)(const SSL_CIPHER *const *, const SSL_CIPHER *const *))(cmp);
  const SSL_CIPHER *const * at = (const SSL_CIPHER *const *)a;
  const SSL_CIPHER *const * bt = (const SSL_CIPHER *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline const SSL_CIPHER * ossl_check_SSL_CIPHER_type(const SSL_CIPHER * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SSL_CIPHER_sk_type(const struct stack_st_SSL_CIPHER * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_SSL_CIPHER_sk_type(struct stack_st_SSL_CIPHER * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_SSL_CIPHER_compfunc_type(sk_SSL_CIPHER_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_typedef enum { TLS_ST_BEFORE, TLS_ST_OK, DTLS_ST_CR_HELLO_VERIFY_REQUEST, TLS_ST_CR_SRVR_HELLO, TLS_ST_CR_CERT, TLS_ST_CR_COMP_CERT, TLS_ST_CR_CERT_STATUS, TLS_ST_CR_KEY_EXCH, TLS_ST_CR_CERT_REQ, TLS_ST_CR_SRVR_DONE, TLS_ST_CR_SESSION_TICKET, TLS_ST_CR_CHANGE, TLS_ST_CR_FINISHED, TLS_ST_CW_CLNT_HELLO, TLS_ST_CW_CERT, TLS_ST_CW_COMP_CERT, TLS_ST_CW_KEY_EXCH, TLS_ST_CW_CERT_VRFY, TLS_ST_CW_CHANGE, TLS_ST_CW_NEXT_PROTO, TLS_ST_CW_FINISHED, TLS_ST_SW_HELLO_REQ, TLS_ST_SR_CLNT_HELLO, DTLS_ST_SW_HELLO_VERIFY_REQUEST, TLS_ST_SW_SRVR_HELLO, TLS_ST_SW_CERT, TLS_ST_SW_COMP_CERT, TLS_ST_SW_KEY_EXCH, TLS_ST_SW_CERT_REQ, TLS_ST_SW_SRVR_DONE, TLS_ST_SR_CERT, TLS_ST_SR_COMP_CERT, TLS_ST_SR_KEY_EXCH, TLS_ST_SR_CERT_VRFY, TLS_ST_SR_NEXT_PROTO, TLS_ST_SR_CHANGE, TLS_ST_SR_FINISHED, TLS_ST_SW_SESSION_TICKET, TLS_ST_SW_CERT_STATUS, TLS_ST_SW_CHANGE, TLS_ST_SW_FINISHED, TLS_ST_SW_ENCRYPTED_EXTENSIONS, TLS_ST_CR_ENCRYPTED_EXTENSIONS, TLS_ST_CR_CERT_VRFY, TLS_ST_SW_CERT_VRFY, TLS_ST_CR_HELLO_REQ, TLS_ST_SW_KEY_UPDATE, TLS_ST_CW_KEY_UPDATE, TLS_ST_SR_KEY_UPDATE, TLS_ST_CR_KEY_UPDATE, TLS_ST_EARLY_DATA, TLS_ST_PENDING_EARLY_DATA_END, TLS_ST_CW_END_OF_EARLY_DATA, TLS_ST_SR_END_OF_EARLY_DATA, TLS_ST_CR_ACK, TLS_ST_CW_ACK, TLS_ST_SR_ACK, TLS_ST_SW_ACK } OSSL_HANDSHAKE_STATE;

c_proto int SSL_in_init(const SSL * s);

c_proto int SSL_in_before(const SSL * s);

c_proto int SSL_set0_tmp_dh_pkey(SSL * s, EVP_PKEY * dhpkey);

c_proto int SSL_CTX_set0_tmp_dh_pkey(SSL_CTX * ctx, EVP_PKEY * dhpkey);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_typedef int (*ssl_ct_validation_cb)(const CT_POLICY_EVAL_CTX *, const struct stack_st_SCT *, void *);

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

c_proto void ossl_statem_set_renegotiate(SSL_CONNECTION * s);

c_proto void ossl_statem_fatal(SSL_CONNECTION * s, int al, int reason, const char * fmt, ...);

c_proto void ossl_statem_set_in_handshake(SSL_CONNECTION * s, int inhand);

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

c_pp "__attribute__((unused))"
c_fn static inline WPACKET_SUB * wpacket_sub_new(WPACKET * pkt) {
  WPACKET_SUB * sub;
  uint32_t idx;
  if (pkt->nsubs != 0) {
    idx = __builtin_ffs(pkt->nsubs) - 1;
    pkt->nsubs &= (~(1 << idx));
    sub = &pkt->inline_subs[idx];
    memset(sub, 0, (sizeof((*sub))));
    sub->flags = 8;
  } else {
    sub = CRYPTO_zalloc((sizeof((*sub))), "include/internal/packet_inline.h", 143);
    if (sub == ((void *)0))
      return ((void *)0);
  }
  return sub;
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * WPACKET_get_curr_int(WPACKET * pkt) {
  unsigned char * buf = (((pkt)->staticbuf != ((void *)0)) ? (pkt)->staticbuf : ((pkt)->buf != ((void *)0) ? (unsigned char *)(pkt)->buf->data : ((void *)0)));
  if (buf == ((void *)0))
    return ((void *)0);
  if (pkt->endfirst)
    return buf + pkt->maxsize - pkt->curr;
  return buf + pkt->curr;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_reserve_bytes_int(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  if (!__builtin_expect(!!((pkt->subs != ((void *)0) && len != 0) != 0), 1))
    return 0;
  if (pkt->maxsize - pkt->written < len)
    return 0;
  if (pkt->buf != ((void *)0) && (pkt->buf->length - pkt->written < len)) {
    size_t newlen;
    size_t reflen;
    reflen = (len > pkt->buf->length) ? len : pkt->buf->length;
    if (reflen > (18446744073709551615UL) / 2) {
      newlen = (18446744073709551615UL);
    } else {
      newlen = reflen * 2;
      if (newlen < 256)
        newlen = 256;
    }
    if (BUF_MEM_grow(pkt->buf, newlen) == 0)
      return 0;
  }
  if (allocbytes != ((void *)0)) {
    *allocbytes = WPACKET_get_curr_int(pkt);
    if (pkt->endfirst && *allocbytes != ((void *)0))
      *allocbytes -= len;
  }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_allocate_bytes_int(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  if (!WPACKET_reserve_bytes_int(pkt, len, allocbytes))
    return 0;
  pkt->written += len;
  pkt->curr += len;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_start_sub_packet_at_offset_len___int(WPACKET * pkt, size_t lenbytes, size_t offset) {
  WPACKET_SUB * sub;
  unsigned char * lenchars;
  if (!__builtin_expect(!!((pkt->subs != ((void *)0)) != 0), 1))
    return 0;
  if (lenbytes > 0 && pkt->endfirst)
    return 0;
  if ((sub = wpacket_sub_new(pkt)) == ((void *)0))
    return 0;
  sub->parent = pkt->subs;
  pkt->subs = sub;
  sub->pwritten = pkt->written + lenbytes + offset;
  sub->lenbytes = lenbytes;
  if (lenbytes == 0) {
    sub->packet_len = 0;
    return 1;
  }
  sub->packet_len = pkt->written;
  if (!WPACKET_allocate_bytes_int(pkt, lenbytes, &lenchars) || (offset > 0 && !WPACKET_allocate_bytes_int(pkt, offset, &lenchars)))
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_start_sub_packet_len___int(WPACKET * pkt, size_t lenbytes) {
  return WPACKET_start_sub_packet_at_offset_len___int(pkt, lenbytes, 0);
}

c_pp "__attribute__((unused))"
c_fn static inline int put_value(unsigned char * data, uint64_t value, size_t len) {
  if (data == ((void *)0))
    return 1;
  for (data += len - 1; len > 0; len.-) {
    *data = (unsigned char)(value & 255);
    data.-;
    value >>= 8;
  }
  if (value > 0)
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_put_bytes___int(WPACKET * pkt, uint64_t val, size_t size) {
  unsigned char * data;
  if (!__builtin_expect(!!((size <= (sizeof(uint64_t))) != 0), 1) || !WPACKET_allocate_bytes_int(pkt, size, &data) || !put_value(data, val, size))
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_memcpy_int(WPACKET * pkt, const void * src, size_t len) {
  unsigned char * dest;
  if (len == 0)
    return 1;
  if (!WPACKET_allocate_bytes_int(pkt, len, &dest))
    return 0;
  if (dest != ((void *)0))
    memcpy(dest, src, len);
  return 1;
}

c_typedef struct {
  const unsigned char * curr;
  const unsigned char * msgstart;
  size_t remaining;
} PACKET;

c_fn static inline int WPACKET_start_sub_packet_len__(WPACKET * pkt, size_t lenbytes) {
  return WPACKET_start_sub_packet_len___int(pkt, lenbytes);
}

c_fn static inline int WPACKET_put_bytes__(WPACKET * pkt, uint64_t val, size_t bytes) {
  return WPACKET_put_bytes___int(pkt, val, bytes);
}

c_fn static inline int WPACKET_memcpy(WPACKET * pkt, const void * src, size_t len) {
  return WPACKET_memcpy_int(pkt, src, len);
}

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

c_proto int RECORD_LAYER_read_pending(const RECORD_LAYER * rl);

c_proto int RECORD_LAYER_write_pending(const RECORD_LAYER * rl);

c_fwd struct quic_tls_st;

c_typedef struct quic_tls_st QUIC_TLS;

c_proto void ossl_quic_tls_free(QUIC_TLS * qtls);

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

c_global extern const unsigned char tls11downgrade[8];

c_global extern const unsigned char tls12downgrade[8];

c_fn static inline int ssl_has_cert_type(const SSL_CONNECTION * sc, unsigned char ct) {
  unsigned char * ptr;
  size_t len;
  if (sc->server) {
    ptr = sc->server_cert_type;
    len = sc->server_cert_type_len;
  } else {
    ptr = sc->client_cert_type;
    len = sc->client_cert_type_len;
  }
  if (ptr == ((void *)0))
    return 0;
  return memchr(ptr, ct, len) != ((void *)0);
}

c_fn static inline int ssl_has_cert(const SSL_CONNECTION * s, int idx) {
  if (idx < 0 || idx >= (int)s->ssl_pkey_num)
    return 0;
  if (ssl_has_cert_type(s, 2))
    return s->cert->pkeys[idx].privatekey != ((void *)0);
  return s->cert->pkeys[idx].x509 != ((void *)0) && s->cert->pkeys[idx].privatekey != ((void *)0);
}

c_proto SSL_CIPHER * OBJ_bsearch_ssl_cipher_id(SSL_CIPHER * key, const SSL_CIPHER * base, int num);

c_proto int ssl_cert_set0_chain(SSL_CONNECTION * s, SSL_CTX * ctx, struct stack_st_X509 * chain);

c_proto int ssl_cert_set1_chain(SSL_CONNECTION * s, SSL_CTX * ctx, struct stack_st_X509 * chain);

c_proto int ssl_cert_add0_chain_cert(SSL_CONNECTION * s, SSL_CTX * ctx, X509 * x);

c_proto int ssl_cert_add1_chain_cert(SSL_CONNECTION * s, SSL_CTX * ctx, X509 * x);

c_proto int ssl_cert_select_current(CERT * c, X509 * x);

c_proto int ssl_cert_set_current(CERT * c, long arg);

c_proto int ssl_build_cert_chain(SSL_CONNECTION * s, SSL_CTX * ctx, int flags);

c_proto int ssl_cert_set_cert_store(CERT * c, X509_STORE * store, int chain, int ref);

c_proto int ssl_cert_get_cert_store(CERT * c, X509_STORE * * pstore, int chain);

c_proto int ssl_security(const SSL_CONNECTION * s, int op, int bits, int nid, void * other);

c_proto void ssl_set_masks(SSL_CONNECTION * s);

c_proto int ssl_generate_master_secret(SSL_CONNECTION * s, unsigned char * pms, size_t pmslen, int free_pms);

c_proto int ssl_gensecret(SSL_CONNECTION * s, unsigned char * pms, size_t pmslen);

c_proto EVP_PKEY * ssl_dh_to_pkey(DH * dh);

c_proto int ssl_set_tmp_ecdh_groups(uint16_t * * pext, size_t * pextlen, uint16_t * * ksext, size_t * ksextlen, size_t * * tplext, size_t * tplextlen, void * key);

c_proto const SSL_CIPHER * ssl3_get_cipher_by_id(uint32_t id);

c_proto void ssl3_cleanup_key_block(SSL_CONNECTION * s);

c_proto int ssl3_do_write(SSL_CONNECTION * s, uint8_t type);

c_proto int ssl3_send_alert(SSL_CONNECTION * s, int level, int desc);

c_proto int ssl3_renegotiate_check(SSL * ssl, int initok);

c_proto void ssl3_free_digest_list(SSL_CONNECTION * s);

c_proto int ssl_version_cmp(const SSL_CONNECTION * s, int versiona, int versionb);

c_proto int ssl_free_wbio_buffer(SSL_CONNECTION * s);

c_proto int tls13_generate_secret(SSL_CONNECTION * s, const EVP_MD * md, const unsigned char * prevsecret, const unsigned char * insecret, size_t insecretlen, unsigned char * outsecret);

c_proto int tls13_generate_handshake_secret(SSL_CONNECTION * s, const unsigned char * insecret, size_t insecretlen);

c_proto const TLS_GROUP_INFO * tls1_group_id_lookup(SSL_CTX * ctx, uint16_t curve_id);

c_proto const char * tls1_group_id2name(SSL_CTX * ctx, uint16_t group_id);

c_proto int tls1_group_id2nid(uint16_t group_id, int include_unknown);

c_proto uint16_t tls1_nid2group_id(int nid);

c_proto int tls1_get0_implemented_groups(int min_proto_version, int max_proto_version, TLS_GROUP_INFO * grps, size_t num, long all, struct stack_st_OPENSSL_CSTRING * out);

c_proto uint16_t tls1_shared_group(SSL_CONNECTION * s, int nmatch, int groups);

c_proto int tls1_set_groups(uint16_t * * grpext, size_t * grpextlen, uint16_t * * ksext, size_t * ksextlen, size_t * * tplext, size_t * tplextlen, int * curves, size_t ncurves);

c_proto int tls1_set_groups_list(SSL_CTX * ctx, uint16_t * * grpext, size_t * grpextlen, uint16_t * * ksext, size_t * ksextlen, size_t * * tplext, size_t * tplextlen, const char * str);

c_proto int tls1_check_ffdhe_tmp_key(SSL_CONNECTION * s, unsigned long id);

c_proto int tls1_check_ec_tmp_key(SSL_CONNECTION * s, unsigned long id);

c_proto void ssl_set_sig_mask(uint32_t * pmask_a, SSL_CONNECTION * s, int op);

c_proto int tls1_set_sigalgs_list(SSL_CTX * ctx, CERT * c, const char * str, int client);

c_proto int tls1_set_sigalgs(CERT * c, const int * salg, size_t salglen, int client);

c_proto void tls1_set_cert_validity(SSL_CONNECTION * s);

c_proto const EVP_MD * ssl_md(SSL_CTX * ctx, int idx);

c_proto const EVP_MD * ssl_handshake_md(SSL_CONNECTION * s);

c_proto void ssl_evp_cipher_free(const EVP_CIPHER * cipher);

c_proto void ssl_evp_md_free(const EVP_MD * md);

c_proto int ssl_srp_ctx_free_intern(SSL_CONNECTION * s);

c_proto int ssl_srp_ctx_init_intern(SSL_CONNECTION * s);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto struct ssl_connection_st * ossl_quic_obj_get0_handshake_layer(QUIC_OBJ * obj);

c_fwd struct stack_st_OCSP_RESPID;

c_proto extern void OCSP_RESPONSE_free(OCSP_RESPONSE * a);

c_proto extern OCSP_RESPONSE * d2i_OCSP_RESPONSE(OCSP_RESPONSE * * a, const unsigned char * * in, long len);

c_proto extern int i2d_OCSP_RESPONSE(const OCSP_RESPONSE * a, unsigned char * * out);

c_global const unsigned char tls11downgrade[8] = { 68, 79, 87, 78, 71, 82, 68, 0 };

c_global const unsigned char tls12downgrade[8] = { 68, 79, 87, 78, 71, 82, 68, 1 };

c_global static SSL_CIPHER tls13_ciphers[9] = {
  {
    1, "TLS_AES_128_GCM_SHA256", "TLS_AES_128_GCM_SHA256", 50336513, 0U, 0U, (1U << 10), 64U,
    772, 772, 65276, 65276, 8U, 4 | 262144U, 128, 128
  }, {
    1, "TLS_AES_256_GCM_SHA384", "TLS_AES_256_GCM_SHA384", 50336514, 0U, 0U, (1U << 11), 64U,
    772, 772, 65276, 65276, 8U, 5 | 262144U, 256, 256
  }, {
    1, "TLS_CHACHA20_POLY1305_SHA256", "TLS_CHACHA20_POLY1305_SHA256", 50336515, 0U, 0U, (1U << 17), 64U,
    772, 772, 65276, 65276, 8U, 4 | 262144U, 256, 256
  }, {
    1, "TLS_AES_128_CCM_SHA256", "TLS_AES_128_CCM_SHA256", 50336516, 0U, 0U, (1U << 12), 64U,
    772, 772, 65276, 65276, 32U | 8U, 4, 128, 128
  }, {
    1, "TLS_AES_128_CCM_8_SHA256", "TLS_AES_128_CCM_8_SHA256", 50336517, 0U, 0U, (1U << 14), 64U,
    772, 772, 0, 0, 32U | 4U, 4, 64, 128
  }, {
    1, "TLS_SHA256_SHA256", "TLS_SHA256_SHA256", 50380980, 0U, 0U, (1U << 3), 16U,
    772, 772, 65276, 65276, 32U | 1U, 4, 0, 256
  }, {
    1, "TLS_SHA384_SHA384", "TLS_SHA384_SHA384", 50380981, 0U, 0U, (1U << 3), 32U,
    772, 772, 65276, 65276, 32U | 1U, 5, 0, 384
  }, {
    1, "TLS_SM4_GCM_SM3", "TLS_SM4_GCM_SM3", 50331846, 0U, 0U, (1U << 22), 64U,
    772, 772, 65276, 65276, 32U | 8U, 14, 128, 128
  },
  {
    1, "TLS_SM4_CCM_SM3", "TLS_SM4_CCM_SM3", 50331847, 0U, 0U, (1U << 23), 64U,
    772, 772, 65276, 65276, 32U | 8U, 14, 128, 128
  }
};

c_global static SSL_CIPHER ssl3_ciphers[167] = {
  {
    1, "NULL-MD5", "TLS_RSA_WITH_NULL_MD5", 50331649, 1U, 1U, (1U << 3), 1U,
    768, 771, 256, 65277, 1U, 9 | (9 << 8), 0, 0
  }, {
    1, "NULL-SHA", "TLS_RSA_WITH_NULL_SHA", 50331650, 1U, 1U, (1U << 3), 2U,
    768, 771, 256, 65277, 1U, 9 | (9 << 8), 0, 0
  }, {
    1, "AES128-SHA", "TLS_RSA_WITH_AES_128_CBC_SHA", 50331695, 1U, 1U, (1U << 4), 2U,
    768, 771, 256, 65277, 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "DHE-DSS-AES128-SHA", "TLS_DHE_DSS_WITH_AES_128_CBC_SHA", 50331698, 2U, 2U, (1U << 4), 2U,
    768, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "DHE-RSA-AES128-SHA", "TLS_DHE_RSA_WITH_AES_128_CBC_SHA", 50331699, 2U, 1U, (1U << 4), 2U,
    768, 771, 256, 65277, 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "ADH-AES128-SHA", "TLS_DH_anon_WITH_AES_128_CBC_SHA", 50331700, 2U, 4U, (1U << 4), 2U,
    768, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "AES256-SHA", "TLS_RSA_WITH_AES_256_CBC_SHA", 50331701, 1U, 1U, (1U << 5), 2U,
    768, 771, 256, 65277, 8U, 9 | (9 << 8), 256, 256
  }, {
    1, "DHE-DSS-AES256-SHA", "TLS_DHE_DSS_WITH_AES_256_CBC_SHA", 50331704, 2U, 2U, (1U << 5), 2U,
    768, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 256, 256
  },
  {
    1, "DHE-RSA-AES256-SHA", "TLS_DHE_RSA_WITH_AES_256_CBC_SHA", 50331705, 2U, 1U, (1U << 5), 2U,
    768, 771, 256, 65277, 8U, 9 | (9 << 8), 256, 256
  }, {
    1, "ADH-AES256-SHA", "TLS_DH_anon_WITH_AES_256_CBC_SHA", 50331706, 2U, 4U, (1U << 5), 2U,
    768, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 256, 256
  }, {
    1, "NULL-SHA256", "TLS_RSA_WITH_NULL_SHA256", 50331707, 1U, 1U, (1U << 3), 16U,
    771, 771, 65277, 65277, 1U, 9 | (9 << 8), 0, 0
  }, {
    1, "AES128-SHA256", "TLS_RSA_WITH_AES_128_CBC_SHA256", 50331708, 1U, 1U, (1U << 4), 16U,
    771, 771, 65277, 65277, 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "AES256-SHA256", "TLS_RSA_WITH_AES_256_CBC_SHA256", 50331709, 1U, 1U, (1U << 5), 16U,
    771, 771, 65277, 65277, 8U, 9 | (9 << 8), 256, 256
  }, {
    1, "DHE-DSS-AES128-SHA256", "TLS_DHE_DSS_WITH_AES_128_CBC_SHA256", 50331712, 2U, 2U, (1U << 4), 16U,
    771, 771, 65277, 65277, 32U | 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "DHE-RSA-AES128-SHA256", "TLS_DHE_RSA_WITH_AES_128_CBC_SHA256", 50331751, 2U, 1U, (1U << 4), 16U,
    771, 771, 65277, 65277, 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "DHE-DSS-AES256-SHA256", "TLS_DHE_DSS_WITH_AES_256_CBC_SHA256", 50331754, 2U, 2U, (1U << 5), 16U,
    771, 771, 65277, 65277, 32U | 8U, 9 | (9 << 8), 256, 256
  },
  {
    1, "DHE-RSA-AES256-SHA256", "TLS_DHE_RSA_WITH_AES_256_CBC_SHA256", 50331755, 2U, 1U, (1U << 5), 16U,
    771, 771, 65277, 65277, 8U, 9 | (9 << 8), 256, 256
  }, {
    1, "ADH-AES128-SHA256", "TLS_DH_anon_WITH_AES_128_CBC_SHA256", 50331756, 2U, 4U, (1U << 4), 16U,
    771, 771, 65277, 65277, 32U | 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "ADH-AES256-SHA256", "TLS_DH_anon_WITH_AES_256_CBC_SHA256", 50331757, 2U, 4U, (1U << 5), 16U,
    771, 771, 65277, 65277, 32U | 8U, 9 | (9 << 8), 256, 256
  }, {
    1, "AES128-GCM-SHA256", "TLS_RSA_WITH_AES_128_GCM_SHA256", 50331804, 1U, 1U, (1U << 10), 64U,
    771, 771, 65277, 65277, 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "AES256-GCM-SHA384", "TLS_RSA_WITH_AES_256_GCM_SHA384", 50331805, 1U, 1U, (1U << 11), 64U,
    771, 771, 65277, 65277, 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "DHE-RSA-AES128-GCM-SHA256", "TLS_DHE_RSA_WITH_AES_128_GCM_SHA256", 50331806, 2U, 1U, (1U << 10), 64U,
    771, 771, 65277, 65277, 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "DHE-RSA-AES256-GCM-SHA384", "TLS_DHE_RSA_WITH_AES_256_GCM_SHA384", 50331807, 2U, 1U, (1U << 11), 64U,
    771, 771, 65277, 65277, 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "DHE-DSS-AES128-GCM-SHA256", "TLS_DHE_DSS_WITH_AES_128_GCM_SHA256", 50331810, 2U, 2U, (1U << 10), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  },
  {
    1, "DHE-DSS-AES256-GCM-SHA384", "TLS_DHE_DSS_WITH_AES_256_GCM_SHA384", 50331811, 2U, 2U, (1U << 11), 64U,
    771, 771, 65277, 65277, 32U | 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "ADH-AES128-GCM-SHA256", "TLS_DH_anon_WITH_AES_128_GCM_SHA256", 50331814, 2U, 4U, (1U << 10), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "ADH-AES256-GCM-SHA384", "TLS_DH_anon_WITH_AES_256_GCM_SHA384", 50331815, 2U, 4U, (1U << 11), 64U,
    771, 771, 65277, 65277, 32U | 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "AES128-CCM", "TLS_RSA_WITH_AES_128_CCM", 50380956, 1U, 1U, (1U << 12), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "AES256-CCM", "TLS_RSA_WITH_AES_256_CCM", 50380957, 1U, 1U, (1U << 13), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 256, 256
  }, {
    1, "DHE-RSA-AES128-CCM", "TLS_DHE_RSA_WITH_AES_128_CCM", 50380958, 2U, 1U, (1U << 12), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "DHE-RSA-AES256-CCM", "TLS_DHE_RSA_WITH_AES_256_CCM", 50380959, 2U, 1U, (1U << 13), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 256, 256
  }, {
    1, "AES128-CCM8", "TLS_RSA_WITH_AES_128_CCM_8", 50380960, 1U, 1U, (1U << 14), 64U,
    771, 771, 65277, 65277, 32U | 4U, 4 | (4 << 8), 64, 128
  },
  {
    1, "AES256-CCM8", "TLS_RSA_WITH_AES_256_CCM_8", 50380961, 1U, 1U, (1U << 15), 64U,
    771, 771, 65277, 65277, 32U | 4U, 4 | (4 << 8), 64, 256
  }, {
    1, "DHE-RSA-AES128-CCM8", "TLS_DHE_RSA_WITH_AES_128_CCM_8", 50380962, 2U, 1U, (1U << 14), 64U,
    771, 771, 65277, 65277, 32U | 4U, 4 | (4 << 8), 64, 128
  }, {
    1, "DHE-RSA-AES256-CCM8", "TLS_DHE_RSA_WITH_AES_256_CCM_8", 50380963, 2U, 1U, (1U << 15), 64U,
    771, 771, 65277, 65277, 32U | 4U, 4 | (4 << 8), 64, 256
  }, {
    1, "PSK-AES128-CCM", "TLS_PSK_WITH_AES_128_CCM", 50380964, 8U, 16U, (1U << 12), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "PSK-AES256-CCM", "TLS_PSK_WITH_AES_256_CCM", 50380965, 8U, 16U, (1U << 13), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 256, 256
  }, {
    1, "DHE-PSK-AES128-CCM", "TLS_DHE_PSK_WITH_AES_128_CCM", 50380966, 256U, 16U, (1U << 12), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "DHE-PSK-AES256-CCM", "TLS_DHE_PSK_WITH_AES_256_CCM", 50380967, 256U, 16U, (1U << 13), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 256, 256
  }, {
    1, "PSK-AES128-CCM8", "TLS_PSK_WITH_AES_128_CCM_8", 50380968, 8U, 16U, (1U << 14), 64U,
    771, 771, 65277, 65277, 32U | 4U, 4 | (4 << 8), 64, 128
  },
  {
    1, "PSK-AES256-CCM8", "TLS_PSK_WITH_AES_256_CCM_8", 50380969, 8U, 16U, (1U << 15), 64U,
    771, 771, 65277, 65277, 32U | 4U, 4 | (4 << 8), 64, 256
  }, {
    1, "DHE-PSK-AES128-CCM8", "TLS_PSK_DHE_WITH_AES_128_CCM_8", 50380970, 256U, 16U, (1U << 14), 64U,
    771, 771, 65277, 65277, 32U | 4U, 4 | (4 << 8), 64, 128
  }, {
    1, "DHE-PSK-AES256-CCM8", "TLS_PSK_DHE_WITH_AES_256_CCM_8", 50380971, 256U, 16U, (1U << 15), 64U,
    771, 771, 65277, 65277, 32U | 4U, 4 | (4 << 8), 64, 256
  }, {
    1, "ECDHE-ECDSA-AES128-CCM", "TLS_ECDHE_ECDSA_WITH_AES_128_CCM", 50380972, 4U, 8U, (1U << 12), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "ECDHE-ECDSA-AES256-CCM", "TLS_ECDHE_ECDSA_WITH_AES_256_CCM", 50380973, 4U, 8U, (1U << 13), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 256, 256
  }, {
    1, "ECDHE-ECDSA-AES128-CCM8", "TLS_ECDHE_ECDSA_WITH_AES_128_CCM_8", 50380974, 4U, 8U, (1U << 14), 64U,
    771, 771, 65277, 65277, 32U | 4U, 4 | (4 << 8), 64, 128
  }, {
    1, "ECDHE-ECDSA-AES256-CCM8", "TLS_ECDHE_ECDSA_WITH_AES_256_CCM_8", 50380975, 4U, 8U, (1U << 15), 64U,
    771, 771, 65277, 65277, 32U | 4U, 4 | (4 << 8), 64, 256
  }, {
    1, "ECDHE-ECDSA-NULL-SHA", "TLS_ECDHE_ECDSA_WITH_NULL_SHA", 50380806, 4U, 8U, (1U << 3), 2U,
    769, 771, 256, 65277, 1U, 9 | (9 << 8), 0, 0
  },
  {
    1, "ECDHE-ECDSA-AES128-SHA", "TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA", 50380809, 4U, 8U, (1U << 4), 2U,
    769, 771, 256, 65277, 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "ECDHE-ECDSA-AES256-SHA", "TLS_ECDHE_ECDSA_WITH_AES_256_CBC_SHA", 50380810, 4U, 8U, (1U << 5), 2U,
    769, 771, 256, 65277, 8U, 9 | (9 << 8), 256, 256
  }, {
    1, "ECDHE-RSA-NULL-SHA", "TLS_ECDHE_RSA_WITH_NULL_SHA", 50380816, 4U, 1U, (1U << 3), 2U,
    769, 771, 256, 65277, 1U, 9 | (9 << 8), 0, 0
  }, {
    1, "ECDHE-RSA-AES128-SHA", "TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA", 50380819, 4U, 1U, (1U << 4), 2U,
    769, 771, 256, 65277, 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "ECDHE-RSA-AES256-SHA", "TLS_ECDHE_RSA_WITH_AES_256_CBC_SHA", 50380820, 4U, 1U, (1U << 5), 2U,
    769, 771, 256, 65277, 8U, 9 | (9 << 8), 256, 256
  }, {
    1, "AECDH-NULL-SHA", "TLS_ECDH_anon_WITH_NULL_SHA", 50380821, 4U, 4U, (1U << 3), 2U,
    769, 771, 256, 65277, 1U, 9 | (9 << 8), 0, 0
  }, {
    1, "AECDH-AES128-SHA", "TLS_ECDH_anon_WITH_AES_128_CBC_SHA", 50380824, 4U, 4U, (1U << 4), 2U,
    769, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "AECDH-AES256-SHA", "TLS_ECDH_anon_WITH_AES_256_CBC_SHA", 50380825, 4U, 4U, (1U << 5), 2U,
    769, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 256, 256
  },
  {
    1, "ECDHE-ECDSA-AES128-SHA256", "TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA256", 50380835, 4U, 8U, (1U << 4), 16U,
    771, 771, 65277, 65277, 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "ECDHE-ECDSA-AES256-SHA384", "TLS_ECDHE_ECDSA_WITH_AES_256_CBC_SHA384", 50380836, 4U, 8U, (1U << 5), 32U,
    771, 771, 65277, 65277, 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "ECDHE-RSA-AES128-SHA256", "TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA256", 50380839, 4U, 1U, (1U << 4), 16U,
    771, 771, 65277, 65277, 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "ECDHE-RSA-AES256-SHA384", "TLS_ECDHE_RSA_WITH_AES_256_CBC_SHA384", 50380840, 4U, 1U, (1U << 5), 32U,
    771, 771, 65277, 65277, 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "ECDHE-ECDSA-AES128-GCM-SHA256", "TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256", 50380843, 4U, 8U, (1U << 10), 64U,
    771, 771, 65277, 65277, 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "ECDHE-ECDSA-AES256-GCM-SHA384", "TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384", 50380844, 4U, 8U, (1U << 11), 64U,
    771, 771, 65277, 65277, 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "ECDHE-RSA-AES128-GCM-SHA256", "TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256", 50380847, 4U, 1U, (1U << 10), 64U,
    771, 771, 65277, 65277, 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "ECDHE-RSA-AES256-GCM-SHA384", "TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384", 50380848, 4U, 1U, (1U << 11), 64U,
    771, 771, 65277, 65277, 8U, 5 | (5 << 8), 256, 256
  },
  {
    1, "PSK-NULL-SHA", "TLS_PSK_WITH_NULL_SHA", 50331692, 8U, 16U, (1U << 3), 2U,
    768, 771, 256, 65277, 1U, 9 | (9 << 8), 0, 0
  }, {
    1, "DHE-PSK-NULL-SHA", "TLS_DHE_PSK_WITH_NULL_SHA", 50331693, 256U, 16U, (1U << 3), 2U,
    768, 771, 256, 65277, 1U, 9 | (9 << 8), 0, 0
  }, {
    1, "RSA-PSK-NULL-SHA", "TLS_RSA_PSK_WITH_NULL_SHA", 50331694, 64U, 1U, (1U << 3), 2U,
    768, 771, 256, 65277, 1U, 9 | (9 << 8), 0, 0
  }, {
    1, "PSK-AES128-CBC-SHA", "TLS_PSK_WITH_AES_128_CBC_SHA", 50331788, 8U, 16U, (1U << 4), 2U,
    768, 771, 256, 65277, 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "PSK-AES256-CBC-SHA", "TLS_PSK_WITH_AES_256_CBC_SHA", 50331789, 8U, 16U, (1U << 5), 2U,
    768, 771, 256, 65277, 8U, 9 | (9 << 8), 256, 256
  }, {
    1, "DHE-PSK-AES128-CBC-SHA", "TLS_DHE_PSK_WITH_AES_128_CBC_SHA", 50331792, 256U, 16U, (1U << 4), 2U,
    768, 771, 256, 65277, 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "DHE-PSK-AES256-CBC-SHA", "TLS_DHE_PSK_WITH_AES_256_CBC_SHA", 50331793, 256U, 16U, (1U << 5), 2U,
    768, 771, 256, 65277, 8U, 9 | (9 << 8), 256, 256
  }, {
    1, "RSA-PSK-AES128-CBC-SHA", "TLS_RSA_PSK_WITH_AES_128_CBC_SHA", 50331796, 64U, 1U, (1U << 4), 2U,
    768, 771, 256, 65277, 8U, 9 | (9 << 8), 128, 128
  },
  {
    1, "RSA-PSK-AES256-CBC-SHA", "TLS_RSA_PSK_WITH_AES_256_CBC_SHA", 50331797, 64U, 1U, (1U << 5), 2U,
    768, 771, 256, 65277, 8U, 9 | (9 << 8), 256, 256
  }, {
    1, "PSK-AES128-GCM-SHA256", "TLS_PSK_WITH_AES_128_GCM_SHA256", 50331816, 8U, 16U, (1U << 10), 64U,
    771, 771, 65277, 65277, 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "PSK-AES256-GCM-SHA384", "TLS_PSK_WITH_AES_256_GCM_SHA384", 50331817, 8U, 16U, (1U << 11), 64U,
    771, 771, 65277, 65277, 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "DHE-PSK-AES128-GCM-SHA256", "TLS_DHE_PSK_WITH_AES_128_GCM_SHA256", 50331818, 256U, 16U, (1U << 10), 64U,
    771, 771, 65277, 65277, 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "DHE-PSK-AES256-GCM-SHA384", "TLS_DHE_PSK_WITH_AES_256_GCM_SHA384", 50331819, 256U, 16U, (1U << 11), 64U,
    771, 771, 65277, 65277, 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "RSA-PSK-AES128-GCM-SHA256", "TLS_RSA_PSK_WITH_AES_128_GCM_SHA256", 50331820, 64U, 1U, (1U << 10), 64U,
    771, 771, 65277, 65277, 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "RSA-PSK-AES256-GCM-SHA384", "TLS_RSA_PSK_WITH_AES_256_GCM_SHA384", 50331821, 64U, 1U, (1U << 11), 64U,
    771, 771, 65277, 65277, 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "PSK-AES128-CBC-SHA256", "TLS_PSK_WITH_AES_128_CBC_SHA256", 50331822, 8U, 16U, (1U << 4), 16U,
    769, 771, 256, 65277, 8U, 9 | (9 << 8), 128, 128
  },
  {
    1, "PSK-AES256-CBC-SHA384", "TLS_PSK_WITH_AES_256_CBC_SHA384", 50331823, 8U, 16U, (1U << 5), 32U,
    769, 771, 256, 65277, 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "PSK-NULL-SHA256", "TLS_PSK_WITH_NULL_SHA256", 50331824, 8U, 16U, (1U << 3), 16U,
    769, 771, 256, 65277, 1U, 9 | (9 << 8), 0, 0
  }, {
    1, "PSK-NULL-SHA384", "TLS_PSK_WITH_NULL_SHA384", 50331825, 8U, 16U, (1U << 3), 32U,
    769, 771, 256, 65277, 1U, 5 | (5 << 8), 0, 0
  }, {
    1, "DHE-PSK-AES128-CBC-SHA256", "TLS_DHE_PSK_WITH_AES_128_CBC_SHA256", 50331826, 256U, 16U, (1U << 4), 16U,
    769, 771, 256, 65277, 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "DHE-PSK-AES256-CBC-SHA384", "TLS_DHE_PSK_WITH_AES_256_CBC_SHA384", 50331827, 256U, 16U, (1U << 5), 32U,
    769, 771, 256, 65277, 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "DHE-PSK-NULL-SHA256", "TLS_DHE_PSK_WITH_NULL_SHA256", 50331828, 256U, 16U, (1U << 3), 16U,
    769, 771, 256, 65277, 1U, 9 | (9 << 8), 0, 0
  }, {
    1, "DHE-PSK-NULL-SHA384", "TLS_DHE_PSK_WITH_NULL_SHA384", 50331829, 256U, 16U, (1U << 3), 32U,
    769, 771, 256, 65277, 1U, 5 | (5 << 8), 0, 0
  }, {
    1, "RSA-PSK-AES128-CBC-SHA256", "TLS_RSA_PSK_WITH_AES_128_CBC_SHA256", 50331830, 64U, 1U, (1U << 4), 16U,
    769, 771, 256, 65277, 8U, 9 | (9 << 8), 128, 128
  },
  {
    1, "RSA-PSK-AES256-CBC-SHA384", "TLS_RSA_PSK_WITH_AES_256_CBC_SHA384", 50331831, 64U, 1U, (1U << 5), 32U,
    769, 771, 256, 65277, 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "RSA-PSK-NULL-SHA256", "TLS_RSA_PSK_WITH_NULL_SHA256", 50331832, 64U, 1U, (1U << 3), 16U,
    769, 771, 256, 65277, 1U, 9 | (9 << 8), 0, 0
  }, {
    1, "RSA-PSK-NULL-SHA384", "TLS_RSA_PSK_WITH_NULL_SHA384", 50331833, 64U, 1U, (1U << 3), 32U,
    769, 771, 256, 65277, 1U, 5 | (5 << 8), 0, 0
  }, {
    1, "ECDHE-PSK-AES128-CBC-SHA", "TLS_ECDHE_PSK_WITH_AES_128_CBC_SHA", 50380853, 128U, 16U, (1U << 4), 2U,
    769, 771, 256, 65277, 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "ECDHE-PSK-AES256-CBC-SHA", "TLS_ECDHE_PSK_WITH_AES_256_CBC_SHA", 50380854, 128U, 16U, (1U << 5), 2U,
    769, 771, 256, 65277, 8U, 9 | (9 << 8), 256, 256
  }, {
    1, "ECDHE-PSK-AES128-CBC-SHA256", "TLS_ECDHE_PSK_WITH_AES_128_CBC_SHA256", 50380855, 128U, 16U, (1U << 4), 16U,
    769, 771, 256, 65277, 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "ECDHE-PSK-AES256-CBC-SHA384", "TLS_ECDHE_PSK_WITH_AES_256_CBC_SHA384", 50380856, 128U, 16U, (1U << 5), 32U,
    769, 771, 256, 65277, 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "ECDHE-PSK-NULL-SHA", "TLS_ECDHE_PSK_WITH_NULL_SHA", 50380857, 128U, 16U, (1U << 3), 2U,
    769, 771, 256, 65277, 1U, 9 | (9 << 8), 0, 0
  },
  {
    1, "ECDHE-PSK-NULL-SHA256", "TLS_ECDHE_PSK_WITH_NULL_SHA256", 50380858, 128U, 16U, (1U << 3), 16U,
    769, 771, 256, 65277, 1U, 9 | (9 << 8), 0, 0
  }, {
    1, "ECDHE-PSK-NULL-SHA384", "TLS_ECDHE_PSK_WITH_NULL_SHA384", 50380859, 128U, 16U, (1U << 3), 32U,
    769, 771, 256, 65277, 1U, 5 | (5 << 8), 0, 0
  }, {
    1, "SRP-AES-128-CBC-SHA", "TLS_SRP_SHA_WITH_AES_128_CBC_SHA", 50380829, 32U, 64U, (1U << 4), 2U,
    768, 771, 256, 65277, 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "SRP-RSA-AES-128-CBC-SHA", "TLS_SRP_SHA_RSA_WITH_AES_128_CBC_SHA", 50380830, 32U, 1U, (1U << 4), 2U,
    768, 771, 256, 65277, 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "SRP-DSS-AES-128-CBC-SHA", "TLS_SRP_SHA_DSS_WITH_AES_128_CBC_SHA", 50380831, 32U, 2U, (1U << 4), 2U,
    768, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "SRP-AES-256-CBC-SHA", "TLS_SRP_SHA_WITH_AES_256_CBC_SHA", 50380832, 32U, 64U, (1U << 5), 2U,
    768, 771, 256, 65277, 8U, 9 | (9 << 8), 256, 256
  }, {
    1, "SRP-RSA-AES-256-CBC-SHA", "TLS_SRP_SHA_RSA_WITH_AES_256_CBC_SHA", 50380833, 32U, 1U, (1U << 5), 2U,
    768, 771, 256, 65277, 8U, 9 | (9 << 8), 256, 256
  }, {
    1, "SRP-DSS-AES-256-CBC-SHA", "TLS_SRP_SHA_DSS_WITH_AES_256_CBC_SHA", 50380834, 32U, 2U, (1U << 5), 2U,
    768, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 256, 256
  },
  {
    1, "DHE-RSA-CHACHA20-POLY1305", "TLS_DHE_RSA_WITH_CHACHA20_POLY1305_SHA256", 50384042, 2U, 1U, (1U << 17), 64U,
    771, 771, 65277, 65277, 8U, 4 | (4 << 8), 256, 256
  }, {
    1, "ECDHE-RSA-CHACHA20-POLY1305", "TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256", 50384040, 4U, 1U, (1U << 17), 64U,
    771, 771, 65277, 65277, 8U, 4 | (4 << 8), 256, 256
  }, {
    1, "ECDHE-ECDSA-CHACHA20-POLY1305", "TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256", 50384041, 4U, 8U, (1U << 17), 64U,
    771, 771, 65277, 65277, 8U, 4 | (4 << 8), 256, 256
  }, {
    1, "PSK-CHACHA20-POLY1305", "TLS_PSK_WITH_CHACHA20_POLY1305_SHA256", 50384043, 8U, 16U, (1U << 17), 64U,
    771, 771, 65277, 65277, 8U, 4 | (4 << 8), 256, 256
  }, {
    1, "ECDHE-PSK-CHACHA20-POLY1305", "TLS_ECDHE_PSK_WITH_CHACHA20_POLY1305_SHA256", 50384044, 128U, 16U, (1U << 17), 64U,
    771, 771, 65277, 65277, 8U, 4 | (4 << 8), 256, 256
  }, {
    1, "DHE-PSK-CHACHA20-POLY1305", "TLS_DHE_PSK_WITH_CHACHA20_POLY1305_SHA256", 50384045, 256U, 16U, (1U << 17), 64U,
    771, 771, 65277, 65277, 8U, 4 | (4 << 8), 256, 256
  }, {
    1, "RSA-PSK-CHACHA20-POLY1305", "TLS_RSA_PSK_WITH_CHACHA20_POLY1305_SHA256", 50384046, 64U, 1U, (1U << 17), 64U,
    771, 771, 65277, 65277, 8U, 4 | (4 << 8), 256, 256
  }, {
    1, "CAMELLIA128-SHA256", "TLS_RSA_WITH_CAMELLIA_128_CBC_SHA256", 50331834, 1U, 1U, (1U << 6), 16U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  },
  {
    1, "DHE-DSS-CAMELLIA128-SHA256", "TLS_DHE_DSS_WITH_CAMELLIA_128_CBC_SHA256", 50331837, 2U, 2U, (1U << 6), 16U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "DHE-RSA-CAMELLIA128-SHA256", "TLS_DHE_RSA_WITH_CAMELLIA_128_CBC_SHA256", 50331838, 2U, 1U, (1U << 6), 16U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "ADH-CAMELLIA128-SHA256", "TLS_DH_anon_WITH_CAMELLIA_128_CBC_SHA256", 50331839, 2U, 4U, (1U << 6), 16U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "CAMELLIA256-SHA256", "TLS_RSA_WITH_CAMELLIA_256_CBC_SHA256", 50331840, 1U, 1U, (1U << 7), 16U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 256, 256
  }, {
    1, "DHE-DSS-CAMELLIA256-SHA256", "TLS_DHE_DSS_WITH_CAMELLIA_256_CBC_SHA256", 50331843, 2U, 2U, (1U << 7), 16U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 256, 256
  }, {
    1, "DHE-RSA-CAMELLIA256-SHA256", "TLS_DHE_RSA_WITH_CAMELLIA_256_CBC_SHA256", 50331844, 2U, 1U, (1U << 7), 16U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 256, 256
  }, {
    1, "ADH-CAMELLIA256-SHA256", "TLS_DH_anon_WITH_CAMELLIA_256_CBC_SHA256", 50331845, 2U, 4U, (1U << 7), 16U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 256, 256
  }, {
    1, "CAMELLIA256-SHA", "TLS_RSA_WITH_CAMELLIA_256_CBC_SHA", 50331780, 1U, 1U, (1U << 7), 2U,
    768, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 256, 256
  },
  {
    1, "DHE-DSS-CAMELLIA256-SHA", "TLS_DHE_DSS_WITH_CAMELLIA_256_CBC_SHA", 50331783, 2U, 2U, (1U << 7), 2U,
    768, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 256, 256
  }, {
    1, "DHE-RSA-CAMELLIA256-SHA", "TLS_DHE_RSA_WITH_CAMELLIA_256_CBC_SHA", 50331784, 2U, 1U, (1U << 7), 2U,
    768, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 256, 256
  }, {
    1, "ADH-CAMELLIA256-SHA", "TLS_DH_anon_WITH_CAMELLIA_256_CBC_SHA", 50331785, 2U, 4U, (1U << 7), 2U,
    768, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 256, 256
  }, {
    1, "CAMELLIA128-SHA", "TLS_RSA_WITH_CAMELLIA_128_CBC_SHA", 50331713, 1U, 1U, (1U << 6), 2U,
    768, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "DHE-DSS-CAMELLIA128-SHA", "TLS_DHE_DSS_WITH_CAMELLIA_128_CBC_SHA", 50331716, 2U, 2U, (1U << 6), 2U,
    768, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "DHE-RSA-CAMELLIA128-SHA", "TLS_DHE_RSA_WITH_CAMELLIA_128_CBC_SHA", 50331717, 2U, 1U, (1U << 6), 2U,
    768, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "ADH-CAMELLIA128-SHA", "TLS_DH_anon_WITH_CAMELLIA_128_CBC_SHA", 50331718, 2U, 4U, (1U << 6), 2U,
    768, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "ECDHE-ECDSA-CAMELLIA128-SHA256", "TLS_ECDHE_ECDSA_WITH_CAMELLIA_128_CBC_SHA256", 50380914, 4U, 8U, (1U << 6), 16U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  },
  {
    1, "ECDHE-ECDSA-CAMELLIA256-SHA384", "TLS_ECDHE_ECDSA_WITH_CAMELLIA_256_CBC_SHA384", 50380915, 4U, 8U, (1U << 7), 32U,
    771, 771, 65277, 65277, 32U | 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "ECDHE-RSA-CAMELLIA128-SHA256", "TLS_ECDHE_RSA_WITH_CAMELLIA_128_CBC_SHA256", 50380918, 4U, 1U, (1U << 6), 16U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "ECDHE-RSA-CAMELLIA256-SHA384", "TLS_ECDHE_RSA_WITH_CAMELLIA_256_CBC_SHA384", 50380919, 4U, 1U, (1U << 7), 32U,
    771, 771, 65277, 65277, 32U | 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "PSK-CAMELLIA128-SHA256", "TLS_PSK_WITH_CAMELLIA_128_CBC_SHA256", 50380948, 8U, 16U, (1U << 6), 16U,
    769, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "PSK-CAMELLIA256-SHA384", "TLS_PSK_WITH_CAMELLIA_256_CBC_SHA384", 50380949, 8U, 16U, (1U << 7), 32U,
    769, 771, 256, 65277, 32U | 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "DHE-PSK-CAMELLIA128-SHA256", "TLS_DHE_PSK_WITH_CAMELLIA_128_CBC_SHA256", 50380950, 256U, 16U, (1U << 6), 16U,
    769, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "DHE-PSK-CAMELLIA256-SHA384", "TLS_DHE_PSK_WITH_CAMELLIA_256_CBC_SHA384", 50380951, 256U, 16U, (1U << 7), 32U,
    769, 771, 256, 65277, 32U | 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "RSA-PSK-CAMELLIA128-SHA256", "TLS_RSA_PSK_WITH_CAMELLIA_128_CBC_SHA256", 50380952, 64U, 1U, (1U << 6), 16U,
    769, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 128, 128
  },
  {
    1, "RSA-PSK-CAMELLIA256-SHA384", "TLS_RSA_PSK_WITH_CAMELLIA_256_CBC_SHA384", 50380953, 64U, 1U, (1U << 7), 32U,
    769, 771, 256, 65277, 32U | 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "ECDHE-PSK-CAMELLIA128-SHA256", "TLS_ECDHE_PSK_WITH_CAMELLIA_128_CBC_SHA256", 50380954, 128U, 16U, (1U << 6), 16U,
    769, 771, 256, 65277, 32U | 8U, 9 | (9 << 8), 128, 128
  }, {
    1, "ECDHE-PSK-CAMELLIA256-SHA384", "TLS_ECDHE_PSK_WITH_CAMELLIA_256_CBC_SHA384", 50380955, 128U, 16U, (1U << 7), 32U,
    769, 771, 256, 65277, 32U | 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "GOST2001-GOST89-GOST89", "TLS_GOSTR341001_WITH_28147_CNT_IMIT", 50331777, 16U, 32U, (1U << 8), 8U,
    769, 771, 0, 0, 8U, 2 | (2 << 8) | 65536, 256, 256
  }, {
    1, "GOST2001-NULL-GOST94", "TLS_GOSTR341001_WITH_NULL_GOSTR3411", 50331779, 16U, 32U, (1U << 3), 4U,
    769, 771, 0, 0, 1U, 2 | (2 << 8), 0, 0
  }, {
    1, "IANA-GOST2012-GOST8912-GOST8912", ((void *)0), 50381058, 16U, 128U | 32U, (1U << 16), 256U,
    769, 771, 0, 0, 8U, 6 | (6 << 8) | 65536, 256, 256
  }, {
    1, "LEGACY-GOST2012-GOST8912-GOST8912", ((void *)0), 50397061, 16U, 128U | 32U, (1U << 16), 256U,
    769, 771, 0, 0, 8U, 6 | (6 << 8) | 65536, 256, 256
  }, {
    1, "GOST2012-NULL-GOST12", ((void *)0), 50397063, 16U, 128U | 32U, (1U << 3), 128U,
    769, 771, 0, 0, 1U, 6 | (6 << 8) | 65536, 0, 0
  },
  {
    1, "GOST2012-KUZNYECHIK-KUZNYECHIKOMAC", ((void *)0), 50381056, 512U, 128U, (1U << 21), 2048U,
    771, 771, 0, 0, 8U, 6 | (6 << 8) | 131072, 256, 256
  }, {
    1, "GOST2012-MAGMA-MAGMAOMAC", ((void *)0), 50381057, 512U, 128U, (1U << 20), 1024U,
    771, 771, 0, 0, 8U, 6 | (6 << 8) | 131072, 256, 256
  }, {
    1, "IDEA-CBC-SHA", "TLS_RSA_WITH_IDEA_CBC_SHA", 50331655, 1U, 1U, (1U << 2), 2U,
    768, 770, 256, 65279, 32U | 4U, 9 | (9 << 8), 128, 128
  }, {
    1, "SEED-SHA", "TLS_RSA_WITH_SEED_CBC_SHA", 50331798, 1U, 1U, (1U << 9), 2U,
    768, 771, 256, 65277, 32U | 4U, 9 | (9 << 8), 128, 128
  }, {
    1, "DHE-DSS-SEED-SHA", "TLS_DHE_DSS_WITH_SEED_CBC_SHA", 50331801, 2U, 2U, (1U << 9), 2U,
    768, 771, 256, 65277, 32U | 4U, 9 | (9 << 8), 128, 128
  }, {
    1, "DHE-RSA-SEED-SHA", "TLS_DHE_RSA_WITH_SEED_CBC_SHA", 50331802, 2U, 1U, (1U << 9), 2U,
    768, 771, 256, 65277, 32U | 4U, 9 | (9 << 8), 128, 128
  }, {
    1, "ADH-SEED-SHA", "TLS_DH_anon_WITH_SEED_CBC_SHA", 50331803, 2U, 4U, (1U << 9), 2U,
    768, 771, 256, 65277, 32U | 4U, 9 | (9 << 8), 128, 128
  }, {
    1, "ARIA128-GCM-SHA256", "TLS_RSA_WITH_ARIA_128_GCM_SHA256", 50380880, 1U, 1U, (1U << 18), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  },
  {
    1, "ARIA256-GCM-SHA384", "TLS_RSA_WITH_ARIA_256_GCM_SHA384", 50380881, 1U, 1U, (1U << 19), 64U,
    771, 771, 65277, 65277, 32U | 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "DHE-RSA-ARIA128-GCM-SHA256", "TLS_DHE_RSA_WITH_ARIA_128_GCM_SHA256", 50380882, 2U, 1U, (1U << 18), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "DHE-RSA-ARIA256-GCM-SHA384", "TLS_DHE_RSA_WITH_ARIA_256_GCM_SHA384", 50380883, 2U, 1U, (1U << 19), 64U,
    771, 771, 65277, 65277, 32U | 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "DHE-DSS-ARIA128-GCM-SHA256", "TLS_DHE_DSS_WITH_ARIA_128_GCM_SHA256", 50380886, 2U, 2U, (1U << 18), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "DHE-DSS-ARIA256-GCM-SHA384", "TLS_DHE_DSS_WITH_ARIA_256_GCM_SHA384", 50380887, 2U, 2U, (1U << 19), 64U,
    771, 771, 65277, 65277, 32U | 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "ECDHE-ECDSA-ARIA128-GCM-SHA256", "TLS_ECDHE_ECDSA_WITH_ARIA_128_GCM_SHA256", 50380892, 4U, 8U, (1U << 18), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "ECDHE-ECDSA-ARIA256-GCM-SHA384", "TLS_ECDHE_ECDSA_WITH_ARIA_256_GCM_SHA384", 50380893, 4U, 8U, (1U << 19), 64U,
    771, 771, 65277, 65277, 32U | 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "ECDHE-ARIA128-GCM-SHA256", "TLS_ECDHE_RSA_WITH_ARIA_128_GCM_SHA256", 50380896, 4U, 1U, (1U << 18), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  },
  {
    1, "ECDHE-ARIA256-GCM-SHA384", "TLS_ECDHE_RSA_WITH_ARIA_256_GCM_SHA384", 50380897, 4U, 1U, (1U << 19), 64U,
    771, 771, 65277, 65277, 32U | 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "PSK-ARIA128-GCM-SHA256", "TLS_PSK_WITH_ARIA_128_GCM_SHA256", 50380906, 8U, 16U, (1U << 18), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "PSK-ARIA256-GCM-SHA384", "TLS_PSK_WITH_ARIA_256_GCM_SHA384", 50380907, 8U, 16U, (1U << 19), 64U,
    771, 771, 65277, 65277, 32U | 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "DHE-PSK-ARIA128-GCM-SHA256", "TLS_DHE_PSK_WITH_ARIA_128_GCM_SHA256", 50380908, 256U, 16U, (1U << 18), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "DHE-PSK-ARIA256-GCM-SHA384", "TLS_DHE_PSK_WITH_ARIA_256_GCM_SHA384", 50380909, 256U, 16U, (1U << 19), 64U,
    771, 771, 65277, 65277, 32U | 8U, 5 | (5 << 8), 256, 256
  }, {
    1, "RSA-PSK-ARIA128-GCM-SHA256", "TLS_RSA_PSK_WITH_ARIA_128_GCM_SHA256", 50380910, 64U, 1U, (1U << 18), 64U,
    771, 771, 65277, 65277, 32U | 8U, 4 | (4 << 8), 128, 128
  }, {
    1, "RSA-PSK-ARIA256-GCM-SHA384", "TLS_RSA_PSK_WITH_ARIA_256_GCM_SHA384", 50380911, 64U, 1U, (1U << 19), 64U,
    771, 771, 65277, 65277, 32U | 8U, 5 | (5 << 8), 256, 256
  }
};

c_global static SSL_CIPHER ssl3_scsvs[2] = { {
    0, "TLS_EMPTY_RENEGOTIATION_INFO_SCSV", "TLS_EMPTY_RENEGOTIATION_INFO_SCSV", 50331903, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0
  }, {
    0, "TLS_FALLBACK_SCSV", "TLS_FALLBACK_SCSV", 50353664, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0
  } };

c_fn static int cipher_compare(const void * a, const void * b) {
  const SSL_CIPHER * ap = (const SSL_CIPHER *)a;
  const SSL_CIPHER * bp = (const SSL_CIPHER *)b;
  if (ap->id == bp->id)
    return 0;
  return ap->id < bp->id ? -1 : 1;
}

c_fn void ssl_sort_cipher_list(void) {
  qsort(tls13_ciphers, ((sizeof((tls13_ciphers))) / (sizeof(((tls13_ciphers)[0])))), (sizeof((tls13_ciphers[0]))), cipher_compare);
  qsort(ssl3_ciphers, ((sizeof((ssl3_ciphers))) / (sizeof(((ssl3_ciphers)[0])))), (sizeof((ssl3_ciphers[0]))), cipher_compare);
  qsort(ssl3_scsvs, ((sizeof((ssl3_scsvs))) / (sizeof(((ssl3_scsvs)[0])))), (sizeof((ssl3_scsvs[0]))), cipher_compare);
}

c_fn int ssl3_num_ciphers(void) {
  return ((sizeof((ssl3_ciphers))) / (sizeof(((ssl3_ciphers)[0]))));
}

c_fn const SSL_CIPHER * ssl3_get_cipher(unsigned int u) {
  if (u < ((sizeof((ssl3_ciphers))) / (sizeof(((ssl3_ciphers)[0])))))
    return &(ssl3_ciphers[((sizeof((ssl3_ciphers))) / (sizeof(((ssl3_ciphers)[0])))) - 1 - u]);
  else
    return ((void *)0);
}

c_fn int ssl3_set_handshake_header(SSL_CONNECTION * s, WPACKET * pkt, int htype) {
  if (htype == 257)
    return 1;
  if (!WPACKET_put_bytes__((pkt), (htype), 1) || !WPACKET_start_sub_packet_len__((pkt), 3))
    return 0;
  return 1;
}

c_fn int ssl3_handshake_write(SSL_CONNECTION * s) {
  return ssl3_do_write(s, 22);
}

c_fn int ssl3_new(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (!ssl_srp_ctx_init_intern(sc))
    return 0;
  if (!s->method->ssl_clear(s))
    return 0;
  return 1;
}

c_fn void ssl3_free(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  size_t i;
  if (sc == ((void *)0))
    return;
  ssl3_cleanup_key_block(sc);
  EVP_PKEY_free(sc->s3.peer_tmp);
  sc->s3.peer_tmp = ((void *)0);
  for (i = 0; i < sc->s3.tmp.num_ks_pkey; i++)
    if (sc->s3.tmp.ks_pkey[i] != ((void *)0)) {
      if (sc->s3.tmp.pkey == sc->s3.tmp.ks_pkey[i])
        sc->s3.tmp.pkey = ((void *)0);
      EVP_PKEY_free(sc->s3.tmp.ks_pkey[i]);
      sc->s3.tmp.ks_pkey[i] = ((void *)0);
    }
  sc->s3.tmp.num_ks_pkey = 0;
  if (sc->s3.tmp.pkey != ((void *)0)) {
    EVP_PKEY_free(sc->s3.tmp.pkey);
    sc->s3.tmp.pkey = ((void *)0);
  }
  ssl_evp_cipher_free(sc->s3.tmp.new_sym_enc);
  ssl_evp_cipher_free(sc->s3.tmp.new_sym_enc_sn);
  ssl_evp_md_free(sc->s3.tmp.new_hash);
  CRYPTO_free(sc->s3.tmp.ctype, "ssl/s3_lib.c", 3862);
  OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(sc->s3.tmp.peer_ca_names), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
  CRYPTO_free(sc->s3.tmp.ciphers_raw, "ssl/s3_lib.c", 3864);
  CRYPTO_clear_free(sc->s3.tmp.pms, sc->s3.tmp.pmslen, "ssl/s3_lib.c", 3865);
  CRYPTO_free(sc->s3.tmp.peer_sigalgs, "ssl/s3_lib.c", 3866);
  CRYPTO_free(sc->s3.tmp.peer_cert_sigalgs, "ssl/s3_lib.c", 3867);
  CRYPTO_free(sc->s3.tmp.valid_flags, "ssl/s3_lib.c", 3868);
  OSSL_STACK_OF_X509_free(sc->s3.tmp.pending_peer_chain);
  EVP_PKEY_free(sc->s3.tmp.pending_peer_rpk);
  ssl3_free_digest_list(sc);
  CRYPTO_free(sc->s3.alpn_selected, "ssl/s3_lib.c", 3872);
  CRYPTO_free(sc->s3.alpn_proposed, "ssl/s3_lib.c", 3873);
  ossl_quic_tls_free(sc->qtls);
  CRYPTO_free(sc->s3.tmp.psk, "ssl/s3_lib.c", 3877);
  ssl_srp_ctx_free_intern(sc);
  memset(&sc->s3, 0, (sizeof((sc->s3))));
}

c_fn int ssl3_clear(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  int flags;
  size_t i;
  if (sc == ((void *)0))
    return 0;
  ssl3_cleanup_key_block(sc);
  CRYPTO_free(sc->s3.tmp.ctype, "ssl/s3_lib.c", 3896);
  OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(sc->s3.tmp.peer_ca_names), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
  CRYPTO_free(sc->s3.tmp.ciphers_raw, "ssl/s3_lib.c", 3898);
  CRYPTO_clear_free(sc->s3.tmp.pms, sc->s3.tmp.pmslen, "ssl/s3_lib.c", 3899);
  CRYPTO_free(sc->s3.tmp.peer_sigalgs, "ssl/s3_lib.c", 3900);
  CRYPTO_free(sc->s3.tmp.peer_cert_sigalgs, "ssl/s3_lib.c", 3901);
  CRYPTO_free(sc->s3.tmp.valid_flags, "ssl/s3_lib.c", 3902);
  OSSL_STACK_OF_X509_free(sc->s3.tmp.pending_peer_chain);
  EVP_PKEY_free(sc->s3.tmp.pending_peer_rpk);
  EVP_PKEY_free(sc->s3.peer_tmp);
  for (i = 0; i < sc->s3.tmp.num_ks_pkey; i++)
    if (sc->s3.tmp.ks_pkey[i] != ((void *)0)) {
      if (sc->s3.tmp.pkey == sc->s3.tmp.ks_pkey[i])
        sc->s3.tmp.pkey = ((void *)0);
      EVP_PKEY_free(sc->s3.tmp.ks_pkey[i]);
      sc->s3.tmp.ks_pkey[i] = ((void *)0);
    }
  sc->s3.tmp.num_ks_pkey = 0;
  if (sc->s3.tmp.pkey != ((void *)0)) {
    EVP_PKEY_free(sc->s3.tmp.pkey);
    sc->s3.tmp.pkey = ((void *)0);
  }
  ssl3_free_digest_list(sc);
  CRYPTO_free(sc->s3.alpn_selected, "ssl/s3_lib.c", 3925);
  CRYPTO_free(sc->s3.alpn_proposed, "ssl/s3_lib.c", 3926);
  flags = sc->s3.flags & (8192 | 16384);
  memset(&sc->s3, 0, (sizeof((sc->s3))));
  sc->s3.flags |= flags;
  if (!ssl_free_wbio_buffer(sc))
    return 0;
  sc->version = 769;
  CRYPTO_free(sc->ext.npn, "ssl/s3_lib.c", 3942);
  sc->ext.npn = ((void *)0);
  sc->ext.npn_len = 0;
  return 1;
}

c_fn static char * srp_password_from_info_cb(SSL * s, void * arg) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  return CRYPTO_strdup(sc->srp_ctx.info, "ssl/s3_lib.c", 3958);
}

c_proto static int ssl3_set_req_cert_type(CERT * c, const unsigned char * p, size_t len);

c_fn long ssl3_ctrl(SSL * s, int cmd, long larg, void * parg) {
  int ret = 0;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  unsigned char * p = ((void *)0);
  OCSP_RESPONSE * resp = ((void *)0);
  if (sc == ((void *)0))
    return ret;
  switch (cmd) {
  case 9:
    break;
  case 10:
    ret = sc->s3.num_renegotiations;
  break;
  case 11:
    ret = sc->s3.num_renegotiations;
  sc->s3.num_renegotiations = 0;
  break;
  case 12:
    ret = sc->s3.total_renegotiations;
  break;
  case 13:
    ret = (int)(sc->s3.flags);
  break;
  case 3:
    {
      EVP_PKEY * pkdh = ((void *)0);
      if (parg == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 3996, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
      pkdh = ssl_dh_to_pkey(parg);
      if (pkdh == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 4001, __func__), ERR_set_error)((20), ((5 | (2 << 18L))), ((void *)0));
        return 0;
      }
      if (!SSL_set0_tmp_dh_pkey(s, pkdh)) {
        EVP_PKEY_free(pkdh);
        return 0;
      }
      return 1;
    }
  break;
  case 6:
    {
      (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 4011, __func__), ERR_set_error)((20), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return ret;
    }
  case 118:
    sc->cert->dh_tmp_auto = larg;
  return 1;
  case 4:
    {
      if (parg == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 4021, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
      return ssl_set_tmp_ecdh_groups(&sc->ext.supportedgroups, &sc->ext.supportedgroups_len, &sc->ext.keyshares, &sc->ext.keyshares_len, &sc->ext.tuples, &sc->ext.tuples_len, parg);
    }
  case 55:
    if (larg == 0) {
      size_t len;
      char * newhost = ((void *)0);
      if (parg != ((void *)0)) {
        len = strlen((char *)parg);
        if (len == 0 || len > 255) {
          (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 4048, __func__), ERR_set_error)((20), (319), ((void *)0));
          return 0;
        }
        if ((newhost = CRYPTO_strdup((char *)parg, "ssl/s3_lib.c", 4051)) == ((void *)0)) {
          (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 4052, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          return 0;
        }
      }
      CRYPTO_free(sc->ext.hostname, "ssl/s3_lib.c", 4056);
      sc->ext.hostname = newhost;
      ret = 1;
    } else {
      (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 4060, __func__), ERR_set_error)((20), (320), ((void *)0));
      return 0;
    }
  break;
  case 57:
    sc->ext.debug_arg = parg;
  ret = 1;
  break;
  case 127:
    ret = sc->ext.status_type;
  break;
  case 65:
    sc->ext.status_type = larg;
  ret = 1;
  break;
  case 66:
    *(struct stack_st_X509_EXTENSION * *)parg = sc->ext.ocsp.exts;
  ret = 1;
  break;
  case 67:
    sc->ext.ocsp.exts = parg;
  ret = 1;
  break;
  case 68:
    *(struct stack_st_OCSP_RESPID * *)parg = sc->ext.ocsp.ids;
  ret = 1;
  break;
  case 69:
    sc->ext.ocsp.ids = parg;
  ret = 1;
  break;
  case 70:
    *(unsigned char * *)parg = ((void *)0);
  ret = -1;
  resp = sk_OCSP_RESPONSE_value(sc->ext.ocsp.resp_ex, 0);
  if (resp != ((void *)0)) {
    int resp_len = i2d_OCSP_RESPONSE(resp, &p);
    if (resp_len > 0) {
      CRYPTO_free(sc->ext.ocsp.resp, "ssl/s3_lib.c", 4109);
      *(unsigned char * *)parg = sc->ext.ocsp.resp = p;
      sc->ext.ocsp.resp_len = (size_t)resp_len;
      ret = resp_len;
    }
  }
  break;
  case 71:
    ret = 1;
  CRYPTO_free(sc->ext.ocsp.resp, "ssl/s3_lib.c", 4126);
  sc->ext.ocsp.resp = ((void *)0);
  sc->ext.ocsp.resp_len = 0;
  sk_OCSP_RESPONSE_pop_free(sc->ext.ocsp.resp_ex, OCSP_RESPONSE_free);
  sc->ext.ocsp.resp_ex = ((void *)0);
  if (parg != ((void *)0)) {
    sc->ext.ocsp.resp_ex = sk_OCSP_RESPONSE_new_reserve(((void *)0), 1);
    if (sc->ext.ocsp.resp_ex == ((void *)0))
      return 0;
    p = parg;
    resp = d2i_OCSP_RESPONSE(((void *)0), (const unsigned char * *)&p, larg);
    if (resp != ((void *)0))
      sk_OCSP_RESPONSE_push(sc->ext.ocsp.resp_ex, resp);
    sc->ext.ocsp.resp = parg;
    sc->ext.ocsp.resp_len = larg;
  }
  break;
  case 142:
    *(struct stack_st_OCSP_RESPONSE * *)parg = sc->ext.ocsp.resp_ex;
  ret = sk_OCSP_RESPONSE_num(sc->ext.ocsp.resp_ex);
  break;
  case 143:
    if (sc->ext.ocsp.resp != ((void *)0)) {
      CRYPTO_free(sc->ext.ocsp.resp, "ssl/s3_lib.c", 4166);
      sc->ext.ocsp.resp = ((void *)0);
      sc->ext.ocsp.resp_len = 0;
    }
  sk_OCSP_RESPONSE_pop_free(sc->ext.ocsp.resp_ex, OCSP_RESPONSE_free);
  sc->ext.ocsp.resp_ex = (struct stack_st_OCSP_RESPONSE *)parg;
  ret = 1;
  break;
  case 88:
    if (larg)
      return ssl_cert_set1_chain(sc, ((void *)0), (struct stack_st_X509 *)parg);
    else
      return ssl_cert_set0_chain(sc, ((void *)0), (struct stack_st_X509 *)parg);
  case 89:
    if (larg)
      return ssl_cert_add1_chain_cert(sc, ((void *)0), (X509 *)parg);
    else
      return ssl_cert_add0_chain_cert(sc, ((void *)0), (X509 *)parg);
  case 115:
    *(struct stack_st_X509 * *)parg = sc->cert->key->chain;
  ret = 1;
  break;
  case 116:
    return ssl_cert_select_current(sc->cert, (X509 *)parg);
  case 117:
    if (larg == 3) {
      const SSL_CIPHER * cipher;
      if (!sc->server)
        return 0;
      cipher = sc->s3.tmp.new_cipher;
      if (cipher == ((void *)0))
        return 0;
      if (cipher->algorithm_auth & (4U | 64U))
        return 2;
      if (sc->s3.tmp.cert == ((void *)0))
        return 0;
      sc->cert->key = sc->s3.tmp.cert;
      return 1;
    }
  return ssl_cert_set_current(sc->cert, larg);
  case 90:
    {
      uint16_t * clist;
      size_t clistlen;
      if (!sc->session)
        return 0;
      clist = sc->ext.peer_supportedgroups;
      clistlen = sc->ext.peer_supportedgroups_len;
      if (parg) {
        size_t i;
        int * cptr = parg;
        for (i = 0; i < clistlen; i++) {
          const TLS_GROUP_INFO * cinf = tls1_group_id_lookup(s->ctx, clist[i]);
          if (cinf != ((void *)0))
            cptr[i] = tls1_group_id2nid(cinf->group_id, 1);
          else
            cptr[i] = 16777216 | clist[i];
        }
      }
      return (int)clistlen;
    }
  case 91:
    return tls1_set_groups(&sc->ext.supportedgroups, &sc->ext.supportedgroups_len, &sc->ext.keyshares, &sc->ext.keyshares_len, &sc->ext.tuples, &sc->ext.tuples_len, parg, larg);
  case 92:
    return tls1_set_groups_list(s->ctx, &sc->ext.supportedgroups, &sc->ext.supportedgroups_len, &sc->ext.keyshares, &sc->ext.keyshares_len, &sc->ext.tuples, &sc->ext.tuples_len, parg);
  case 93:
    {
      uint16_t id = tls1_shared_group(sc, larg, 2);
      if (larg != -1)
        return tls1_group_id2nid(id, 1);
      return id;
    }
  case 134:
    {
      unsigned int id;
      if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536)) && sc->s3.did_kex)
        id = sc->s3.group_id;
      else
        id = (sc->session != ((void *)0)) ? sc->session->kex_group : 0;
      ret = tls1_group_id2nid(id, 1);
      break;
    }
  case 97:
    return tls1_set_sigalgs(sc->cert, parg, larg, 0);
  case 98:
    return tls1_set_sigalgs_list(s->ctx, sc->cert, parg, 0);
  case 101:
    return tls1_set_sigalgs(sc->cert, parg, larg, 1);
  case 102:
    return tls1_set_sigalgs_list(s->ctx, sc->cert, parg, 1);
  case 103:
    {
      const unsigned char * * pctype = parg;
      if (sc->server || !sc->s3.tmp.cert_req)
        return 0;
      if (pctype)
        *pctype = sc->s3.tmp.ctype;
      return (long)sc->s3.tmp.ctype_len;
    }
  case 104:
    if (!sc->server)
      return 0;
  return ssl3_set_req_cert_type(sc->cert, parg, larg);
  case 105:
    return ssl_build_cert_chain(sc, ((void *)0), larg);
  case 106:
    return ssl_cert_set_cert_store(sc->cert, parg, 0, larg);
  case 107:
    return ssl_cert_set_cert_store(sc->cert, parg, 1, larg);
  case 137:
    return ssl_cert_get_cert_store(sc->cert, parg, 0);
  case 138:
    return ssl_cert_get_cert_store(sc->cert, parg, 1);
  case 141:
    if (parg == ((void *)0) || sc->s3.tmp.peer_sigalg == ((void *)0))
      return 0;
  *(const char * *)parg = sc->s3.tmp.peer_sigalg->name;
  return 1;
  case 108:
    if (sc->s3.tmp.peer_sigalg == ((void *)0))
      return 0;
  *(int *)parg = sc->s3.tmp.peer_sigalg->hash;
  return 1;
  case 140:
    if (parg == ((void *)0) || sc->s3.tmp.sigalg == ((void *)0))
      return 0;
  *(const char * *)parg = sc->s3.tmp.sigalg->name;
  return 1;
  case 132:
    if (sc->s3.tmp.sigalg == ((void *)0))
      return 0;
  *(int *)parg = sc->s3.tmp.sigalg->hash;
  return 1;
  case 109:
    if (sc->session == ((void *)0) || sc->s3.peer_tmp == ((void *)0)) {
      return 0;
    } else {
      if (!EVP_PKEY_up_ref(sc->s3.peer_tmp))
        return 0;
      *(EVP_PKEY * *)parg = sc->s3.peer_tmp;
      return 1;
    }
  case 133:
    if (sc->session == ((void *)0) || sc->s3.tmp.pkey == ((void *)0)) {
      return 0;
    } else {
      if (!EVP_PKEY_up_ref(sc->s3.tmp.pkey))
        return 0;
      *(EVP_PKEY * *)parg = sc->s3.tmp.pkey;
      return 1;
    }
  case 111:
    {
      const unsigned char * * pformat = parg;
      if (sc->ext.peer_ecpointformats == ((void *)0))
        return 0;
      *pformat = sc->ext.peer_ecpointformats;
      return (int)sc->ext.peer_ecpointformats_len;
    }
  case 135:
    {
      if (parg != ((void *)0)) {
        *(uint16_t * *)parg = (uint16_t *)sc->ext.peer_supportedgroups;
      }
      return (int)sc->ext.peer_supportedgroups_len;
    }
  case 16:
    sc->msg_callback_arg = parg;
  return 1;
  default:
    break;
  }
  return ret;
}

c_fn long ssl3_callback_ctrl(SSL * s, int cmd, void (*fp)(void)) {
  int ret = 0;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ret;
  switch (cmd) {
  case 6:
    sc->cert->dh_tmp_cb = (DH *(*)(SSL *, int, int))fp;
  ret = 1;
  break;
  case 56:
    sc->ext.debug_cb = (void (*)(SSL *, int, int, const unsigned char *, int, void *))fp;
  ret = 1;
  break;
  case 79:
    sc->not_resumable_session_cb = (int (*)(SSL *, int))fp;
  ret = 1;
  break;
  case 15:
    sc->msg_callback = (ossl_msg_cb)fp;
  return 1;
  default:
    break;
  }
  return ret;
}

c_typedef int (*c2lean_fp_3)(SSL *, void *);

c_fn long ssl3_ctx_ctrl(SSL_CTX * ctx, int cmd, long larg, void * parg) {
  switch (cmd) {
  case 3:
    {
      EVP_PKEY * pkdh = ((void *)0);
      if (parg == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 4434, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
      pkdh = ssl_dh_to_pkey(parg);
      if (pkdh == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 4439, __func__), ERR_set_error)((20), ((5 | (2 << 18L))), ((void *)0));
        return 0;
      }
      if (!SSL_CTX_set0_tmp_dh_pkey(ctx, pkdh)) {
        EVP_PKEY_free(pkdh);
        return 0;
      }
      return 1;
    }
  case 6:
    {
      (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 4449, __func__), ERR_set_error)((20), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  case 118:
    ctx->cert->dh_tmp_auto = larg;
  return 1;
  case 4:
    {
      if (parg == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 4459, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
      return ssl_set_tmp_ecdh_groups(&ctx->ext.supportedgroups, &ctx->ext.supportedgroups_len, &ctx->ext.keyshares, &ctx->ext.keyshares_len, &ctx->ext.tuples, &ctx->ext.tuples_len, parg);
    }
  case 54:
    ctx->ext.servername_arg = parg;
  break;
  case 59:
  case 58:
    {
      unsigned char * keys = parg;
      long tick_keylen = ((sizeof((ctx->ext.tick_key_name))) + (sizeof((ctx->ext.secure->tick_hmac_key))) + (sizeof((ctx->ext.secure->tick_aes_key))));
      if (keys == ((void *)0))
        return tick_keylen;
      if (larg != tick_keylen) {
        (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 4481, __func__), ERR_set_error)((20), (325), ((void *)0));
        return 0;
      }
      if (cmd == 59) {
        memcpy(ctx->ext.tick_key_name, keys, (sizeof((ctx->ext.tick_key_name))));
        memcpy(ctx->ext.secure->tick_hmac_key, keys + (sizeof((ctx->ext.tick_key_name))), (sizeof((ctx->ext.secure->tick_hmac_key))));
        memcpy(ctx->ext.secure->tick_aes_key, keys + (sizeof((ctx->ext.tick_key_name))) + (sizeof((ctx->ext.secure->tick_hmac_key))), (sizeof((ctx->ext.secure->tick_aes_key))));
      } else {
        memcpy(keys, ctx->ext.tick_key_name, (sizeof((ctx->ext.tick_key_name))));
        memcpy(keys + (sizeof((ctx->ext.tick_key_name))), ctx->ext.secure->tick_hmac_key, (sizeof((ctx->ext.secure->tick_hmac_key))));
        memcpy(keys + (sizeof((ctx->ext.tick_key_name))) + (sizeof((ctx->ext.secure->tick_hmac_key))), ctx->ext.secure->tick_aes_key, (sizeof((ctx->ext.secure->tick_aes_key))));
      }
      return 1;
    }
  case 127:
    return ctx->ext.status_type;
  case 65:
    ctx->ext.status_type = larg;
  break;
  case 64:
    ctx->ext.status_arg = parg;
  return 1;
  case 129:
    *(void * *)parg = ctx->ext.status_arg;
  break;
  case 128:
    *(c2lean_fp_3 *)parg = ctx->ext.status_cb;
  break;
  case 79:
    ctx->srp_ctx.srp_Mask |= 32U;
  CRYPTO_free(ctx->srp_ctx.login, "ssl/s3_lib.c", 4528);
  ctx->srp_ctx.login = ((void *)0);
  if (parg == ((void *)0))
    break;
  if (strlen((const char *)parg) > 255 || strlen((const char *)parg) < 1) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 4533, __func__), ERR_set_error)((20), (357), ((void *)0));
    return 0;
  }
  if ((ctx->srp_ctx.login = CRYPTO_strdup((char *)parg, "ssl/s3_lib.c", 4536)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 4537, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  break;
  case 81:
    ctx->srp_ctx.SRP_give_srp_client_pwd_callback = srp_password_from_info_cb;
  if (ctx->srp_ctx.info != ((void *)0))
    CRYPTO_free(ctx->srp_ctx.info, "ssl/s3_lib.c", 4544);
  if ((ctx->srp_ctx.info = CRYPTO_strdup((char *)parg, "ssl/s3_lib.c", 4545)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 4546, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  break;
  case 78:
    ctx->srp_ctx.srp_Mask |= 32U;
  ctx->srp_ctx.SRP_cb_arg = parg;
  break;
  case 80:
    ctx->srp_ctx.strength = larg;
  break;
  case 91:
    return tls1_set_groups(&ctx->ext.supportedgroups, &ctx->ext.supportedgroups_len, &ctx->ext.keyshares, &ctx->ext.keyshares_len, &ctx->ext.tuples, &ctx->ext.tuples_len, parg, larg);
  case 92:
    return tls1_set_groups_list(ctx, &ctx->ext.supportedgroups, &ctx->ext.supportedgroups_len, &ctx->ext.keyshares, &ctx->ext.keyshares_len, &ctx->ext.tuples, &ctx->ext.tuples_len, parg);
  case 139:
    return tls1_get0_implemented_groups(ctx->min_proto_version, ctx->max_proto_version, ctx->group_list, ctx->group_list_len, larg, parg);
  case 97:
    return tls1_set_sigalgs(ctx->cert, parg, larg, 0);
  case 98:
    return tls1_set_sigalgs_list(ctx, ctx->cert, parg, 0);
  case 101:
    return tls1_set_sigalgs(ctx->cert, parg, larg, 1);
  case 102:
    return tls1_set_sigalgs_list(ctx, ctx->cert, parg, 1);
  case 104:
    return ssl3_set_req_cert_type(ctx->cert, parg, larg);
  case 105:
    return ssl_build_cert_chain(((void *)0), ctx, larg);
  case 106:
    return ssl_cert_set_cert_store(ctx->cert, parg, 0, larg);
  case 107:
    return ssl_cert_set_cert_store(ctx->cert, parg, 1, larg);
  case 137:
    return ssl_cert_get_cert_store(ctx->cert, parg, 0);
  case 138:
    return ssl_cert_get_cert_store(ctx->cert, parg, 1);
  case 14:
    if (ctx->extra_certs == ((void *)0)) {
      if ((ctx->extra_certs = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk))) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 4619, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
        return 0;
      }
    }
  if (!OPENSSL_sk_push(ossl_check_X509_sk_type(ctx->extra_certs), ossl_check_X509_type((X509 *)parg))) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 4624, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  break;
  case 82:
    if (ctx->extra_certs == ((void *)0) && larg == 0)
      *(struct stack_st_X509 * *)parg = ctx->cert->key->chain;
    else
      *(struct stack_st_X509 * *)parg = ctx->extra_certs;
  break;
  case 83:
    OSSL_STACK_OF_X509_free(ctx->extra_certs);
  ctx->extra_certs = ((void *)0);
  break;
  case 88:
    if (larg)
      return ssl_cert_set1_chain(((void *)0), ctx, (struct stack_st_X509 *)parg);
    else
      return ssl_cert_set0_chain(((void *)0), ctx, (struct stack_st_X509 *)parg);
  case 89:
    if (larg)
      return ssl_cert_add1_chain_cert(((void *)0), ctx, (X509 *)parg);
    else
      return ssl_cert_add0_chain_cert(((void *)0), ctx, (X509 *)parg);
  case 115:
    *(struct stack_st_X509 * *)parg = ctx->cert->key->chain;
  break;
  case 116:
    return ssl_cert_select_current(ctx->cert, (X509 *)parg);
  case 117:
    return ssl_cert_set_current(ctx->cert, larg);
  default:
    return 0;
  }
  return 1;
}

c_fn long ssl3_ctx_callback_ctrl(SSL_CTX * ctx, int cmd, void (*fp)(void)) {
  switch (cmd) {
  case 6:
    {
      ctx->cert->dh_tmp_cb = (DH *(*)(SSL *, int, int))fp;
    }
  break;
  case 53:
    ctx->ext.servername_cb = (int (*)(SSL *, int *, void *))fp;
  break;
  case 63:
    ctx->ext.status_cb = (int (*)(SSL *, void *))fp;
  break;
  case 72:
    ctx->ext.ticket_key_cb = (int (*)(SSL *, unsigned char *, unsigned char *, EVP_CIPHER_CTX *, HMAC_CTX *, int))fp;
  break;
  case 76:
    ctx->srp_ctx.srp_Mask |= 32U;
  ctx->srp_ctx.SRP_verify_param_callback = (int (*)(SSL *, void *))fp;
  break;
  case 75:
    ctx->srp_ctx.srp_Mask |= 32U;
  ctx->srp_ctx.TLS_ext_srp_username_callback = (int (*)(SSL *, int *, void *))fp;
  break;
  case 77:
    ctx->srp_ctx.srp_Mask |= 32U;
  ctx->srp_ctx.SRP_give_srp_client_pwd_callback = (char *(*)(SSL *, void *))fp;
  break;
  case 79:
    {
      ctx->not_resumable_session_cb = (int (*)(SSL *, int))fp;
    }
  break;
  default:
    return 0;
  }
  return 1;
}

c_fn int SSL_CTX_set_tlsext_ticket_key_evp_cb(SSL_CTX * ctx, int (*fp)(SSL *, unsigned char *, unsigned char *, EVP_CIPHER_CTX *, EVP_MAC_CTX *, int)) {
  ctx->ext.ticket_key_evp_cb = fp;
  return 1;
}

c_fn const SSL_CIPHER * ssl3_get_cipher_by_id(uint32_t id) {
  SSL_CIPHER c;
  const SSL_CIPHER * cp;
  c.id = id;
  cp = OBJ_bsearch_ssl_cipher_id(&c, tls13_ciphers, ((sizeof((tls13_ciphers))) / (sizeof(((tls13_ciphers)[0])))));
  if (cp != ((void *)0))
    return cp;
  cp = OBJ_bsearch_ssl_cipher_id(&c, ssl3_ciphers, ((sizeof((ssl3_ciphers))) / (sizeof(((ssl3_ciphers)[0])))));
  if (cp != ((void *)0))
    return cp;
  return OBJ_bsearch_ssl_cipher_id(&c, ssl3_scsvs, ((sizeof((ssl3_scsvs))) / (sizeof(((ssl3_scsvs)[0])))));
}

c_fn const SSL_CIPHER * ssl3_get_tls13_cipher_by_std_name(const char * stdname) {
  SSL_CIPHER * end = &tls13_ciphers[((sizeof((tls13_ciphers))) / (sizeof(((tls13_ciphers)[0]))))];
  {
    SSL_CIPHER * c = tls13_ciphers;
    for (; c < end; ++c) {
      if (c->stdname == ((void *)0))
        continue;
      if (OPENSSL_strcasecmp(stdname, c->stdname) == 0)
        return c;
    }
  }
  return ((void *)0);
}

c_fn const SSL_CIPHER * ssl3_get_cipher_by_std_name(const char * stdname) {
  SSL_CIPHER * tbl;
  SSL_CIPHER * alltabs[2] = { ssl3_ciphers, ssl3_scsvs };
  size_t i;
  size_t j;
  size_t tblsize[2] = { ((sizeof((ssl3_ciphers))) / (sizeof(((ssl3_ciphers)[0])))), ((sizeof((ssl3_scsvs))) / (sizeof(((ssl3_scsvs)[0])))) };
  for (j = 0; j < ((sizeof((alltabs))) / (sizeof(((alltabs)[0])))); j++) {
    for (i = 0, tbl = alltabs[j]; i < tblsize[j]; i++, tbl++) {
      if (tbl->stdname == ((void *)0))
        continue;
      if (OPENSSL_strcasecmp(stdname, tbl->stdname) == 0) {
        return tbl;
      }
    }
  }
  return ((void *)0);
}

c_fn const SSL_CIPHER * ssl3_get_cipher_by_char(const unsigned char * p) {
  return ssl3_get_cipher_by_id(50331648 | ((uint32_t)p[0] << 8L) | (uint32_t)p[1]);
}

c_fn int ssl3_put_cipher_by_char(const SSL_CIPHER * c, WPACKET * pkt, size_t * len) {
  if ((c->id & 4278190080U) != 50331648) {
    *len = 0;
    return 1;
  }
  if (!WPACKET_put_bytes__((pkt), (c->id & 65535), 2))
    return 0;
  *len = 2;
  return 1;
}

c_fn const SSL_CIPHER * ssl3_choose_cipher(SSL_CONNECTION * s, struct stack_st_SSL_CIPHER * clnt, struct stack_st_SSL_CIPHER * srvr) {
  const SSL_CIPHER * c;
  const SSL_CIPHER * ret = ((void *)0);
  struct stack_st_SSL_CIPHER * prio;
  struct stack_st_SSL_CIPHER * allow;
  int i;
  int ii;
  int ok;
  int prefer_sha256 = 0;
  unsigned long alg_k = 0;
  unsigned long alg_a = 0;
  unsigned long mask_k = 0;
  unsigned long mask_a = 0;
  struct stack_st_SSL_CIPHER * prio_chacha = ((void *)0);
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "Server has %d from %p:\x0a", OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(srvr)), (void *)srvr);
      for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(srvr)); ++i) {
        c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(srvr), (i)));
        BIO_printf(trc_out, "%p:%s\x0a", (void *)c, c->name);
      }
      BIO_printf(trc_out, "Client sent %d from %p:\x0a", OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(clnt)), (void *)clnt);
      for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(clnt)); ++i) {
        c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(clnt), (i)));
        BIO_printf(trc_out, "%p:%s\x0a", (void *)c, c->name);
      }
    }
  } while (0);
  if ((s->cert->cert_flags & 196608)) {
    prio = srvr;
    allow = clnt;
  } else
    if (s->options & ((uint64_t)1 << (uint64_t)22)) {
      prio = srvr;
      allow = clnt;
      if (s->options & ((uint64_t)1 << (uint64_t)21) && OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(clnt)) > 0) {
        c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(clnt), (0)));
        if (c->algorithm_enc == (1U << 17)) {
          int num = OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(srvr));
          int found = 0;
          for (i = 0; i < num; i++) {
            c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(srvr), (i)));
            if (c->algorithm_enc == (1U << 17)) {
              found = 1;
              break;
            }
          }
          if (found) {
            prio_chacha = ((struct stack_st_SSL_CIPHER *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_SSL_CIPHER_compfunc_type(((void *)0)), (num)), sk_SSL_CIPHER_cmpfunc_thunk), sk_SSL_CIPHER_copyfunc_thunk), sk_SSL_CIPHER_freefunc_thunk));
            if (prio_chacha != ((void *)0)) {
              OPENSSL_sk_push(ossl_check_SSL_CIPHER_sk_type(prio_chacha), ossl_check_SSL_CIPHER_type(c));
              for (i++; i < num; i++) {
                c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(srvr), (i)));
                if (c->algorithm_enc == (1U << 17))
                  OPENSSL_sk_push(ossl_check_SSL_CIPHER_sk_type(prio_chacha), ossl_check_SSL_CIPHER_type(c));
              }
              for (i = 0; i < num; i++) {
                c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(srvr), (i)));
                if (c->algorithm_enc != (1U << 17))
                  OPENSSL_sk_push(ossl_check_SSL_CIPHER_sk_type(prio_chacha), ossl_check_SSL_CIPHER_type(c));
              }
              prio = prio_chacha;
            }
          }
        }
      }
    } else {
      prio = clnt;
      allow = srvr;
    }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    size_t j;
    if (s->psk_server_callback != ((void *)0)) {
      for (j = 0; j < s->ssl_pkey_num && !ssl_has_cert(s, (int)j); j++)
        ;
      if (j == s->ssl_pkey_num) {
        prefer_sha256 = 1;
      }
    }
  } else {
    tls1_set_cert_validity(s);
    ssl_set_masks(s);
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(prio)); i++) {
    int minversion;
    int maxversion;
    c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(prio), (i)));
    minversion = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? c->min_dtls : c->min_tls;
    maxversion = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? c->max_dtls : c->max_tls;
    if (minversion <= 0 || maxversion <= 0 || ssl_version_cmp(s, s->version, minversion) < 0 || ssl_version_cmp(s, s->version, maxversion) > 0)
      continue;
    if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
      mask_k = s->s3.tmp.mask_k;
      mask_a = s->s3.tmp.mask_a;
      if (s->srp_ctx.srp_Mask & 32U) {
        mask_k |= 32U;
        mask_a |= 64U;
      }
      alg_k = c->algorithm_mkey;
      alg_a = c->algorithm_auth;
      if ((alg_k & (8U | 64U | 128U | 256U)) && s->psk_server_callback == ((void *)0))
        continue;
      ok = (alg_k & mask_k) && (alg_a & mask_a);
      ((void)0);
      if (alg_k & (2U | 256U))
        ok = ok && tls1_check_ffdhe_tmp_key(s, c->id);
      if (alg_k & (4U | 128U))
        ok = ok && tls1_check_ec_tmp_key(s, c->id);
      if (!ok)
        continue;
    }
    ii = OPENSSL_sk_find(ossl_check_SSL_CIPHER_sk_type(allow), ossl_check_SSL_CIPHER_type(c));
    if (ii >= 0) {
      if (!ssl_security(s, (2 | (1 << 16)), c->strength_bits, 0, (void *)c))
        continue;
      if ((alg_k & 4U) && (alg_a & 8U) && s->s3.is_probably_safari) {
        if (!ret)
          ret = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(allow), (ii)));
        continue;
      }
      if (prefer_sha256) {
        const SSL_CIPHER * tmp = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(allow), (ii)));
        const EVP_MD * md = ssl_md(((s)->ssl.ctx), tmp->algorithm2);
        if (md != ((void *)0) && EVP_MD_is_a(md, "SHA2-256")) {
          ret = tmp;
          break;
        }
        if (ret == ((void *)0))
          ret = tmp;
        continue;
      }
      ret = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(allow), (ii)));
      break;
    }
  }
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(prio_chacha));
  return ret;
}

c_fn int ssl3_get_req_cert_type(SSL_CONNECTION * s, WPACKET * pkt) {
  uint32_t alg_k;
  uint32_t alg_a = 0;
  if (s->cert->ctype)
    return WPACKET_memcpy(pkt, s->cert->ctype, s->cert->ctype_len);
  ssl_set_sig_mask(&alg_a, s, (14 | (5 << 16)));
  alg_k = s->s3.tmp.new_cipher->algorithm_mkey;
  if (s->version >= 769 && (alg_k & 16U))
    if (!WPACKET_put_bytes__((pkt), (22), 1) || !WPACKET_put_bytes__((pkt), (67), 1) || !WPACKET_put_bytes__((pkt), (68), 1) || !WPACKET_put_bytes__((pkt), (238), 1) || !WPACKET_put_bytes__((pkt), (239), 1))
      return 0;
  if (s->version >= 771 && (alg_k & 512U))
    if (!WPACKET_put_bytes__((pkt), (67), 1) || !WPACKET_put_bytes__((pkt), (68), 1))
      return 0;
  if (!(alg_a & 1U) && !WPACKET_put_bytes__((pkt), (1), 1))
    return 0;
  if (!(alg_a & 2U) && !WPACKET_put_bytes__((pkt), (2), 1))
    return 0;
  if (s->version >= 769 && !(alg_a & 8U) && !WPACKET_put_bytes__((pkt), (64), 1))
    return 0;
  return 1;
}

c_fn static int ssl3_set_req_cert_type(CERT * c, const unsigned char * p, size_t len) {
  CRYPTO_free(c->ctype, "ssl/s3_lib.c", 5060);
  c->ctype = ((void *)0);
  c->ctype_len = 0;
  if (p == ((void *)0) || len == 0)
    return 1;
  if (len > 255)
    return 0;
  c->ctype = CRYPTO_memdup((p), len, "ssl/s3_lib.c", 5067);
  if (c->ctype == ((void *)0))
    return 0;
  c->ctype_len = len;
  return 1;
}

c_fn int ssl3_shutdown(SSL * s) {
  int ret;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  if (sc->quiet_shutdown || SSL_in_before(s)) {
    sc->shutdown = (1 | 2);
    return 1;
  }
  if (!(sc->shutdown & 1)) {
    sc->shutdown |= 1;
    ssl3_send_alert(sc, 1, 0);
    if (sc->s3.alert_dispatch != 0)
      return -1;
  } else
    if (sc->s3.alert_dispatch != 0) {
      ret = s->method->ssl_dispatch_alert(s);
      if (ret == -1) {
        return ret;
      }
    } else
      if (!(sc->shutdown & 2)) {
        size_t readbytes;
        s->method->ssl_read_bytes(s, 0, ((void *)0), ((void *)0), 0, 0, &readbytes);
        if (!(sc->shutdown & 2)) {
          return -1;
        }
      }
  if ((sc->shutdown == (1 | 2)) && sc->s3.alert_dispatch == 0)
    return 1;
  else
    return 0;
}

c_fn int ssl3_write(SSL * s, const void * buf, size_t len, size_t * written) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  (*__errno_location()) = 0;
  if (sc->s3.renegotiate)
    ssl3_renegotiate_check(s, 0);
  return s->method->ssl_write_bytes(s, 23, buf, len, written);
}

c_fn static int ssl3_read_internal(SSL * s, void * buf, size_t len, int peek, size_t * readbytes) {
  int ret;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  (*__errno_location()) = 0;
  if (sc->s3.renegotiate)
    ssl3_renegotiate_check(s, 0);
  sc->s3.in_read_app_data = 1;
  ret = s->method->ssl_read_bytes(s, 23, ((void *)0), buf, len, peek, readbytes);
  if ((ret == -1) && (sc->s3.in_read_app_data == 2)) {
    ossl_statem_set_in_handshake(sc, 1);
    ret = s->method->ssl_read_bytes(s, 23, ((void *)0), buf, len, peek, readbytes);
    ossl_statem_set_in_handshake(sc, 0);
  } else
    sc->s3.in_read_app_data = 0;
  return ret;
}

c_fn int ssl3_read(SSL * s, void * buf, size_t len, size_t * readbytes) {
  return ssl3_read_internal(s, buf, len, 0, readbytes);
}

c_fn int ssl3_peek(SSL * s, void * buf, size_t len, size_t * readbytes) {
  return ssl3_read_internal(s, buf, len, 1, readbytes);
}

c_fn int ssl3_renegotiate(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  if (sc->handshake_func == ((void *)0))
    return 1;
  sc->s3.renegotiate = 1;
  return 1;
}

c_fn int ssl3_renegotiate_check(SSL * s, int initok) {
  int ret = 0;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  if (sc->s3.renegotiate) {
    if (!RECORD_LAYER_read_pending(&sc->rlayer) && !RECORD_LAYER_write_pending(&sc->rlayer) && (initok || !SSL_in_init(s))) {
      ossl_statem_set_renegotiate(sc);
      sc->s3.renegotiate = 0;
      sc->s3.num_renegotiations++;
      sc->s3.total_renegotiations++;
      ret = 1;
    }
  }
  return ret;
}

c_fn long ssl_get_algorithm2(SSL_CONNECTION * s) {
  long alg2;
  SSL * ssl = (&(s)->ssl);
  if (s->s3.tmp.new_cipher == ((void *)0))
    return -1;
  alg2 = s->s3.tmp.new_cipher->algorithm2;
  if (ssl->method->ssl3_enc->enc_flags & 4) {
    if (alg2 == (9 | (9 << 8)))
      return 4 | (4 << 8);
  } else
    if (s->s3.tmp.new_cipher->algorithm_mkey & (8U | 64U | 128U | 256U)) {
      if (alg2 == (5 | (5 << 8)))
        return 9 | (9 << 8);
    }
  return alg2;
}

c_fn int ssl_fill_hello_random(SSL_CONNECTION * s, int server, unsigned char * result, size_t len, DOWNGRADE dgrd) {
  int send_time = 0;
  int ret;
  if (len < 4)
    return 0;
  if (server)
    send_time = (s->mode & 64U) != 0;
  else
    send_time = (s->mode & 32U) != 0;
  if (send_time) {
    unsigned long Time = (unsigned long)time(((void *)0));
    unsigned char * p = result;
    (*((p)++) = (unsigned char)(((Time) >> 24) & 255), *((p)++) = (unsigned char)(((Time) >> 16) & 255), *((p)++) = (unsigned char)(((Time) >> 8) & 255), *((p)++) = (unsigned char)(((Time)) & 255));
    ret = RAND_bytes_ex(((s)->ssl.ctx)->libctx, p, len - 4, 0);
  } else {
    ret = RAND_bytes_ex(((s)->ssl.ctx)->libctx, result, len, 0);
  }
  if (ret > 0) {
    if (!__builtin_expect(!!(((sizeof((tls11downgrade))) < len) != 0), 1) || !__builtin_expect(!!(((sizeof((tls12downgrade))) < len) != 0), 1))
      return 0;
    if (dgrd == DOWNGRADE_TO_1_2)
      memcpy(result + len - (sizeof((tls12downgrade))), tls12downgrade, (sizeof((tls12downgrade))));
    else
      if (dgrd == DOWNGRADE_TO_1_1)
        memcpy(result + len - (sizeof((tls11downgrade))), tls11downgrade, (sizeof((tls11downgrade))));
  }
  return ret;
}

c_fn int ssl_generate_master_secret(SSL_CONNECTION * s, unsigned char * pms, size_t pmslen, int free_pms) {
  unsigned long alg_k = s->s3.tmp.new_cipher->algorithm_mkey;
  int ret = 0;
  SSL * ssl = (&(s)->ssl);
  if (alg_k & (8U | 64U | 128U | 256U)) {
    unsigned char * pskpms;
    unsigned char * t;
    size_t psklen = s->s3.tmp.psklen;
    size_t pskpmslen;
    if (alg_k & 8U)
      pmslen = psklen;
    pskpmslen = 4 + pmslen + psklen;
    pskpms = CRYPTO_malloc(pskpmslen, "ssl/s3_lib.c", 5321);
    if (pskpms == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5323, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    t = pskpms;
    (((t)[0] = (unsigned char)(((pmslen) >> 8) & 255), (t)[1] = (unsigned char)(((pmslen)) & 255)), (t) += 2);
    if (alg_k & 8U)
      memset(t, 0, pmslen);
    else
      memcpy(t, pms, pmslen);
    t += pmslen;
    (((t)[0] = (unsigned char)(((psklen) >> 8) & 255), (t)[1] = (unsigned char)(((psklen)) & 255)), (t) += 2);
    memcpy(t, s->s3.tmp.psk, psklen);
    CRYPTO_clear_free(s->s3.tmp.psk, psklen, "ssl/s3_lib.c", 5336);
    s->s3.tmp.psk = ((void *)0);
    s->s3.tmp.psklen = 0;
    if (!ssl->method->ssl3_enc->generate_master_secret(s, s->session->master_key, pskpms, pskpmslen, &s->session->master_key_length)) {
      CRYPTO_clear_free(pskpms, pskpmslen, "ssl/s3_lib.c", 5342);
      goto err;
    }
    CRYPTO_clear_free(pskpms, pskpmslen, "ssl/s3_lib.c", 5346);
  } else {
    if (!ssl->method->ssl3_enc->generate_master_secret(s, s->session->master_key, pms, pmslen, &s->session->master_key_length)) {
      goto err;
    }
  }
  ret = 1;
  err:
  if (pms) {
    if (free_pms)
      CRYPTO_clear_free(pms, pmslen, "ssl/s3_lib.c", 5365);
    else
      OPENSSL_cleanse(pms, pmslen);
  }
  if (s->server == 0) {
    s->s3.tmp.pms = ((void *)0);
    s->s3.tmp.pmslen = 0;
  }
  return ret;
}

c_fn EVP_PKEY * ssl_generate_pkey(SSL_CONNECTION * s, EVP_PKEY * pm) {
  EVP_PKEY_CTX * pctx = ((void *)0);
  EVP_PKEY * pkey = ((void *)0);
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (pm == ((void *)0))
    return ((void *)0);
  pctx = EVP_PKEY_CTX_new_from_pkey(sctx->libctx, pm, sctx->propq);
  if (pctx == ((void *)0))
    goto err;
  if (EVP_PKEY_keygen_init(pctx) <= 0)
    goto err;
  if (EVP_PKEY_keygen(pctx, &pkey) <= 0) {
    EVP_PKEY_free(pkey);
    pkey = ((void *)0);
  }
  err:
  EVP_PKEY_CTX_free(pctx);
  return pkey;
}

c_fn EVP_PKEY * ssl_generate_pkey_group(SSL_CONNECTION * s, uint16_t id) {
  SSL_CTX * sctx = ((s)->ssl.ctx);
  const TLS_GROUP_INFO * ginf = tls1_group_id_lookup(sctx, id);
  EVP_PKEY_CTX * pctx = ((void *)0);
  EVP_PKEY * pkey = ((void *)0);
  if (ginf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5409, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  pctx = EVP_PKEY_CTX_new_from_name(sctx->libctx, ginf->algorithm, sctx->propq);
  if (pctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5417, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_keygen_init(pctx) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5421, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_CTX_set_group_name(pctx, ginf->realname) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5425, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_keygen(pctx, &pkey) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5429, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    EVP_PKEY_free(pkey);
    pkey = ((void *)0);
  }
  err:
  EVP_PKEY_CTX_free(pctx);
  return pkey;
}

c_fn EVP_PKEY * ssl_generate_param_group(SSL_CONNECTION * s, uint16_t id) {
  SSL_CTX * sctx = ((s)->ssl.ctx);
  EVP_PKEY_CTX * pctx = ((void *)0);
  EVP_PKEY * pkey = ((void *)0);
  const TLS_GROUP_INFO * ginf = tls1_group_id_lookup(sctx, id);
  if (ginf == ((void *)0))
    goto err;
  pctx = EVP_PKEY_CTX_new_from_name(sctx->libctx, ginf->algorithm, sctx->propq);
  if (pctx == ((void *)0))
    goto err;
  if (EVP_PKEY_paramgen_init(pctx) <= 0)
    goto err;
  if (EVP_PKEY_CTX_set_group_name(pctx, ginf->realname) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5460, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_paramgen(pctx, &pkey) <= 0) {
    EVP_PKEY_free(pkey);
    pkey = ((void *)0);
  }
  err:
  EVP_PKEY_CTX_free(pctx);
  return pkey;
}

c_fn int ssl_gensecret(SSL_CONNECTION * s, unsigned char * pms, size_t pmslen) {
  int rv = 0;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if (!s->hit)
      rv = tls13_generate_secret(s, ssl_handshake_md(s), ((void *)0), ((void *)0), 0, (unsigned char *)&s->early_secret);
    else
      rv = 1;
    rv = rv && tls13_generate_handshake_secret(s, pms, pmslen);
  } else {
    rv = ssl_generate_master_secret(s, pms, pmslen, 0);
  }
  return rv;
}

c_fn int ssl_derive(SSL_CONNECTION * s, EVP_PKEY * privkey, EVP_PKEY * pubkey, int gensecret) {
  int rv = 0;
  unsigned char * pms = ((void *)0);
  size_t pmslen = 0;
  EVP_PKEY_CTX * pctx;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (privkey == ((void *)0) || pubkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5509, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  pctx = EVP_PKEY_CTX_new_from_pkey(sctx->libctx, privkey, sctx->propq);
  ;
  if (EVP_PKEY_derive_init(pctx) <= 0 || EVP_PKEY_derive_set_peer(pctx, pubkey) <= 0 || EVP_PKEY_derive(pctx, ((void *)0), &pmslen) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5520, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && EVP_PKEY_is_a(privkey, "DH"))
    EVP_PKEY_CTX_set_dh_pad(pctx, 1);
  pms = CRYPTO_malloc(pmslen, "ssl/s3_lib.c", 5527);
  if (pms == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5529, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_derive(pctx, pms, &pmslen) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5537, __func__), ossl_statem_fatal)((s), (47), (108), ((void *)0));
    goto err;
  }
  if (gensecret) {
    rv = ssl_gensecret(s, pms, pmslen);
  } else {
    s->s3.tmp.pms = pms;
    s->s3.tmp.pmslen = pmslen;
    pms = ((void *)0);
    rv = 1;
  }
  err:
  CRYPTO_clear_free(pms, pmslen, "ssl/s3_lib.c", 5553);
  ;
  EVP_PKEY_CTX_free(pctx);
  return rv;
}

c_fn int ssl_decapsulate(SSL_CONNECTION * s, EVP_PKEY * privkey, const unsigned char * ct, size_t ctlen, int gensecret) {
  int rv = 0;
  unsigned char * pms = ((void *)0);
  size_t pmslen = 0;
  EVP_PKEY_CTX * pctx;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (privkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5571, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  pctx = EVP_PKEY_CTX_new_from_pkey(sctx->libctx, privkey, sctx->propq);
  ;
  if (EVP_PKEY_decapsulate_init(pctx, ((void *)0)) <= 0 || EVP_PKEY_decapsulate(pctx, ((void *)0), &pmslen, ct, ctlen) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5581, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  pms = CRYPTO_malloc(pmslen, "ssl/s3_lib.c", 5585);
  if (pms == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5587, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_decapsulate(pctx, pms, &pmslen, ct, ctlen) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5592, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (gensecret) {
    rv = ssl_gensecret(s, pms, pmslen);
  } else {
    s->s3.tmp.pms = pms;
    s->s3.tmp.pmslen = pmslen;
    pms = ((void *)0);
    rv = 1;
  }
  err:
  CRYPTO_clear_free(pms, pmslen, "ssl/s3_lib.c", 5608);
  ;
  EVP_PKEY_CTX_free(pctx);
  return rv;
}

c_fn int ssl_encapsulate(SSL_CONNECTION * s, EVP_PKEY * pubkey, unsigned char * * ctp, size_t * ctlenp, int gensecret) {
  int rv = 0;
  unsigned char * pms = ((void *)0);
  unsigned char * ct = ((void *)0);
  size_t pmslen = 0;
  size_t ctlen = 0;
  EVP_PKEY_CTX * pctx;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (pubkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5625, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  pctx = EVP_PKEY_CTX_new_from_pkey(sctx->libctx, pubkey, sctx->propq);
  ;
  if (EVP_PKEY_encapsulate_init(pctx, ((void *)0)) <= 0 || EVP_PKEY_encapsulate(pctx, ((void *)0), &ctlen, ((void *)0), &pmslen) <= 0 || pmslen == 0 || ctlen == 0) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5636, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  pms = CRYPTO_malloc(pmslen, "ssl/s3_lib.c", 5640);
  ct = CRYPTO_malloc(ctlen, "ssl/s3_lib.c", 5641);
  if (pms == ((void *)0) || ct == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5643, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_encapsulate(pctx, ct, &ctlen, pms, &pmslen) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/s3_lib.c", 5648, __func__), ossl_statem_fatal)((s), (47), (108), ((void *)0));
    goto err;
  }
  if (gensecret) {
    rv = ssl_gensecret(s, pms, pmslen);
  } else {
    s->s3.tmp.pms = pms;
    s->s3.tmp.pmslen = pmslen;
    pms = ((void *)0);
    rv = 1;
  }
  if (rv > 0) {
    *ctp = ct;
    *ctlenp = ctlen;
    ct = ((void *)0);
  }
  err:
  CRYPTO_clear_free(pms, pmslen, "ssl/s3_lib.c", 5671);
  CRYPTO_free(ct, "ssl/s3_lib.c", 5672);
  ;
  EVP_PKEY_CTX_free(pctx);
  return rv;
}

c_fn const char * SSL_get0_group_name(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  unsigned int id;
  if (sc == ((void *)0))
    return ((void *)0);
  if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536)) && sc->s3.did_kex)
    id = sc->s3.group_id;
  else
    if (sc->session != ((void *)0))
      id = sc->session->kex_group;
    else
      return ((void *)0);
  return tls1_group_id2name(s->ctx, id);
}

c_fn const char * SSL_group_to_name(SSL * s, int nid) {
  int group_id = 0;
  const TLS_GROUP_INFO * cinf = ((void *)0);
  if (nid & 16777216)
    group_id = nid & 65535;
  else
    group_id = tls1_nid2group_id(nid);
  cinf = tls1_group_id_lookup(s->ctx, group_id);
  if (cinf != ((void *)0))
    return cinf->tlsname;
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.Ssl.S3Lib
