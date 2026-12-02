import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslStatem.StatemLib

open C99

c_tu_begin sourceTU "ssl/statem/statem_lib.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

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

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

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

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto void BUF_MEM_free(BUF_MEM * a);

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_proto size_t BUF_MEM_grow_clean(BUF_MEM * str, size_t len);

c_proto void BUF_reverse(unsigned char * out, const unsigned char * in, size_t siz);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_clear_error(void);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_MD_CTX_copy_ex(EVP_MD_CTX * out, const EVP_MD_CTX * in);

c_proto int EVP_DigestSign(EVP_MD_CTX * ctx, unsigned char * sigret, size_t * siglen, const unsigned char * tbs, size_t tbslen);

c_proto int EVP_DigestVerify(EVP_MD_CTX * ctx, const unsigned char * sigret, size_t siglen, const unsigned char * tbs, size_t tbslen);

c_proto int EVP_DigestSignInit_ex(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const char * mdname, OSSL_LIB_CTX * libctx, const char * props, EVP_PKEY * pkey, const OSSL_PARAM * params);

c_proto int EVP_DigestVerifyInit_ex(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const char * mdname, OSSL_LIB_CTX * libctx, const char * props, EVP_PKEY * pkey, const OSSL_PARAM * params);

c_proto int EVP_PKEY_get_id(const EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_missing_parameters(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_CTX_set_rsa_padding(EVP_PKEY_CTX * ctx, int pad_mode);

c_proto int EVP_PKEY_CTX_set_rsa_pss_saltlen(EVP_PKEY_CTX * ctx, int saltlen);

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

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_X509_EXTENSION;

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_fwd struct stack_st_OCSP_RESPONSE;

c_proto int X509_verify_cert(X509_STORE_CTX * ctx);

c_proto X509_STORE_CTX * X509_STORE_CTX_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto void X509_STORE_CTX_free(X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_init(X509_STORE_CTX * ctx, X509_STORE * trust_store, const X509 * target, struct stack_st_X509 * untrusted);

c_proto struct stack_st_X509 * X509_STORE_CTX_get0_chain(const X509_STORE_CTX * ctx);

c_proto extern int i2d_X509_PUBKEY(const X509_PUBKEY * a, unsigned char * * out);

c_proto extern int i2d_PUBKEY(const EVP_PKEY * a, unsigned char * * out);

c_proto EVP_PKEY * d2i_PUBKEY_ex(EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern void X509_NAME_free(X509_NAME * a);

c_proto extern X509_NAME * d2i_X509_NAME(X509_NAME * * a, const unsigned char * * in, long len);

c_proto extern int i2d_X509_NAME(const X509_NAME * a, unsigned char * * out);

c_proto extern int i2d_X509(const X509 * a, unsigned char * * out);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_proto const X509_PUBKEY * X509_get_X509_PUBKEY(const X509 * x);

c_proto int X509_NAME_cmp(const X509_NAME * a, const X509_NAME * b);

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

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SSL_CIPHER_sk_type(const struct stack_st_SSL_CIPHER * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_typedef enum { TLS_ST_BEFORE, TLS_ST_OK, DTLS_ST_CR_HELLO_VERIFY_REQUEST, TLS_ST_CR_SRVR_HELLO, TLS_ST_CR_CERT, TLS_ST_CR_COMP_CERT, TLS_ST_CR_CERT_STATUS, TLS_ST_CR_KEY_EXCH, TLS_ST_CR_CERT_REQ, TLS_ST_CR_SRVR_DONE, TLS_ST_CR_SESSION_TICKET, TLS_ST_CR_CHANGE, TLS_ST_CR_FINISHED, TLS_ST_CW_CLNT_HELLO, TLS_ST_CW_CERT, TLS_ST_CW_COMP_CERT, TLS_ST_CW_KEY_EXCH, TLS_ST_CW_CERT_VRFY, TLS_ST_CW_CHANGE, TLS_ST_CW_NEXT_PROTO, TLS_ST_CW_FINISHED, TLS_ST_SW_HELLO_REQ, TLS_ST_SR_CLNT_HELLO, DTLS_ST_SW_HELLO_VERIFY_REQUEST, TLS_ST_SW_SRVR_HELLO, TLS_ST_SW_CERT, TLS_ST_SW_COMP_CERT, TLS_ST_SW_KEY_EXCH, TLS_ST_SW_CERT_REQ, TLS_ST_SW_SRVR_DONE, TLS_ST_SR_CERT, TLS_ST_SR_COMP_CERT, TLS_ST_SR_KEY_EXCH, TLS_ST_SR_CERT_VRFY, TLS_ST_SR_NEXT_PROTO, TLS_ST_SR_CHANGE, TLS_ST_SR_FINISHED, TLS_ST_SW_SESSION_TICKET, TLS_ST_SW_CERT_STATUS, TLS_ST_SW_CHANGE, TLS_ST_SW_FINISHED, TLS_ST_SW_ENCRYPTED_EXTENSIONS, TLS_ST_CR_ENCRYPTED_EXTENSIONS, TLS_ST_CR_CERT_VRFY, TLS_ST_SW_CERT_VRFY, TLS_ST_CR_HELLO_REQ, TLS_ST_SW_KEY_UPDATE, TLS_ST_CW_KEY_UPDATE, TLS_ST_SR_KEY_UPDATE, TLS_ST_CR_KEY_UPDATE, TLS_ST_EARLY_DATA, TLS_ST_PENDING_EARLY_DATA_END, TLS_ST_CW_END_OF_EARLY_DATA, TLS_ST_SR_END_OF_EARLY_DATA, TLS_ST_CR_ACK, TLS_ST_CW_ACK, TLS_ST_SR_ACK, TLS_ST_SW_ACK } OSSL_HANDSHAKE_STATE;

c_proto int SSL_CTX_remove_session(SSL_CTX * ctx, SSL_SESSION * session);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_proto long SSL_ctrl(SSL * ssl, int cmd, long larg, void * parg);

c_proto const SSL_METHOD * TLS_method(void);

c_proto const SSL_METHOD * DTLS_method(void);

c_proto struct stack_st_SSL_CIPHER * SSL_get_ciphers(const SSL * s);

c_proto const struct stack_st_X509_NAME * SSL_get0_CA_list(const SSL * s);

c_proto struct stack_st_X509_NAME * SSL_get_client_CA_list(const SSL * s);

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

c_typedef enum { CON_FUNC_ERROR = 0, CON_FUNC_SUCCESS, CON_FUNC_DONT_SEND } CON_FUNC_RETURN;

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

c_proto int ossl_statem_accept(SSL * s);

c_proto int ossl_statem_connect(SSL * s);

c_proto void ossl_statem_fatal(SSL_CONNECTION * s, int al, int reason, const char * fmt, ...);

c_proto void ossl_statem_set_in_init(SSL_CONNECTION * s, int init);

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_quic_vlint_encode_len(uint64_t v) {
  if (v < 64)
    return 1;
  if (v < 16384)
    return 2;
  if (v < 1073741824)
    return 4;
  if (v <= (((uint64_t)1 << 62) - 1))
    return 8;
  return 0;
}

c_proto void ossl_quic_vlint_encode_n(unsigned char * buf, uint64_t v, int n);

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
c_fn static inline void wpacket_sub_free(WPACKET * pkt, WPACKET_SUB * sub) {
  if (sub == ((void *)0))
    return;
  if (sub->flags & 8) {
    uintptr_t idx = ((uintptr_t)sub - (uintptr_t)pkt->inline_subs) / (sizeof(WPACKET_SUB));
    pkt->nsubs |= (1 << idx);
    return;
  }
  CRYPTO_free(sub, "include/internal/packet_inline.h", 160);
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
c_fn static inline int put_quic_value(unsigned char * data, size_t value, size_t len) {
  if (data == ((void *)0))
    return 1;
  if (ossl_quic_vlint_encode_len(value) > len)
    return 0;
  ossl_quic_vlint_encode_n(data, value, (int)len);
  return 1;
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
c_fn static inline int wpacket_intern_close(WPACKET * pkt, WPACKET_SUB * sub, int doclose) {
  size_t packlen = pkt->written - sub->pwritten;
  if (packlen == 0 && (sub->flags & 1) != 0)
    return 0;
  if (packlen == 0 && sub->flags & 2) {
    if (!doclose)
      return 0;
    if ((pkt->curr - sub->lenbytes) == sub->packet_len) {
      pkt->written -= sub->lenbytes;
      pkt->curr -= sub->lenbytes;
    }
    sub->packet_len = 0;
    sub->lenbytes = 0;
  }
  if (sub->lenbytes > 0) {
    unsigned char * buf = (((pkt)->staticbuf != ((void *)0)) ? (pkt)->staticbuf : ((pkt)->buf != ((void *)0) ? (unsigned char *)(pkt)->buf->data : ((void *)0)));
    if (buf != ((void *)0)) {
      if ((sub->flags & 4) == 0) {
        if (!put_value(&buf[sub->packet_len], packlen, sub->lenbytes))
          return 0;
      } else {
        if (!put_quic_value(&buf[sub->packet_len], packlen, sub->lenbytes))
          return 0;
      }
    }
  } else
    if (pkt->endfirst && sub->parent != ((void *)0) && (packlen != 0 || (sub->flags & 2) == 0)) {
      size_t tmplen = packlen;
      size_t numlenbytes = 1;
      while ((tmplen = tmplen >> 8) > 0)
        numlenbytes++;
      if (!WPACKET_put_bytes___int(pkt, packlen, numlenbytes))
        return 0;
      if (packlen > 127) {
        numlenbytes |= 128;
        if (!WPACKET_put_bytes___int(pkt, numlenbytes, 1))
          return 0;
      }
    }
  if (doclose) {
    pkt->subs = sub->parent;
    wpacket_sub_free(pkt, sub);
  }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_close_int(WPACKET * pkt) {
  if (pkt->subs == ((void *)0) || pkt->subs->parent == ((void *)0))
    return 0;
  return wpacket_intern_close(pkt, pkt->subs, 1);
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

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_sub_allocate_bytes___int(WPACKET * pkt, size_t len, unsigned char * * allocbytes, size_t lenbytes) {
  if (!WPACKET_start_sub_packet_len___int(pkt, lenbytes) || !WPACKET_allocate_bytes_int(pkt, len, allocbytes) || !WPACKET_close_int(pkt))
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_sub_memcpy___int(WPACKET * pkt, const void * src, size_t len, size_t lenbytes) {
  if (!WPACKET_start_sub_packet_len___int(pkt, lenbytes) || !WPACKET_memcpy_int(pkt, src, len) || !WPACKET_close_int(pkt))
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_get_length_int(WPACKET * pkt, size_t * len) {
  if (!__builtin_expect(!!((pkt->subs != ((void *)0) && len != ((void *)0)) != 0), 1))
    return 0;
  *len = pkt->written - pkt->subs->pwritten;
  return 1;
}

c_typedef struct {
  const unsigned char * curr;
  const unsigned char * msgstart;
  size_t remaining;
} PACKET;

c_fn static inline void packet_forward(PACKET * pkt, size_t len) {
  pkt->curr += len;
  pkt->remaining -= len;
}

c_fn static inline size_t PACKET_remaining(const PACKET * pkt) {
  return pkt->remaining;
}

c_fn static inline const unsigned char * PACKET_data(const PACKET * pkt) {
  return pkt->curr;
}

c_fn static inline int PACKET_equal(const PACKET * pkt, const void * ptr, size_t num) {
  if (PACKET_remaining(pkt) != num)
    return 0;
  return CRYPTO_memcmp(pkt->curr, ptr, num) == 0;
}

c_fn static inline int PACKET_peek_net_2(const PACKET * pkt, unsigned int * data) {
  if (PACKET_remaining(pkt) < 2)
    return 0;
  *data = ((unsigned int)(*pkt->curr)) << 8;
  *data |= *(pkt->curr + 1);
  return 1;
}

c_fn static inline int PACKET_get_net_2(PACKET * pkt, unsigned int * data) {
  if (!PACKET_peek_net_2(pkt, data))
    return 0;
  packet_forward(pkt, 2);
  return 1;
}

c_fn static inline int PACKET_peek_net_3(const PACKET * pkt, unsigned long * data) {
  if (PACKET_remaining(pkt) < 3)
    return 0;
  *data = ((unsigned long)(*pkt->curr)) << 16;
  *data |= ((unsigned long)(*(pkt->curr + 1))) << 8;
  *data |= *(pkt->curr + 2);
  return 1;
}

c_fn static inline int PACKET_get_net_3(PACKET * pkt, unsigned long * data) {
  if (!PACKET_peek_net_3(pkt, data))
    return 0;
  packet_forward(pkt, 3);
  return 1;
}

c_fn static inline int PACKET_peek_1(const PACKET * pkt, unsigned int * data) {
  if (!PACKET_remaining(pkt))
    return 0;
  *data = *pkt->curr;
  return 1;
}

c_fn static inline int PACKET_get_1(PACKET * pkt, unsigned int * data) {
  if (!PACKET_peek_1(pkt, data))
    return 0;
  packet_forward(pkt, 1);
  return 1;
}

c_fn static inline int PACKET_peek_bytes(const PACKET * pkt, const unsigned char * * data, size_t len) {
  if (PACKET_remaining(pkt) < len)
    return 0;
  *data = pkt->curr;
  return 1;
}

c_fn static inline int PACKET_get_bytes(PACKET * pkt, const unsigned char * * data, size_t len) {
  if (!PACKET_peek_bytes(pkt, data, len))
    return 0;
  packet_forward(pkt, len);
  return 1;
}

c_fn static inline int PACKET_get_length_prefixed_1(PACKET * pkt, PACKET * subpkt) {
  unsigned int length;
  const unsigned char * data;
  PACKET tmp = *pkt;
  if (!PACKET_get_1(&tmp, &length) || !PACKET_get_bytes(&tmp, &data, (size_t)length)) {
    return 0;
  }
  *pkt = tmp;
  subpkt->curr = data;
  subpkt->msgstart = pkt->msgstart;
  subpkt->remaining = length;
  return 1;
}

c_fn static inline int PACKET_as_length_prefixed_1(PACKET * pkt, PACKET * subpkt) {
  unsigned int length;
  const unsigned char * data;
  PACKET tmp = *pkt;
  if (!PACKET_get_1(&tmp, &length) || !PACKET_get_bytes(&tmp, &data, (size_t)length) || PACKET_remaining(&tmp) != 0) {
    return 0;
  }
  *pkt = tmp;
  subpkt->curr = data;
  subpkt->msgstart = pkt->msgstart;
  subpkt->remaining = length;
  return 1;
}

c_fn static inline int PACKET_get_length_prefixed_2(PACKET * pkt, PACKET * subpkt) {
  unsigned int length;
  const unsigned char * data;
  PACKET tmp = *pkt;
  if (!PACKET_get_net_2(&tmp, &length) || !PACKET_get_bytes(&tmp, &data, (size_t)length)) {
    return 0;
  }
  *pkt = tmp;
  subpkt->curr = data;
  subpkt->msgstart = pkt->msgstart;
  subpkt->remaining = length;
  return 1;
}

c_fn static inline int PACKET_as_length_prefixed_2(PACKET * pkt, PACKET * subpkt) {
  unsigned int length;
  const unsigned char * data;
  PACKET tmp = *pkt;
  if (!PACKET_get_net_2(&tmp, &length) || !PACKET_get_bytes(&tmp, &data, (size_t)length) || PACKET_remaining(&tmp) != 0) {
    return 0;
  }
  *pkt = tmp;
  subpkt->curr = data;
  subpkt->msgstart = pkt->msgstart;
  subpkt->remaining = length;
  return 1;
}

c_fn static inline int WPACKET_close(WPACKET * pkt) {
  return WPACKET_close_int(pkt);
}

c_fn static inline int WPACKET_start_sub_packet_len__(WPACKET * pkt, size_t lenbytes) {
  return WPACKET_start_sub_packet_len___int(pkt, lenbytes);
}

c_fn static inline int WPACKET_sub_allocate_bytes__(WPACKET * pkt, size_t len, unsigned char * * allocbytes, size_t lenbytes) {
  return WPACKET_sub_allocate_bytes___int(pkt, len, allocbytes, lenbytes);
}

c_fn static inline int WPACKET_put_bytes__(WPACKET * pkt, uint64_t val, size_t bytes) {
  return WPACKET_put_bytes___int(pkt, val, bytes);
}

c_fn static inline int WPACKET_memcpy(WPACKET * pkt, const void * src, size_t len) {
  return WPACKET_memcpy_int(pkt, src, len);
}

c_fn static inline int WPACKET_sub_memcpy__(WPACKET * pkt, const void * src, size_t len, size_t lenbytes) {
  return WPACKET_sub_memcpy___int(pkt, src, len, lenbytes);
}

c_fn static inline int WPACKET_get_length(WPACKET * pkt, size_t * len) {
  return WPACKET_get_length_int(pkt, len);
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

c_proto int RECORD_LAYER_processed_read_pending(const RECORD_LAYER * rl);

c_proto int ssl3_write_bytes(SSL * s, uint8_t type, const void * buf, size_t len, size_t * written);

c_proto uint64_t dtls1_get_epoch(SSL_CONNECTION * s, int rw);

c_proto int ssl_set_record_protocol_version(SSL_CONNECTION * s, int vers);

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

c_enum tlsext_index_en {
  TLSEXT_IDX_renegotiate,
  TLSEXT_IDX_server_name,
  TLSEXT_IDX_max_fragment_length,
  TLSEXT_IDX_srp,
  TLSEXT_IDX_ec_point_formats,
  TLSEXT_IDX_supported_groups,
  TLSEXT_IDX_session_ticket,
  TLSEXT_IDX_status_request,
  TLSEXT_IDX_next_proto_neg,
  TLSEXT_IDX_application_layer_protocol_negotiation,
  TLSEXT_IDX_use_srtp,
  TLSEXT_IDX_encrypt_then_mac,
  TLSEXT_IDX_signed_certificate_timestamp,
  TLSEXT_IDX_extended_master_secret,
  TLSEXT_IDX_signature_algorithms_cert,
  TLSEXT_IDX_post_handshake_auth,
  TLSEXT_IDX_client_cert_type,
  TLSEXT_IDX_server_cert_type,
  TLSEXT_IDX_signature_algorithms,
  TLSEXT_IDX_supported_versions,
  TLSEXT_IDX_psk_kex_modes,
  TLSEXT_IDX_key_share,
  TLSEXT_IDX_cookie,
  TLSEXT_IDX_cryptopro_bug,
  TLSEXT_IDX_compress_certificate,
  TLSEXT_IDX_early_data,
  TLSEXT_IDX_certificate_authorities,
  TLSEXT_IDX_ech,
  TLSEXT_IDX_outer_extensions,
  TLSEXT_IDX_grease1,
  TLSEXT_IDX_grease2,
  TLSEXT_IDX_psk,
  TLSEXT_IDX_num_builtins
};

c_typedef enum tlsext_index_en TLSEXT_INDEX;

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

c_proto int ssl_get_EC_curve_nid(const EVP_PKEY * pkey);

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

c_typedef struct sigalg_lookup_st SIGALG_LOOKUP;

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

c_proto const SSL_METHOD * tlsv1_server_method(void);

c_proto const SSL_METHOD * tlsv1_client_method(void);

c_proto const SSL_METHOD * tlsv1_1_server_method(void);

c_proto const SSL_METHOD * tlsv1_1_client_method(void);

c_proto const SSL_METHOD * tlsv1_2_server_method(void);

c_proto const SSL_METHOD * tlsv1_2_client_method(void);

c_proto const SSL_METHOD * tlsv1_3_server_method(void);

c_proto const SSL_METHOD * tlsv1_3_client_method(void);

c_proto const SSL_METHOD * dtlsv1_server_method(void);

c_proto const SSL_METHOD * dtlsv1_client_method(void);

c_proto const SSL_METHOD * dtls_bad_ver_client_method(void);

c_proto const SSL_METHOD * dtlsv1_2_server_method(void);

c_proto const SSL_METHOD * dtlsv1_2_client_method(void);

c_proto const SSL_METHOD * dtlsv1_3_server_method(void);

c_proto const SSL_METHOD * dtlsv1_3_client_method(void);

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

c_proto void ssl_update_cache(SSL_CONNECTION * s, int mode);

c_proto int ssl_security(const SSL_CONNECTION * s, int op, int bits, int nid, void * other);

c_proto const SSL_CERT_LOOKUP * ssl_cert_lookup_by_pkey(const EVP_PKEY * pk, size_t * pidx, SSL_CTX * ctx);

c_proto int ssl3_init_finished_mac(SSL_CONNECTION * s);

c_proto void ssl3_cleanup_key_block(SSL_CONNECTION * s);

c_proto int ssl3_finish_mac(SSL_CONNECTION * s, const unsigned char * buf, size_t len);

c_proto int ssl3_digest_cached_records(SSL_CONNECTION * s, int keep);

c_proto int ssl3_do_change_cipher_spec(SSL_CONNECTION * s);

c_proto int ssl_version_cmp(const SSL_CONNECTION * s, int versiona, int versionb);

c_proto int ssl_version_supported(const SSL_CONNECTION * s, int version, const SSL_METHOD * * meth);

c_proto int ssl_get_min_max_version(const SSL_CONNECTION * s, int * min_version, int * max_version, int * real_max);

c_proto void dtls1_clear_received_buffer(SSL_CONNECTION * s);

c_proto int ssl_free_wbio_buffer(SSL_CONNECTION * s);

c_proto int tls13_store_server_finished_hash(SSL_CONNECTION * s);

c_proto int tls13_update_key(SSL_CONNECTION * s, int send);

c_proto int tls_group_allowed(SSL_CONNECTION * s, uint16_t curve, int op);

c_proto int ssl_security_cert_chain(SSL_CONNECTION * s, struct stack_st_X509 * sk, X509 * ex);

c_proto int tls1_set_peer_legacy_sigalg(SSL_CONNECTION * s, const EVP_PKEY * pkey);

c_proto int tls1_lookup_md(SSL_CTX * ctx, const SIGALG_LOOKUP * lu, const EVP_MD * * pmd);

c_proto int tls_check_sigalg_curve(const SSL_CONNECTION * s, int curve);

c_proto int tls12_check_peer_sigalg(SSL_CONNECTION * s, uint16_t arg1, EVP_PKEY * pkey);

c_proto int ssl_handshake_hash(SSL_CONNECTION * s, unsigned char * out, size_t outlen, size_t * hashlen);

c_proto int ssl_log_secret(SSL_CONNECTION * s, const char * label, const uint8_t * secret, size_t secret_len);

c_pp "__attribute__((unused))"
c_fn static inline int ssl_tsan_lock(const SSL_CTX * ctx) {
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void ssl_tsan_unlock(const SSL_CTX * ctx) {
}

c_pp "__attribute__((unused))"
c_fn static inline void ssl_tsan_counter(const SSL_CTX * ctx, _Atomic(int) * stat) {
  if (ssl_tsan_lock(ctx)) {
    __c11_atomic_fetch_add(((stat)), (1), memory_order_relaxed);
    ssl_tsan_unlock(ctx);
  }
}

c_global extern const unsigned char hrrrandom[];

c_typedef enum { MSG_PROCESS_ERROR, MSG_PROCESS_FINISHED_READING, MSG_PROCESS_CONTINUE_PROCESSING, MSG_PROCESS_CONTINUE_READING } MSG_PROCESS_RETURN;

c_proto int ssl3_take_mac(SSL_CONNECTION * s);

c_proto int tls_common_finish_mac(SSL_CONNECTION * s);

c_proto int tls_process_initial_server_flight(SSL_CONNECTION * s);

c_proto int tls_collect_extensions(SSL_CONNECTION * s, PACKET * packet, unsigned int context, RAW_EXTENSION * * res, size_t * len, int init);

c_proto int tls_parse_extension(SSL_CONNECTION * s, TLSEXT_INDEX idx, int context, RAW_EXTENSION * exts, X509 * x, size_t chainidx);

c_proto int tls_parse_all_extensions(SSL_CONNECTION * s, int context, RAW_EXTENSION * exts, X509 * x, size_t chainidx, int fin);

c_proto int tls_construct_extensions(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls13_save_handshake_digest_for_pha(SSL_CONNECTION * s);

c_proto EVP_PKEY * tls_get_peer_pkey(const SSL_CONNECTION * sc);

c_proto struct ssl_connection_st * ossl_quic_obj_get0_handshake_layer(QUIC_OBJ * obj);

c_global extern const char *const OSSL_SIGNATURE_PARAM_digest;

c_global extern const char *const OSSL_SIGNATURE_PARAM_tls_version;

c_struct x509err2alert_st {
  int x509err;
  int alert;
};

c_typedef struct x509err2alert_st X509ERR2ALERT;

c_global const unsigned char hrrrandom[32] = {
  207, 33, 173, 116, 229, 154, 97, 17,
  190, 29, 140, 2, 30, 101, 184, 145,
  194, 162, 17, 22, 122, 187, 140, 94,
  7, 158, 9, 226, 200, 168, 51, 156
};

c_fn int ossl_statem_set_mutator(SSL * s, ossl_statem_mutate_handshake_cb mutate_handshake_cb, ossl_statem_finish_mutate_handshake_cb finish_mutate_handshake_cb, void * mutatearg) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  sc->statem.mutate_handshake_cb = mutate_handshake_cb;
  sc->statem.mutatearg = mutatearg;
  sc->statem.finish_mutate_handshake_cb = finish_mutate_handshake_cb;
  return 1;
}

c_fn int ssl3_do_write(SSL_CONNECTION * s, uint8_t type) {
  int ret;
  size_t written = 0;
  SSL * ssl = (&(s)->ssl);
  SSL * ussl = ((s)->user_ssl);
  if (s->statem.mutate_handshake_cb != ((void *)0) && !s->statem.write_in_progress && type == 22 && s->init_num >= 4) {
    unsigned char * msg;
    size_t msglen;
    if (!s->statem.mutate_handshake_cb((unsigned char *)s->init_buf->data, s->init_num, &msg, &msglen, s->statem.mutatearg))
      return -1;
    if (msglen < 4 || !BUF_MEM_grow(s->init_buf, msglen))
      return -1;
    memcpy(s->init_buf->data, msg, msglen);
    s->init_num = msglen;
    s->init_msg = s->init_buf->data + 4;
    s->statem.finish_mutate_handshake_cb(s->statem.mutatearg);
    s->statem.write_in_progress = 1;
  }
  ret = ssl3_write_bytes(ssl, type, &s->init_buf->data[s->init_off], s->init_num, &written);
  if (ret <= 0)
    return -1;
  if (type == 22)
    if (!(!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536) || (s->statem.hand_state != TLS_ST_SW_SESSION_TICKET && s->statem.hand_state != TLS_ST_CW_KEY_UPDATE && s->statem.hand_state != TLS_ST_SW_KEY_UPDATE))
      if (!ssl3_finish_mac(s, (unsigned char *)&s->init_buf->data[s->init_off], written))
        return -1;
  if (written == s->init_num) {
    s->statem.write_in_progress = 0;
    if (s->msg_callback)
      s->msg_callback(1, s->version, type, s->init_buf->data, (size_t)(s->init_off + s->init_num), ussl, s->msg_callback_arg);
    return 1;
  }
  s->init_off += written;
  s->init_num -= written;
  return 0;
}

c_fn int tls_close_construct_packet(SSL_CONNECTION * s, WPACKET * pkt, int htype) {
  size_t msglen;
  if ((htype != 257 && !WPACKET_close(pkt)) || !WPACKET_get_length(pkt, &msglen) || msglen > 2147483647)
    return 0;
  s->init_num = msglen;
  s->init_off = 0;
  return 1;
}

c_fn int tls_setup_handshake(SSL_CONNECTION * s) {
  int ver_min;
  int ver_max;
  int ok;
  SSL * ssl = (&(s)->ssl);
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (!ssl3_init_finished_mac(s)) {
    return 0;
  }
  memset(s->ext.extflags, 0, (sizeof((s->ext.extflags))));
  if (ssl_get_min_max_version(s, &ver_min, &ver_max, ((void *)0)) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 157, __func__), ossl_statem_fatal)((s), (70), (191), ((void *)0));
    return 0;
  }
  if (sctx->ssl_digest_methods[9] == ((void *)0)) {
    const int version1_2 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65277 : 771;
    const int version1_1 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65279 : 770;
    if (ssl_version_cmp(s, ver_max, version1_1) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 170, __func__), ossl_statem_fatal)(s, 40, 297, "The max supported SSL/TLS version needs the MD5-SHA1 digest but it is not available in the loaded providers. Use (D)TLSv1.2 or above, or load different providers");
      return 0;
    }
    ok = 1;
    if (ssl_version_cmp(s, ver_min, version1_2) < 0)
      ok = SSL_ctrl(ssl, 123, version1_2, ((void *)0));
    if (!ok) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 186, __func__), ossl_statem_fatal)((s), (40), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  }
  ok = 0;
  if (s->server) {
    struct stack_st_SSL_CIPHER * ciphers = SSL_get_ciphers(ssl);
    int i;
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(ciphers)); i++) {
      const SSL_CIPHER * c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(ciphers), (i)));
      int cipher_minprotover = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? c->min_dtls : c->min_tls;
      int cipher_maxprotover = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? c->max_dtls : c->max_tls;
      if (cipher_minprotover > 0 && cipher_maxprotover > 0 && ssl_version_cmp(s, ver_max, cipher_minprotover) >= 0 && ssl_version_cmp(s, ver_max, cipher_maxprotover) <= 0) {
        ok = 1;
        break;
      }
    }
    if (!ok) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 218, __func__), ossl_statem_fatal)(s, 40, 181, "No ciphers enabled for max supported SSL/TLS version");
      return 0;
    }
    if (((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0)) {
      ssl_tsan_counter(s->session_ctx, &s->session_ctx->stats.sess_accept);
    } else {
      ssl_tsan_counter(sctx, &sctx->stats.sess_accept_renegotiate);
      s->s3.tmp.cert_request = 0;
    }
  } else {
    if (((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0))
      ssl_tsan_counter(s->session_ctx, &s->session_ctx->stats.sess_connect);
    else
      ssl_tsan_counter(s->session_ctx, &s->session_ctx->stats.sess_connect_renegotiate);
    memset(s->s3.client_random, 0, (sizeof((s->s3.client_random))));
    s->hit = 0;
    s->s3.tmp.cert_req = 0;
    if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8))
      s->statem.use_timer = 1;
  }
  return 1;
}

c_fn static int get_cert_verify_tbs_data(SSL_CONNECTION * s, unsigned char * tls13tbs, void * * hdata, size_t * hdatalen) {
  static const char servercontext[34] = "TLS 1.3, server CertificateVerify";
  static const char clientcontext[34] = "TLS 1.3, client CertificateVerify";
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    size_t hashlen;
    memset(tls13tbs, 32, 64);
    if (s->statem.hand_state == TLS_ST_CR_CERT_VRFY || s->statem.hand_state == TLS_ST_SW_CERT_VRFY)
      strcpy((char *)tls13tbs + 64, servercontext);
    else
      strcpy((char *)tls13tbs + 64, clientcontext);
    if (s->statem.hand_state == TLS_ST_CR_CERT_VRFY || s->statem.hand_state == TLS_ST_SR_CERT_VRFY) {
      memcpy(tls13tbs + (64 + 33 + 1), s->cert_verify_hash, s->cert_verify_hash_len);
      hashlen = s->cert_verify_hash_len;
    } else
      if (!ssl_handshake_hash(s, tls13tbs + (64 + 33 + 1), 64, &hashlen)) {
        return 0;
      }
    *hdata = tls13tbs;
    *hdatalen = (64 + 33 + 1) + hashlen;
  } else {
    size_t retlen;
    long retlen_l;
    retlen = retlen_l = BIO_ctrl(s->s3.handshake_buffer, 3, 0, (char *)(hdata));
    if (retlen_l <= 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 306, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    *hdatalen = retlen;
  }
  return 1;
}

c_fn CON_FUNC_RETURN tls_construct_cert_verify(SSL_CONNECTION * s, WPACKET * pkt) {
  EVP_PKEY * pkey = ((void *)0);
  const EVP_MD * md = ((void *)0);
  EVP_MD_CTX * mctx = ((void *)0);
  EVP_PKEY_CTX * pctx = ((void *)0);
  size_t hdatalen = 0;
  size_t siglen = 0;
  void * hdata;
  unsigned char * sig = ((void *)0);
  unsigned char tls13tbs[162];
  const SIGALG_LOOKUP * lu = s->s3.tmp.sigalg;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  OSSL_PARAM params[3];
  OSSL_PARAM * p = params;
  if (lu == ((void *)0) || s->s3.tmp.cert == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 330, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  pkey = s->s3.tmp.cert->privatekey;
  if (pkey == ((void *)0) || !tls1_lookup_md(sctx, lu, &md)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 336, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  mctx = EVP_MD_CTX_new();
  if (mctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 342, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!get_cert_verify_tbs_data(s, tls13tbs, &hdata, &hdatalen)) {
    goto err;
  }
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 2) && !WPACKET_put_bytes__((pkt), (lu->sigalg), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 353, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ;
  *p++ = OSSL_PARAM_construct_int(OSSL_SIGNATURE_PARAM_tls_version, &s->version);
  if (md != ((void *)0))
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_SIGNATURE_PARAM_digest, (char *)EVP_MD_get0_name(md), 0);
  *p = OSSL_PARAM_construct_end();
  if (EVP_DigestSignInit_ex(mctx, &pctx, md == ((void *)0) ? ((void *)0) : EVP_MD_get0_name(md), sctx->libctx, sctx->propq, pkey, params) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 374, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (lu->sig == 912) {
    if (EVP_PKEY_CTX_set_rsa_padding(pctx, 6) <= 0 || EVP_PKEY_CTX_set_rsa_pss_saltlen(pctx, -1) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 383, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  if (EVP_DigestSign(mctx, ((void *)0), &siglen, hdata, hdatalen) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 393, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  sig = CRYPTO_malloc(siglen, "ssl/statem/statem_lib.c", 396);
  if (sig == ((void *)0) || EVP_DigestSign(mctx, sig, &siglen, hdata, hdatalen) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 399, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  {
    int pktype = lu->sig;
    if (pktype == 811 || pktype == 979 || pktype == 980)
      BUF_reverse(sig, ((void *)0), siglen);
  }
  if (!WPACKET_sub_memcpy__((pkt), (sig), (siglen), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 415, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (!ssl3_digest_cached_records(s, 0)) {
    goto err;
  }
  CRYPTO_free(sig, "ssl/statem/statem_lib.c", 425);
  EVP_MD_CTX_free(mctx);
  return CON_FUNC_SUCCESS;
  err:
  CRYPTO_free(sig, "ssl/statem/statem_lib.c", 429);
  EVP_MD_CTX_free(mctx);
  return CON_FUNC_ERROR;
}

c_fn MSG_PROCESS_RETURN tls_process_cert_verify(SSL_CONNECTION * s, PACKET * pkt) {
  EVP_PKEY * pkey = ((void *)0);
  const unsigned char * data;
  unsigned char * gost_data = ((void *)0);
  MSG_PROCESS_RETURN ret = MSG_PROCESS_ERROR;
  int j;
  unsigned int len;
  const EVP_MD * md = ((void *)0);
  size_t hdatalen = 0;
  void * hdata;
  unsigned char tls13tbs[162];
  EVP_MD_CTX * mctx = EVP_MD_CTX_new();
  EVP_PKEY_CTX * pctx = ((void *)0);
  SSL_CTX * sctx = ((s)->ssl.ctx);
  OSSL_PARAM params[3];
  OSSL_PARAM * p = params;
  if (mctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 454, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  pkey = tls_get_peer_pkey(s);
  if (pkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 460, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (ssl_cert_lookup_by_pkey(pkey, ((void *)0), sctx) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 466, __func__), ossl_statem_fatal)((s), (47), (220), ((void *)0));
    goto err;
  }
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 2)) {
    unsigned int sigalg;
    if (!PACKET_get_net_2(pkt, &sigalg)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 474, __func__), ossl_statem_fatal)((s), (50), (240), ((void *)0));
      goto err;
    }
    if (tls12_check_peer_sigalg(s, sigalg, pkey) <= 0) {
      goto err;
    }
  } else
    if (!tls1_set_peer_legacy_sigalg(s, pkey)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 483, __func__), ossl_statem_fatal)((s), (80), (333), ((void *)0));
      goto err;
    }
  if (!tls1_lookup_md(sctx, s->s3.tmp.peer_sigalg, &md)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 488, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 2))
    ((void)0);
  if (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 2) && ((PACKET_remaining(pkt) == 64 && (EVP_PKEY_get_id(pkey) == 811 || EVP_PKEY_get_id(pkey) == 979)) || (PACKET_remaining(pkt) == 128 && EVP_PKEY_get_id(pkey) == 980))) {
    len = (unsigned int)PACKET_remaining(pkt);
  } else
    if (!PACKET_get_net_2(pkt, &len)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 512, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      goto err;
    }
  if (!PACKET_get_bytes(pkt, &data, len)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 517, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    goto err;
  }
  if (PACKET_remaining(pkt) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 521, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    goto err;
  }
  if (!get_cert_verify_tbs_data(s, tls13tbs, &hdata, &hdatalen)) {
    goto err;
  }
  ((void)0);
  ;
  *p++ = OSSL_PARAM_construct_int(OSSL_SIGNATURE_PARAM_tls_version, &s->version);
  if (md != ((void *)0))
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_SIGNATURE_PARAM_digest, (char *)EVP_MD_get0_name(md), 0);
  *p = OSSL_PARAM_construct_end();
  if (EVP_DigestVerifyInit_ex(mctx, &pctx, md == ((void *)0) ? ((void *)0) : EVP_MD_get0_name(md), sctx->libctx, sctx->propq, pkey, params) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 550, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  {
    int pktype = EVP_PKEY_get_id(pkey);
    if (pktype == 811 || pktype == 979 || pktype == 980) {
      if ((gost_data = CRYPTO_malloc(len, "ssl/statem/statem_lib.c", 559)) == ((void *)0))
        goto err;
      BUF_reverse(gost_data, data, len);
      data = gost_data;
    }
  }
  if ((s->s3.tmp.peer_sigalg != ((void *)0) && s->s3.tmp.peer_sigalg->sig == 912)) {
    if (EVP_PKEY_CTX_set_rsa_padding(pctx, 6) <= 0 || EVP_PKEY_CTX_set_rsa_pss_saltlen(pctx, -1) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 572, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  j = EVP_DigestVerify(mctx, data, len, hdata, hdatalen);
  if (j <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 584, __func__), ossl_statem_fatal)((s), (51), (123), ((void *)0));
    goto err;
  }
  if (!s->server && ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && s->s3.tmp.cert_req == 1)
    ret = MSG_PROCESS_CONTINUE_PROCESSING;
  else
    ret = MSG_PROCESS_CONTINUE_READING;
  err:
  BIO_free(s->s3.handshake_buffer);
  s->s3.handshake_buffer = ((void *)0);
  EVP_MD_CTX_free(mctx);
  CRYPTO_free(gost_data, "ssl/statem/statem_lib.c", 605);
  return ret;
}

c_fn CON_FUNC_RETURN tls_construct_finished(SSL_CONNECTION * s, WPACKET * pkt) {
  size_t finish_md_len;
  const char * sender;
  size_t slen;
  SSL * ssl = (&(s)->ssl);
  if (!s->server && s->post_handshake_auth != SSL_PHA_REQUESTED)
    s->statem.cleanuphand = 1;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && !s->server && !(((s)->s3.flags & 8192) != 0) && (s->early_data_state != SSL_EARLY_DATA_NONE || ((s->options & ((uint64_t)1 << (uint64_t)20)) != 0 && !((&(s)->ssl)->method->ssl3_enc->enc_flags & 8))) && s->s3.tmp.cert_req == 0 && (!ssl->method->ssl3_enc->change_cipher_state(s, 128 | (16 | 2)))) {
    ;
    return CON_FUNC_ERROR;
  }
  if (s->server) {
    sender = ssl->method->ssl3_enc->server_finished_label;
    slen = ssl->method->ssl3_enc->server_finished_label_len;
  } else {
    sender = ssl->method->ssl3_enc->client_finished_label;
    slen = ssl->method->ssl3_enc->client_finished_label_len;
  }
  finish_md_len = ssl->method->ssl3_enc->final_finish_mac(s, sender, slen, s->s3.tmp.finish_md);
  if (finish_md_len == 0) {
    return CON_FUNC_ERROR;
  }
  s->s3.tmp.finish_md_len = finish_md_len;
  if (!WPACKET_memcpy(pkt, s->s3.tmp.finish_md, finish_md_len)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 659, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && !ssl_log_secret(s, "CLIENT_RANDOM", s->session->master_key, s->session->master_key_length)) {
    return CON_FUNC_ERROR;
  }
  if (!__builtin_expect(!!((finish_md_len <= 64) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 678, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  if (!s->server) {
    memcpy(s->s3.previous_client_finished, s->s3.tmp.finish_md, finish_md_len);
    s->s3.previous_client_finished_len = finish_md_len;
  } else {
    memcpy(s->s3.previous_server_finished, s->s3.tmp.finish_md, finish_md_len);
    s->s3.previous_server_finished_len = finish_md_len;
  }
  return CON_FUNC_SUCCESS;
}

c_fn CON_FUNC_RETURN tls_construct_key_update(SSL_CONNECTION * s, WPACKET * pkt) {
  if (!WPACKET_put_bytes__((pkt), (s->key_update), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 697, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  s->key_update = -1;
  return CON_FUNC_SUCCESS;
}

c_fn MSG_PROCESS_RETURN tls_process_key_update(SSL_CONNECTION * s, PACKET * pkt) {
  unsigned int updatetype;
  if (RECORD_LAYER_processed_read_pending(&s->rlayer)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 714, __func__), ossl_statem_fatal)((s), (10), (182), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  if (!PACKET_get_1(pkt, &updatetype) || PACKET_remaining(pkt) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 720, __func__), ossl_statem_fatal)((s), (50), (122), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  if (updatetype != 0 && updatetype != 1) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 730, __func__), ossl_statem_fatal)((s), (47), (122), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  if (updatetype == 1) {
    s->key_update = 0;
    if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071))
      ossl_statem_set_in_init(s, 1);
  }
  if (!tls13_update_key(s, 0)) {
    return MSG_PROCESS_ERROR;
  }
  return MSG_PROCESS_FINISHED_READING;
}

c_fn int ssl3_take_mac(SSL_CONNECTION * s) {
  const char * sender;
  size_t slen;
  SSL * ssl = (&(s)->ssl);
  if (!s->server) {
    sender = ssl->method->ssl3_enc->server_finished_label;
    slen = ssl->method->ssl3_enc->server_finished_label_len;
  } else {
    sender = ssl->method->ssl3_enc->client_finished_label;
    slen = ssl->method->ssl3_enc->client_finished_label_len;
  }
  s->s3.tmp.peer_finish_md_len = ssl->method->ssl3_enc->final_finish_mac(s, sender, slen, s->s3.tmp.peer_finish_md);
  if (s->s3.tmp.peer_finish_md_len == 0) {
    return 0;
  }
  return 1;
}

c_fn MSG_PROCESS_RETURN tls_process_change_cipher_spec(SSL_CONNECTION * s, PACKET * pkt) {
  size_t remain;
  remain = PACKET_remaining(pkt);
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    if ((s->version == 256 && remain != 1 + 1) || (s->version != 256 && remain != 1 - 1)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 804, __func__), ossl_statem_fatal)((s), (50), (103), ((void *)0));
      return MSG_PROCESS_ERROR;
    }
  } else {
    if (remain != 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 809, __func__), ossl_statem_fatal)((s), (50), (103), ((void *)0));
      return MSG_PROCESS_ERROR;
    }
  }
  if (s->s3.tmp.new_cipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 816, __func__), ossl_statem_fatal)((s), (10), (133), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  s->s3.change_cipher_spec = 1;
  if (!ssl3_do_change_cipher_spec(s)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 822, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    if (s->version == 256)
      s->d1->handshake_read_seq++;
  }
  return MSG_PROCESS_CONTINUE_READING;
}

c_fn MSG_PROCESS_RETURN tls_process_finished(SSL_CONNECTION * s, PACKET * pkt) {
  size_t md_len;
  SSL * ssl = (&(s)->ssl);
  int was_first = ((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0);
  int ok;
  if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && dtls1_get_epoch(s, 1) < 2) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 856, __func__), ossl_statem_fatal)((s), (10), (244), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  if (s->server) {
    if (s->rlayer.rrlmethod->set_plain_alerts != ((void *)0))
      s->rlayer.rrlmethod->set_plain_alerts(s->rlayer.rrl, 0);
    if (s->post_handshake_auth != SSL_PHA_REQUESTED)
      s->statem.cleanuphand = 1;
    if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && !tls13_save_handshake_digest_for_pha(s)) {
      return MSG_PROCESS_ERROR;
    }
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && RECORD_LAYER_processed_read_pending(&s->rlayer)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 884, __func__), ossl_statem_fatal)((s), (10), (182), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && !s->s3.change_cipher_spec) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 890, __func__), ossl_statem_fatal)((s), (10), (154), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  s->s3.change_cipher_spec = 0;
  md_len = s->s3.tmp.peer_finish_md_len;
  if (md_len != PACKET_remaining(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 898, __func__), ossl_statem_fatal)((s), (50), (111), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  ok = CRYPTO_memcmp(PACKET_data(pkt), s->s3.tmp.peer_finish_md, md_len);
  if (ok != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 912, __func__), ossl_statem_fatal)((s), (51), (149), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  if (!__builtin_expect(!!((md_len <= 64) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 920, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  if (s->server) {
    memcpy(s->s3.previous_client_finished, s->s3.tmp.peer_finish_md, md_len);
    s->s3.previous_client_finished_len = md_len;
  } else {
    memcpy(s->s3.previous_server_finished, s->s3.tmp.peer_finish_md, md_len);
    s->s3.previous_server_finished_len = md_len;
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if (s->server) {
      if (s->post_handshake_auth != SSL_PHA_REQUESTED && !ssl->method->ssl3_enc->change_cipher_state(s, 256 | (32 | 1))) {
        return MSG_PROCESS_ERROR;
      }
    } else {
      size_t dummy;
      if (!ssl->method->ssl3_enc->generate_master_secret(s, s->master_secret, s->handshake_secret, 0, &dummy)) {
        return MSG_PROCESS_ERROR;
      }
      if (!tls13_store_server_finished_hash(s)) {
        return MSG_PROCESS_ERROR;
      }
      if (!(((s)->s3.flags & 8192) != 0) && !ssl->method->ssl3_enc->change_cipher_state(s, 256 | (16 | 1))) {
        return MSG_PROCESS_ERROR;
      }
      if (!tls_process_initial_server_flight(s)) {
        return MSG_PROCESS_ERROR;
      }
    }
  }
  if (was_first && !((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0) && s->rlayer.rrlmethod->set_first_handshake != ((void *)0))
    s->rlayer.rrlmethod->set_first_handshake(s->rlayer.rrl, 0);
  return MSG_PROCESS_FINISHED_READING;
}

c_fn CON_FUNC_RETURN tls_construct_change_cipher_spec(SSL_CONNECTION * s, WPACKET * pkt) {
  if (!WPACKET_put_bytes__((pkt), (1), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 989, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  return CON_FUNC_SUCCESS;
}

c_fn static int ssl_add_cert_to_wpacket(SSL_CONNECTION * s, WPACKET * pkt, X509 * x, int chain, int for_comp) {
  int len;
  unsigned char * outbytes;
  int context = 4096;
  if (for_comp)
    context |= 32768;
  len = i2d_X509(x, ((void *)0));
  if (len < 0) {
    if (!for_comp)
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1010, __func__), ossl_statem_fatal)((s), (80), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!WPACKET_sub_allocate_bytes__((pkt), (len), (&outbytes), 3) || i2d_X509(x, &outbytes) != len) {
    if (!for_comp)
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1016, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) || for_comp) && !tls_construct_extensions(s, pkt, context, x, chain)) {
    return 0;
  }
  return 1;
}

c_fn static int ssl_add_cert_chain(SSL_CONNECTION * s, WPACKET * pkt, CERT_PKEY * cpk, int for_comp) {
  int i;
  int chain_count;
  X509 * x;
  struct stack_st_X509 * extra_certs;
  struct stack_st_X509 * chain = ((void *)0);
  X509_STORE * chain_store;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (cpk == ((void *)0) || cpk->x509 == ((void *)0))
    return 1;
  x = cpk->x509;
  if (cpk->chain != ((void *)0))
    extra_certs = cpk->chain;
  else
    extra_certs = sctx->extra_certs;
  if ((s->mode & 8U) || extra_certs)
    chain_store = ((void *)0);
  else
    if (s->cert->chain_store)
      chain_store = s->cert->chain_store;
    else
      chain_store = sctx->cert_store;
  if (chain_store != ((void *)0)) {
    X509_STORE_CTX * xs_ctx = X509_STORE_CTX_new_ex(sctx->libctx, sctx->propq);
    if (xs_ctx == ((void *)0)) {
      if (!for_comp)
        (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1065, __func__), ossl_statem_fatal)((s), (80), ((11 | (2 << 18L))), ((void *)0));
      return 0;
    }
    if (!X509_STORE_CTX_init(xs_ctx, chain_store, x, ((void *)0))) {
      X509_STORE_CTX_free(xs_ctx);
      if (!for_comp)
        (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1071, __func__), ossl_statem_fatal)((s), (80), ((11 | (2 << 18L))), ((void *)0));
      return 0;
    }
    (void)X509_verify_cert(xs_ctx);
    ERR_clear_error();
    chain = X509_STORE_CTX_get0_chain(xs_ctx);
    i = ssl_security_cert_chain(s, chain, ((void *)0));
    if (i != 1) {
      X509_STORE_CTX_free(xs_ctx);
      if (!for_comp)
        (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1094, __func__), ossl_statem_fatal)((s), (80), (i), ((void *)0));
      return 0;
    }
    chain_count = OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain));
    for (i = 0; i < chain_count; i++) {
      x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (i)));
      if (!ssl_add_cert_to_wpacket(s, pkt, x, i, for_comp)) {
        X509_STORE_CTX_free(xs_ctx);
        return 0;
      }
    }
    X509_STORE_CTX_free(xs_ctx);
  } else {
    i = ssl_security_cert_chain(s, extra_certs, x);
    if (i != 1) {
      if (!for_comp)
        (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1112, __func__), ossl_statem_fatal)((s), (80), (i), ((void *)0));
      return 0;
    }
    if (!ssl_add_cert_to_wpacket(s, pkt, x, 0, for_comp)) {
      return 0;
    }
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(extra_certs)); i++) {
      x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(extra_certs), (i)));
      if (!ssl_add_cert_to_wpacket(s, pkt, x, i + 1, for_comp)) {
        return 0;
      }
    }
  }
  return 1;
}

c_fn EVP_PKEY * tls_get_peer_pkey(const SSL_CONNECTION * sc) {
  if (sc->session->peer_rpk != ((void *)0))
    return sc->session->peer_rpk;
  if (sc->session->peer != ((void *)0))
    return X509_get0_pubkey(sc->session->peer);
  return ((void *)0);
}

c_fn int tls_process_rpk(SSL_CONNECTION * sc, PACKET * pkt, EVP_PKEY * * peer_rpk) {
  EVP_PKEY * pkey = ((void *)0);
  int ret = 0;
  RAW_EXTENSION * rawexts = ((void *)0);
  PACKET extensions;
  PACKET context;
  unsigned long cert_len = 0;
  unsigned long spki_len = 0;
  const unsigned char * spki;
  const unsigned char * spkistart;
  SSL_CTX * sctx = ((sc)->ssl.ctx);
  if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536))) {
    if (!PACKET_get_length_prefixed_1(pkt, &context)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1228, __func__), ossl_statem_fatal)((sc), (50), (282), ((void *)0));
      goto err;
    }
    if (sc->server) {
      if (sc->pha_context == ((void *)0)) {
        if (PACKET_remaining(&context) != 0) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1234, __func__), ossl_statem_fatal)((sc), (50), (282), ((void *)0));
          goto err;
        }
      } else {
        if (!PACKET_equal(&context, sc->pha_context, sc->pha_context_len)) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1239, __func__), ossl_statem_fatal)((sc), (50), (282), ((void *)0));
          goto err;
        }
      }
    } else {
      if (PACKET_remaining(&context) != 0) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1245, __func__), ossl_statem_fatal)((sc), (50), (282), ((void *)0));
        goto err;
      }
    }
  }
  if (!PACKET_get_net_3(pkt, &cert_len) || PACKET_remaining(pkt) != cert_len) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1253, __func__), ossl_statem_fatal)((sc), (50), (159), ((void *)0));
    goto err;
  }
  if (cert_len == 0)
    return 1;
  if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536))) {
    if (!PACKET_get_net_3(pkt, &spki_len)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1274, __func__), ossl_statem_fatal)((sc), (50), (159), ((void *)0));
      goto err;
    }
    if (spki_len == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1279, __func__), ossl_statem_fatal)((sc), (50), (349), ((void *)0));
      goto err;
    }
  } else {
    spki_len = cert_len;
  }
  if (!PACKET_get_bytes(pkt, &spki, spki_len)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1287, __func__), ossl_statem_fatal)((sc), (50), (159), ((void *)0));
    goto err;
  }
  spkistart = spki;
  if ((pkey = d2i_PUBKEY_ex(((void *)0), &spki, spki_len, sctx->libctx, sctx->propq)) == ((void *)0) || spki != (spkistart + spki_len)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1293, __func__), ossl_statem_fatal)((sc), (50), (159), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_missing_parameters(pkey)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1298, __func__), ossl_statem_fatal)((sc), (80), (239), ((void *)0));
    goto err;
  }
  if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536))) {
    if (PACKET_remaining(pkt) != (cert_len - 3 - spki_len)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1305, __func__), ossl_statem_fatal)((sc), (50), (271), ((void *)0));
      goto err;
    }
    if (!PACKET_as_length_prefixed_2(pkt, &extensions) || PACKET_remaining(pkt) != 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1310, __func__), ossl_statem_fatal)((sc), (50), (159), ((void *)0));
      goto err;
    }
    if (!tls_collect_extensions(sc, &extensions, 65536, &rawexts, ((void *)0), 1)) {
      goto err;
    }
    if (!tls_parse_all_extensions(sc, 65536, rawexts, ((void *)0), 0, 1)) {
      goto err;
    }
  }
  ret = 1;
  if (peer_rpk != ((void *)0)) {
    *peer_rpk = pkey;
    pkey = ((void *)0);
  }
  err:
  CRYPTO_free(rawexts, "ssl/statem/statem_lib.c", 1332);
  EVP_PKEY_free(pkey);
  return ret;
}

c_fn unsigned long tls_output_rpk(SSL_CONNECTION * sc, WPACKET * pkt, CERT_PKEY * cpk) {
  int pdata_len = 0;
  unsigned char * pdata = ((void *)0);
  const X509_PUBKEY * xpk = ((void *)0);
  unsigned long ret = 0;
  X509 * x509 = ((void *)0);
  if (cpk != ((void *)0) && cpk->x509 != ((void *)0)) {
    x509 = cpk->x509;
    xpk = X509_get_X509_PUBKEY(cpk->x509);
    if (xpk == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1350, __func__), ossl_statem_fatal)((sc), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    pdata_len = i2d_X509_PUBKEY(xpk, &pdata);
  } else
    if (cpk != ((void *)0) && cpk->privatekey != ((void *)0)) {
      pdata_len = i2d_PUBKEY(cpk->privatekey, &pdata);
    } else {
      if (sc->server) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1360, __func__), ossl_statem_fatal)((sc), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      if (!WPACKET_sub_memcpy__((pkt), (pdata), (pdata_len), 3)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1365, __func__), ossl_statem_fatal)((sc), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      return 1;
    }
  if (pdata_len <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1372, __func__), ossl_statem_fatal)((sc), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536))) {
    if (!WPACKET_start_sub_packet_len__((pkt), 3)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1382, __func__), ossl_statem_fatal)((sc), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  }
  if (!WPACKET_sub_memcpy__((pkt), (pdata), (pdata_len), 3)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1388, __func__), ossl_statem_fatal)((sc), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536))) {
    if (!tls_construct_extensions(sc, pkt, 65536, x509, 0)) {
      goto err;
    }
    if (!WPACKET_close(pkt)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1404, __func__), ossl_statem_fatal)((sc), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  }
  ret = 1;
  err:
  CRYPTO_free(pdata, "ssl/statem/statem_lib.c", 1411);
  return ret;
}

c_fn unsigned long ssl3_output_cert_chain(SSL_CONNECTION * s, WPACKET * pkt, CERT_PKEY * cpk, int for_comp) {
  if (!WPACKET_start_sub_packet_len__((pkt), 3)) {
    if (!for_comp)
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1420, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!ssl_add_cert_chain(s, pkt, cpk, for_comp))
    return 0;
  if (!WPACKET_close(pkt)) {
    if (!for_comp)
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1429, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn WORK_STATE tls_finish_handshake(SSL_CONNECTION * s, WORK_STATE wst, int clearbufs, int stop) {
  void (*cb)(const SSL *, int, int) = ((void *)0);
  int cleanuphand = s->statem.cleanuphand;
  SSL * ssl = ((s)->user_ssl);
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (clearbufs) {
    if (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
      BUF_MEM_free(s->init_buf);
      s->init_buf = ((void *)0);
    }
    if (!ssl_free_wbio_buffer(s)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1470, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return WORK_ERROR;
    }
    s->init_num = 0;
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && !s->server && s->post_handshake_auth == SSL_PHA_REQUESTED)
    s->post_handshake_auth = SSL_PHA_EXT_SENT;
  if (cleanuphand) {
    s->renegotiate = 0;
    s->new_session = 0;
    s->statem.cleanuphand = 0;
    s->ext.ticket_expected = 0;
    ssl3_cleanup_key_block(s);
    if (s->server) {
      if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)))
        ssl_update_cache(s, 2);
      ssl_tsan_counter(sctx, &sctx->stats.sess_accept_good);
      s->handshake_func = ossl_statem_accept;
    } else {
      if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
        if ((s->session_ctx->session_cache_mode & 1) != 0)
          SSL_CTX_remove_session(s->session_ctx, s->session);
      } else {
        ssl_update_cache(s, 1);
      }
      if (s->hit)
        ssl_tsan_counter(s->session_ctx, &s->session_ctx->stats.sess_hit);
      s->handshake_func = ossl_statem_connect;
      ssl_tsan_counter(s->session_ctx, &s->session_ctx->stats.sess_connect_good);
    }
    if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
      if (!(((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071)) {
        s->d1->handshake_read_seq = 0;
        s->d1->handshake_write_seq = 0;
        s->d1->next_handshake_write_seq = 0;
      }
      dtls1_clear_received_buffer(s);
    }
  }
  if (s->info_callback != ((void *)0))
    cb = s->info_callback;
  else
    if (sctx->info_callback != ((void *)0))
      cb = sctx->info_callback;
  if (!(((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || s->key_update == -1)
    ossl_statem_set_in_init(s, 0);
  if (cb != ((void *)0)) {
    if (cleanuphand || !((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) || ((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0))
      cb(ssl, 32, 1);
  }
  if (!stop) {
    ossl_statem_set_in_init(s, 1);
    return WORK_FINISHED_CONTINUE;
  }
  return WORK_FINISHED_STOP;
}

c_fn static int should_skip_hello_request(const SSL_CONNECTION * s) {
  if ((!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))
    return 0;
  return s->version > 0 && s->version < 772;
}

c_fn int tls_get_message_header(SSL_CONNECTION * s, int * mt) {
  int skip_message;
  int i;
  uint8_t recvd_type;
  unsigned char * p;
  size_t l;
  size_t readbytes;
  SSL * ssl = (&(s)->ssl);
  SSL * ussl = ((s)->user_ssl);
  p = (unsigned char *)s->init_buf->data;
  do {
    while (s->init_num < 4) {
      i = ssl->method->ssl_read_bytes(ssl, 22, &recvd_type, &p[s->init_num], 4 - s->init_num, 0, &readbytes);
      if (i <= 0) {
        s->rwstate = 3;
        return 0;
      }
      if (recvd_type == 20) {
        if (s->init_num != 0 || readbytes != 1 || p[0] != 1) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1625, __func__), ossl_statem_fatal)((s), (10), (103), ((void *)0));
          return 0;
        }
        if (s->statem.hand_state == TLS_ST_BEFORE && (s->s3.flags & 2048) != 0) {
          return 0;
        }
        s->s3.tmp.message_type = *mt = 257;
        s->init_num = readbytes - 1;
        s->init_msg = s->init_buf->data;
        s->s3.tmp.message_size = readbytes;
        return 1;
      } else
        if (recvd_type != 22) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1646, __func__), ossl_statem_fatal)((s), (10), (133), ((void *)0));
          return 0;
        }
      s->init_num += readbytes;
    }
    skip_message = 0;
    if (!s->server)
      if (s->statem.hand_state != TLS_ST_OK && p[0] == 0 && should_skip_hello_request(s))
        if (p[1] == 0 && p[2] == 0 && p[3] == 0) {
          s->init_num = 0;
          skip_message = 1;
          if (s->msg_callback)
            s->msg_callback(0, s->version, 22, p, 4, ussl, s->msg_callback_arg);
        }
  } while (skip_message);
  *mt = *p;
  s->s3.tmp.message_type = *(p++);
  ((l = (((unsigned long)((p)[0])) << 16) | (((unsigned long)((p)[1])) << 8) | (((unsigned long)((p)[2])))), (p) += 3);
  if (l > (2147483647 - 4)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1681, __func__), ossl_statem_fatal)((s), (47), (152), ((void *)0));
    return 0;
  }
  s->s3.tmp.message_size = l;
  s->init_msg = s->init_buf->data + 4;
  s->init_num = 0;
  return 1;
}

c_fn static int grow_init_buf(SSL_CONNECTION * s, size_t size) {
  size_t msg_offset = (char *)s->init_msg - s->init_buf->data;
  if (!BUF_MEM_grow_clean(s->init_buf, size))
    return 0;
  if (size < msg_offset)
    return 0;
  s->init_msg = s->init_buf->data + msg_offset;
  return 1;
}

c_fn int tls_common_finish_mac(SSL_CONNECTION * s) {
  unsigned char * msg = (unsigned char *)s->init_buf->data;
  size_t msg_len = s->init_num;
  size_t hdr_len = 0;
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    if (s->version != 256)
      hdr_len = 12;
    else
      msg += 12;
  } else {
    hdr_len = 4;
  }
  msg_len += hdr_len;
  const size_t srvhellorandom_offs = hdr_len + 2;
  if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) || (s->s3.tmp.message_type != 4 && s->s3.tmp.message_type != 24)) {
    if (s->s3.tmp.message_type != 2 || s->init_num < srvhellorandom_offs + 32 || memcmp(hrrrandom, s->init_buf->data + srvhellorandom_offs, 32) != 0) {
      if (!ssl3_finish_mac(s, msg, msg_len))
        return 0;
    }
  }
  return 1;
}

c_fn int tls_get_message_body(SSL_CONNECTION * s, size_t * len) {
  size_t toread;
  size_t readbytes;
  unsigned char * p;
  int i;
  SSL * ssl = (&(s)->ssl);
  SSL * ussl = ((s)->user_ssl);
  if (s->s3.tmp.message_type == 257) {
    *len = (unsigned long)s->init_num;
    return 1;
  }
  toread = s->s3.tmp.message_size - s->init_num;
  while (toread > 0) {
    size_t chunk = toread > 16384 ? 16384 : toread;
    if (!grow_init_buf(s, s->init_num + chunk + 4)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 1777, __func__), ossl_statem_fatal)((s), (80), ((7 | (2 << 18L))), ((void *)0));
      return 0;
    }
    p = s->init_msg;
    i = ssl->method->ssl_read_bytes(ssl, 22, ((void *)0), &p[s->init_num], chunk, 0, &readbytes);
    if (i <= 0) {
      s->rwstate = 3;
      *len = 0;
      return 0;
    }
    s->init_num += readbytes;
    toread -= readbytes;
  }
  if (*(s->init_buf->data) == 20 && !ssl3_take_mac(s)) {
    *len = 0;
    return 0;
  }
  if (!tls_common_finish_mac(s)) {
    *len = 0;
    return 0;
  }
  if (s->msg_callback)
    s->msg_callback(0, s->version, 22, s->init_buf->data, (size_t)s->init_num + 4, ussl, s->msg_callback_arg);
  *len = s->init_num;
  return 1;
}

c_global static const X509ERR2ALERT x509table[41] = {
  { 50, 40 }, { 67, 42 }, { 94, 42 }, { 68, 42 }, { 22, 48 }, { 10, 45 }, { 9, 42 }, { 28, 42 },
  { 23, 44 }, { 7, 51 }, { 27, 42 }, { 12, 45 }, { 11, 42 }, { 8, 51 }, { 65, 42 }, { 18, 48 },
  { 66, 42 }, { 63, 42 }, { 14, 42 }, { 13, 42 }, { 15, 42 }, { 16, 42 }, { 62, 42 }, { 79, 48 },
  { 69, 80 }, { 26, 43 }, { 64, 42 }, { 17, 80 }, { 25, 48 }, { 19, 48 }, { 70, 80 }, { 6, 42 },
  { 4, 42 }, { 5, 42 }, { 3, 48 }, { 33, 48 }, { 2, 48 }, { 20, 48 }, { 21, 48 }, { 1, 80 },
  { 0, 46 }
};

c_fn int ssl_x509err2alert(int x509err) {
  const X509ERR2ALERT * tp;
  for (tp = x509table; tp->x509err != 0; ++tp)
    if (tp->x509err == x509err)
      break;
  return tp->alert;
}

c_fn int ssl_allow_compression(SSL_CONNECTION * s) {
  if (s->options & ((uint64_t)1 << (uint64_t)17))
    return 0;
  return ssl_security(s, (15 | 0), 0, 0, ((void *)0));
}

c_fn int ssl_version_cmp(const SSL_CONNECTION * s, int versiona, int versionb) {
  int dtls = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8);
  if (versiona == versionb)
    return 0;
  if (!dtls)
    return versiona < versionb ? -1 : 1;
  return ((((versiona) == 256) ? 65280 : (versiona)) > (((versionb) == 256) ? 65280 : (versionb))) ? -1 : 1;
}

c_typedef struct {
  int version;
  const SSL_METHOD * (*cmeth)(void);
  const SSL_METHOD * (*smeth)(void);
} version_info;

c_global static const version_info tls_version_table[5] = { { 772, tlsv1_3_client_method, tlsv1_3_server_method }, { 771, tlsv1_2_client_method, tlsv1_2_server_method }, { 770, tlsv1_1_client_method, tlsv1_1_server_method }, { 769, tlsv1_client_method, tlsv1_server_method }, { 0, ((void *)0), ((void *)0) } };

c_global static const version_info dtls_version_table[5] = { { 65276, dtlsv1_3_client_method, dtlsv1_3_server_method }, { 65277, dtlsv1_2_client_method, dtlsv1_2_server_method }, { 65279, dtlsv1_client_method, dtlsv1_server_method }, { 256, dtls_bad_ver_client_method, ((void *)0) }, { 0, ((void *)0), ((void *)0) } };

c_fn static int ssl_method_error(const SSL_CONNECTION * s, const SSL_METHOD * method) {
  int version = method->version;
  if ((s->min_proto_version != 0 && ssl_version_cmp(s, version, s->min_proto_version) < 0) || ssl_security(s, (9 | 0), 0, version, ((void *)0)) == 0)
    return 396;
  if (s->max_proto_version != 0 && ssl_version_cmp(s, version, s->max_proto_version) > 0)
    return 166;
  if ((s->options & method->mask) != 0)
    return 258;
  if ((method->flags & (1U << 1)) != 0 && (s->cert->cert_flags & 196608))
    return 158;
  return 0;
}

c_fn static int is_tls13_capable(const SSL_CONNECTION * s) {
  size_t i;
  int curve;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (!__builtin_expect(!!((sctx != ((void *)0)) != 0), 1) || !__builtin_expect(!!((s->session_ctx != ((void *)0)) != 0), 1))
    return 0;
  if (sctx->ext.servername_cb != ((void *)0) || s->session_ctx->ext.servername_cb != ((void *)0))
    return 1;
  if (s->psk_server_callback != ((void *)0))
    return 1;
  if (s->psk_find_session_cb != ((void *)0) || s->cert->cert_cb != ((void *)0))
    return 1;
  for (i = 0; i < s->ssl_pkey_num; i++) {
    switch (i) {
    case 2:
    case 4:
    case 5:
    case 6:
      continue;
    default:
      break;
    }
    if (!ssl_has_cert(s, (int)i))
      continue;
    if (i != 3)
      return 1;
    curve = ssl_get_EC_curve_nid(s->cert->pkeys[3].privatekey);
    if (tls_check_sigalg_curve(s, curve))
      return 1;
  }
  return 0;
}

c_fn int ssl_version_supported(const SSL_CONNECTION * s, int version, const SSL_METHOD * * meth) {
  const version_info * vent;
  const version_info * table;
  switch ((&(s)->ssl)->method->version) {
  default:
    return ssl_version_cmp(s, version, s->version) == 0;
  case 65536:
    table = tls_version_table;
  break;
  case 131071:
    table = dtls_version_table;
  break;
  }
  for (vent = table; vent->version != 0 && ssl_version_cmp(s, version, vent->version) <= 0; ++vent) {
    const SSL_METHOD * (*thismeth)(void) = s->server ? vent->smeth : vent->cmeth;
    if (thismeth != ((void *)0) && ssl_version_cmp(s, version, vent->version) == 0 && ssl_method_error(s, thismeth()) == 0 && (!s->server || (version != 772 && version != 65276) || is_tls13_capable(s))) {
      if (meth != ((void *)0))
        *meth = thismeth();
      return 1;
    }
  }
  return 0;
}

c_fn int ssl_check_version_downgrade(SSL_CONNECTION * s) {
  const version_info * vent;
  const version_info * table;
  SSL * ssl = (&(s)->ssl);
  if (s->version == ssl->defltmeth->version)
    return 1;
  if (ssl->defltmeth->version == TLS_method()->version)
    table = tls_version_table;
  else
    if (ssl->defltmeth->version == DTLS_method()->version)
      table = dtls_version_table;
    else {
      return 0;
    }
  for (vent = table; vent->version != 0; ++vent) {
    if (vent->smeth != ((void *)0) && ssl_method_error(s, vent->smeth()) == 0)
      return s->version == vent->version;
  }
  return 0;
}

c_fn int ssl_set_version_bound(int method_version, int version, int * bound) {
  int valid_tls;
  int valid_dtls;
  if (version == 0) {
    *bound = version;
    return 1;
  }
  valid_tls = version > 768 && version <= 772;
  valid_dtls = (version == 256) || (((((version) == 256) ? 65280 : (version)) >= (((65276) == 256) ? 65280 : (65276))) && ((((version) == 256) ? 65280 : (version)) <= (((65279) == 256) ? 65280 : (65279))));
  if (!valid_tls && !valid_dtls)
    return 0;
  switch (method_version) {
  default:
    break;
  case 65536:
    if (valid_tls)
      *bound = version;
  break;
  case 131071:
    if (valid_dtls)
      *bound = version;
  break;
  }
  return 1;
}

c_fn static void check_for_downgrade(SSL_CONNECTION * s, int vers, DOWNGRADE * dgrd) {
  int version12 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65277 : 771;
  int version13 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  if (vers == version12 && ssl_version_supported(s, version13, ((void *)0))) {
    *dgrd = DOWNGRADE_TO_1_2;
  } else
    if (ssl_version_cmp(s, vers, version12) < 0 && ssl_version_supported(s, version12, ((void *)0))) {
      *dgrd = DOWNGRADE_TO_1_1;
    } else {
      *dgrd = DOWNGRADE_NONE;
    }
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8))
    s->d1->downgrade_after_hvr = *dgrd;
}

c_fn int ssl_choose_server_version(SSL_CONNECTION * s, CLIENTHELLO_MSG * hello, DOWNGRADE * dgrd) {
  SSL * ssl = (&(s)->ssl);
  int server_version = ssl->method->version;
  int client_version = hello->legacy_version;
  const version_info * vent;
  const version_info * table;
  int disabled = 0;
  RAW_EXTENSION * suppversions;
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  const int version1_2 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65277 : 771;
  if (client_version <= 0)
    return 266;
  s->client_version = client_version;
  switch (server_version) {
  default:
    if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
      if (ssl_version_cmp(s, client_version, s->version) < 0)
        return 266;
      if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && s->d1->hello_verify_request != SSL_HVR_NONE) {
        *dgrd = s->d1->downgrade_after_hvr;
      } else {
        *dgrd = DOWNGRADE_NONE;
      }
      return 0;
    }
  case 65536:
    table = tls_version_table;
  break;
  case 131071:
    table = dtls_version_table;
  break;
  }
  suppversions = &hello->pre_proc_exts[TLSEXT_IDX_supported_versions];
  if (!suppversions->present && s->ext.ech.success == 1)
    return 258;
  if (!suppversions->present && s->hello_retry_request != SSL_HRR_NONE)
    return 258;
  if (suppversions->present) {
    int candidate_vers = 0;
    const int best_vers_init = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 2147483647 : 0;
    int best_vers = best_vers_init;
    const SSL_METHOD * best_method = ((void *)0);
    PACKET versionslist;
    suppversions->parsed = 1;
    if (!PACKET_as_length_prefixed_1(&suppversions->data, &versionslist)) {
      return 159;
    }
    if (client_version <= 768)
      return 292;
    while (PACKET_get_net_2(&versionslist, (unsigned int *)&candidate_vers)) {
      if (candidate_vers <= 0 || (best_vers != best_vers_init && ssl_version_cmp(s, candidate_vers, best_vers) <= 0))
        continue;
      if (ssl_version_supported(s, candidate_vers, &best_method))
        best_vers = candidate_vers;
    }
    if (PACKET_remaining(&versionslist) != 0) {
      return 159;
    }
    if (best_vers != best_vers_init) {
      if (s->ext.ech.success == 1 && best_vers != 772)
        return 258;
      if (s->hello_retry_request != SSL_HRR_NONE) {
        if (best_vers != version1_3)
          return 258;
        return 0;
      }
      check_for_downgrade(s, best_vers, dgrd);
      s->version = best_vers;
      ssl->method = best_method;
      if (!ssl_set_record_protocol_version(s, best_vers))
        return (259 | ((1 << 18L) | (2 << 18L)));
      return 0;
    }
    return 258;
  }
  if (ssl_version_cmp(s, client_version, version1_3) >= 0)
    client_version = version1_2;
  for (vent = table; vent->version != 0; ++vent) {
    const SSL_METHOD * method;
    if (vent->smeth == ((void *)0) || ssl_version_cmp(s, client_version, vent->version) < 0)
      continue;
    method = vent->smeth();
    if (ssl_method_error(s, method) == 0) {
      check_for_downgrade(s, vent->version, dgrd);
      s->version = vent->version;
      ssl->method = method;
      if (!ssl_set_record_protocol_version(s, s->version))
        return (259 | ((1 << 18L) | (2 << 18L)));
      return 0;
    }
    disabled = 1;
  }
  return disabled ? 258 : 396;
}

c_fn int ssl_choose_client_version(SSL_CONNECTION * s, int version, RAW_EXTENSION * extensions) {
  const version_info * vent;
  const version_info * table;
  int ret;
  int ver_min;
  int ver_max;
  int real_max;
  int origv;
  SSL * ssl = (&(s)->ssl);
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  origv = s->version;
  s->version = version;
  if (!tls_parse_extension(s, TLSEXT_IDX_supported_versions, 256 | 512, extensions, ((void *)0), 0)) {
    s->version = origv;
    return 0;
  }
  if (s->hello_retry_request != SSL_HRR_NONE && s->version != version1_3) {
    s->version = origv;
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2468, __func__), ossl_statem_fatal)((s), (70), (266), ((void *)0));
    return 0;
  }
  switch (ssl->method->version) {
  default:
    if (s->version != ssl->method->version) {
      s->version = origv;
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2491, __func__), ossl_statem_fatal)((s), (70), (266), ((void *)0));
      return 0;
    }
  if (!ssl_set_record_protocol_version(s, s->version)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2502, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return 1;
  case 65536:
    table = tls_version_table;
  break;
  case 131071:
    table = dtls_version_table;
  break;
  }
  ret = ssl_get_min_max_version(s, &ver_min, &ver_max, &real_max);
  if (ret != 0) {
    s->version = origv;
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2517, __func__), ossl_statem_fatal)((s), (70), (ret), ((void *)0));
    return 0;
  }
  if (ssl_version_cmp(s, s->version, ver_min) < 0 || ssl_version_cmp(s, s->version, ver_max) > 0) {
    s->version = origv;
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2523, __func__), ossl_statem_fatal)((s), (70), (258), ((void *)0));
    return 0;
  }
  if ((s->mode & 128U) == 0)
    real_max = ver_max;
  if (ssl_version_cmp(s, real_max, s->version) > 0) {
    if (memcmp(tls11downgrade, s->s3.server_random + 32 - (sizeof((tls11downgrade))), (sizeof((tls11downgrade)))) == 0) {
      s->version = origv;
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2540, __func__), ossl_statem_fatal)((s), (47), (373), ((void *)0));
      return 0;
    }
    if (ssl_version_cmp(s, s->version, version1_3) && memcmp(tls12downgrade, s->s3.server_random + 32 - (sizeof((tls12downgrade))), (sizeof((tls12downgrade)))) == 0) {
      s->version = origv;
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2552, __func__), ossl_statem_fatal)((s), (47), (373), ((void *)0));
      return 0;
    }
  }
  for (vent = table; vent->version != 0; ++vent) {
    if (vent->cmeth == ((void *)0) || s->version != vent->version)
      continue;
    ssl->method = vent->cmeth();
    if (!ssl_set_record_protocol_version(s, s->version)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2563, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    return 1;
  }
  s->version = origv;
  (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2570, __func__), ossl_statem_fatal)((s), (70), (258), ((void *)0));
  return 0;
}

c_fn int ssl_get_min_max_version(const SSL_CONNECTION * s, int * min_version, int * max_version, int * real_max) {
  int version;
  int tmp_real_max;
  int hole;
  const SSL_METHOD * method;
  const version_info * table;
  const version_info * vent;
  const SSL * ssl = (&(s)->ssl);
  switch (ssl->method->version) {
  default:
    *min_version = *max_version = s->version;
  if (!__builtin_expect(!!((real_max == ((void *)0)) != 0), 1))
    return (259 | ((1 << 18L) | (2 << 18L)));
  return 0;
  case 65536:
    table = tls_version_table;
  break;
  case 131071:
    table = dtls_version_table;
  break;
  }
  *min_version = version = 0;
  hole = 1;
  if (real_max != ((void *)0))
    *real_max = 0;
  tmp_real_max = 0;
  for (vent = table; vent->version != 0; ++vent) {
    if (vent->cmeth == ((void *)0)) {
      hole = 1;
      tmp_real_max = 0;
      continue;
    }
    method = vent->cmeth();
    if (hole == 1 && tmp_real_max == 0)
      tmp_real_max = vent->version;
    if (ssl_method_error(s, method) != 0) {
      hole = 1;
    } else
      if (!hole) {
        *min_version = method->version;
      } else {
        if (real_max != ((void *)0) && tmp_real_max != 0)
          *real_max = tmp_real_max;
        version = method->version;
        *min_version = version;
        hole = 0;
      }
  }
  *max_version = version;
  if (version == 0)
    return 191;
  return 0;
}

c_fn int ssl_set_client_hello_version(SSL_CONNECTION * s) {
  int ver_min;
  int ver_max;
  int ret;
  const int version1_2 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65277 : 771;
  if (!((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0))
    return 0;
  ret = ssl_get_min_max_version(s, &ver_min, &ver_max, ((void *)0));
  if (ret != 0)
    return ret;
  s->version = ver_max;
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && ver_max == 256) {
    if (!ssl_set_record_protocol_version(s, ver_max))
      return 0;
  } else
    if (ssl_version_cmp(s, ver_max, version1_2) > 0) {
      ver_max = version1_2;
    }
  s->client_version = ver_max;
  return 0;
}

c_fn int check_in_list(SSL_CONNECTION * s, uint16_t group_id, const uint16_t * groups, size_t num_groups, int checkallow, size_t * pos) {
  size_t i;
  if (groups == ((void *)0) || num_groups == 0)
    return 0;
  for (i = 0; i < num_groups; i++) {
    uint16_t group = groups[i];
    if (group_id == group && (!checkallow || tls_group_allowed(s, group, (6 | (2 << 16))))) {
      if (pos != ((void *)0))
        *pos = i;
      return 1;
    }
  }
  return 0;
}

c_fn int create_synthetic_message_hash(SSL_CONNECTION * s, const unsigned char * hashval, size_t hashlen, const unsigned char * hrr, size_t hrrlen) {
  unsigned char * hashvaltmp;
  unsigned char synmsg[68];
  size_t currmsghdr_len = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 12 : 4;
  memset(synmsg, 0, 4);
  hashvaltmp = synmsg + 4;
  if (hashval == ((void *)0)) {
    if (!ssl3_digest_cached_records(s, 0) || !ssl_handshake_hash(s, hashvaltmp, 64, &hashlen)) {
      return 0;
    }
  } else {
    if (!__builtin_expect(!!((hashlen <= 64) != 0), 1))
      return 0;
    memcpy(hashvaltmp, hashval, hashlen);
  }
  if (!ssl3_init_finished_mac(s)) {
    return 0;
  }
  synmsg[0] = 254;
  synmsg[4 - 1] = (unsigned char)hashlen;
  if (!ssl3_finish_mac(s, synmsg, 4 + hashlen)) {
    return 0;
  }
  if (hrr != ((void *)0) && (!ssl3_finish_mac(s, hrr, hrrlen) || !ssl3_finish_mac(s, (unsigned char *)s->init_buf->data, s->s3.tmp.message_size + currmsghdr_len))) {
    return 0;
  }
  return 1;
}

c_fn static int ca_dn_cmp(const X509_NAME *const * a, const X509_NAME *const * b) {
  return X509_NAME_cmp(*a, *b);
}

c_fn int parse_ca_names(SSL_CONNECTION * s, PACKET * pkt) {
  struct stack_st_X509_NAME * ca_sk = ((struct stack_st_X509_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new(ossl_check_X509_NAME_compfunc_type(ca_dn_cmp)), sk_X509_NAME_cmpfunc_thunk), sk_X509_NAME_copyfunc_thunk), sk_X509_NAME_freefunc_thunk));
  X509_NAME * xn = ((void *)0);
  PACKET cadns;
  if (ca_sk == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2852, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!PACKET_get_length_prefixed_2(pkt, &cadns)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2857, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    goto err;
  }
  while (PACKET_remaining(&cadns)) {
    const unsigned char * namestart;
    const unsigned char * namebytes;
    unsigned int name_len;
    if (!PACKET_get_net_2(&cadns, &name_len) || !PACKET_get_bytes(&cadns, &namebytes, name_len)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2867, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      goto err;
    }
    namestart = namebytes;
    if ((xn = d2i_X509_NAME(((void *)0), &namebytes, name_len)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2873, __func__), ossl_statem_fatal)((s), (50), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (namebytes != (namestart + name_len)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2877, __func__), ossl_statem_fatal)((s), (50), (131), ((void *)0));
      goto err;
    }
    if (!OPENSSL_sk_push(ossl_check_X509_NAME_sk_type(ca_sk), ossl_check_X509_NAME_type(xn))) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2882, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    xn = ((void *)0);
  }
  OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(s->s3.tmp.peer_ca_names), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
  s->s3.tmp.peer_ca_names = ca_sk;
  return 1;
  err:
  OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(ca_sk), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
  X509_NAME_free(xn);
  return 0;
}

c_fn const struct stack_st_X509_NAME * get_ca_names(SSL_CONNECTION * s) {
  const struct stack_st_X509_NAME * ca_sk = ((void *)0);
  SSL * ssl = (&(s)->ssl);
  if (s->server) {
    ca_sk = SSL_get_client_CA_list(ssl);
    if (ca_sk != ((void *)0) && OPENSSL_sk_num(ossl_check_const_X509_NAME_sk_type(ca_sk)) == 0)
      ca_sk = ((void *)0);
  }
  if (ca_sk == ((void *)0))
    ca_sk = SSL_get0_CA_list(ssl);
  return ca_sk;
}

c_fn int construct_ca_names(SSL_CONNECTION * s, const struct stack_st_X509_NAME * ca_sk, WPACKET * pkt) {
  if (!WPACKET_start_sub_packet_len__((pkt), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2921, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((ca_sk != ((void *)0)) && !(s->options & ((uint64_t)1 << (uint64_t)9))) {
    int i;
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_NAME_sk_type(ca_sk)); i++) {
      unsigned char * namebytes;
      X509_NAME * name = ((X509_NAME *)OPENSSL_sk_value(ossl_check_const_X509_NAME_sk_type(ca_sk), (i)));
      int namelen;
      if (name == ((void *)0) || (namelen = i2d_X509_NAME(name, ((void *)0))) < 0 || !WPACKET_sub_allocate_bytes__((pkt), (namelen), (&namebytes), 2) || i2d_X509_NAME(name, &namebytes) != namelen) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2938, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
    }
  }
  if (!WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2945, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn size_t construct_key_exchange_tbs(SSL_CONNECTION * s, unsigned char * * ptbs, const void * param, size_t paramlen) {
  size_t tbslen = 2 * 32 + paramlen;
  unsigned char * tbs = CRYPTO_malloc(tbslen, "ssl/statem/statem_lib.c", 2957);
  if (tbs == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2960, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  memcpy(tbs, s->s3.client_random, 32);
  memcpy(tbs + 32, s->s3.server_random, 32);
  memcpy(tbs + 32 * 2, param, paramlen);
  *ptbs = tbs;
  return tbslen;
}

c_fn int tls13_save_handshake_digest_for_pha(SSL_CONNECTION * s) {
  if (s->pha_dgst == ((void *)0)) {
    if (!ssl3_digest_cached_records(s, 1))
      return 0;
    s->pha_dgst = EVP_MD_CTX_new();
    if (s->pha_dgst == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2985, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    if (!EVP_MD_CTX_copy_ex(s->pha_dgst, s->s3.handshake_dgst)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 2990, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      EVP_MD_CTX_free(s->pha_dgst);
      s->pha_dgst = ((void *)0);
      return 0;
    }
  }
  return 1;
}

c_fn int tls13_restore_handshake_digest_for_pha(SSL_CONNECTION * s) {
  if (s->pha_dgst == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 3006, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!EVP_MD_CTX_copy_ex(s->s3.handshake_dgst, s->pha_dgst)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_lib.c", 3011, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.SslStatem.StatemLib
