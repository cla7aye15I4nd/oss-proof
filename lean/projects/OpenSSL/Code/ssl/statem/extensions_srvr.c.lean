import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslStatem.ExtensionsSrvr

open C99

c_tu_begin sourceTU "ssl/statem/extensions_srvr.c"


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

c_typedef unsigned long uintptr_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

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

c_fwd struct ocsp_responder_id_st;

c_typedef struct ocsp_responder_id_st OCSP_RESPID;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_is_a(const EVP_MD * md, const char * name);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestSign(EVP_MD_CTX * ctx, unsigned char * sigret, size_t * siglen, const unsigned char * tbs, size_t tbslen);

c_proto int EVP_DigestSignInit_ex(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const char * mdname, OSSL_LIB_CTX * libctx, const char * props, EVP_PKEY * pkey, const OSSL_PARAM * params);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto size_t EVP_PKEY_get1_encoded_public_key(EVP_PKEY * pkey, unsigned char * * ppub);

c_proto EVP_PKEY * EVP_PKEY_new_raw_private_key_ex(OSSL_LIB_CTX * libctx, const char * keytype, const char * propq, const unsigned char * priv, size_t len);

c_fwd struct stack_st_X509_NAME;

c_fwd struct stack_st_X509;

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef void (*sk_X509_EXTENSION_freefunc)(X509_EXTENSION *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_EXTENSION_sk_type(struct stack_st_X509_EXTENSION * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_EXTENSION_freefunc_type(sk_X509_EXTENSION_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_fwd struct stack_st_OCSP_RESPONSE;

c_proto extern void X509_EXTENSION_free(X509_EXTENSION * a);

c_proto extern X509_EXTENSIONS * d2i_X509_EXTENSIONS(X509_EXTENSIONS * * a, const unsigned char * * in, long len);

c_fwd struct stack_st_OCSP_RESPID;

c_typedef void (*sk_OCSP_RESPID_freefunc)(OCSP_RESPID *);

c_typedef OCSP_RESPID * (*sk_OCSP_RESPID_copyfunc)(const OCSP_RESPID *);

c_fn static inline void sk_OCSP_RESPID_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OCSP_RESPID_freefunc freefunc = (sk_OCSP_RESPID_freefunc)freefunc_arg;
  freefunc((OCSP_RESPID *)ptr);
}

c_fn static inline void * sk_OCSP_RESPID_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OCSP_RESPID_copyfunc copyfunc = (sk_OCSP_RESPID_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OCSP_RESPID *)ptr);
}

c_fn static inline int sk_OCSP_RESPID_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OCSP_RESPID *const *, const OCSP_RESPID *const *) = (int (*)(const OCSP_RESPID *const *, const OCSP_RESPID *const *))(cmp);
  const OCSP_RESPID *const * at = (const OCSP_RESPID *const *)a;
  const OCSP_RESPID *const * bt = (const OCSP_RESPID *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline OCSP_RESPID * ossl_check_OCSP_RESPID_type(OCSP_RESPID * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OCSP_RESPID_sk_type(struct stack_st_OCSP_RESPID * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_OCSP_RESPID_freefunc_type(sk_OCSP_RESPID_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto extern void OCSP_RESPID_free(OCSP_RESPID * a);

c_proto extern OCSP_RESPID * d2i_OCSP_RESPID(OCSP_RESPID * * a, const unsigned char * * in, long len);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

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

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type(const struct stack_st_SRTP_PROTECTION_PROFILE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_typedef int (*tls_session_ticket_ext_cb_fn)(SSL *, const unsigned char *, int, void *);

c_typedef int (*tls_session_secret_cb_fn)(SSL *, void *, int *, struct stack_st_SSL_CIPHER *, const SSL_CIPHER * *, void *);

c_typedef int (*SSL_custom_ext_add_cb_ex)(SSL *, unsigned int, unsigned int, const unsigned char * *, size_t *, X509 *, size_t, int *, void *);

c_typedef void (*SSL_custom_ext_free_cb_ex)(SSL *, unsigned int, unsigned int, const unsigned char *, void *);

c_typedef int (*SSL_custom_ext_parse_cb_ex)(SSL *, unsigned int, unsigned int, const unsigned char *, size_t, X509 *, size_t, int *, void *);

c_typedef int (*SSL_async_callback_fn)(SSL *, void *);

c_proto uint64_t SSL_get_options(const SSL * s);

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

c_proto struct stack_st_SRTP_PROTECTION_PROFILE * SSL_get_srtp_profiles(SSL * ssl);

c_typedef enum { TLS_ST_BEFORE, TLS_ST_OK, DTLS_ST_CR_HELLO_VERIFY_REQUEST, TLS_ST_CR_SRVR_HELLO, TLS_ST_CR_CERT, TLS_ST_CR_COMP_CERT, TLS_ST_CR_CERT_STATUS, TLS_ST_CR_KEY_EXCH, TLS_ST_CR_CERT_REQ, TLS_ST_CR_SRVR_DONE, TLS_ST_CR_SESSION_TICKET, TLS_ST_CR_CHANGE, TLS_ST_CR_FINISHED, TLS_ST_CW_CLNT_HELLO, TLS_ST_CW_CERT, TLS_ST_CW_COMP_CERT, TLS_ST_CW_KEY_EXCH, TLS_ST_CW_CERT_VRFY, TLS_ST_CW_CHANGE, TLS_ST_CW_NEXT_PROTO, TLS_ST_CW_FINISHED, TLS_ST_SW_HELLO_REQ, TLS_ST_SR_CLNT_HELLO, DTLS_ST_SW_HELLO_VERIFY_REQUEST, TLS_ST_SW_SRVR_HELLO, TLS_ST_SW_CERT, TLS_ST_SW_COMP_CERT, TLS_ST_SW_KEY_EXCH, TLS_ST_SW_CERT_REQ, TLS_ST_SW_SRVR_DONE, TLS_ST_SR_CERT, TLS_ST_SR_COMP_CERT, TLS_ST_SR_KEY_EXCH, TLS_ST_SR_CERT_VRFY, TLS_ST_SR_NEXT_PROTO, TLS_ST_SR_CHANGE, TLS_ST_SR_FINISHED, TLS_ST_SW_SESSION_TICKET, TLS_ST_SW_CERT_STATUS, TLS_ST_SW_CHANGE, TLS_ST_SW_FINISHED, TLS_ST_SW_ENCRYPTED_EXTENSIONS, TLS_ST_CR_ENCRYPTED_EXTENSIONS, TLS_ST_CR_CERT_VRFY, TLS_ST_SW_CERT_VRFY, TLS_ST_CR_HELLO_REQ, TLS_ST_SW_KEY_UPDATE, TLS_ST_CW_KEY_UPDATE, TLS_ST_SR_KEY_UPDATE, TLS_ST_CR_KEY_UPDATE, TLS_ST_EARLY_DATA, TLS_ST_PENDING_EARLY_DATA_END, TLS_ST_CW_END_OF_EARLY_DATA, TLS_ST_SR_END_OF_EARLY_DATA, TLS_ST_CR_ACK, TLS_ST_CW_ACK, TLS_ST_SR_ACK, TLS_ST_SW_ACK } OSSL_HANDSHAKE_STATE;

c_proto int SSL_SESSION_set_protocol_version(SSL_SESSION * s, int version);

c_proto int SSL_SESSION_set_cipher(SSL_SESSION * s, const SSL_CIPHER * cipher);

c_proto SSL_SESSION * SSL_SESSION_new(void);

c_proto void SSL_SESSION_free(SSL_SESSION * ses);

c_proto int SSL_CTX_remove_session(SSL_CTX * ctx, SSL_SESSION * session);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_proto int SSL_version(const SSL * ssl);

c_proto int SSL_SESSION_set1_master_key(SSL_SESSION * sess, const unsigned char * in, size_t len);

c_proto const SSL_CIPHER * SSL_CIPHER_find(SSL * ssl, const unsigned char * ptr);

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

c_proto void ossl_statem_fatal(SSL_CONNECTION * s, int al, int reason, const char * fmt, ...);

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
c_fn static inline size_t maxmaxsize(size_t lenbytes) {
  if (lenbytes >= (sizeof(size_t)) || lenbytes == 0)
    return (18446744073709551615UL);
  return ((size_t)1 << (lenbytes * 8)) - 1 + lenbytes;
}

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
c_fn static inline int wpacket_intern_init_len(WPACKET * pkt, size_t lenbytes) {
  unsigned char * lenchars;
  pkt->curr = 0;
  pkt->written = 0;
  pkt->nsubs = (1 << 6) - 1;
  if ((pkt->subs = wpacket_sub_new(pkt)) == ((void *)0))
    return 0;
  if (lenbytes == 0)
    return 1;
  pkt->subs->pwritten = lenbytes;
  pkt->subs->lenbytes = lenbytes;
  if (!WPACKET_allocate_bytes_int(pkt, lenbytes, &lenchars)) {
    wpacket_sub_free(pkt, pkt->subs);
    pkt->subs = ((void *)0);
    return 0;
  }
  pkt->subs->packet_len = 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_init_static_len_int(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  size_t max = maxmaxsize(lenbytes);
  pkt->staticbuf = buf;
  pkt->buf = ((void *)0);
  pkt->maxsize = (max < len) ? max : len;
  pkt->endfirst = 0;
  pkt->subs = ((void *)0);
  if (!__builtin_expect(!!((buf != ((void *)0) && len > 0) != 0), 1))
    return 0;
  return wpacket_intern_init_len(pkt, lenbytes);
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
c_fn static inline int WPACKET_finish_int(WPACKET * pkt) {
  int ret;
  if (pkt->subs == ((void *)0) || pkt->subs->parent != ((void *)0))
    return 0;
  ret = wpacket_intern_close(pkt, pkt->subs, 1);
  if (ret) {
    wpacket_sub_free(pkt, pkt->subs);
    pkt->subs = ((void *)0);
  }
  return ret;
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
c_fn static inline int WPACKET_sub_memcpy___int(WPACKET * pkt, const void * src, size_t len, size_t lenbytes) {
  if (!WPACKET_start_sub_packet_len___int(pkt, lenbytes) || !WPACKET_memcpy_int(pkt, src, len) || !WPACKET_close_int(pkt))
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_get_total_written_int(WPACKET * pkt, size_t * written) {
  if (!__builtin_expect(!!((written != ((void *)0)) != 0), 1))
    return 0;
  *written = pkt->written;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void WPACKET_cleanup_int(WPACKET * pkt) {
  WPACKET_SUB * sub;
  WPACKET_SUB * parent;
  for (sub = pkt->subs; sub != ((void *)0); sub = parent) {
    parent = sub->parent;
    wpacket_sub_free(pkt, sub);
  }
  pkt->subs = ((void *)0);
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

c_fn static inline const unsigned char * PACKET_end(const PACKET * pkt) {
  return pkt->curr + pkt->remaining;
}

c_fn static inline const unsigned char * PACKET_msg_start(const PACKET * pkt) {
  return pkt->msgstart;
}

c_fn static inline const unsigned char * PACKET_data(const PACKET * pkt) {
  return pkt->curr;
}

c_fn static inline int PACKET_buf_init(PACKET * pkt, const unsigned char * buf, size_t len) {
  if (len > (size_t)((18446744073709551615UL) / 2))
    return 0;
  pkt->curr = pkt->msgstart = buf;
  pkt->remaining = len;
  return 1;
}

c_fn static inline int PACKET_equal(const PACKET * pkt, const void * ptr, size_t num) {
  if (PACKET_remaining(pkt) != num)
    return 0;
  return CRYPTO_memcmp(pkt->curr, ptr, num) == 0;
}

c_fn static inline int PACKET_peek_sub_packet(const PACKET * pkt, PACKET * subpkt, size_t len) {
  if (PACKET_remaining(pkt) < len)
    return 0;
  if (!PACKET_buf_init(subpkt, pkt->curr, len))
    return 0;
  subpkt->msgstart = pkt->msgstart;
  return 1;
}

c_fn static inline int PACKET_get_sub_packet(PACKET * pkt, PACKET * subpkt, size_t len) {
  if (!PACKET_peek_sub_packet(pkt, subpkt, len))
    return 0;
  packet_forward(pkt, len);
  return 1;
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

c_fn static inline int PACKET_peek_net_4(const PACKET * pkt, unsigned long * data) {
  if (PACKET_remaining(pkt) < 4)
    return 0;
  *data = ((unsigned long)(*pkt->curr)) << 24;
  *data |= ((unsigned long)(*(pkt->curr + 1))) << 16;
  *data |= ((unsigned long)(*(pkt->curr + 2))) << 8;
  *data |= *(pkt->curr + 3);
  return 1;
}

c_fn static inline int PACKET_peek_net_8(const PACKET * pkt, uint64_t * data) {
  if (PACKET_remaining(pkt) < 8)
    return 0;
  *data = ((uint64_t)(*pkt->curr)) << 56;
  *data |= ((uint64_t)(*(pkt->curr + 1))) << 48;
  *data |= ((uint64_t)(*(pkt->curr + 2))) << 40;
  *data |= ((uint64_t)(*(pkt->curr + 3))) << 32;
  *data |= ((uint64_t)(*(pkt->curr + 4))) << 24;
  *data |= ((uint64_t)(*(pkt->curr + 5))) << 16;
  *data |= ((uint64_t)(*(pkt->curr + 6))) << 8;
  *data |= *(pkt->curr + 7);
  return 1;
}

c_fn static inline int PACKET_get_net_4(PACKET * pkt, unsigned long * data) {
  if (!PACKET_peek_net_4(pkt, data))
    return 0;
  packet_forward(pkt, 4);
  return 1;
}

c_fn static inline int PACKET_get_net_8(PACKET * pkt, uint64_t * data) {
  if (!PACKET_peek_net_8(pkt, data))
    return 0;
  packet_forward(pkt, 8);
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

c_fn static inline int PACKET_memdup(const PACKET * pkt, unsigned char * * data, size_t * len) {
  size_t length;
  CRYPTO_free(*data, "include/internal/packet.h", 519);
  *data = ((void *)0);
  *len = 0;
  length = PACKET_remaining(pkt);
  if (length == 0)
    return 1;
  *data = CRYPTO_memdup((pkt->curr), length, "include/internal/packet.h", 528);
  if (*data == ((void *)0))
    return 0;
  *len = length;
  return 1;
}

c_fn static inline int PACKET_strndup(const PACKET * pkt, char * * data) {
  CRYPTO_free(*data, "include/internal/packet.h", 548);
  *data = CRYPTO_strndup((const char *)pkt->curr, PACKET_remaining(pkt), "include/internal/packet.h", 551);
  return (*data != ((void *)0));
}

c_fn static inline int PACKET_contains_zero_byte(const PACKET * pkt) {
  return memchr(pkt->curr, 0, pkt->remaining) != ((void *)0);
}

c_fn static inline int PACKET_forward(PACKET * pkt, size_t len) {
  if (PACKET_remaining(pkt) < len)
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

c_fn static inline int WPACKET_init_static_len(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  return WPACKET_init_static_len_int(pkt, buf, len, lenbytes);
}

c_fn static inline int WPACKET_close(WPACKET * pkt) {
  return WPACKET_close_int(pkt);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline int WPACKET_start_sub_packet_at_offset_len__(WPACKET * pkt, size_t lenbytes, size_t offset) {
  return WPACKET_start_sub_packet_at_offset_len___int(pkt, lenbytes, offset);
}

c_fn static inline int WPACKET_start_sub_packet_len__(WPACKET * pkt, size_t lenbytes) {
  return WPACKET_start_sub_packet_len___int(pkt, lenbytes);
}

c_fn static inline int WPACKET_allocate_bytes(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  return WPACKET_allocate_bytes_int(pkt, len, allocbytes);
}

c_fn static inline int WPACKET_reserve_bytes(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  return WPACKET_reserve_bytes_int(pkt, len, allocbytes);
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

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
}

c_fn static inline void WPACKET_cleanup(WPACKET * pkt) {
  WPACKET_cleanup_int(pkt);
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

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_add_time(uint64_t a, uint64_t b, int * err) {
  uint64_t r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a + b;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_sub_time(uint64_t a, uint64_t b, int * err) {
  if (b > a)
    *err |= 1;
  return a - b;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_ticks2time(uint64_t ticks) {
  OSSL_TIME r;
  r.t = ticks;
  return r;
}

c_proto OSSL_TIME ossl_time_now(void);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_zero(void) {
  return ossl_ticks2time(0);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_infinite(void) {
  return ossl_ticks2time(~(uint64_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_time_compare(OSSL_TIME a, OSSL_TIME b) {
  if (a.t > b.t)
    return 1;
  if (a.t < b.t)
    return -1;
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_add(OSSL_TIME a, OSSL_TIME b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_add_time(a.t, b.t, &err);
  return err ? ossl_time_infinite() : r;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_subtract(OSSL_TIME a, OSSL_TIME b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_sub_time(a.t, b.t, &err);
  return err ? ossl_time_zero() : r;
}

c_typedef void (*ossl_msg_cb)(int, int, int, const void *, size_t, SSL *, void *);

c_fwd struct ssl_token_store_st;

c_typedef struct ssl_token_store_st SSL_TOKEN_STORE;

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

c_fwd struct crypto_condvar_st;

c_typedef struct crypto_condvar_st CRYPTO_CONDVAR;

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

c_fwd struct dgram_conn_lookup_st;

c_typedef struct dgram_conn_lookup_st DGRAM_CONN_LOOKUP;

c_fwd struct dgram_conn_lookup_methods_st;

c_typedef struct dgram_conn_lookup_methods_st DGRAM_CONN_LOOKUP_METHODS;

c_typedef void (*ossl_dgram_conn_lookup_iter_fn)(SSL *, const BIO_ADDR *, void *);

c_struct dgram_conn_lookup_methods_st {
  SSL * (*lookup)(DGRAM_CONN_LOOKUP *, const DGRAM_URXE *);
  int (*register_conn)(DGRAM_CONN_LOOKUP *, const DGRAM_URXE *, SSL *);
  int (*register_conn_addr)(DGRAM_CONN_LOOKUP *, const BIO_ADDR *, SSL *);
  int (*unregister_conn)(DGRAM_CONN_LOOKUP *, const BIO_ADDR *);
  void (*foreach)(DGRAM_CONN_LOOKUP *, ossl_dgram_conn_lookup_iter_fn, void *);
  void (*free)(DGRAM_CONN_LOOKUP *);
  size_t (*num_items)(const DGRAM_CONN_LOOKUP *);
};

c_struct dgram_conn_lookup_st {
  const DGRAM_CONN_LOOKUP_METHODS * methods;
  void * impl_data;
};

c_struct rio_notifier_st {
  int rfd;
  int wfd;
};

c_typedef struct rio_notifier_st RIO_NOTIFIER;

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

c_proto int ossl_ech_get_retry_configs(SSL_CONNECTION * s, unsigned char * * rcfgs, size_t * rcfgslen);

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

c_proto int tls13_set_encoded_pub_key(EVP_PKEY * pkey, const unsigned char * enckey, size_t enckeylen);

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

c_fwd struct stack_st_SSL;

c_struct dtls_listener_st {
  struct ssl_st ssl;
  CRYPTO_MUTEX * mutex;
  DGRAM_DEMUX * demux;
  BIO * net_rbio;
  BIO * net_wbio;
  struct stack_st_SSL * incoming_connections;
  DGRAM_CONN_LOOKUP * pending_conns;
  DGRAM_CONN_LOOKUP * established_conns;
  _Atomic(int) listening;
  int fatal;
  unsigned int require_hvr_cookie : 1;
  unsigned int require_hrr_cookie : 1;
  unsigned int have_notifier : 1;
  int signalled_notifier;
  uint64_t notify_generation;
  unsigned int pending_input;
  OSSL_TIME (*now_cb)(void *);
  void * now_cb_arg;
  OSSL_TIME pending_timeout;
  size_t max_pending_conns;
  size_t max_dgram_size;
  CRYPTO_CONDVAR * notifier_cv;
  RIO_NOTIFIER notifier;
  size_t cur_blocking_waiters;
  unsigned int req_blocking_mode : 2;
};

c_typedef struct dtls_listener_st DTLS_LISTENER;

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

c_fn static inline void tls1_get_peer_groups(SSL_CONNECTION * s, const uint16_t * * pgroups, size_t * pgroupslen) {
  *pgroups = s->ext.peer_supportedgroups;
  *pgroupslen = s->ext.peer_supportedgroups_len;
}

c_proto SSL_SESSION * lookup_sess_in_cache(SSL_CONNECTION * s, const unsigned char * sess_id, size_t sess_id_len);

c_proto SSL_SESSION * ssl_session_dup(const SSL_SESSION * src, int ticket);

c_proto const SSL_CIPHER * ssl_get_cipher_by_char(SSL_CONNECTION * ssl, const unsigned char * ptr, int all);

c_proto EVP_PKEY * ssl_generate_pkey(SSL_CONNECTION * s, EVP_PKEY * pm);

c_proto int ssl_gensecret(SSL_CONNECTION * s, unsigned char * pms, size_t pmslen);

c_proto int ssl_derive(SSL_CONNECTION * s, EVP_PKEY * privkey, EVP_PKEY * pubkey, int genmaster);

c_proto int ssl_encapsulate(SSL_CONNECTION * s, EVP_PKEY * pubkey, unsigned char * * ctp, size_t * ctlenp, int gensecret);

c_proto int ssl3_digest_cached_records(SSL_CONNECTION * s, int keep);

c_proto int ossl_dtls_listener_gen_stateless_cookie_cb(SSL * ssl, unsigned char * cookie, size_t * cookie_len);

c_proto int ossl_dtls_listener_verify_stateless_cookie_cb(SSL * ssl, const unsigned char * cookie, size_t cookie_len);

c_proto int tls13_generate_handshake_secret(SSL_CONNECTION * s, const unsigned char * insecret, size_t insecretlen);

c_proto const TLS_GROUP_INFO * tls1_group_id_lookup(SSL_CTX * ctx, uint16_t curve_id);

c_proto int tls_valid_group(SSL_CONNECTION * s, uint16_t group_id, int minversion, int maxversion, int * okfortls13, const TLS_GROUP_INFO * * giptr);

c_proto EVP_PKEY * ssl_generate_param_group(SSL_CONNECTION * s, uint16_t id);

c_proto void tls1_get_formatlist(SSL_CONNECTION * s, const unsigned char * * pformats, size_t * num_formats);

c_proto int tls_group_allowed(SSL_CONNECTION * s, uint16_t curve, int op);

c_proto void tls1_get_supported_groups(SSL_CONNECTION * s, const uint16_t * * pgroups, size_t * pgroupslen);

c_proto void tls1_get_group_tuples(SSL_CONNECTION * s, const size_t * * ptuples, size_t * ptupleslen);

c_proto SSL_TICKET_STATUS tls_decrypt_ticket(SSL_CONNECTION * s, const unsigned char * etick, size_t eticklen, const unsigned char * sess_id, size_t sesslen, SSL_SESSION * * psess);

c_proto int tls_use_ticket(SSL_CONNECTION * s);

c_proto int tls1_save_u16(PACKET * pkt, uint16_t * * pdest, size_t * pdestlen, size_t maxnum);

c_proto int tls1_save_sigalgs(SSL_CONNECTION * s, PACKET * pkt, int cert);

c_proto int ssl_handshake_hash(SSL_CONNECTION * s, unsigned char * out, size_t outlen, size_t * hashlen);

c_proto const EVP_MD * ssl_md(SSL_CTX * ctx, int idx);

c_proto int send_certificate_request(SSL_CONNECTION * s);

c_proto OCSP_RESPONSE * ossl_get_ocsp_response(SSL_CONNECTION * s, int chainidx);

c_global extern const unsigned char hrrrandom[];

c_proto int check_in_list(SSL_CONNECTION * s, uint16_t group_id, const uint16_t * groups, size_t num_groups, int checkallow, size_t * pos);

c_proto int create_synthetic_message_hash(SSL_CONNECTION * s, const unsigned char * hashval, size_t hashlen, const unsigned char * hrr, size_t hrrlen);

c_proto int tls_construct_cert_status_body(SSL_CONNECTION * s, OCSP_RESPONSE * resp, WPACKET * pkt);

c_enum ext_return_en { EXT_RETURN_FAIL, EXT_RETURN_SENT, EXT_RETURN_NOT_SENT };

c_typedef enum ext_return_en EXT_RETURN;

c_proto int tls_psk_do_binder(SSL_CONNECTION * s, const EVP_MD * md, const unsigned char * msgstart, size_t binderoffset, const unsigned char * binderin, unsigned char * binderout, SSL_SESSION * sess, int sign, int external);

c_proto int tls_hrr_cookie_required(const SSL_CONNECTION * s);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_fn int tls_parse_ctos_renegotiate(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  unsigned int ilen;
  const unsigned char * data;
  int ok;
  if (!PACKET_get_1(pkt, &ilen) || !PACKET_get_bytes(pkt, &data, ilen)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 62, __func__), ossl_statem_fatal)((s), (50), (336), ((void *)0));
    return 0;
  }
  if (ilen != s->s3.previous_client_finished_len) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 68, __func__), ossl_statem_fatal)((s), (40), (337), ((void *)0));
    return 0;
  }
  ok = memcmp(data, s->s3.previous_client_finished, s->s3.previous_client_finished_len);
  if (ok) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 82, __func__), ossl_statem_fatal)((s), (40), (337), ((void *)0));
    return 0;
  }
  s->s3.send_connection_binding = 1;
  return 1;
}

c_fn int tls_parse_ctos_server_name(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  unsigned int servname_type;
  PACKET sni;
  PACKET hostname;
  if (!PACKET_as_length_prefixed_2(pkt, &sni) || PACKET_remaining(&sni) == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 123, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if (!PACKET_get_1(&sni, &servname_type) || servname_type != 0 || !PACKET_as_length_prefixed_2(&sni, &hostname)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 141, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if (!s->hit || ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if (PACKET_remaining(&hostname) > 255) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 151, __func__), ossl_statem_fatal)((s), (112), (110), ((void *)0));
      return 0;
    }
    if (PACKET_contains_zero_byte(&hostname)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 156, __func__), ossl_statem_fatal)((s), (112), (110), ((void *)0));
      return 0;
    }
    CRYPTO_free(s->ext.hostname, "ssl/statem/extensions_srvr.c", 164);
    s->ext.hostname = ((void *)0);
    if (!PACKET_strndup(&hostname, &s->ext.hostname)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 167, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    s->servername_done = 1;
  } else {
    s->servername_done = (s->session->ext.hostname != ((void *)0)) && PACKET_equal(&hostname, s->session->ext.hostname, strlen(s->session->ext.hostname));
  }
  return 1;
}

c_fn int tls_parse_ctos_maxfragmentlen(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  unsigned int value;
  if (PACKET_remaining(pkt) != 1 || !PACKET_get_1(pkt, &value)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 193, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if (!(((value) >= 1) && ((value) <= 4))) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 200, __func__), ossl_statem_fatal)((s), (47), (232), ((void *)0));
    return 0;
  }
  if (s->session->ext.max_fragment_len_mode == 255)
    s->session->ext.max_fragment_len_mode = value;
  return 1;
}

c_fn int tls_parse_ctos_srp(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  PACKET srp_I;
  if (!PACKET_as_length_prefixed_1(pkt, &srp_I) || PACKET_contains_zero_byte(&srp_I)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 236, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if (!PACKET_strndup(&srp_I, &s->srp_ctx.login)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 241, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int tls_parse_ctos_session_ticket(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (s->ext.session_ticket_cb && !s->ext.session_ticket_cb(((s)->user_ssl), PACKET_data(pkt), (int)PACKET_remaining(pkt), s->ext.session_ticket_cb_arg)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 254, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int tls_parse_ctos_sig_algs_cert(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  PACKET supported_sig_algs;
  if (!PACKET_as_length_prefixed_2(pkt, &supported_sig_algs) || PACKET_remaining(&supported_sig_algs) == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 270, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if ((!s->server || (s->server && !s->hit)) && !tls1_save_sigalgs(s, &supported_sig_algs, 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 281, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int tls_parse_ctos_sig_algs(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  PACKET supported_sig_algs;
  if (!PACKET_as_length_prefixed_2(pkt, &supported_sig_algs) || PACKET_remaining(&supported_sig_algs) == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 295, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if ((!s->server || (s->server && !s->hit)) && !tls1_save_sigalgs(s, &supported_sig_algs, 0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 306, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int tls_parse_ctos_status_request(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  PACKET responder_id_list;
  PACKET exts;
  if (s->hit)
    return 1;
  if (x != ((void *)0))
    return 1;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (sctx == ((void *)0) || sctx->ext.status_cb == ((void *)0))
    return 1;
  if (!PACKET_get_1(pkt, (unsigned int *)&s->ext.status_type)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 338, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if (s->ext.status_type != 1) {
    s->ext.status_type = -1;
    return 1;
  }
  if (!PACKET_get_length_prefixed_2(pkt, &responder_id_list)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 351, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  OPENSSL_sk_pop_free(ossl_check_OCSP_RESPID_sk_type(s->ext.ocsp.ids), ossl_check_OCSP_RESPID_freefunc_type(OCSP_RESPID_free));
  if (PACKET_remaining(&responder_id_list) > 0) {
    s->ext.ocsp.ids = ((struct stack_st_OCSP_RESPID *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_OCSP_RESPID_cmpfunc_thunk), sk_OCSP_RESPID_copyfunc_thunk), sk_OCSP_RESPID_freefunc_thunk));
    if (s->ext.ocsp.ids == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 363, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
      return 0;
    }
  } else {
    s->ext.ocsp.ids = ((void *)0);
  }
  while (PACKET_remaining(&responder_id_list) > 0) {
    OCSP_RESPID * id;
    PACKET responder_id;
    const unsigned char * id_data;
    if (!PACKET_get_length_prefixed_2(&responder_id_list, &responder_id) || PACKET_remaining(&responder_id) == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 377, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
      return 0;
    }
    id_data = PACKET_data(&responder_id);
    id = d2i_OCSP_RESPID(((void *)0), &id_data, (int)PACKET_remaining(&responder_id));
    if (id == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 385, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
      return 0;
    }
    if (id_data != PACKET_end(&responder_id)) {
      OCSP_RESPID_free(id);
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 391, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
      return 0;
    }
    if (!OPENSSL_sk_push(ossl_check_OCSP_RESPID_sk_type(s->ext.ocsp.ids), ossl_check_OCSP_RESPID_type(id))) {
      OCSP_RESPID_free(id);
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 398, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  }
  if (!PACKET_as_length_prefixed_2(pkt, &exts)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 406, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if (PACKET_remaining(&exts) > 0) {
    const unsigned char * ext_data = PACKET_data(&exts);
    OPENSSL_sk_pop_free(ossl_check_X509_EXTENSION_sk_type(s->ext.ocsp.exts), ossl_check_X509_EXTENSION_freefunc_type(X509_EXTENSION_free));
    s->ext.ocsp.exts = d2i_X509_EXTENSIONS(((void *)0), &ext_data, (int)PACKET_remaining(&exts));
    if (s->ext.ocsp.exts == ((void *)0) || ext_data != PACKET_end(&exts)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 417, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn int tls_parse_ctos_npn(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0))
    s->s3.npn_seen = 1;
  return 1;
}

c_fn int tls_parse_ctos_alpn(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  PACKET protocol_list;
  PACKET save_protocol_list;
  PACKET protocol;
  if (!((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0))
    return 1;
  if (!PACKET_as_length_prefixed_2(pkt, &protocol_list) || PACKET_remaining(&protocol_list) < 2) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 455, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  save_protocol_list = protocol_list;
  do {
    if (!PACKET_get_length_prefixed_1(&protocol_list, &protocol) || PACKET_remaining(&protocol) == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 464, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
      return 0;
    }
  } while (PACKET_remaining(&protocol_list) != 0);
  CRYPTO_free(s->s3.alpn_proposed, "ssl/statem/extensions_srvr.c", 469);
  s->s3.alpn_proposed = ((void *)0);
  s->s3.alpn_proposed_len = 0;
  if (!PACKET_memdup(&save_protocol_list, &s->s3.alpn_proposed, &s->s3.alpn_proposed_len)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 474, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int tls_parse_ctos_use_srtp(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  struct stack_st_SRTP_PROTECTION_PROFILE * srvr;
  unsigned int ct;
  unsigned int mki_len;
  unsigned int id;
  int i;
  int srtp_pref;
  PACKET subpkt;
  SSL * ssl = (&(s)->ssl);
  if (SSL_get_srtp_profiles(ssl) == ((void *)0))
    return 1;
  if (!PACKET_get_net_2(pkt, &ct) || (ct & 1) != 0 || !PACKET_get_sub_packet(pkt, &subpkt, ct)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 499, __func__), ossl_statem_fatal)((s), (50), (353), ((void *)0));
    return 0;
  }
  srvr = SSL_get_srtp_profiles(ssl);
  s->srtp_profile = ((void *)0);
  srtp_pref = OPENSSL_sk_num(ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type(srvr));
  while (PACKET_remaining(&subpkt)) {
    if (!PACKET_get_net_2(&subpkt, &id)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 511, __func__), ossl_statem_fatal)((s), (50), (353), ((void *)0));
      return 0;
    }
    for (i = 0; i < srtp_pref; i++) {
      SRTP_PROTECTION_PROFILE * sprof = ((SRTP_PROTECTION_PROFILE *)OPENSSL_sk_value(ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type(srvr), (i)));
      if (sprof->id == id) {
        s->srtp_profile = sprof;
        srtp_pref = i;
        break;
      }
    }
  }
  if (!PACKET_get_1(pkt, &mki_len)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 535, __func__), ossl_statem_fatal)((s), (50), (353), ((void *)0));
    return 0;
  }
  if (!PACKET_forward(pkt, mki_len) || PACKET_remaining(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 541, __func__), ossl_statem_fatal)((s), (50), (352), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int tls_parse_ctos_etm(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (!(s->options & ((uint64_t)1 << (uint64_t)19)))
    s->ext.use_etm = 1;
  return 1;
}

c_fn int tls_parse_ctos_psk_kex_modes(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  PACKET psk_kex_modes;
  unsigned int mode;
  if (!PACKET_as_length_prefixed_1(pkt, &psk_kex_modes) || PACKET_remaining(&psk_kex_modes) == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 572, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  while (PACKET_get_1(&psk_kex_modes, &mode)) {
    if (mode == 1)
      s->ext.psk_kex_mode |= 2;
    else
      if (mode == 0 && (s->options & ((uint64_t)1 << (uint64_t)10)) != 0)
        s->ext.psk_kex_mode |= 1;
  }
  if (((s->ext.psk_kex_mode & 1) != 0) && (s->options & ((uint64_t)1 << (uint64_t)35)) != 0) {
    s->ext.psk_kex_mode = 1;
  }
  return 1;
}

c_fn static int tls_accept_ksgroup(SSL_CONNECTION * s, uint16_t ksgroup, PACKET * encoded_pubkey) {
  s->s3.group_id = ksgroup;
  s->s3.group_id_candidate = ksgroup;
  s->session->kex_group = ksgroup;
  if ((s->s3.peer_tmp = ssl_generate_param_group(s, ksgroup)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 624, __func__), ossl_statem_fatal)((s), (80), (314), ((void *)0));
    return 0;
  }
  if (tls13_set_encoded_pub_key(s->s3.peer_tmp, PACKET_data(encoded_pubkey), PACKET_remaining(encoded_pubkey)) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 631, __func__), ossl_statem_fatal)((s), (47), (108), ((void *)0));
    return 0;
  }
  return 1;
}

c_enum KS_EXTRACTION_RESULT { EXTRACTION_FAILURE, EXTRACTION_SUCCESS, EXTRACTION_SUCCESS_HRR };

c_typedef enum KS_EXTRACTION_RESULT KS_EXTRACTION_RESULT;

c_fn static KS_EXTRACTION_RESULT extract_keyshares(SSL_CONNECTION * s, PACKET * key_share_list, const uint16_t * clntgroups, size_t clnt_num_groups, const uint16_t * srvrgroups, size_t srvr_num_groups, uint16_t * * keyshares_arr, PACKET * * encoded_pubkey_arr, size_t * keyshares_cnt) {
  PACKET encoded_pubkey;
  size_t key_share_pos = 0;
  size_t previous_key_share_pos = 0;
  unsigned int group_id = 0;
  unsigned int i;
  *keyshares_arr = CRYPTO_malloc_array(16, (sizeof((**keyshares_arr))), "ssl/statem/extensions_srvr.c", 667);
  if (*keyshares_arr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 669, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto failure;
  }
  *encoded_pubkey_arr = CRYPTO_malloc_array(16, (sizeof((**encoded_pubkey_arr))), "ssl/statem/extensions_srvr.c", 673);
  if (*encoded_pubkey_arr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 675, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto failure;
  }
  for (i = 0; PACKET_remaining(key_share_list) > 0 && i < 16; i++) {
    if (!PACKET_get_net_2(key_share_list, &group_id) || !PACKET_get_length_prefixed_2(key_share_list, &encoded_pubkey) || PACKET_remaining(&encoded_pubkey) == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 689, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      goto failure;
    }
    if (s->s3.group_id != 0 && (group_id != s->s3.group_id || PACKET_remaining(key_share_list) != 0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 700, __func__), ossl_statem_fatal)((s), (47), (108), ((void *)0));
      goto failure;
    }
    if (!check_in_list(s, group_id, clntgroups, clnt_num_groups, 0, &key_share_pos)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 713, __func__), ossl_statem_fatal)((s), (47), (108), ((void *)0));
      goto failure;
    }
    if (key_share_pos < previous_key_share_pos)
      ((void)0);
    previous_key_share_pos = key_share_pos;
    if (s->s3.group_id != 0) {
      if (!tls_accept_ksgroup(s, s->s3.group_id, &encoded_pubkey))
        goto failure;
      return EXTRACTION_SUCCESS_HRR;
    }
    if (!check_in_list(s, group_id, srvrgroups, srvr_num_groups, 1, ((void *)0)) || !tls_group_allowed(s, group_id, (4 | (2 << 16))) || !tls_valid_group(s, group_id, 772, 772, ((void *)0), ((void *)0))) {
      continue;
    }
    (*keyshares_arr)[*keyshares_cnt] = group_id;
    (*encoded_pubkey_arr)[(*keyshares_cnt)++] = encoded_pubkey;
  }
  return EXTRACTION_SUCCESS;
  failure:
  CRYPTO_free(*keyshares_arr, "ssl/statem/extensions_srvr.c", 756);
  CRYPTO_free(*encoded_pubkey_arr, "ssl/statem/extensions_srvr.c", 757);
  return EXTRACTION_FAILURE;
}

c_fn static void check_overlap(SSL_CONNECTION * s, const uint16_t * prio_groups, size_t prio_num_groups, const uint16_t * candidate_groups, size_t candidate_num_groups, int * prio_group_idx, int * candidate_group_idx, uint16_t * selected_group) {
  uint16_t current_group;
  size_t group_idx = prio_num_groups;
  size_t new_group_idx = 0;
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  *candidate_group_idx = 0;
  *prio_group_idx = 0;
  *selected_group = 0;
  for (current_group = 0; current_group < candidate_num_groups; current_group++) {
    if (!check_in_list(s, candidate_groups[current_group], prio_groups, prio_num_groups, 1, &new_group_idx) || !tls_group_allowed(s, candidate_groups[current_group], (4 | (2 << 16))) || !tls_valid_group(s, candidate_groups[current_group], version1_3, version1_3, ((void *)0), ((void *)0)))
      continue;
    if (new_group_idx < group_idx) {
      group_idx = new_group_idx;
      *candidate_group_idx = current_group;
      *prio_group_idx = (int)group_idx;
      *selected_group = prio_groups[group_idx];
    }
  }
}

c_fn int tls_parse_ctos_key_share(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  PACKET key_share_list;
  const uint16_t * clntgroups;
  const uint16_t * srvrgroups;
  const size_t * srvrtuples;
  uint16_t * first_group_in_tuple;
  size_t clnt_num_groups;
  size_t srvr_num_groups;
  size_t srvr_num_tuples;
  size_t srvr_groups_remaining;
  PACKET * encoded_pubkey_arr = ((void *)0);
  uint16_t * keyshares_arr = ((void *)0);
  size_t keyshares_cnt = 0;
  uint16_t group_id_candidate = 0;
  KS_EXTRACTION_RESULT ks_extraction_result;
  size_t current_tuple;
  int ret = 0;
  s->s3.group_id_candidate = 0;
  if (s->hit && (s->ext.psk_kex_mode & 2) == 0)
    return 1;
  if (s->s3.peer_tmp != ((void *)0)) {
    EVP_PKEY_free(s->s3.peer_tmp);
    s->s3.peer_tmp = ((void *)0);
    s->s3.group_id = 0;
  }
  if (!PACKET_as_length_prefixed_2(pkt, &key_share_list)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 842, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  tls1_get_supported_groups(s, &srvrgroups, &srvr_num_groups);
  tls1_get_group_tuples(s, &srvrtuples, &srvr_num_tuples);
  tls1_get_peer_groups(s, &clntgroups, &clnt_num_groups);
  if (clnt_num_groups == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 859, __func__), ossl_statem_fatal)((s), (109), (209), ((void *)0));
    return 0;
  }
  if (s->s3.group_id != 0 && PACKET_remaining(&key_share_list) == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 869, __func__), ossl_statem_fatal)((s), (47), (108), ((void *)0));
    return 0;
  }
  ks_extraction_result = extract_keyshares(s, &key_share_list, clntgroups, clnt_num_groups, srvrgroups, srvr_num_groups, &keyshares_arr, &encoded_pubkey_arr, &keyshares_cnt);
  if (ks_extraction_result == EXTRACTION_FAILURE)
    return 0;
  if (ks_extraction_result == EXTRACTION_SUCCESS_HRR)
    goto end;
  first_group_in_tuple = (uint16_t *)srvrgroups;
  srvr_groups_remaining = srvr_num_groups;
  for (current_tuple = 0; current_tuple < srvr_num_tuples; current_tuple++) {
    size_t number_of_groups_in_tuple = srvrtuples[current_tuple];
    int prio_group_idx = 0;
    int candidate_group_idx = 0;
    if (number_of_groups_in_tuple > srvr_groups_remaining) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 916, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    srvr_groups_remaining -= number_of_groups_in_tuple;
    if (s->options & ((uint64_t)1 << (uint64_t)22)) {
      check_overlap(s, first_group_in_tuple, number_of_groups_in_tuple, keyshares_arr, keyshares_cnt, &prio_group_idx, &candidate_group_idx, &group_id_candidate);
      if (group_id_candidate > 0) {
        if (!tls_accept_ksgroup(s, group_id_candidate, &encoded_pubkey_arr[candidate_group_idx]))
          goto err;
        goto end;
      } else {
        check_overlap(s, first_group_in_tuple, number_of_groups_in_tuple, clntgroups, clnt_num_groups, &prio_group_idx, &candidate_group_idx, &group_id_candidate);
        if (group_id_candidate > 0) {
          s->s3.group_id_candidate = group_id_candidate;
          goto end;
        } else {
          first_group_in_tuple = &first_group_in_tuple[number_of_groups_in_tuple];
          continue;
        }
      }
    } else {
      check_overlap(s, keyshares_arr, keyshares_cnt, first_group_in_tuple, number_of_groups_in_tuple, &prio_group_idx, &candidate_group_idx, &group_id_candidate);
      if (group_id_candidate > 0) {
        if (!tls_accept_ksgroup(s, group_id_candidate, &encoded_pubkey_arr[prio_group_idx]))
          goto err;
        goto end;
      } else {
        check_overlap(s, clntgroups, clnt_num_groups, first_group_in_tuple, number_of_groups_in_tuple, &prio_group_idx, &candidate_group_idx, &group_id_candidate);
        if (group_id_candidate > 0) {
          s->s3.group_id_candidate = group_id_candidate;
          goto end;
        } else {
          first_group_in_tuple = &first_group_in_tuple[number_of_groups_in_tuple];
          continue;
        }
      }
    }
  }
  end:
  ret = 1;
  err:
  CRYPTO_free(keyshares_arr, "ssl/statem/extensions_srvr.c", 995);
  CRYPTO_free(encoded_pubkey_arr, "ssl/statem/extensions_srvr.c", 996);
  return ret;
  return 1;
}

c_fn int tls_parse_ctos_cookie(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  unsigned int format;
  unsigned int version;
  unsigned int key_share;
  unsigned int group_id;
  EVP_MD_CTX * hctx;
  EVP_PKEY * pkey;
  PACKET cookie;
  PACKET raw;
  PACKET chhash;
  PACKET appcookie;
  WPACKET hrrpkt;
  const unsigned char * data;
  const unsigned char * mdin;
  const unsigned char * ciphdata;
  unsigned char hmac[32];
  unsigned char hrr[4308];
  size_t rawlen;
  size_t hmaclen;
  size_t hrrlen;
  size_t ciphlen;
  uint64_t tm;
  uint64_t now;
  SSL * ssl = (&(s)->ssl);
  SSL_CTX * sctx = ((s)->ssl.ctx);
  const int version1_2 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65277 : 771;
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  size_t msgbody_offs = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 12 - 4 : 0;
  int verify_ret = 0;
  DTLS_LISTENER * dl = (s->d1 != ((void *)0) && s->d1->listener != ((void *)0)) ? (DTLS_LISTENER *)s->d1->listener : ((void *)0);
  int have_verify_cb = (sctx->verify_stateless_cookie_cb != ((void *)0)) || (dl != ((void *)0) && dl->require_hrr_cookie) || (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && sctx->app_verify_cookie_cb != ((void *)0));
  if (!have_verify_cb || !tls_hrr_cookie_required(s))
    return 1;
  if (!PACKET_as_length_prefixed_2(pkt, &cookie)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1043, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  raw = cookie;
  data = PACKET_data(&raw);
  rawlen = PACKET_remaining(&raw);
  if (rawlen < 32 || !PACKET_forward(&raw, rawlen - 32)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1052, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  mdin = PACKET_data(&raw);
  hctx = EVP_MD_CTX_new();
  pkey = EVP_PKEY_new_raw_private_key_ex(sctx->libctx, "HMAC", sctx->propq, s->session_ctx->ext.cookie_hmac_key, (sizeof((s->session_ctx->ext.cookie_hmac_key))));
  if (hctx == ((void *)0) || pkey == ((void *)0)) {
    EVP_MD_CTX_free(hctx);
    EVP_PKEY_free(pkey);
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1066, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    return 0;
  }
  hmaclen = 32;
  if (EVP_DigestSignInit_ex(hctx, ((void *)0), "SHA2-256", sctx->libctx, sctx->propq, pkey, ((void *)0)) <= 0 || EVP_DigestSign(hctx, hmac, &hmaclen, data, rawlen - 32) <= 0 || hmaclen != 32) {
    EVP_MD_CTX_free(hctx);
    EVP_PKEY_free(pkey);
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1080, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  EVP_MD_CTX_free(hctx);
  EVP_PKEY_free(pkey);
  if (CRYPTO_memcmp(hmac, mdin, 32) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1088, __func__), ossl_statem_fatal)((s), (47), (308), ((void *)0));
    return 0;
  }
  if (!PACKET_get_net_2(&cookie, &format)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1093, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  if (format != 1)
    return 1;
  if (!PACKET_get_net_2(&cookie, &version)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1107, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  if ((int)version != version1_3) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1112, __func__), ossl_statem_fatal)((s), (47), (116), ((void *)0));
    return 0;
  }
  if (!PACKET_get_net_2(&cookie, &group_id)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1117, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  ciphdata = PACKET_data(&cookie);
  if (!PACKET_forward(&cookie, 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1123, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  if (s->s3.tmp.new_cipher != ssl_get_cipher_by_char(s, ciphdata, 0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1131, __func__), ossl_statem_fatal)((s), (47), (186), ((void *)0));
    return 0;
  }
  if (!PACKET_get_1(&cookie, &key_share) || !PACKET_get_net_8(&cookie, &tm) || !PACKET_get_length_prefixed_2(&cookie, &chhash) || !PACKET_get_length_prefixed_1(&cookie, &appcookie) || PACKET_remaining(&cookie) != 32) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1140, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  now = time(((void *)0));
  if (tm > now || (now - tm) > 600) {
    return 1;
  }
  if (dl != ((void *)0) && dl->require_hrr_cookie && sctx->verify_stateless_cookie_cb == ((void *)0)) {
    verify_ret = ossl_dtls_listener_verify_stateless_cookie_cb(((s)->user_ssl), PACKET_data(&appcookie), PACKET_remaining(&appcookie));
  } else
    if (sctx->verify_stateless_cookie_cb == ((void *)0) && ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && sctx->app_verify_cookie_cb != ((void *)0)) {
      verify_ret = sctx->app_verify_cookie_cb(((s)->user_ssl), PACKET_data(&appcookie), (unsigned int)PACKET_remaining(&appcookie));
    } else
      if (sctx->verify_stateless_cookie_cb != ((void *)0)) {
        verify_ret = sctx->verify_stateless_cookie_cb(((s)->user_ssl), PACKET_data(&appcookie), PACKET_remaining(&appcookie));
      }
  if (verify_ret == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1173, __func__), ossl_statem_fatal)((s), (47), (308), ((void *)0));
    return 0;
  }
  if (!WPACKET_init_static_len(&hrrpkt, hrr, (sizeof((hrr))), 0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1183, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!WPACKET_put_bytes__((&hrrpkt), (2), 1) || !WPACKET_start_sub_packet_at_offset_len__((&hrrpkt), 3, (msgbody_offs)) || !WPACKET_put_bytes__((&hrrpkt), (version1_2), 2) || !WPACKET_memcpy(&hrrpkt, hrrrandom, 32) || !WPACKET_sub_memcpy__((&hrrpkt), (s->tmp_session_id), (s->tmp_session_id_len), 1) || !ssl->method->put_cipher_by_char(s->s3.tmp.new_cipher, &hrrpkt, &ciphlen) || !WPACKET_put_bytes__((&hrrpkt), (0), 1) || !WPACKET_start_sub_packet_len__((&hrrpkt), 2)) {
    WPACKET_cleanup(&hrrpkt);
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1204, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!WPACKET_put_bytes__((&hrrpkt), (43), 2) || !WPACKET_start_sub_packet_len__((&hrrpkt), 2) || !WPACKET_put_bytes__((&hrrpkt), (s->version), 2) || !WPACKET_close(&hrrpkt)) {
    WPACKET_cleanup(&hrrpkt);
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1212, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (key_share) {
    if (!WPACKET_put_bytes__((&hrrpkt), (51), 2) || !WPACKET_start_sub_packet_len__((&hrrpkt), 2) || !WPACKET_put_bytes__((&hrrpkt), (group_id), 2) || !WPACKET_close(&hrrpkt)) {
      WPACKET_cleanup(&hrrpkt);
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1221, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  }
  if (!WPACKET_put_bytes__((&hrrpkt), (44), 2) || !WPACKET_start_sub_packet_len__((&hrrpkt), 2) || !WPACKET_sub_memcpy__((&hrrpkt), (data), (rawlen), 2) || !WPACKET_close(&hrrpkt) || !WPACKET_close(&hrrpkt) || !WPACKET_close(&hrrpkt) || !WPACKET_get_total_written(&hrrpkt, &hrrlen) || !WPACKET_finish(&hrrpkt)) {
    WPACKET_cleanup(&hrrpkt);
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1234, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!create_synthetic_message_hash(s, PACKET_data(&chhash), PACKET_remaining(&chhash), hrr, hrrlen)) {
    return 0;
  }
  s->hello_retry_request = SSL_HRR_PENDING;
  if (key_share)
    s->s3.group_id = group_id;
  s->ext.cookieok = 1;
  return 1;
}

c_fn int tls_parse_ctos_supported_groups(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  PACKET supported_groups_list;
  if (!PACKET_as_length_prefixed_2(pkt, &supported_groups_list) || PACKET_remaining(&supported_groups_list) == 0 || (PACKET_remaining(&supported_groups_list) % 2) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1268, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if (!s->hit || ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    CRYPTO_free(s->ext.peer_supportedgroups, "ssl/statem/extensions_srvr.c", 1273);
    s->ext.peer_supportedgroups = ((void *)0);
    s->ext.peer_supportedgroups_len = 0;
    if (!tls1_save_u16(&supported_groups_list, &s->ext.peer_supportedgroups, &s->ext.peer_supportedgroups_len, 128)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1286, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn int tls_parse_ctos_ems(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (PACKET_remaining(pkt) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1299, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if (s->options & ((uint64_t)1 << (uint64_t)0))
    return 1;
  s->s3.flags |= 512;
  return 1;
}

c_fn int tls_parse_ctos_early_data(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (PACKET_remaining(pkt) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1315, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if (s->hello_retry_request != SSL_HRR_NONE) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1320, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static SSL_TICKET_STATUS tls_get_stateful_ticket(SSL_CONNECTION * s, PACKET * tick, SSL_SESSION * * sess) {
  SSL_SESSION * tmpsess = ((void *)0);
  s->ext.ticket_expected = 1;
  switch (PACKET_remaining(tick)) {
  case 0:
    return 3;
  case 32:
    break;
  default:
    return 4;
  }
  tmpsess = lookup_sess_in_cache(s, PACKET_data(tick), 32);
  if (tmpsess == ((void *)0))
    return 4;
  *sess = tmpsess;
  return 5;
}

c_fn int tls_parse_ctos_psk(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  PACKET identities;
  PACKET binders;
  PACKET binder;
  size_t binderoffset;
  int hashsize;
  SSL_SESSION * sess = ((void *)0);
  unsigned int id;
  unsigned int i;
  unsigned int ext = 0;
  const EVP_MD * md = ((void *)0);
  SSL_CTX * sctx = ((s)->ssl.ctx);
  SSL * ussl = ((s)->user_ssl);
  if ((s->ext.psk_kex_mode & (1 | 2)) == 0)
    return 1;
  if (!PACKET_get_length_prefixed_2(pkt, &identities)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1377, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if (PACKET_remaining(&identities) == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1382, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  s->ext.ticket_expected = 0;
  for (id = 0; PACKET_remaining(&identities) != 0 && id < 16; id++) {
    PACKET identity;
    unsigned long ticket_agel;
    size_t idlen;
    sess = ((void *)0);
    if (!PACKET_get_length_prefixed_2(&identities, &identity) || !PACKET_get_net_4(&identities, &ticket_agel)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1397, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
      return 0;
    }
    idlen = PACKET_remaining(&identity);
    if (idlen == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1403, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
      return 0;
    }
    if (s->psk_find_session_cb != ((void *)0) && !s->psk_find_session_cb(ussl, PACKET_data(&identity), idlen, &sess)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1409, __func__), ossl_statem_fatal)((s), (80), (110), ((void *)0));
      return 0;
    }
    if (sess == ((void *)0) && s->psk_server_callback != ((void *)0) && idlen <= 256) {
      char * pskid = ((void *)0);
      unsigned char pskdata[512];
      unsigned int pskdatalen;
      if (!PACKET_strndup(&identity, &pskid)) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1422, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
      pskdatalen = s->psk_server_callback(ussl, pskid, pskdata, (sizeof((pskdata))));
      CRYPTO_free(pskid, "ssl/statem/extensions_srvr.c", 1427);
      if (pskdatalen > 512) {
        OPENSSL_cleanse(pskdata, (sizeof((pskdata))));
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1430, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      } else
        if (pskdatalen > 0) {
          const SSL_CIPHER * cipher;
          const unsigned char tls13_aes128gcmsha256_id[2] = { 19, 1 };
          const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
          cipher = SSL_CIPHER_find((&(s)->ssl), tls13_aes128gcmsha256_id);
          if (cipher == ((void *)0)) {
            OPENSSL_cleanse(pskdata, pskdatalen);
            (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1446, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
            return 0;
          }
          sess = SSL_SESSION_new();
          if (sess == ((void *)0) || !SSL_SESSION_set1_master_key(sess, pskdata, pskdatalen) || !SSL_SESSION_set_cipher(sess, cipher) || !SSL_SESSION_set_protocol_version(sess, version1_3)) {
            OPENSSL_cleanse(pskdata, pskdatalen);
            (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1458, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
            goto err;
          }
          OPENSSL_cleanse(pskdata, pskdatalen);
        }
    }
    if (sess != ((void *)0)) {
      SSL_SESSION * sesstmp = ssl_session_dup(sess, 0);
      if (sesstmp == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1474, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      SSL_SESSION_free(sess);
      sess = sesstmp;
      memcpy(sess->sid_ctx, s->sid_ctx, s->sid_ctx_length);
      sess->sid_ctx_length = s->sid_ctx_length;
      sess->psk_external = ext = 1;
      if (id == 0)
        s->ext.early_data_ok = 1;
      s->ext.ticket_expected = 1;
    } else {
      OSSL_TIME t;
      OSSL_TIME age;
      OSSL_TIME expire;
      int ret;
      if ((s->options & ((uint64_t)1 << (uint64_t)14)) != 0 || (s->max_early_data > 0 && (s->options & ((uint64_t)1 << (uint64_t)24)) == 0))
        ret = tls_get_stateful_ticket(s, &identity, &sess);
      else
        ret = tls_decrypt_ticket(s, PACKET_data(&identity), PACKET_remaining(&identity), ((void *)0), 0, &sess);
      if (ret == 3) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1509, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
        goto err;
      }
      if (ret == 0 || ret == 1) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1515, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      if (ret == 2 || ret == 4)
        continue;
      if (s->max_early_data > 0 && (s->options & ((uint64_t)1 << (uint64_t)24)) == 0 && !SSL_CTX_remove_session(s->session_ctx, sess)) {
        SSL_SESSION_free(sess);
        sess = ((void *)0);
        continue;
      }
      age = ossl_ticks2time(((uint32_t)(ticket_agel - sess->ext.tick_age_add)) * (((uint64_t)1000000000) / 1000));
      t = ossl_time_subtract(ossl_time_now(), sess->time);
      expire = ossl_time_add(t, ossl_ticks2time((1000) * (((uint64_t)1000000000) / 1000)));
      if (id == 0 && ossl_time_compare(sess->timeout, t) >= 0 && ossl_time_compare(age, expire) <= 0 && ossl_time_compare(ossl_time_add(age, ossl_ticks2time((10) * ((uint64_t)1000000000))), expire) >= 0) {
        s->ext.early_data_ok = 1;
      }
      ext = 0;
    }
    if (sess->cipher == ((void *)0) || sess->cipher->min_tls < 772) {
      SSL_SESSION_free(sess);
      sess = ((void *)0);
      s->ext.early_data_ok = 0;
      s->ext.ticket_expected = 1;
      continue;
    }
    md = ssl_md(sctx, sess->cipher->algorithm2);
    if (md == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1583, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (!EVP_MD_is_a(md, EVP_MD_get0_name(ssl_md(sctx, s->s3.tmp.new_cipher->algorithm2)))) {
      SSL_SESSION_free(sess);
      sess = ((void *)0);
      s->ext.early_data_ok = 0;
      s->ext.ticket_expected = 1;
      continue;
    }
    if (sess->cipher->id != s->s3.tmp.new_cipher->id)
      s->ext.early_data_ok = 0;
    break;
  }
  if (sess == ((void *)0)) {
    size_t j;
    for (j = 0; j < s->ssl_pkey_num && !ssl_has_cert(s, (int)j); j++)
      ;
    if (j < s->ssl_pkey_num) {
      return 1;
    }
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1626, __func__), ossl_statem_fatal)((s), (51), (110), ((void *)0));
    goto err;
  }
  binderoffset = PACKET_data(pkt) - PACKET_msg_start(pkt);
  hashsize = EVP_MD_get_size(md);
  if (hashsize <= 0)
    goto err;
  if (!PACKET_get_length_prefixed_2(pkt, &binders)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1636, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  for (i = 0; i <= id; i++) {
    if (!PACKET_get_length_prefixed_1(&binders, &binder)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1642, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
      goto err;
    }
  }
  if (PACKET_remaining(&binder) != (size_t)hashsize) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1648, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  if (tls_psk_do_binder(s, md, PACKET_msg_start(pkt), binderoffset, PACKET_data(&binder), ((void *)0), sess, 0, ext) != 1) {
    goto err;
  }
  s->ext.tick_identity = id;
  SSL_SESSION_free(s->session);
  s->session = sess;
  return 1;
  err:
  SSL_SESSION_free(sess);
  return 0;
}

c_fn int tls_parse_ctos_post_handshake_auth(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (PACKET_remaining(pkt) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1675, __func__), ossl_statem_fatal)((s), (50), (278), ((void *)0));
    return 0;
  }
  s->post_handshake_auth = SSL_PHA_EXT_RECEIVED;
  return 1;
}

c_fn EXT_RETURN tls_construct_stoc_renegotiate(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (!s->s3.send_connection_binding)
    return EXT_RETURN_NOT_SENT;
  if (!WPACKET_put_bytes__((pkt), (65281), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_start_sub_packet_len__((pkt), 1) || !WPACKET_memcpy(pkt, s->s3.previous_client_finished, s->s3.previous_client_finished_len) || !WPACKET_memcpy(pkt, s->s3.previous_server_finished, s->s3.previous_server_finished_len) || !WPACKET_close(pkt) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1704, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_stoc_server_name(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (s->servername_done != 1)
    return EXT_RETURN_NOT_SENT;
  if (s->hit && !((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)))
    return EXT_RETURN_NOT_SENT;
  if (!WPACKET_put_bytes__((pkt), (0), 2) || !WPACKET_put_bytes__((pkt), (0), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1727, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_stoc_maxfragmentlen(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (!(((s->session->ext.max_fragment_len_mode) >= 1) && ((s->session->ext.max_fragment_len_mode) <= 4)))
    return EXT_RETURN_NOT_SENT;
  if (!WPACKET_put_bytes__((pkt), (1), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (s->session->ext.max_fragment_len_mode), 1) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1750, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_stoc_ec_pt_formats(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  unsigned long alg_k = s->s3.tmp.new_cipher->algorithm_mkey;
  unsigned long alg_a = s->s3.tmp.new_cipher->algorithm_auth;
  int using_ecc = (alg_k & 4U) || (alg_a & 8U);
  const unsigned char * plist;
  size_t plistlen;
  if (!using_ecc || s->ext.peer_ecpointformats == ((void *)0))
    return EXT_RETURN_NOT_SENT;
  if (memchr(s->ext.peer_ecpointformats, 0, s->ext.peer_ecpointformats_len) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1782, __func__), ossl_statem_fatal)((s), (47), (157), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  tls1_get_formatlist(s, &plist, &plistlen);
  if (!WPACKET_put_bytes__((pkt), (11), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_sub_memcpy__((pkt), (plist), (plistlen), 1) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1791, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_stoc_supported_groups(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  const uint16_t * groups;
  size_t numgroups;
  size_t i;
  size_t first = 1;
  int version;
  if (s->s3.group_id == 0)
    return EXT_RETURN_NOT_SENT;
  tls1_get_supported_groups(s, &groups, &numgroups);
  if (numgroups == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1813, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  version = SSL_version((&(s)->ssl));
  for (i = 0; i < numgroups; i++) {
    uint16_t group = groups[i];
    if (tls_valid_group(s, group, version, version, ((void *)0), ((void *)0)) && tls_group_allowed(s, group, (4 | (2 << 16)))) {
      if (first) {
        if (s->s3.group_id == group)
          return EXT_RETURN_NOT_SENT;
        if (!WPACKET_put_bytes__((pkt), (10), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_start_sub_packet_len__((pkt), 2)) {
          (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1837, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          return EXT_RETURN_FAIL;
        }
        first = 0;
      }
      if (!WPACKET_put_bytes__((pkt), (group), 2)) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1844, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return EXT_RETURN_FAIL;
      }
    }
  }
  if (!WPACKET_close(pkt) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1851, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_stoc_session_ticket(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (!s->ext.ticket_expected || !tls_use_ticket(s) || ((s->verify_mode & 1) != 0 && s->sid_ctx_length == 0)) {
    s->ext.ticket_expected = 0;
    return EXT_RETURN_NOT_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (35), 2) || !WPACKET_put_bytes__((pkt), (0), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1877, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_stoc_status_request(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  OCSP_RESPONSE * resp;
  if (context == 16384)
    return EXT_RETURN_NOT_SENT;
  if (!s->ext.status_expected)
    return EXT_RETURN_NOT_SENT;
  resp = ossl_get_ocsp_response(s, (int)chainidx);
  if (resp == ((void *)0))
    return EXT_RETURN_NOT_SENT;
  if (!WPACKET_put_bytes__((pkt), (5), 2) || !WPACKET_start_sub_packet_len__((pkt), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1907, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && !tls_construct_cert_status_body(s, resp, pkt)) {
    return EXT_RETURN_FAIL;
  }
  if (!WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1922, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_stoc_next_proto_neg(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  const unsigned char * npa;
  unsigned int npalen;
  int ret;
  int npn_seen = s->s3.npn_seen;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  s->s3.npn_seen = 0;
  if (!npn_seen || sctx->ext.npn_advertised_cb == ((void *)0))
    return EXT_RETURN_NOT_SENT;
  ret = sctx->ext.npn_advertised_cb(((s)->user_ssl), &npa, &npalen, sctx->ext.npn_advertised_cb_arg);
  if (ret == 0) {
    if (!WPACKET_put_bytes__((pkt), (13172), 2) || !WPACKET_sub_memcpy__((pkt), (npa), (npalen), 2)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1950, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    s->s3.npn_seen = 1;
    return EXT_RETURN_SENT;
  }
  return EXT_RETURN_NOT_SENT;
}

c_fn EXT_RETURN tls_construct_stoc_alpn(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (s->s3.alpn_selected == ((void *)0))
    return EXT_RETURN_NOT_SENT;
  if (!WPACKET_put_bytes__((pkt), (16), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_sub_memcpy__((pkt), (s->s3.alpn_selected), (s->s3.alpn_selected_len), 1) || !WPACKET_close(pkt) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1975, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_stoc_use_srtp(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (s->srtp_profile == ((void *)0))
    return EXT_RETURN_NOT_SENT;
  if (!WPACKET_put_bytes__((pkt), (14), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (2), 2) || !WPACKET_put_bytes__((pkt), (s->srtp_profile->id), 2) || !WPACKET_put_bytes__((pkt), (0), 1) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 1996, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_stoc_etm(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (!s->ext.use_etm)
    return EXT_RETURN_NOT_SENT;
  if (s->s3.tmp.new_cipher->algorithm_mac == 64U || s->s3.tmp.new_cipher->algorithm_enc == (1U << 1) || s->s3.tmp.new_cipher->algorithm_enc == (1U << 8) || s->s3.tmp.new_cipher->algorithm_enc == (1U << 16) || s->s3.tmp.new_cipher->algorithm_enc == (1U << 20) || s->s3.tmp.new_cipher->algorithm_enc == (1U << 21)) {
    s->ext.use_etm = 0;
    return EXT_RETURN_NOT_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (22), 2) || !WPACKET_put_bytes__((pkt), (0), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2027, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_stoc_ems(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if ((s->s3.flags & 512) == 0)
    return EXT_RETURN_NOT_SENT;
  if (!WPACKET_put_bytes__((pkt), (23), 2) || !WPACKET_put_bytes__((pkt), (0), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2043, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_stoc_supported_versions(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (!__builtin_expect(!!((((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2055, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (!WPACKET_put_bytes__((pkt), (43), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (s->version), 2) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2063, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn static int hrr_sends_key_share(const SSL_CONNECTION * s) {
  return s->s3.peer_tmp == ((void *)0) && s->s3.group_id != 0;
}

c_fn EXT_RETURN tls_construct_stoc_key_share(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  unsigned char * encoded_pubkey;
  size_t encoded_pubkey_len = 0;
  EVP_PKEY * ckey = s->s3.peer_tmp;
  EVP_PKEY * skey = ((void *)0);
  const TLS_GROUP_INFO * ginf = ((void *)0);
  if (s->hello_retry_request == SSL_HRR_PENDING) {
    if (!hrr_sends_key_share(s))
      return EXT_RETURN_NOT_SENT;
    if (!WPACKET_put_bytes__((pkt), (51), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (s->s3.group_id), 2) || !WPACKET_close(pkt)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2093, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    return EXT_RETURN_SENT;
  }
  if (ckey == ((void *)0)) {
    if (!s->hit || !tls13_generate_handshake_secret(s, ((void *)0), 0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2103, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    return EXT_RETURN_NOT_SENT;
  }
  if (s->hit && (s->ext.psk_kex_mode & 2) == 0) {
    return EXT_RETURN_NOT_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (51), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (s->s3.group_id), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2122, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if ((ginf = tls1_group_id_lookup(((s)->ssl.ctx), s->s3.group_id)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2129, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  ;
  if (!ginf->is_kem) {
    skey = ssl_generate_pkey(s, ckey);
    if (skey == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2140, __func__), ossl_statem_fatal)((s), (80), ((20 | (2 << 18L))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    encoded_pubkey_len = EVP_PKEY_get1_encoded_public_key(skey, &encoded_pubkey);
    if (encoded_pubkey_len == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2147, __func__), ossl_statem_fatal)((s), (80), ((16 | (2 << 18L))), ((void *)0));
      EVP_PKEY_free(skey);
      return EXT_RETURN_FAIL;
    }
    if (!WPACKET_sub_memcpy__((pkt), (encoded_pubkey), (encoded_pubkey_len), 2) || !WPACKET_close(pkt)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2154, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      EVP_PKEY_free(skey);
      CRYPTO_free(encoded_pubkey, "ssl/statem/extensions_srvr.c", 2156);
      return EXT_RETURN_FAIL;
    }
    CRYPTO_free(encoded_pubkey, "ssl/statem/extensions_srvr.c", 2159);
    if (ssl_derive(s, skey, ckey, 1) == 0) {
      EVP_PKEY_free(skey);
      return EXT_RETURN_FAIL;
    }
    s->s3.tmp.pkey = skey;
  } else {
    unsigned char * ct = ((void *)0);
    size_t ctlen = 0;
    if (ssl_encapsulate(s, ckey, &ct, &ctlen, 0) == 0) {
      return EXT_RETURN_FAIL;
    }
    if (ctlen == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2187, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      CRYPTO_free(ct, "ssl/statem/extensions_srvr.c", 2188);
      return EXT_RETURN_FAIL;
    }
    if (!WPACKET_sub_memcpy__((pkt), (ct), (ctlen), 2) || !WPACKET_close(pkt)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2194, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      CRYPTO_free(ct, "ssl/statem/extensions_srvr.c", 2195);
      return EXT_RETURN_FAIL;
    }
    CRYPTO_free(ct, "ssl/statem/extensions_srvr.c", 2198);
    if (ssl_gensecret(s, s->s3.tmp.pms, s->s3.tmp.pmslen) == 0) {
      return EXT_RETURN_FAIL;
    }
  }
  s->s3.did_kex = 1;
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_stoc_cookie(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  unsigned char * hashval1;
  unsigned char * hashval2;
  unsigned char * appcookie1;
  unsigned char * appcookie2;
  unsigned char * cookie;
  unsigned char * hmac;
  unsigned char * hmac2;
  size_t startlen;
  size_t ciphlen;
  size_t totcookielen;
  size_t hashlen;
  size_t hmaclen;
  size_t appcookielen = 0;
  EVP_MD_CTX * hctx;
  EVP_PKEY * pkey;
  int ret = EXT_RETURN_FAIL;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  SSL * ssl = (&(s)->ssl);
  SSL * ussl = ((s)->user_ssl);
  const int version = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  int gen_ret = 0;
  DTLS_LISTENER * dl = (s->d1 != ((void *)0) && s->d1->listener != ((void *)0)) ? (DTLS_LISTENER *)s->d1->listener : ((void *)0);
  int have_gen_cb = (sctx->gen_stateless_cookie_cb != ((void *)0)) || (dl != ((void *)0) && dl->require_hrr_cookie) || (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && sctx->app_gen_cookie_cb != ((void *)0));
  if (!tls_hrr_cookie_required(s))
    return EXT_RETURN_NOT_SENT;
  if (!have_gen_cb) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2248, __func__), ossl_statem_fatal)((s), (80), (287), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (!WPACKET_put_bytes__((pkt), (44), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_get_total_written(pkt, &startlen) || !WPACKET_reserve_bytes(pkt, (2 + 2 + 2 + 2 + 2 + 1 + 8 + 2 + 64 + 1 + 4096 + 32), &cookie) || !WPACKET_put_bytes__((pkt), (1), 2) || !WPACKET_put_bytes__((pkt), (version), 2) || !WPACKET_put_bytes__((pkt), (s->s3.group_id), 2) || !ssl->method->put_cipher_by_char(s->s3.tmp.new_cipher, pkt, &ciphlen) || !WPACKET_put_bytes__((pkt), (hrr_sends_key_share(s)), 1) || !WPACKET_put_bytes__((pkt), (time(((void *)0))), 8) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_reserve_bytes(pkt, 64, &hashval1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2267, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (!ssl3_digest_cached_records(s, 0) || !ssl_handshake_hash(s, hashval1, 64, &hashlen)) {
    return EXT_RETURN_FAIL;
  }
  if (!WPACKET_allocate_bytes(pkt, hashlen, &hashval2) || !__builtin_expect(!!((hashval1 == hashval2) != 0), 1) || !WPACKET_close(pkt) || !WPACKET_start_sub_packet_len__((pkt), 1) || !WPACKET_reserve_bytes(pkt, 4096, &appcookie1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2287, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (dl != ((void *)0) && dl->require_hrr_cookie && sctx->gen_stateless_cookie_cb == ((void *)0)) {
    gen_ret = ossl_dtls_listener_gen_stateless_cookie_cb(ussl, appcookie1, &appcookielen);
  } else
    if (sctx->gen_stateless_cookie_cb == ((void *)0) && ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && sctx->app_gen_cookie_cb != ((void *)0)) {
      unsigned int applen = 0;
      gen_ret = sctx->app_gen_cookie_cb(ussl, appcookie1, &applen) && applen <= 255;
      appcookielen = applen;
    } else
      if (sctx->gen_stateless_cookie_cb != ((void *)0)) {
        gen_ret = sctx->gen_stateless_cookie_cb(ussl, appcookie1, &appcookielen);
      }
  if (gen_ret == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2311, __func__), ossl_statem_fatal)((s), (80), (400), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (!WPACKET_allocate_bytes(pkt, appcookielen, &appcookie2) || !__builtin_expect(!!((appcookie1 == appcookie2) != 0), 1) || !WPACKET_close(pkt) || !WPACKET_get_total_written(pkt, &totcookielen) || !WPACKET_reserve_bytes(pkt, 32, &hmac)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2320, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  hmaclen = 32;
  totcookielen -= startlen;
  if (!__builtin_expect(!!((totcookielen <= (2 + 2 + 2 + 2 + 2 + 1 + 8 + 2 + 64 + 1 + 4096 + 32) - 32) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2327, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  hctx = EVP_MD_CTX_new();
  pkey = EVP_PKEY_new_raw_private_key_ex(sctx->libctx, "HMAC", sctx->propq, s->session_ctx->ext.cookie_hmac_key, (sizeof((s->session_ctx->ext.cookie_hmac_key))));
  if (hctx == ((void *)0) || pkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2338, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_DigestSignInit_ex(hctx, ((void *)0), "SHA2-256", sctx->libctx, sctx->propq, pkey, ((void *)0)) <= 0 || EVP_DigestSign(hctx, hmac, &hmaclen, cookie, totcookielen) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2348, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (!__builtin_expect(!!((totcookielen + hmaclen <= (2 + 2 + 2 + 2 + 2 + 1 + 8 + 2 + 64 + 1 + 4096 + 32)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2353, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (!WPACKET_allocate_bytes(pkt, hmaclen, &hmac2) || !__builtin_expect(!!((hmac == hmac2) != 0), 1) || !__builtin_expect(!!((cookie == hmac - totcookielen) != 0), 1) || !WPACKET_close(pkt) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2362, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ret = EXT_RETURN_SENT;
  err:
  EVP_MD_CTX_free(hctx);
  EVP_PKEY_free(pkey);
  return ret;
}

c_fn EXT_RETURN tls_construct_stoc_cryptopro_bug(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  const unsigned char cryptopro_ext[36] = {
    253, 232, 0, 32, 48, 30, 48, 8,
    6, 6, 42, 133, 3, 2, 2, 9,
    48, 8, 6, 6, 42, 133, 3, 2,
    2, 22, 48, 8, 6, 6, 42, 133,
    3, 2, 2, 23
  };
  if (((s->s3.tmp.new_cipher->id & 65535) != 128 && (s->s3.tmp.new_cipher->id & 65535) != 129) || (SSL_get_options((&(s)->ssl)) & ((uint64_t)1 << (uint64_t)31)) == 0)
    return EXT_RETURN_NOT_SENT;
  if (!WPACKET_memcpy(pkt, cryptopro_ext, (sizeof((cryptopro_ext))))) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2399, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_stoc_early_data(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (context == 8192) {
    if (s->max_early_data == 0)
      return EXT_RETURN_NOT_SENT;
    if (!WPACKET_put_bytes__((pkt), (42), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (s->max_early_data), 4) || !WPACKET_close(pkt)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2418, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    return EXT_RETURN_SENT;
  }
  if (s->ext.early_data != 2)
    return EXT_RETURN_NOT_SENT;
  if (!WPACKET_put_bytes__((pkt), (42), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2431, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_stoc_psk(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (!s->hit)
    return EXT_RETURN_NOT_SENT;
  if (!WPACKET_put_bytes__((pkt), (41), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (s->ext.tick_identity), 2) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2449, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_stoc_client_cert_type(SSL_CONNECTION * sc, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (sc->ext.client_cert_type_ctos == 2 && (send_certificate_request(sc) || sc->post_handshake_auth == SSL_PHA_EXT_RECEIVED)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2464, __func__), ossl_statem_fatal)((sc), (43), (110), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (sc->ext.client_cert_type == 0) {
    sc->ext.client_cert_type_ctos = 0;
    return EXT_RETURN_NOT_SENT;
  }
  if ((!send_certificate_request(sc) && sc->post_handshake_auth != SSL_PHA_EXT_RECEIVED) || sc->ext.client_cert_type_ctos != 1 || sc->client_cert_type == ((void *)0)) {
    sc->ext.client_cert_type_ctos = 0;
    sc->ext.client_cert_type = 0;
    return EXT_RETURN_NOT_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (19), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (sc->ext.client_cert_type), 1) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2490, __func__), ossl_statem_fatal)((sc), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn static int reconcile_cert_type(const unsigned char * pref, size_t pref_len, const unsigned char * other, size_t other_len, uint8_t * chosen_cert_type) {
  size_t i;
  for (i = 0; i < pref_len; i++) {
    if (memchr(other, pref[i], other_len) != ((void *)0)) {
      *chosen_cert_type = pref[i];
      return 1;
    }
  }
  return 2;
}

c_fn int tls_parse_ctos_client_cert_type(SSL_CONNECTION * sc, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  PACKET supported_cert_types;
  const unsigned char * data;
  size_t len;
  if (sc->client_cert_type == ((void *)0)) {
    sc->ext.client_cert_type_ctos = 0;
    sc->ext.client_cert_type = 0;
    return 1;
  }
  if (!PACKET_as_length_prefixed_1(pkt, &supported_cert_types)) {
    sc->ext.client_cert_type_ctos = 2;
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2529, __func__), ossl_statem_fatal)((sc), (50), (110), ((void *)0));
    return 0;
  }
  if ((len = PACKET_remaining(&supported_cert_types)) == 0) {
    sc->ext.client_cert_type_ctos = 2;
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2534, __func__), ossl_statem_fatal)((sc), (50), (110), ((void *)0));
    return 0;
  }
  if (!PACKET_get_bytes(&supported_cert_types, &data, len)) {
    sc->ext.client_cert_type_ctos = 2;
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2539, __func__), ossl_statem_fatal)((sc), (50), (110), ((void *)0));
    return 0;
  }
  sc->ext.client_cert_type_ctos = reconcile_cert_type(data, len, sc->client_cert_type, sc->client_cert_type_len, &sc->ext.client_cert_type);
  return 1;
}

c_fn EXT_RETURN tls_construct_stoc_server_cert_type(SSL_CONNECTION * sc, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (sc->ext.server_cert_type == 0) {
    sc->ext.server_cert_type_ctos = 0;
    return EXT_RETURN_NOT_SENT;
  }
  if (sc->ext.server_cert_type_ctos != 1 || sc->server_cert_type == ((void *)0)) {
    sc->ext.server_cert_type_ctos = 0;
    sc->ext.server_cert_type = 0;
    return EXT_RETURN_NOT_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (20), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (sc->ext.server_cert_type), 1) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2571, __func__), ossl_statem_fatal)((sc), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn int tls_parse_ctos_server_cert_type(SSL_CONNECTION * sc, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  PACKET supported_cert_types;
  const unsigned char * data;
  size_t len;
  if (sc->server_cert_type == ((void *)0)) {
    sc->ext.server_cert_type_ctos = 0;
    sc->ext.server_cert_type = 0;
    return 1;
  }
  if (!PACKET_as_length_prefixed_1(pkt, &supported_cert_types)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2593, __func__), ossl_statem_fatal)((sc), (50), (110), ((void *)0));
    return 0;
  }
  if ((len = PACKET_remaining(&supported_cert_types)) == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2598, __func__), ossl_statem_fatal)((sc), (50), (110), ((void *)0));
    return 0;
  }
  if (!PACKET_get_bytes(&supported_cert_types, &data, len)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2602, __func__), ossl_statem_fatal)((sc), (50), (110), ((void *)0));
    return 0;
  }
  sc->ext.server_cert_type_ctos = reconcile_cert_type(sc->server_cert_type, sc->server_cert_type_len, data, len, &sc->ext.server_cert_type);
  if (sc->ext.server_cert_type_ctos == 1)
    return 1;
  (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2613, __func__), ossl_statem_fatal)((sc), (43), (110), ((void *)0));
  return 0;
}

c_fn int tls_parse_ctos_ech(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  unsigned int echtype = 0;
  if (s->ext.ech.grease == 1) {
    return 1;
  }
  if (s->ext.ech.es == ((void *)0)) {
    return 1;
  }
  if (s->ext.ech.attempted_type != 65037) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2644, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
    return 0;
  }
  if (PACKET_get_1(pkt, &echtype) != 1 || PACKET_remaining(pkt) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2653, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if (echtype != 1) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2657, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
    return 0;
  }
  s->ext.ech.inner_ech_seen_ok = 1;
  if (s->ext.ech.success != 1 && s->ext.ech.backend != 1) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2662, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
    return 0;
  }
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "ECH seen in inner as expected.\x0a");
    }
  } while (0);
  return 1;
}

c_fn EXT_RETURN tls_construct_stoc_ech(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  unsigned char * rcfgs = ((void *)0);
  size_t rcfgslen = 0;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (context == 2048 && (s->ext.ech.success == 1 || s->ext.ech.backend == 1) && s->ext.ech.attempted_type == 65037) {
    unsigned char eightzeros[8] = { 0, 0, 0, 0, 0, 0, 0, 0 };
    if (!WPACKET_put_bytes__((pkt), (s->ext.ech.attempted_type), 2) || !WPACKET_sub_memcpy__((pkt), (eightzeros), (8), 2)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2699, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "set 8 zeros for ECH accept confirm in HRR\x0a");
      }
    } while (0);
    return EXT_RETURN_SENT;
  }
  if (context == 2048 && s->ext.ech.attempted_type == 65037 && s->ext.ech.attempted == 1) {
    unsigned char randomconf[8];
    if (RAND_bytes_ex(sctx->libctx, randomconf, 8, 256) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2718, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    if (!WPACKET_put_bytes__((pkt), (s->ext.ech.attempted_type), 2) || !WPACKET_sub_memcpy__((pkt), (randomconf), (8), 2)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2723, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "set random for ECH acccpt confirm in HRR\x0a");
      }
    } while (0);
    return EXT_RETURN_SENT;
  }
  if (context == 2048)
    return EXT_RETURN_NOT_SENT;
  if (s->ext.ech.grease != 1 || s->ext.ech.attempted_type != 65037)
    return EXT_RETURN_NOT_SENT;
  if (s->ext.ech.es == ((void *)0)) {
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "ECH - not sending ECHConfigList to client even though they GREASE'd as I've no loaded configs\x0a");
      }
    } while (0);
    return EXT_RETURN_NOT_SENT;
  }
  if (ossl_ech_get_retry_configs(s, &rcfgs, &rcfgslen) != 1) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2756, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (rcfgslen == 0) {
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "ECH - not sending ECHConfigList to client even though they GREASE'd and I have configs but I've no configs set to be returned\x0a");
      }
    } while (0);
    CRYPTO_free(rcfgs, "ssl/statem/extensions_srvr.c", 2767);
    return EXT_RETURN_NOT_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (65037), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_sub_memcpy__((pkt), (rcfgs), (rcfgslen), 2) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_srvr.c", 2774, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    CRYPTO_free(rcfgs, "ssl/statem/extensions_srvr.c", 2775);
    return 0;
  }
  CRYPTO_free(rcfgs, "ssl/statem/extensions_srvr.c", 2778);
  return EXT_RETURN_SENT;
}

c_tu_end sourceTU

end OpenSSL.SslStatem.ExtensionsSrvr
