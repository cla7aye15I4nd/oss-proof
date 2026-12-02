import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.SslCiph

open C99

c_tu_begin sourceTU "ssl/ssl_ciph.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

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

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_delete(OPENSSL_STACK * st, int loc);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_unshift(OPENSSL_STACK * st, const void * data);

c_proto OPENSSL_sk_compfunc OPENSSL_sk_set_cmp_func(OPENSSL_STACK * sk, OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_dup(const OPENSSL_STACK * st);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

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

c_fwd struct evp_keyexch_st;

c_typedef struct evp_keyexch_st EVP_KEYEXCH;

c_fwd struct evp_signature_st;

c_typedef struct evp_signature_st EVP_SIGNATURE;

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

c_proto int OPENSSL_strncasecmp(const char * s1, const char * s2, size_t n);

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

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * OSSL_LIB_CTX_get_data(OSSL_LIB_CTX * ctx, int index);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto const char * OBJ_nid2sn(int n);

c_proto int COMP_get_type(const COMP_METHOD * meth);

c_proto const char * COMP_get_name(const COMP_METHOD * meth);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_pp "__attribute__((unused))"
c_fn static inline SSL_COMP * ossl_check_SSL_COMP_type(SSL_COMP * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SSL_COMP_sk_type(const struct stack_st_SSL_COMP * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_SSL_COMP_sk_type(struct stack_st_SSL_COMP * sk) {
  return (OPENSSL_STACK *)sk;
}

c_proto int CONF_parse_list(const char * list, int sep, int nospc, int (*list_cb)(const char *, int, void *), void * arg);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto int EVP_CIPHER_get_block_size(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_iv_length(const EVP_CIPHER * cipher);

c_proto unsigned long EVP_CIPHER_get_flags(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_mode(const EVP_CIPHER * cipher);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto const EVP_CIPHER * EVP_get_cipherbyname(const char * name);

c_proto const EVP_MD * EVP_get_digestbyname(const char * name);

c_proto void EVP_SIGNATURE_free(EVP_SIGNATURE * signature);

c_proto EVP_SIGNATURE * EVP_SIGNATURE_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_KEYEXCH_free(EVP_KEYEXCH * exchange);

c_proto EVP_KEYEXCH * EVP_KEYEXCH_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_fwd struct stack_st_X509_NAME;

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_fwd struct stack_st_OCSP_RESPONSE;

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

c_proto const char * SSL_CIPHER_get_name(const SSL_CIPHER * c);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_proto struct stack_st_SSL_CIPHER * SSL_get_ciphers(const SSL * s);

c_proto struct stack_st_SSL_COMP * SSL_COMP_get_compression_methods(void);

c_proto int SSL_CIPHER_get_cipher_nid(const SSL_CIPHER * c);

c_proto int SSL_CIPHER_get_digest_nid(const SSL_CIPHER * c);

c_typedef int (*ssl_ct_validation_cb)(const CT_POLICY_EVAL_CTX *, const struct stack_st_SCT *, void *);

c_typedef int SSL_TICKET_STATUS;

c_typedef int SSL_TICKET_RETURN;

c_typedef int (*SSL_CTX_generate_session_ticket_fn)(SSL *, void *);

c_typedef SSL_TICKET_RETURN (*SSL_CTX_decrypt_session_ticket_fn)(SSL *, SSL_SESSION *, const unsigned char *, size_t, SSL_TICKET_STATUS, void *);

c_typedef unsigned int (*DTLS_timer_cb)(SSL *, unsigned int);

c_typedef int (*SSL_allow_early_data_cb_fn)(SSL *, void *);

c_proto const char * OSSL_default_cipher_list(void);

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

c_typedef struct {
  const unsigned char * curr;
  const unsigned char * msgstart;
  size_t remaining;
} PACKET;

c_fn static inline int WPACKET_put_bytes__(WPACKET * pkt, uint64_t val, size_t bytes) {
  return WPACKET_put_bytes___int(pkt, val, bytes);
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

c_proto const char * ssl_protocol_to_string(int version);

c_proto int ssl_cipher_ptr_id_cmp(const SSL_CIPHER *const * ap, const SSL_CIPHER *const * bp);

c_proto int ssl_cipher_get_evp_cipher(SSL_CTX * ctx, const SSL_CIPHER * sslc, const EVP_CIPHER * * enc);

c_proto int ssl_cipher_get_evp_cipher_sn(SSL_CTX * ctx, const SSL_CIPHER * sslc, const EVP_CIPHER * * enc);

c_proto int ssl_cipher_get_evp_md_mac(SSL_CTX * ctx, const SSL_CIPHER * sslc, const EVP_MD * * md, int * mac_pkey_type, size_t * mac_secret_size);

c_proto int ssl_security(const SSL_CONNECTION * s, int op, int bits, int nid, void * other);

c_proto const SSL_CERT_LOOKUP * ssl_cert_lookup_by_idx(size_t idx, SSL_CTX * ctx);

c_proto uint16_t ossl_grease_value(SSL_CONNECTION * s, int index);

c_proto const SSL_CIPHER * ssl3_get_cipher_by_std_name(const char * stdname);

c_proto const SSL_CIPHER * ssl3_get_tls13_cipher_by_std_name(const char * stdname);

c_proto int ssl_version_cmp(const SSL_CONNECTION * s, int versiona, int versionb);

c_proto long ssl_get_algorithm2(SSL_CONNECTION * s);

c_proto int ssl_set_client_disabled(SSL_CONNECTION * s);

c_proto int ssl_cipher_disabled(const SSL_CONNECTION * s, const SSL_CIPHER * c, int op);

c_proto const EVP_MD * ssl_md(SSL_CTX * ctx, int idx);

c_proto int ssl_cipher_get_handshake_digest_nid(const SSL_CIPHER * c);

c_proto const EVP_CIPHER * ssl_evp_cipher_fetch(OSSL_LIB_CTX * libctx, const char * name, const char * properties);

c_proto int ssl_evp_cipher_up_ref(const EVP_CIPHER * cipher);

c_proto void ssl_evp_cipher_free(const EVP_CIPHER * cipher);

c_proto int ssl_evp_md_up_ref(const EVP_MD * md);

c_proto void ssl_evp_md_free(const EVP_MD * md);

c_struct ssl_comp_st {
  int id;
  const char * name;
  COMP_METHOD * method;
};

c_proto struct ssl_connection_st * ossl_quic_obj_get0_handshake_layer(QUIC_OBJ * obj);

c_typedef struct {
  uint32_t mask;
  int nid;
} ssl_cipher_table;

c_global static const ssl_cipher_table ssl_cipher_table_cipher[24] = {
  { 1U, 44 }, { (1U << 1), 5 }, { (1U << 2), 34 }, { (1U << 3), 0 }, { (1U << 4), 419 }, { (1U << 5), 427 }, { (1U << 6), 751 }, { (1U << 7), 753 },
  { (1U << 8), 814 }, { (1U << 9), 777 }, { (1U << 10), 895 }, { (1U << 11), 901 }, { (1U << 12), 896 }, { (1U << 13), 902 }, { (1U << 14), 896 }, { (1U << 15), 902 },
  { (1U << 16), 975 }, { (1U << 17), 1018 }, { (1U << 18), 1123 }, { (1U << 19), 1125 }, { (1U << 20), 1174 }, { (1U << 21), 1177 }, { (1U << 22), 1248 }, { (1U << 23), 1249 }
};

c_global static const ssl_cipher_table ssl_cipher_table_mac[15] = {
  { 1U, 4 }, { 2U, 64 }, { 4U, 809 }, { 8U, 815 }, { 16U, 672 }, { 32U, 673 }, { 128U, 982 }, { 256U, 976 },
  { 512U, 983 }, { 0, 114 }, { 0, 675 }, { 0, 674 }, { 1024U, 1192 }, { 2048U, 1017 }, { 0, 1143 }
};

c_global static const ssl_cipher_table ssl_cipher_table_kx[11] = {
  { 1U, 1037 }, { 4U, 1038 }, { 2U, 1039 }, { 128U, 1040 }, { 256U, 1041 }, { 64U, 1042 }, { 8U, 1043 }, { 32U, 1044 },
  { 16U, 1045 }, { 512U, 1218 }, { 0U, 1063 }
};

c_global static const ssl_cipher_table ssl_cipher_table_auth[9] = {
  { 1U, 1046 }, { 8U, 1047 }, { 16U, 1048 }, { 2U, 1049 }, { 32U, 1050 }, { 128U, 1051 }, { 64U, 1052 }, { 4U, 1053 },
  { 0U, 1064 }
};

c_fn static int ssl_cipher_info_find(const ssl_cipher_table * table, size_t table_cnt, uint32_t mask) {
  size_t i;
  for (i = 0; i < table_cnt; i++, table++) {
    if (table->mask == mask)
      return (int)i;
  }
  return -1;
}

c_global static const int default_mac_pkey_id[15] = {
  855, 855, 855, 0, 855, 855, 855, 0,
  855, 0, 0, 0, 0, 0
};

c_struct cipher_order_st {
  const SSL_CIPHER * cipher;
  int active;
  struct cipher_order_st * next;
  struct cipher_order_st * prev;
};

c_typedef struct cipher_order_st CIPHER_ORDER;

c_global static const SSL_CIPHER cipher_aliases[76] = {
  { 0, "ALL", ((void *)0), 0, 0, 0, ~(1U << 3) }, { 0, "COMPLEMENTOFALL", ((void *)0), 0, 0, 0, (1U << 3) }, {
    0, "COMPLEMENTOFDEFAULT", ((void *)0), 0, 0, 0, 0, 0,
    0, 0, 0, 0, 32U
  }, { 0, "kRSA", ((void *)0), 0, 1U }, { 0, "kEDH", ((void *)0), 0, 2U }, { 0, "kDHE", ((void *)0), 0, 2U }, { 0, "DH", ((void *)0), 0, 2U }, { 0, "kEECDH", ((void *)0), 0, 4U },
  { 0, "kECDHE", ((void *)0), 0, 4U }, { 0, "ECDH", ((void *)0), 0, 4U }, { 0, "kPSK", ((void *)0), 0, 8U }, { 0, "kRSAPSK", ((void *)0), 0, 64U }, { 0, "kECDHEPSK", ((void *)0), 0, 128U }, { 0, "kDHEPSK", ((void *)0), 0, 256U }, { 0, "kSRP", ((void *)0), 0, 32U }, { 0, "kGOST", ((void *)0), 0, 16U },
  { 0, "kGOST18", ((void *)0), 0, 512U }, { 0, "aRSA", ((void *)0), 0, 0, 1U }, { 0, "aDSS", ((void *)0), 0, 0, 2U }, { 0, "DSS", ((void *)0), 0, 0, 2U }, { 0, "aNULL", ((void *)0), 0, 0, 4U }, { 0, "aECDSA", ((void *)0), 0, 0, 8U }, { 0, "ECDSA", ((void *)0), 0, 0, 8U }, { 0, "aPSK", ((void *)0), 0, 0, 16U },
  { 0, "aGOST01", ((void *)0), 0, 0, 32U }, { 0, "aGOST12", ((void *)0), 0, 0, 128U }, { 0, "aGOST", ((void *)0), 0, 0, 32U | 128U }, { 0, "aSRP", ((void *)0), 0, 0, 64U }, { 0, "EDH", ((void *)0), 0, 2U, ~4U }, { 0, "DHE", ((void *)0), 0, 2U, ~4U }, { 0, "EECDH", ((void *)0), 0, 4U, ~4U }, { 0, "ECDHE", ((void *)0), 0, 4U, ~4U },
  { 0, "NULL", ((void *)0), 0, 0, 0, (1U << 3) }, { 0, "RSA", ((void *)0), 0, 1U, 1U }, { 0, "ADH", ((void *)0), 0, 2U, 4U }, { 0, "AECDH", ((void *)0), 0, 4U, 4U }, { 0, "PSK", ((void *)0), 0, (8U | 64U | 128U | 256U) }, { 0, "SRP", ((void *)0), 0, 32U }, { 0, "3DES", ((void *)0), 0, 0, 0, 1U }, { 0, "RC4", ((void *)0), 0, 0, 0, (1U << 1) },
  { 0, "IDEA", ((void *)0), 0, 0, 0, (1U << 2) }, { 0, "SEED", ((void *)0), 0, 0, 0, (1U << 9) }, { 0, "eNULL", ((void *)0), 0, 0, 0, (1U << 3) }, { 0, "GOST89", ((void *)0), 0, 0, 0, (1U << 8) | (1U << 16) | (1U << 20) | (1U << 21) }, { 0, "AES128", ((void *)0), 0, 0, 0, (1U << 4) | (1U << 10) | (1U << 12) | (1U << 14) }, { 0, "AES256", ((void *)0), 0, 0, 0, (1U << 5) | (1U << 11) | (1U << 13) | (1U << 15) }, { 0, "AES", ((void *)0), 0, 0, 0, ((1U << 4) | (1U << 5) | ((1U << 10) | (1U << 11)) | ((1U << 12) | (1U << 13) | (1U << 14) | (1U << 15))) }, { 0, "AESGCM", ((void *)0), 0, 0, 0, (1U << 10) | (1U << 11) },
  { 0, "AESCCM", ((void *)0), 0, 0, 0, (1U << 12) | (1U << 13) | (1U << 14) | (1U << 15) }, { 0, "AESCCM8", ((void *)0), 0, 0, 0, (1U << 14) | (1U << 15) }, { 0, "CAMELLIA128", ((void *)0), 0, 0, 0, (1U << 6) }, { 0, "CAMELLIA256", ((void *)0), 0, 0, 0, (1U << 7) }, { 0, "CAMELLIA", ((void *)0), 0, 0, 0, ((1U << 6) | (1U << 7)) }, { 0, "CHACHA20", ((void *)0), 0, 0, 0, ((1U << 17)) }, { 0, "GOST2012-GOST8912-GOST8912", ((void *)0), 0, 0, 0, (1U << 16) }, { 0, "ARIA", ((void *)0), 0, 0, 0, (((1U << 18) | (1U << 19))) },
  { 0, "ARIAGCM", ((void *)0), 0, 0, 0, (1U << 18) | (1U << 19) }, { 0, "ARIA128", ((void *)0), 0, 0, 0, (1U << 18) }, { 0, "ARIA256", ((void *)0), 0, 0, 0, (1U << 19) }, { 0, "CBC", ((void *)0), 0, 0, 0, (1U | (1U << 2) | (1U << 4) | (1U << 5) | (1U << 6) | (1U << 7) | (1U << 9)) }, { 0, "MD5", ((void *)0), 0, 0, 0, 0, 1U }, { 0, "SHA1", ((void *)0), 0, 0, 0, 0, 2U }, { 0, "SHA", ((void *)0), 0, 0, 0, 0, 2U }, { 0, "GOST94", ((void *)0), 0, 0, 0, 0, 4U },
  { 0, "GOST89MAC", ((void *)0), 0, 0, 0, 0, 8U | 256U }, { 0, "SHA256", ((void *)0), 0, 0, 0, 0, 16U }, { 0, "SHA384", ((void *)0), 0, 0, 0, 0, 32U }, { 0, "GOST12", ((void *)0), 0, 0, 0, 0, 128U }, {
    0, "TLSv1", ((void *)0), 0, 0, 0, 0, 0,
    769
  }, {
    0, "TLSv1.0", ((void *)0), 0, 0, 0, 0, 0,
    769
  }, {
    0, "TLSv1.2", ((void *)0), 0, 0, 0, 0, 0,
    771
  }, {
    0, "LOW", ((void *)0), 0, 0, 0, 0, 0,
    0, 0, 0, 0, 2U
  },
  {
    0, "MEDIUM", ((void *)0), 0, 0, 0, 0, 0,
    0, 0, 0, 0, 4U
  }, {
    0, "HIGH", ((void *)0), 0, 0, 0, 0, 0,
    0, 0, 0, 0, 8U
  }, {
    0, "EDH-DSS-DES-CBC3-SHA", ((void *)0), 0, 2U, 2U, 1U, 2U,
    0, 0, 0, 0, 8U
  }, {
    0, "EDH-RSA-DES-CBC3-SHA", ((void *)0), 0, 2U, 1U, 1U, 2U,
    0, 0, 0, 0, 8U
  }
};

c_fn int ssl_load_ciphers(SSL_CTX * ctx) {
  size_t i;
  const ssl_cipher_table * t;
  EVP_KEYEXCH * kex = ((void *)0);
  EVP_SIGNATURE * sig = ((void *)0);
  ctx->disabled_enc_mask = 0;
  for (i = 0, t = ssl_cipher_table_cipher; i < 24; i++, t++) {
    const EVP_CIPHER * cipher = ((void *)0);
    const char * sn = ((void *)0);
    if (t->mask == (1U << 3))
      sn = "NULL";
    else
      if (__builtin_expect(!!((t->nid != 0) != 0), 1))
        sn = OBJ_nid2sn(t->nid);
    if (sn != ((void *)0))
      cipher = ssl_evp_cipher_fetch(ctx->libctx, sn, ctx->propq);
    ctx->ssl_cipher_methods[i] = cipher;
    if (cipher == ((void *)0))
      ctx->disabled_enc_mask |= t->mask;
  }
  ctx->disabled_mac_mask = 0;
  for (i = 0, t = ssl_cipher_table_mac; i < 15; i++, t++) {
    ERR_set_mark();
    const EVP_MD * md = EVP_MD_fetch(ctx->libctx, OBJ_nid2sn(t->nid), ctx->propq);
    ERR_pop_to_mark();
    ctx->ssl_digest_methods[i] = md;
    if (md == ((void *)0)) {
      ctx->disabled_mac_mask |= t->mask;
    } else {
      int tmpsize = EVP_MD_get_size(md);
      if (!__builtin_expect(!!((tmpsize > 0) != 0), 1))
        return 0;
      ctx->ssl_mac_secret_size[i] = tmpsize;
    }
  }
  ctx->disabled_mkey_mask = 0;
  ctx->disabled_auth_mask = 0;
  ERR_set_mark();
  sig = EVP_SIGNATURE_fetch(ctx->libctx, "DSA", ctx->propq);
  if (sig == ((void *)0))
    ctx->disabled_auth_mask |= 2U;
  else
    EVP_SIGNATURE_free(sig);
  kex = EVP_KEYEXCH_fetch(ctx->libctx, "DH", ctx->propq);
  if (kex == ((void *)0))
    ctx->disabled_mkey_mask |= 2U | 256U;
  else
    EVP_KEYEXCH_free(kex);
  kex = EVP_KEYEXCH_fetch(ctx->libctx, "ECDH", ctx->propq);
  if (kex == ((void *)0))
    ctx->disabled_mkey_mask |= 4U | 128U;
  else
    EVP_KEYEXCH_free(kex);
  sig = EVP_SIGNATURE_fetch(ctx->libctx, "ECDSA", ctx->propq);
  if (sig == ((void *)0))
    ctx->disabled_auth_mask |= 8U;
  else
    EVP_SIGNATURE_free(sig);
  ERR_pop_to_mark();
  memcpy(ctx->ssl_mac_pkey_id, default_mac_pkey_id, (sizeof((ctx->ssl_mac_pkey_id))));
  ctx->ssl_mac_pkey_id[3] = 0;
  if (ctx->ssl_mac_pkey_id[3])
    ctx->ssl_mac_secret_size[3] = 32;
  else
    ctx->disabled_mac_mask |= 8U;
  ctx->ssl_mac_pkey_id[7] = 0;
  if (ctx->ssl_mac_pkey_id[7])
    ctx->ssl_mac_secret_size[7] = 32;
  else
    ctx->disabled_mac_mask |= 256U;
  ctx->ssl_mac_pkey_id[12] = 0;
  if (ctx->ssl_mac_pkey_id[12])
    ctx->ssl_mac_secret_size[12] = 32;
  else
    ctx->disabled_mac_mask |= 1024U;
  ctx->ssl_mac_pkey_id[13] = 0;
  if (ctx->ssl_mac_pkey_id[13])
    ctx->ssl_mac_secret_size[13] = 32;
  else
    ctx->disabled_mac_mask |= 2048U;
  ctx->disabled_auth_mask |= 32U | 128U;
  ctx->disabled_auth_mask |= 128U;
  ctx->disabled_auth_mask |= 128U;
  if ((ctx->disabled_auth_mask & (32U | 128U)) == (32U | 128U))
    ctx->disabled_mkey_mask |= 16U;
  if ((ctx->disabled_auth_mask & 128U) == 128U)
    ctx->disabled_mkey_mask |= 512U;
  return 1;
}

c_fn int ssl_cipher_get_evp_cipher(SSL_CTX * ctx, const SSL_CIPHER * sslc, const EVP_CIPHER * * enc) {
  int i = ssl_cipher_info_find(ssl_cipher_table_cipher, ((sizeof((ssl_cipher_table_cipher))) / (sizeof(((ssl_cipher_table_cipher)[0])))), sslc->algorithm_enc);
  if (i == -1) {
    *enc = ((void *)0);
  } else {
    const EVP_CIPHER * cipher = ctx->ssl_cipher_methods[i];
    if (cipher == ((void *)0) || !ssl_evp_cipher_up_ref(cipher))
      return 0;
    *enc = ctx->ssl_cipher_methods[i];
  }
  return 1;
}

c_fn int ssl_cipher_get_evp_md_mac(SSL_CTX * ctx, const SSL_CIPHER * sslc, const EVP_MD * * md, int * mac_pkey_type, size_t * mac_secret_size) {
  int i = ssl_cipher_info_find(ssl_cipher_table_mac, ((sizeof((ssl_cipher_table_mac))) / (sizeof(((ssl_cipher_table_mac)[0])))), sslc->algorithm_mac);
  if (i == -1) {
    *md = ((void *)0);
    if (mac_pkey_type != ((void *)0))
      *mac_pkey_type = 0;
    if (mac_secret_size != ((void *)0))
      *mac_secret_size = 0;
  } else {
    const EVP_MD * digest = ctx->ssl_digest_methods[i];
    if (digest == ((void *)0) || !ssl_evp_md_up_ref(digest))
      return 0;
    *md = digest;
    if (mac_pkey_type != ((void *)0))
      *mac_pkey_type = ctx->ssl_mac_pkey_id[i];
    if (mac_secret_size != ((void *)0))
      *mac_secret_size = ctx->ssl_mac_secret_size[i];
  }
  return 1;
}

c_fn int ssl_cipher_get_evp_cipher_sn(SSL_CTX * ctx, const SSL_CIPHER * sslc, const EVP_CIPHER * * enc) {
  int i = ssl_cipher_info_find(ssl_cipher_table_cipher, ((sizeof((ssl_cipher_table_cipher))) / (sizeof(((ssl_cipher_table_cipher)[0])))), sslc->algorithm_enc);
  if (i == -1) {
    *enc = ((void *)0);
  } else {
    const char * sn = ((void *)0);
    *enc = ((void *)0);
    if ((sslc->algorithm_enc & ((1U << 4) | (1U << 12) | (1U << 14) | (1U << 10))) != 0)
      sn = OBJ_nid2sn(418);
    else
      if ((sslc->algorithm_enc & ((1U << 5) | (1U << 13) | (1U << 15) | (1U << 11))) != 0)
        sn = OBJ_nid2sn(426);
      else
        if (sslc->algorithm_enc == (1U << 3))
          sn = "NULL";
        else
          if (__builtin_expect(!!(((sslc->algorithm_enc & ((1U << 17))) != 0) != 0), 1))
            sn = OBJ_nid2sn(1019);
          else
            return 0;
    *enc = ssl_evp_cipher_fetch(ctx->libctx, sn, ctx->propq);
    if (*enc == ((void *)0))
      return 0;
  }
  return 1;
}

c_fn int ssl_cipher_get_evp(SSL_CTX * ctx, const SSL_SESSION * s, const EVP_CIPHER * * snenc, const EVP_CIPHER * * enc, const EVP_MD * * md, int * mac_pkey_type, size_t * mac_secret_size, SSL_COMP * * comp, int use_etm) {
  int i;
  const SSL_CIPHER * c;
  c = s->cipher;
  if (c == ((void *)0))
    return 0;
  if (comp != ((void *)0)) {
    SSL_COMP ctmp;
    struct stack_st_SSL_COMP * comp_methods;
    *comp = ((void *)0);
    ctmp.id = s->compress_meth;
    comp_methods = SSL_COMP_get_compression_methods();
    if (comp_methods != ((void *)0)) {
      i = OPENSSL_sk_find(ossl_check_SSL_COMP_sk_type(comp_methods), ossl_check_SSL_COMP_type(&ctmp));
      if (i >= 0)
        *comp = ((SSL_COMP *)OPENSSL_sk_value(ossl_check_const_SSL_COMP_sk_type(comp_methods), (i)));
    }
    if ((enc == ((void *)0)) && (md == ((void *)0)))
      return 1;
  }
  if ((enc == ((void *)0)) || (md == ((void *)0)))
    return 0;
  if (!ssl_cipher_get_evp_cipher(ctx, c, enc) || (snenc != ((void *)0) && !ssl_cipher_get_evp_cipher_sn(ctx, c, snenc)))
    return 0;
  if (!ssl_cipher_get_evp_md_mac(ctx, c, md, mac_pkey_type, mac_secret_size)) {
    ssl_evp_cipher_free(*enc);
    if (snenc != ((void *)0))
      ssl_evp_cipher_free(*snenc);
    return 0;
  }
  if ((*enc != ((void *)0)) && (*md != ((void *)0) || (EVP_CIPHER_get_flags(*enc) & 2097152)) && (c->algorithm_mac == 64U || mac_pkey_type == ((void *)0) || *mac_pkey_type != 0)) {
    const EVP_CIPHER * evp = ((void *)0);
    if (use_etm || s->ssl_version >> 8 != 3)
      return 1;
    if (c->algorithm_enc == (1U << 1) && c->algorithm_mac == 1U)
      evp = ssl_evp_cipher_fetch(ctx->libctx, "RC4-HMAC-MD5", ctx->propq);
    else
      if (c->algorithm_enc == (1U << 4) && c->algorithm_mac == 2U)
        evp = ssl_evp_cipher_fetch(ctx->libctx, "AES-128-CBC-HMAC-SHA1", ctx->propq);
      else
        if (c->algorithm_enc == (1U << 5) && c->algorithm_mac == 2U)
          evp = ssl_evp_cipher_fetch(ctx->libctx, "AES-256-CBC-HMAC-SHA1", ctx->propq);
        else
          if (c->algorithm_enc == (1U << 4) && c->algorithm_mac == 16U)
            evp = ssl_evp_cipher_fetch(ctx->libctx, "AES-128-CBC-HMAC-SHA256", ctx->propq);
          else
            if (c->algorithm_enc == (1U << 5) && c->algorithm_mac == 16U)
              evp = ssl_evp_cipher_fetch(ctx->libctx, "AES-256-CBC-HMAC-SHA256", ctx->propq);
    if (evp != ((void *)0)) {
      ssl_evp_cipher_free(*enc);
      ssl_evp_md_free(*md);
      *enc = evp;
      *md = ((void *)0);
    }
    return 1;
  }
  return 0;
}

c_fn const EVP_MD * ssl_md(SSL_CTX * ctx, int idx) {
  idx &= 255;
  if (idx < 0 || idx >= 15)
    return ((void *)0);
  return ctx->ssl_digest_methods[idx];
}

c_fn const EVP_MD * ssl_handshake_md(SSL_CONNECTION * s) {
  return ssl_md(((s)->ssl.ctx), ssl_get_algorithm2(s));
}

c_fn const EVP_MD * ssl_prf_md(SSL_CONNECTION * s) {
  return ssl_md(((s)->ssl.ctx), ssl_get_algorithm2(s) >> 8);
}

c_fn static void ll_append_tail(CIPHER_ORDER * * head, CIPHER_ORDER * curr, CIPHER_ORDER * * tail) {
  if (curr == *tail)
    return;
  if (curr == *head)
    *head = curr->next;
  if (curr->prev != ((void *)0))
    curr->prev->next = curr->next;
  if (curr->next != ((void *)0))
    curr->next->prev = curr->prev;
  (*tail)->next = curr;
  curr->prev = *tail;
  curr->next = ((void *)0);
  *tail = curr;
}

c_fn static void ll_append_head(CIPHER_ORDER * * head, CIPHER_ORDER * curr, CIPHER_ORDER * * tail) {
  if (curr == *head)
    return;
  if (curr == *tail)
    *tail = curr->prev;
  if (curr->next != ((void *)0))
    curr->next->prev = curr->prev;
  if (curr->prev != ((void *)0))
    curr->prev->next = curr->next;
  (*head)->prev = curr;
  curr->next = *head;
  curr->prev = ((void *)0);
  *head = curr;
}

c_fn static void ssl_cipher_collect_ciphers(const SSL_METHOD * ssl_method, int num_of_ciphers, uint32_t disabled_mkey, uint32_t disabled_auth, uint32_t disabled_enc, uint32_t disabled_mac, CIPHER_ORDER * co_list, CIPHER_ORDER * * head_p, CIPHER_ORDER * * tail_p) {
  int i;
  int co_list_num;
  const SSL_CIPHER * c;
  co_list_num = 0;
  for (i = 0; i < num_of_ciphers; i++) {
    c = ssl_method->get_cipher(i);
    if (c == ((void *)0) || !c->valid)
      continue;
    if ((c->algorithm_mkey & disabled_mkey) || (c->algorithm_auth & disabled_auth) || (c->algorithm_enc & disabled_enc) || (c->algorithm_mac & disabled_mac))
      continue;
    if (((ssl_method->ssl3_enc->enc_flags & 8) == 0) && c->min_tls == 0)
      continue;
    if (((ssl_method->ssl3_enc->enc_flags & 8) != 0) && c->min_dtls == 0)
      continue;
    co_list[co_list_num].cipher = c;
    co_list[co_list_num].next = ((void *)0);
    co_list[co_list_num].prev = ((void *)0);
    co_list[co_list_num].active = 0;
    co_list_num++;
  }
  if (co_list_num > 0) {
    co_list[0].prev = ((void *)0);
    if (co_list_num > 1) {
      co_list[0].next = &co_list[1];
      for (i = 1; i < co_list_num - 1; i++) {
        co_list[i].prev = &co_list[i - 1];
        co_list[i].next = &co_list[i + 1];
      }
      co_list[co_list_num - 1].prev = &co_list[co_list_num - 2];
    }
    co_list[co_list_num - 1].next = ((void *)0);
    *head_p = &co_list[0];
    *tail_p = &co_list[co_list_num - 1];
  }
}

c_fn static void ssl_cipher_collect_aliases(const SSL_CIPHER * * ca_list, int num_of_group_aliases, uint32_t disabled_mkey, uint32_t disabled_auth, uint32_t disabled_enc, uint32_t disabled_mac, CIPHER_ORDER * head) {
  CIPHER_ORDER * ciph_curr;
  const SSL_CIPHER * * ca_curr;
  int i;
  uint32_t mask_mkey = ~disabled_mkey;
  uint32_t mask_auth = ~disabled_auth;
  uint32_t mask_enc = ~disabled_enc;
  uint32_t mask_mac = ~disabled_mac;
  ciph_curr = head;
  ca_curr = ca_list;
  while (ciph_curr != ((void *)0)) {
    *ca_curr = ciph_curr->cipher;
    ca_curr++;
    ciph_curr = ciph_curr->next;
  }
  for (i = 0; i < num_of_group_aliases; i++) {
    uint32_t algorithm_mkey = cipher_aliases[i].algorithm_mkey;
    uint32_t algorithm_auth = cipher_aliases[i].algorithm_auth;
    uint32_t algorithm_enc = cipher_aliases[i].algorithm_enc;
    uint32_t algorithm_mac = cipher_aliases[i].algorithm_mac;
    if (algorithm_mkey)
      if ((algorithm_mkey & mask_mkey) == 0)
        continue;
    if (algorithm_auth)
      if ((algorithm_auth & mask_auth) == 0)
        continue;
    if (algorithm_enc)
      if ((algorithm_enc & mask_enc) == 0)
        continue;
    if (algorithm_mac)
      if ((algorithm_mac & mask_mac) == 0)
        continue;
    *ca_curr = (SSL_CIPHER *)(cipher_aliases + i);
    ca_curr++;
  }
  *ca_curr = ((void *)0);
}

c_fn static void ssl_cipher_apply_rule(uint32_t cipher_id, uint32_t alg_mkey, uint32_t alg_auth, uint32_t alg_enc, uint32_t alg_mac, int min_tls, uint32_t algo_strength, int rule, int32_t strength_bits, CIPHER_ORDER * * head_p, CIPHER_ORDER * * tail_p) {
  CIPHER_ORDER * head;
  CIPHER_ORDER * tail;
  CIPHER_ORDER * curr;
  CIPHER_ORDER * next;
  CIPHER_ORDER * last;
  const SSL_CIPHER * cp;
  int reverse = 0;
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "Applying rule %d with %08x/%08x/%08x/%08x/%08x %08x (%d)\x0a", rule, (unsigned int)alg_mkey, (unsigned int)alg_auth, (unsigned int)alg_enc, (unsigned int)alg_mac, min_tls, (unsigned int)algo_strength, (int)strength_bits);
    }
    if (rule == 3 || rule == 6)
      reverse = 1;
    head = *head_p;
    tail = *tail_p;
    if (reverse) {
      next = tail;
      last = head;
    } else {
      next = head;
      last = tail;
    }
    curr = ((void *)0);
    for (; ; ) {
      if (curr == last)
        break;
      curr = next;
      if (curr == ((void *)0))
        break;
      next = reverse ? curr->prev : curr->next;
      cp = curr->cipher;
      if (strength_bits >= 0) {
        if (strength_bits != cp->strength_bits)
          continue;
      } else {
        if (trc_out != ((void *)0)) {
          BIO_printf(trc_out, "\x0aName: %s:\x0aAlgo = %08x/%08x/%08x/%08x/%08x Algo_strength = %08x\x0a", cp->name, (unsigned int)cp->algorithm_mkey, (unsigned int)cp->algorithm_auth, (unsigned int)cp->algorithm_enc, (unsigned int)cp->algorithm_mac, cp->min_tls, (unsigned int)cp->algo_strength);
        }
        if (cipher_id != 0 && (cipher_id != cp->id))
          continue;
        if (alg_mkey && !(alg_mkey & cp->algorithm_mkey))
          continue;
        if (alg_auth && !(alg_auth & cp->algorithm_auth))
          continue;
        if (alg_enc && !(alg_enc & cp->algorithm_enc))
          continue;
        if (alg_mac && !(alg_mac & cp->algorithm_mac))
          continue;
        if (min_tls && (min_tls != cp->min_tls))
          continue;
        if ((algo_strength & 31U) && !(algo_strength & 31U & cp->algo_strength))
          continue;
        if ((algo_strength & 32U) && !(algo_strength & 32U & cp->algo_strength))
          continue;
      }
      if (trc_out != ((void *)0))
        BIO_printf(trc_out, "Action = %d\x0a", rule);
      if (rule == 1) {
        if (!curr->active) {
          ll_append_tail(&head, curr, &tail);
          curr->active = 1;
        }
      } else
        if (rule == 4) {
          if (curr->active) {
            ll_append_tail(&head, curr, &tail);
          }
        } else
          if (rule == 3) {
            if (curr->active) {
              ll_append_head(&head, curr, &tail);
              curr->active = 0;
            }
          } else
            if (rule == 6) {
              if (curr->active)
                ll_append_head(&head, curr, &tail);
            } else
              if (rule == 2) {
                if (head == curr)
                  head = curr->next;
                else
                  curr->prev->next = curr->next;
                if (tail == curr)
                  tail = curr->prev;
                curr->active = 0;
                if (curr->next != ((void *)0))
                  curr->next->prev = curr->prev;
                if (curr->prev != ((void *)0))
                  curr->prev->next = curr->next;
                curr->next = ((void *)0);
                curr->prev = ((void *)0);
              }
    }
    *head_p = head;
    *tail_p = tail;
  } while (0);
}

c_fn static int ssl_cipher_strength_sort(CIPHER_ORDER * * head_p, CIPHER_ORDER * * tail_p) {
  int32_t max_strength_bits;
  int i;
  int * number_uses;
  CIPHER_ORDER * curr;
  max_strength_bits = 0;
  curr = *head_p;
  while (curr != ((void *)0)) {
    if (curr->active && (curr->cipher->strength_bits > max_strength_bits))
      max_strength_bits = curr->cipher->strength_bits;
    curr = curr->next;
  }
  number_uses = CRYPTO_calloc(max_strength_bits + 1, (sizeof(int)), "ssl/ssl_ciph.c", 926);
  if (number_uses == ((void *)0))
    return 0;
  curr = *head_p;
  while (curr != ((void *)0)) {
    if (curr->active)
      number_uses[curr->cipher->strength_bits]++;
    curr = curr->next;
  }
  for (i = max_strength_bits; i >= 0; i.-)
    if (number_uses[i] > 0)
      ssl_cipher_apply_rule(0, 0, 0, 0, 0, 0, 0, 4, i, head_p, tail_p);
  CRYPTO_free(number_uses, "ssl/ssl_ciph.c", 948);
  return 1;
}

c_fn static int ssl_cipher_process_rulestr(const char * rule_str, CIPHER_ORDER * * head_p, CIPHER_ORDER * * tail_p, const SSL_CIPHER * * ca_list, CERT * c) {
  uint32_t alg_mkey;
  uint32_t alg_auth;
  uint32_t alg_enc;
  uint32_t alg_mac;
  uint32_t algo_strength;
  int min_tls;
  const char * l;
  const char * buf;
  int j;
  int multi;
  int found;
  int rule;
  int retval;
  int ok;
  int buflen;
  uint32_t cipher_id = 0;
  char ch;
  retval = 1;
  l = rule_str;
  for (; ; ) {
    ch = *l;
    if (ch == '\x00')
      break;
    if (ch == '-') {
      rule = 3;
      l++;
    } else
      if (ch == '+') {
        rule = 4;
        l++;
      } else
        if (ch == '!') {
          rule = 2;
          l++;
        } else
          if (ch == '@') {
            rule = 5;
            l++;
          } else {
            rule = 1;
          }
    if ((((ch) == ':') || ((ch) == ' ') || ((ch) == ';') || ((ch) == ','))) {
      l++;
      continue;
    }
    alg_mkey = 0;
    alg_auth = 0;
    alg_enc = 0;
    alg_mac = 0;
    min_tls = 0;
    algo_strength = 0;
    for (; ; ) {
      ch = *l;
      buf = l;
      buflen = 0;
      while (((ch >= 'A') && (ch <= 'Z')) || ((ch >= '0') && (ch <= '9')) || ((ch >= 'a') && (ch <= 'z')) || (ch == '-') || (ch == '_') || (ch == '.') || (ch == '=')) {
        ch = *(++l);
        buflen++;
      }
      if (buflen == 0) {
        (ERR_new(), ERR_set_debug("ssl/ssl_ciph.c", 1020, __func__), ERR_set_error)((20), (280), ((void *)0));
        return 0;
      }
      if (rule == 5) {
        found = 0;
        break;
      }
      if (ch == '+') {
        multi = 1;
        l++;
      } else {
        multi = 0;
      }
      j = found = 0;
      cipher_id = 0;
      while (ca_list[j]) {
        if (OPENSSL_strncasecmp(buf, ca_list[j]->name, buflen) == 0 && (ca_list[j]->name[buflen] == '\x00')) {
          found = 1;
          break;
        } else
          if (ca_list[j]->stdname != ((void *)0) && OPENSSL_strncasecmp(buf, ca_list[j]->stdname, buflen) == 0 && ca_list[j]->stdname[buflen] == '\x00') {
            found = 1;
            break;
          } else
            j++;
      }
      if (!found)
        break;
      if (ca_list[j]->algorithm_mkey) {
        if (alg_mkey) {
          alg_mkey &= ca_list[j]->algorithm_mkey;
          if (!alg_mkey) {
            found = 0;
            break;
          }
        } else {
          alg_mkey = ca_list[j]->algorithm_mkey;
        }
      }
      if (ca_list[j]->algorithm_auth) {
        if (alg_auth) {
          alg_auth &= ca_list[j]->algorithm_auth;
          if (!alg_auth) {
            found = 0;
            break;
          }
        } else {
          alg_auth = ca_list[j]->algorithm_auth;
        }
      }
      if (ca_list[j]->algorithm_enc) {
        if (alg_enc) {
          alg_enc &= ca_list[j]->algorithm_enc;
          if (!alg_enc) {
            found = 0;
            break;
          }
        } else {
          alg_enc = ca_list[j]->algorithm_enc;
        }
      }
      if (ca_list[j]->algorithm_mac) {
        if (alg_mac) {
          alg_mac &= ca_list[j]->algorithm_mac;
          if (!alg_mac) {
            found = 0;
            break;
          }
        } else {
          alg_mac = ca_list[j]->algorithm_mac;
        }
      }
      if (ca_list[j]->algo_strength & 31U) {
        if (algo_strength & 31U) {
          algo_strength &= (ca_list[j]->algo_strength & 31U) | ~31U;
          if (!(algo_strength & 31U)) {
            found = 0;
            break;
          }
        } else {
          algo_strength = ca_list[j]->algo_strength & 31U;
        }
      }
      if (ca_list[j]->algo_strength & 32U) {
        if (algo_strength & 32U) {
          algo_strength &= (ca_list[j]->algo_strength & 32U) | ~32U;
          if (!(algo_strength & 32U)) {
            found = 0;
            break;
          }
        } else {
          algo_strength |= ca_list[j]->algo_strength & 32U;
        }
      }
      if (ca_list[j]->valid) {
        cipher_id = ca_list[j]->id;
      } else {
        if (ca_list[j]->min_tls) {
          if (min_tls != 0 && min_tls != ca_list[j]->min_tls) {
            found = 0;
            break;
          } else {
            min_tls = ca_list[j]->min_tls;
          }
        }
      }
      if (!multi)
        break;
    }
    if (rule == 5) {
      ok = 0;
      if ((buflen == 8) && (OPENSSL_strncasecmp(buf, "STRENGTH", (sizeof(("STRENGTH"))) - 1) == 0)) {
        ok = ssl_cipher_strength_sort(head_p, tail_p);
      } else
        if (buflen == 10 && ((OPENSSL_strncasecmp(buf, "SECLEVEL=", (sizeof(("SECLEVEL="))) - 1) == 0) ? ((buf) += (sizeof(("SECLEVEL="))) - 1, 1) : 0)) {
          int level = *buf - '0';
          if (level < 0 || level > 5) {
            (ERR_new(), ERR_set_debug("ssl/ssl_ciph.c", 1177, __func__), ERR_set_error)((20), (280), ((void *)0));
          } else {
            c->sec_level = level;
            ok = 1;
          }
        } else {
          (ERR_new(), ERR_set_debug("ssl/ssl_ciph.c", 1183, __func__), ERR_set_error)((20), (280), ((void *)0));
        }
      if (ok == 0)
        retval = 0;
      while ((*l != '\x00') && !(((*l) == ':') || ((*l) == ' ') || ((*l) == ';') || ((*l) == ',')))
        l++;
    } else
      if (found) {
        ssl_cipher_apply_rule(cipher_id, alg_mkey, alg_auth, alg_enc, alg_mac, min_tls, algo_strength, rule, -1, head_p, tail_p);
      } else {
        while ((*l != '\x00') && !(((*l) == ':') || ((*l) == ' ') || ((*l) == ';') || ((*l) == ',')))
          l++;
      }
    if (*l == '\x00')
      break;
  }
  return retval;
}

c_fn static int check_suiteb_cipher_list(const SSL_METHOD * meth, CERT * c, const char * * prule_str) {
  unsigned int suiteb_flags = 0;
  unsigned int suiteb_comb2 = 0;
  if (OPENSSL_strncasecmp(*prule_str, "SUITEB128ONLY", (sizeof(("SUITEB128ONLY"))) - 1) == 0) {
    suiteb_flags = 65536;
  } else
    if (OPENSSL_strncasecmp(*prule_str, "SUITEB128C2", (sizeof(("SUITEB128C2"))) - 1) == 0) {
      suiteb_comb2 = 1;
      suiteb_flags = 196608;
    } else
      if (OPENSSL_strncasecmp(*prule_str, "SUITEB128", (sizeof(("SUITEB128"))) - 1) == 0) {
        suiteb_flags = 196608;
      } else
        if (OPENSSL_strncasecmp(*prule_str, "SUITEB192", (sizeof(("SUITEB192"))) - 1) == 0) {
          suiteb_flags = 131072;
        }
  if (suiteb_flags) {
    c->cert_flags &= ~196608;
    c->cert_flags |= suiteb_flags;
  } else {
    suiteb_flags = c->cert_flags & 196608;
  }
  if (!suiteb_flags)
    return 1;
  if (!(meth->ssl3_enc->enc_flags & 16)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_ciph.c", 1238, __func__), ERR_set_error)((20), (158), ((void *)0));
    return 0;
  }
  switch (suiteb_flags) {
  case 196608:
    if (suiteb_comb2)
      *prule_str = "ECDHE-ECDSA-AES256-GCM-SHA384";
    else
      *prule_str = "ECDHE-ECDSA-AES128-GCM-SHA256:ECDHE-ECDSA-AES256-GCM-SHA384";
  break;
  case 65536:
    *prule_str = "ECDHE-ECDSA-AES128-GCM-SHA256";
  break;
  case 131072:
    *prule_str = "ECDHE-ECDSA-AES256-GCM-SHA384";
  break;
  }
  return 1;
}

c_fn static int ciphersuite_cb(const char * elem, int len, void * arg) {
  struct stack_st_SSL_CIPHER * ciphersuites = (struct stack_st_SSL_CIPHER *)arg;
  const SSL_CIPHER * cipher;
  char name[80];
  if (elem == ((void *)0) || len == 0)
    return 1;
  if (len > (int)((sizeof((name))) - 1))
    return 1;
  memcpy(name, elem, len);
  name[len] = '\x00';
  cipher = ssl3_get_tls13_cipher_by_std_name(name);
  if (cipher == ((void *)0))
    return 1;
  {
    int i = 0;
    for (; i < OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(ciphersuites)); ++i)
      if (((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(ciphersuites), (i)))->id == cipher->id)
        return 1;
  }
  if (!OPENSSL_sk_push(ossl_check_SSL_CIPHER_sk_type(ciphersuites), ossl_check_SSL_CIPHER_type(cipher))) {
    (ERR_new(), ERR_set_debug("ssl/ssl_ciph.c", 1288, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int set_ciphersuites(struct stack_st_SSL_CIPHER * * currciphers, const char * str) {
  struct stack_st_SSL_CIPHER * newciphers = ((struct stack_st_SSL_CIPHER *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_SSL_CIPHER_cmpfunc_thunk), sk_SSL_CIPHER_copyfunc_thunk), sk_SSL_CIPHER_freefunc_thunk));
  if (newciphers == ((void *)0))
    return 0;
  if (*str != '\x00' && (CONF_parse_list(str, ':', 1, ciphersuite_cb, newciphers) <= 0 || OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(newciphers)) == 0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_ciph.c", 1306, __func__), ERR_set_error)((20), (185), ((void *)0));
    OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(newciphers));
    return 0;
  }
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(*currciphers));
  *currciphers = newciphers;
  return 1;
}

c_fn static int update_cipher_list_by_id(struct stack_st_SSL_CIPHER * * cipher_list_by_id, struct stack_st_SSL_CIPHER * cipherstack) {
  struct stack_st_SSL_CIPHER * tmp_cipher_list = ((struct stack_st_SSL_CIPHER *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_dup(ossl_check_const_SSL_CIPHER_sk_type(cipherstack)), sk_SSL_CIPHER_cmpfunc_thunk), sk_SSL_CIPHER_copyfunc_thunk), sk_SSL_CIPHER_freefunc_thunk));
  if (tmp_cipher_list == ((void *)0)) {
    return 0;
  }
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(*cipher_list_by_id));
  *cipher_list_by_id = tmp_cipher_list;
  (void)((sk_SSL_CIPHER_compfunc)OPENSSL_sk_set_cmp_func(ossl_check_SSL_CIPHER_sk_type(*cipher_list_by_id), ossl_check_SSL_CIPHER_compfunc_type(ssl_cipher_ptr_id_cmp)));
  OPENSSL_sk_sort(ossl_check_SSL_CIPHER_sk_type(*cipher_list_by_id));
  return 1;
}

c_fn static int update_cipher_list(SSL_CTX * ctx, struct stack_st_SSL_CIPHER * * cipher_list, struct stack_st_SSL_CIPHER * * cipher_list_by_id, struct stack_st_SSL_CIPHER * tls13_ciphersuites) {
  int i;
  struct stack_st_SSL_CIPHER * tmp_cipher_list = ((struct stack_st_SSL_CIPHER *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_dup(ossl_check_const_SSL_CIPHER_sk_type(*cipher_list)), sk_SSL_CIPHER_cmpfunc_thunk), sk_SSL_CIPHER_copyfunc_thunk), sk_SSL_CIPHER_freefunc_thunk));
  if (tmp_cipher_list == ((void *)0))
    return 0;
  while (OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(tmp_cipher_list)) > 0) {
    const SSL_CIPHER * cipher = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(tmp_cipher_list), (0)));
    const int version1_3 = ((ctx->method->ssl3_enc->enc_flags & 8) != 0) ? 65276 : 772;
    const int minversion = ((ctx->method->ssl3_enc->enc_flags & 8) != 0) ? cipher->min_dtls : cipher->min_tls;
    if (minversion != version1_3)
      break;
    (void)((const SSL_CIPHER *)OPENSSL_sk_delete(ossl_check_SSL_CIPHER_sk_type(tmp_cipher_list), (0)));
  }
  for (i = OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(tls13_ciphersuites)) - 1; i >= 0; i.-) {
    const SSL_CIPHER * sslc = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(tls13_ciphersuites), (i)));
    if ((sslc->algorithm_enc & ctx->disabled_enc_mask) == 0 && (ssl_cipher_table_mac[sslc->algorithm2 & 255].mask & ctx->disabled_mac_mask) == 0) {
      OPENSSL_sk_unshift(ossl_check_SSL_CIPHER_sk_type(tmp_cipher_list), ossl_check_SSL_CIPHER_type(sslc));
    }
  }
  if (!update_cipher_list_by_id(cipher_list_by_id, tmp_cipher_list)) {
    OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(tmp_cipher_list));
    return 0;
  }
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(*cipher_list));
  *cipher_list = tmp_cipher_list;
  return 1;
}

c_fn int SSL_CTX_set_ciphersuites(SSL_CTX * ctx, const char * str) {
  int ret = set_ciphersuites(&(ctx->tls13_ciphersuites), str);
  if (ret && ctx->cipher_list != ((void *)0))
    return update_cipher_list(ctx, &ctx->cipher_list, &ctx->cipher_list_by_id, ctx->tls13_ciphersuites);
  return ret;
}

c_fn int SSL_set_ciphersuites(SSL * s, const char * str) {
  struct stack_st_SSL_CIPHER * cipher_list;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  int ret;
  if (sc == ((void *)0))
    return 0;
  ret = set_ciphersuites(&(sc->tls13_ciphersuites), str);
  if (sc->cipher_list == ((void *)0)) {
    if ((cipher_list = SSL_get_ciphers(s)) != ((void *)0))
      sc->cipher_list = ((struct stack_st_SSL_CIPHER *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_dup(ossl_check_const_SSL_CIPHER_sk_type(cipher_list)), sk_SSL_CIPHER_cmpfunc_thunk), sk_SSL_CIPHER_copyfunc_thunk), sk_SSL_CIPHER_freefunc_thunk));
  }
  if (ret && sc->cipher_list != ((void *)0))
    return update_cipher_list(s->ctx, &sc->cipher_list, &sc->cipher_list_by_id, sc->tls13_ciphersuites);
  return ret;
}

c_fn struct stack_st_SSL_CIPHER * ssl_create_cipher_list(SSL_CTX * ctx, struct stack_st_SSL_CIPHER * tls13_ciphersuites, struct stack_st_SSL_CIPHER * * cipher_list, struct stack_st_SSL_CIPHER * * cipher_list_by_id, const char * rule_str, CERT * c) {
  int ok;
  int num_of_ciphers;
  int num_of_alias_max;
  int num_of_group_aliases;
  int i;
  uint32_t disabled_mkey;
  uint32_t disabled_auth;
  uint32_t disabled_enc;
  uint32_t disabled_mac;
  struct stack_st_SSL_CIPHER * cipherstack;
  const char * rule_p;
  CIPHER_ORDER * co_list = ((void *)0);
  CIPHER_ORDER * head = ((void *)0);
  CIPHER_ORDER * tail = ((void *)0);
  CIPHER_ORDER * curr;
  const SSL_CIPHER * * ca_list = ((void *)0);
  const SSL_METHOD * ssl_method = ctx->method;
  if (rule_str == ((void *)0) || cipher_list == ((void *)0) || cipher_list_by_id == ((void *)0))
    return ((void *)0);
  if (!check_suiteb_cipher_list(ssl_method, c, &rule_str))
    return ((void *)0);
  disabled_mkey = ctx->disabled_mkey_mask;
  disabled_auth = ctx->disabled_auth_mask;
  disabled_enc = ctx->disabled_enc_mask;
  disabled_mac = ctx->disabled_mac_mask;
  num_of_ciphers = ssl_method->num_ciphers();
  if (num_of_ciphers > 0) {
    co_list = CRYPTO_malloc_array(num_of_ciphers, (sizeof((*co_list))), "ssl/ssl_ciph.c", 1464);
    if (co_list == ((void *)0))
      return ((void *)0);
  }
  ssl_cipher_collect_ciphers(ssl_method, num_of_ciphers, disabled_mkey, disabled_auth, disabled_enc, disabled_mac, co_list, &head, &tail);
  ssl_cipher_apply_rule(0, 4U, 8U, 0, 0, 0, 0, 1, -1, &head, &tail);
  ssl_cipher_apply_rule(0, 4U, 0, 0, 0, 0, 0, 1, -1, &head, &tail);
  ssl_cipher_apply_rule(0, 4U, 0, 0, 0, 0, 0, 3, -1, &head, &tail);
  ssl_cipher_apply_rule(0, 0, 0, ((1U << 10) | (1U << 11)), 0, 0, 0, 1, -1, &head, &tail);
  ssl_cipher_apply_rule(0, 0, 0, ((1U << 17)), 0, 0, 0, 1, -1, &head, &tail);
  ssl_cipher_apply_rule(0, 0, 0, ((1U << 4) | (1U << 5) | ((1U << 10) | (1U << 11)) | ((1U << 12) | (1U << 13) | (1U << 14) | (1U << 15))) ^ ((1U << 10) | (1U << 11)), 0, 0, 0, 1, -1, &head, &tail);
  ssl_cipher_apply_rule(0, 0, 0, 0, 0, 0, 0, 1, -1, &head, &tail);
  ssl_cipher_apply_rule(0, 0, 0, 0, 1U, 0, 0, 4, -1, &head, &tail);
  ssl_cipher_apply_rule(0, 0, 4U, 0, 0, 0, 0, 4, -1, &head, &tail);
  ssl_cipher_apply_rule(0, 1U, 0, 0, 0, 0, 0, 4, -1, &head, &tail);
  ssl_cipher_apply_rule(0, 8U, 0, 0, 0, 0, 0, 4, -1, &head, &tail);
  ssl_cipher_apply_rule(0, 0, 0, (1U << 1), 0, 0, 0, 4, -1, &head, &tail);
  if (!ssl_cipher_strength_sort(&head, &tail)) {
    CRYPTO_free(co_list, "ssl/ssl_ciph.c", 1532);
    return ((void *)0);
  }
  ssl_cipher_apply_rule(0, 0, 0, 0, 0, 771, 0, 6, -1, &head, &tail);
  ssl_cipher_apply_rule(0, 0, 0, 0, 64U, 0, 0, 6, -1, &head, &tail);
  ssl_cipher_apply_rule(0, 2U | 4U, 0, 0, 0, 0, 0, 6, -1, &head, &tail);
  ssl_cipher_apply_rule(0, 2U | 4U, 0, 0, 64U, 0, 0, 6, -1, &head, &tail);
  ssl_cipher_apply_rule(0, 0, 0, 0, 0, 0, 0, 3, -1, &head, &tail);
  num_of_group_aliases = ((sizeof((cipher_aliases))) / (sizeof(((cipher_aliases)[0]))));
  num_of_alias_max = num_of_ciphers + num_of_group_aliases + 1;
  ca_list = CRYPTO_malloc_array(num_of_alias_max, (sizeof((*ca_list))), "ssl/ssl_ciph.c", 1575);
  if (ca_list == ((void *)0)) {
    CRYPTO_free(co_list, "ssl/ssl_ciph.c", 1577);
    return ((void *)0);
  }
  ssl_cipher_collect_aliases(ca_list, num_of_group_aliases, disabled_mkey, disabled_auth, disabled_enc, disabled_mac, head);
  ok = 1;
  rule_p = rule_str;
  if (OPENSSL_strncasecmp(rule_str, "DEFAULT", (sizeof(("DEFAULT"))) - 1) == 0) {
    ok = ssl_cipher_process_rulestr(OSSL_default_cipher_list(), &head, &tail, ca_list, c);
    rule_p += 7;
    if (*rule_p == ':')
      rule_p++;
  }
  if (ok && (rule_p[0] != '\x00'))
    ok = ssl_cipher_process_rulestr(rule_p, &head, &tail, ca_list, c);
  CRYPTO_free(ca_list, "ssl/ssl_ciph.c", 1601);
  if (!ok) {
    CRYPTO_free(co_list, "ssl/ssl_ciph.c", 1604);
    return ((void *)0);
  }
  if ((cipherstack = ((struct stack_st_SSL_CIPHER *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_SSL_CIPHER_cmpfunc_thunk), sk_SSL_CIPHER_copyfunc_thunk), sk_SSL_CIPHER_freefunc_thunk))) == ((void *)0)) {
    CRYPTO_free(co_list, "ssl/ssl_ciph.c", 1613);
    return ((void *)0);
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(tls13_ciphersuites)); i++) {
    const SSL_CIPHER * sslc = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(tls13_ciphersuites), (i)));
    if ((sslc->algorithm_enc & disabled_enc) != 0 || (ssl_cipher_table_mac[sslc->algorithm2 & 255].mask & ctx->disabled_mac_mask) != 0) {
      ((const SSL_CIPHER *)OPENSSL_sk_delete(ossl_check_SSL_CIPHER_sk_type(tls13_ciphersuites), (i)));
      i.-;
      continue;
    }
    if (!OPENSSL_sk_push(ossl_check_SSL_CIPHER_sk_type(cipherstack), ossl_check_SSL_CIPHER_type(sslc))) {
      CRYPTO_free(co_list, "ssl/ssl_ciph.c", 1634);
      OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(cipherstack));
      return ((void *)0);
    }
  }
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "cipher selection:\x0a");
    }
    for (curr = head; curr != ((void *)0); curr = curr->next) {
      if (curr->active) {
        if (!OPENSSL_sk_push(ossl_check_SSL_CIPHER_sk_type(cipherstack), ossl_check_SSL_CIPHER_type(curr->cipher))) {
          CRYPTO_free(co_list, "ssl/ssl_ciph.c", 1651);
          OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(cipherstack));
          ((void)0);
          return ((void *)0);
        }
        if (trc_out != ((void *)0))
          BIO_printf(trc_out, "<%s>\x0a", curr->cipher->name);
      }
    }
    CRYPTO_free(co_list, "ssl/ssl_ciph.c", 1660);
  } while (0);
  if (!update_cipher_list_by_id(cipher_list_by_id, cipherstack)) {
    OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(cipherstack));
    return ((void *)0);
  }
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(*cipher_list));
  *cipher_list = cipherstack;
  return cipherstack;
}

c_fn char * SSL_CIPHER_description(const SSL_CIPHER * cipher, char * buf, int len) {
  const char * ver;
  const char * kx;
  const char * au;
  const char * enc;
  const char * mac;
  uint32_t alg_mkey;
  uint32_t alg_auth;
  uint32_t alg_enc;
  uint32_t alg_mac;
  static const char *const format = "%-30s %-7s Kx=%-8s Au=%-5s Enc=%-22s Mac=%-4s\x0a";
  if (buf == ((void *)0)) {
    len = 128;
    if ((buf = CRYPTO_malloc(len, "ssl/ssl_ciph.c", 1682)) == ((void *)0))
      return ((void *)0);
  } else
    if (len < 128) {
      return ((void *)0);
    }
  alg_mkey = cipher->algorithm_mkey;
  alg_auth = cipher->algorithm_auth;
  alg_enc = cipher->algorithm_enc;
  alg_mac = cipher->algorithm_mac;
  ver = ssl_protocol_to_string(cipher->min_tls);
  switch (alg_mkey) {
  case 1U:
    kx = "RSA";
  break;
  case 2U:
    kx = "DH";
  break;
  case 4U:
    kx = "ECDH";
  break;
  case 8U:
    kx = "PSK";
  break;
  case 64U:
    kx = "RSAPSK";
  break;
  case 128U:
    kx = "ECDHEPSK";
  break;
  case 256U:
    kx = "DHEPSK";
  break;
  case 32U:
    kx = "SRP";
  break;
  case 16U:
    kx = "GOST";
  break;
  case 512U:
    kx = "GOST18";
  break;
  case 0U:
    kx = "any";
  break;
  default:
    kx = "unknown";
  }
  switch (alg_auth) {
  case 1U:
    au = "RSA";
  break;
  case 2U:
    au = "DSS";
  break;
  case 4U:
    au = "None";
  break;
  case 8U:
    au = "ECDSA";
  break;
  case 16U:
    au = "PSK";
  break;
  case 64U:
    au = "SRP";
  break;
  case 32U:
    au = "GOST01";
  break;
  case (128U | 32U):
    au = "GOST12";
  break;
  case 0U:
    au = "any";
  break;
  default:
    au = "unknown";
  break;
  }
  switch (alg_enc) {
  case 1U:
    enc = "3DES(168)";
  break;
  case (1U << 1):
    enc = "RC4(128)";
  break;
  case (1U << 2):
    enc = "IDEA(128)";
  break;
  case (1U << 3):
    enc = "None";
  break;
  case (1U << 4):
    enc = "AES(128)";
  break;
  case (1U << 5):
    enc = "AES(256)";
  break;
  case (1U << 10):
    enc = "AESGCM(128)";
  break;
  case (1U << 11):
    enc = "AESGCM(256)";
  break;
  case (1U << 12):
    enc = "AESCCM(128)";
  break;
  case (1U << 13):
    enc = "AESCCM(256)";
  break;
  case (1U << 14):
    enc = "AESCCM8(128)";
  break;
  case (1U << 15):
    enc = "AESCCM8(256)";
  break;
  case (1U << 6):
    enc = "Camellia(128)";
  break;
  case (1U << 7):
    enc = "Camellia(256)";
  break;
  case (1U << 18):
    enc = "ARIAGCM(128)";
  break;
  case (1U << 19):
    enc = "ARIAGCM(256)";
  break;
  case (1U << 9):
    enc = "SEED(128)";
  break;
  case (1U << 8):
  case (1U << 16):
    enc = "GOST89(256)";
  break;
  case (1U << 20):
    enc = "MAGMA";
  break;
  case (1U << 21):
    enc = "KUZNYECHIK";
  break;
  case (1U << 17):
    enc = "CHACHA20/POLY1305(256)";
  break;
  case (1U << 22):
    enc = "SM4GCM";
  break;
  case (1U << 23):
    enc = "SM4CCM";
  break;
  default:
    enc = "unknown";
  break;
  }
  switch (alg_mac) {
  case 1U:
    mac = "MD5";
  break;
  case 2U:
    mac = "SHA1";
  break;
  case 16U:
    mac = "SHA256";
  break;
  case 32U:
    mac = "SHA384";
  break;
  case 64U:
    mac = "AEAD";
  break;
  case 8U:
  case 256U:
    mac = "GOST89";
  break;
  case 4U:
    mac = "GOST94";
  break;
  case 128U:
  case 512U:
    mac = "GOST2012";
  break;
  default:
    mac = "unknown";
  break;
  }
  snprintf(buf, len, format, cipher->name, ver, kx, au, enc, mac);
  return buf;
}

c_fn const char * SSL_CIPHER_get_version(const SSL_CIPHER * c) {
  if (c == ((void *)0))
    return "(NONE)";
  if (c->min_tls == 769)
    return "TLSv1.0";
  return ssl_protocol_to_string(c->min_tls);
}

c_fn const char * SSL_CIPHER_get_name(const SSL_CIPHER * c) {
  if (c != ((void *)0))
    return c->name;
  return "(NONE)";
}

c_fn const char * SSL_CIPHER_standard_name(const SSL_CIPHER * c) {
  if (c != ((void *)0))
    return c->stdname;
  return "(NONE)";
}

c_fn const char * OPENSSL_cipher_name(const char * stdname) {
  const SSL_CIPHER * c;
  if (stdname == ((void *)0))
    return "(NONE)";
  if ((c = ssl3_get_tls13_cipher_by_std_name(stdname)) == ((void *)0))
    c = ssl3_get_cipher_by_std_name(stdname);
  return SSL_CIPHER_get_name(c);
}

c_fn int SSL_CIPHER_get_bits(const SSL_CIPHER * c, int * alg_bits) {
  int ret = 0;
  if (c != ((void *)0)) {
    if (alg_bits != ((void *)0))
      *alg_bits = (int)c->alg_bits;
    ret = (int)c->strength_bits;
  }
  return ret;
}

c_fn uint32_t SSL_CIPHER_get_id(const SSL_CIPHER * c) {
  return c->id;
}

c_fn uint16_t SSL_CIPHER_get_protocol_id(const SSL_CIPHER * c) {
  return c->id & 65535;
}

c_fn SSL_COMP * ssl3_comp_find(struct stack_st_SSL_COMP * sk, int n) {
  SSL_COMP * ctmp;
  SSL_COMP srch_key;
  int i;
  if ((n == 0) || (sk == ((void *)0)))
    return ((void *)0);
  srch_key.id = n;
  i = OPENSSL_sk_find(ossl_check_SSL_COMP_sk_type(sk), ossl_check_SSL_COMP_type(&srch_key));
  if (i >= 0)
    ctmp = ((SSL_COMP *)OPENSSL_sk_value(ossl_check_const_SSL_COMP_sk_type(sk), (i)));
  else
    ctmp = ((void *)0);
  return ctmp;
}

c_fn struct stack_st_SSL_COMP * SSL_COMP_get_compression_methods(void) {
  struct stack_st_SSL_COMP * * rv;
  rv = (struct stack_st_SSL_COMP * *)OSSL_LIB_CTX_get_data(((void *)0), 21);
  if (rv != ((void *)0))
    return *rv;
  else
    return ((void *)0);
}

c_fn struct stack_st_SSL_COMP * SSL_COMP_set0_compression_methods(struct stack_st_SSL_COMP * meths) {
  struct stack_st_SSL_COMP * * comp_methods;
  struct stack_st_SSL_COMP * old_meths;
  comp_methods = (struct stack_st_SSL_COMP * *)OSSL_LIB_CTX_get_data(((void *)0), 21);
  if (comp_methods == ((void *)0)) {
    old_meths = meths;
  } else {
    old_meths = *comp_methods;
    *comp_methods = meths;
  }
  return old_meths;
}

c_fn int SSL_COMP_add_compression_method(int id, COMP_METHOD * cm) {
  struct stack_st_SSL_COMP * comp_methods;
  SSL_COMP * comp;
  comp_methods = SSL_COMP_get_compression_methods();
  if (comp_methods == ((void *)0))
    return 1;
  if (cm == ((void *)0) || COMP_get_type(cm) == 0)
    return 1;
  if (id < 193 || id > 255) {
    (ERR_new(), ERR_set_debug("ssl/ssl_ciph.c", 2033, __func__), ERR_set_error)((20), (307), ((void *)0));
    return 1;
  }
  comp = CRYPTO_malloc((sizeof((*comp))), "ssl/ssl_ciph.c", 2037);
  if (comp == ((void *)0))
    return 1;
  comp->id = id;
  if (OPENSSL_sk_find(ossl_check_SSL_COMP_sk_type(comp_methods), ossl_check_SSL_COMP_type(comp)) >= 0) {
    CRYPTO_free(comp, "ssl/ssl_ciph.c", 2043);
    (ERR_new(), ERR_set_debug("ssl/ssl_ciph.c", 2044, __func__), ERR_set_error)((20), (309), ((void *)0));
    return 1;
  }
  if (!OPENSSL_sk_push(ossl_check_SSL_COMP_sk_type(comp_methods), ossl_check_SSL_COMP_type(comp))) {
    CRYPTO_free(comp, "ssl/ssl_ciph.c", 2048);
    (ERR_new(), ERR_set_debug("ssl/ssl_ciph.c", 2049, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    return 1;
  }
  return 0;
}

c_fn const char * SSL_COMP_get_name(const COMP_METHOD * comp) {
  return comp ? COMP_get_name(comp) : ((void *)0);
}

c_fn const char * SSL_COMP_get0_name(const SSL_COMP * comp) {
  return comp->name;
}

c_fn int SSL_COMP_get_id(const SSL_COMP * comp) {
  return comp->id;
}

c_fn const SSL_CIPHER * ssl_get_cipher_by_char(SSL_CONNECTION * s, const unsigned char * ptr, int all) {
  const SSL_CIPHER * c = (&(s)->ssl)->method->get_cipher_by_char(ptr);
  if (c == ((void *)0) || (!all && c->valid == 0))
    return ((void *)0);
  return c;
}

c_fn const SSL_CIPHER * SSL_CIPHER_find(SSL * ssl, const unsigned char * ptr) {
  return ssl->method->get_cipher_by_char(ptr);
}

c_fn int SSL_CIPHER_get_cipher_nid(const SSL_CIPHER * c) {
  int i;
  if (c == ((void *)0))
    return 0;
  i = ssl_cipher_info_find(ssl_cipher_table_cipher, ((sizeof((ssl_cipher_table_cipher))) / (sizeof(((ssl_cipher_table_cipher)[0])))), c->algorithm_enc);
  if (i == -1)
    return 0;
  return ssl_cipher_table_cipher[i].nid;
}

c_fn int SSL_CIPHER_get_digest_nid(const SSL_CIPHER * c) {
  int i = ssl_cipher_info_find(ssl_cipher_table_mac, ((sizeof((ssl_cipher_table_mac))) / (sizeof(((ssl_cipher_table_mac)[0])))), c->algorithm_mac);
  if (i == -1)
    return 0;
  return ssl_cipher_table_mac[i].nid;
}

c_fn int SSL_CIPHER_get_kx_nid(const SSL_CIPHER * c) {
  int i = ssl_cipher_info_find(ssl_cipher_table_kx, ((sizeof((ssl_cipher_table_kx))) / (sizeof(((ssl_cipher_table_kx)[0])))), c->algorithm_mkey);
  if (i == -1)
    return 0;
  return ssl_cipher_table_kx[i].nid;
}

c_fn int SSL_CIPHER_get_auth_nid(const SSL_CIPHER * c) {
  int i = ssl_cipher_info_find(ssl_cipher_table_auth, ((sizeof((ssl_cipher_table_auth))) / (sizeof(((ssl_cipher_table_auth)[0])))), c->algorithm_auth);
  if (i == -1)
    return 0;
  return ssl_cipher_table_auth[i].nid;
}

c_fn int ssl_get_md_idx(int md_nid) {
  int i;
  for (i = 0; i < 15; i++) {
    if (md_nid == ssl_cipher_table_mac[i].nid)
      return i;
  }
  return -1;
}

c_fn int ssl_cipher_get_handshake_digest_nid(const SSL_CIPHER * c) {
  int idx = c->algorithm2 & 255;
  if (idx < 0 || idx >= 15)
    return 0;
  return ssl_cipher_table_mac[idx].nid;
}

c_fn const EVP_MD * SSL_CIPHER_get_handshake_digest(const SSL_CIPHER * c) {
  int nid = ssl_cipher_get_handshake_digest_nid(c);
  if (nid == 0)
    return ((void *)0);
  return EVP_get_digestbyname(OBJ_nid2sn(nid));
}

c_fn int SSL_CIPHER_is_aead(const SSL_CIPHER * c) {
  return (c->algorithm_mac & 64U) ? 1 : 0;
}

c_fn int ssl_cipher_get_overhead(const SSL_CIPHER * c, int version, size_t * mac_overhead, size_t * int_overhead, size_t * blocksize, size_t * ext_overhead) {
  int mac = 0;
  int in = 0;
  int blk = 0;
  int out = 0;
  if (c->algorithm_enc & (((1U << 10) | (1U << 11)) | ((1U << 18) | (1U << 19)))) {
    out = 16;
    if (version != 65276)
      out += 8;
  } else
    if (c->algorithm_enc & ((1U << 12) | (1U << 13))) {
      out = 16;
      if (version != 65276)
        out += 8;
    } else
      if (c->algorithm_enc & ((1U << 14) | (1U << 15))) {
        out = 8;
        if (version != 65276)
          out += 8;
      } else
        if (c->algorithm_enc & (1U << 17)) {
          out = 16;
        } else
          if (c->algorithm_mac & 64U) {
            return 0;
          } else {
            int digest_nid = SSL_CIPHER_get_digest_nid(c);
            const EVP_MD * e_md = EVP_get_digestbyname(OBJ_nid2sn(digest_nid));
            if (e_md == ((void *)0))
              return 0;
            mac = EVP_MD_get_size(e_md);
            if (mac <= 0)
              return 0;
            if (c->algorithm_enc != (1U << 3)) {
              int cipher_nid = SSL_CIPHER_get_cipher_nid(c);
              const EVP_CIPHER * e_ciph = EVP_get_cipherbyname(OBJ_nid2sn(cipher_nid));
              if (e_ciph == ((void *)0) || EVP_CIPHER_get_mode(e_ciph) != 2)
                return 0;
              in = 1;
              out = EVP_CIPHER_get_iv_length(e_ciph);
              if (out < 0)
                return 0;
              blk = EVP_CIPHER_get_block_size(e_ciph);
              if (blk <= 0)
                return 0;
            }
          }
  *mac_overhead = (size_t)mac;
  *int_overhead = (size_t)in;
  *blocksize = (size_t)blk;
  *ext_overhead = (size_t)out;
  return 1;
}

c_fn int ssl_cert_is_disabled(SSL_CTX * ctx, size_t idx) {
  const SSL_CERT_LOOKUP * cl;
  if (idx >= 9)
    return 0;
  cl = ssl_cert_lookup_by_idx(idx, ctx);
  if (cl == ((void *)0) || (cl->amask & ctx->disabled_auth_mask) != 0)
    return 1;
  return 0;
}

c_fn const char * OSSL_default_cipher_list(void) {
  return "ALL:!COMPLEMENTOFDEFAULT:!eNULL";
}

c_fn const char * OSSL_default_ciphersuites(void) {
  return "TLS_AES_256_GCM_SHA384:TLS_CHACHA20_POLY1305_SHA256:TLS_AES_128_GCM_SHA256";
}

c_fn int ssl_cipher_list_to_bytes(SSL_CONNECTION * s, struct stack_st_SSL_CIPHER * sk, WPACKET * pkt) {
  int i;
  size_t totlen = 0;
  size_t len;
  size_t maxlen;
  size_t maxverok = 0;
  int empty_reneg_info_scsv = !s->renegotiate && !((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && ssl_security(s, (9 | 0), 0, 769, ((void *)0)) && s->min_proto_version <= 769;
  SSL * ssl = (&(s)->ssl);
  if (!ssl_set_client_disabled(s)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_ciph.c", 2287, __func__), ossl_statem_fatal)((s), (80), (191), ((void *)0));
    return 0;
  }
  if (sk == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_ciph.c", 2292, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  maxlen = 65534;
  if (empty_reneg_info_scsv)
    maxlen -= 2;
  if (s->mode & 128U)
    maxlen -= 2;
  if ((s->options & ((uint64_t)1 << (uint64_t)41)) && !s->server) {
    uint16_t grease_cs = ossl_grease_value(s, 0);
    if (!WPACKET_put_bytes__((pkt), (grease_cs), 2)) {
      (ERR_new(), ERR_set_debug("ssl/ssl_ciph.c", 2322, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    totlen += 2;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(sk)) && totlen < maxlen; i++) {
    const SSL_CIPHER * c;
    c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(sk), (i)));
    if (ssl_cipher_disabled(s, c, (1 | (1 << 16))))
      continue;
    if (!ssl->method->put_cipher_by_char(c, pkt, &len)) {
      (ERR_new(), ERR_set_debug("ssl/ssl_ciph.c", 2337, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    if (!maxverok) {
      int minproto = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? c->min_dtls : c->min_tls;
      int maxproto = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? c->max_dtls : c->max_tls;
      if (ssl_version_cmp(s, maxproto, s->s3.tmp.max_ver) >= 0 && ssl_version_cmp(s, minproto, s->s3.tmp.max_ver) <= 0)
        maxverok = 1;
    }
    totlen += len;
  }
  if (totlen == 0 || !maxverok) {
    const char * maxvertext = !maxverok ? "No ciphers enabled for max supported SSL/TLS version" : ((void *)0);
    (ERR_new(), ERR_set_debug("ssl/ssl_ciph.c", 2359, __func__), ossl_statem_fatal)(s, 80, 181, maxvertext);
    return 0;
  }
  if (totlen != 0) {
    if (empty_reneg_info_scsv) {
      static const SSL_CIPHER scsv = {
        0, ((void *)0), ((void *)0), 50331903, 0, 0, 0, 0,
        0, 0, 0, 0, 0
      };
      if (!ssl->method->put_cipher_by_char(&scsv, pkt, &len)) {
        (ERR_new(), ERR_set_debug("ssl/ssl_ciph.c", 2370, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
    }
    if (s->mode & 128U) {
      static const SSL_CIPHER scsv = {
        0, ((void *)0), ((void *)0), 50353664, 0, 0, 0, 0,
        0, 0, 0, 0, 0
      };
      if (!ssl->method->put_cipher_by_char(&scsv, pkt, &len)) {
        (ERR_new(), ERR_set_debug("ssl/ssl_ciph.c", 2379, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
    }
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.Ssl.SslCiph
