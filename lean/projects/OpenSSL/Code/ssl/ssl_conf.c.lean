import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.SslConf

open C99

c_tu_begin sourceTU "ssl/ssl_conf.c"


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

c_typedef unsigned long size_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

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

c_fwd struct ossl_decoder_ctx_st;

c_typedef struct ossl_decoder_ctx_st OSSL_DECODER_CTX;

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

c_proto int OPENSSL_strtoul(const char * str, char * * endptr, int base, unsigned long * num);

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_proto int OPENSSL_strncasecmp(const char * s1, const char * s2, size_t n);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strstr(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern char * strstr(const char * __haystack, const char * __needle);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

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

c_proto int BIO_eof(BIO * b);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_fwd struct stack_st_X509_NAME;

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
c_fn static inline OPENSSL_STACK * ossl_check_X509_NAME_sk_type(struct stack_st_X509_NAME * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_NAME_freefunc_type(sk_X509_NAME_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_fwd struct stack_st_OCSP_RESPONSE;

c_proto X509_STORE * X509_STORE_new(void);

c_proto int X509_STORE_load_path(X509_STORE * xs, const char * path);

c_proto int X509_STORE_load_file_ex(X509_STORE * xs, const char * file, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int X509_STORE_load_store_ex(X509_STORE * xs, const char * store, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int CONF_parse_list(const char * list, int sep, int nospc, int (*list_cb)(const char *, int, void *), void * arg);

c_proto extern void X509_NAME_free(X509_NAME * a);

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

c_fwd struct ssl_conf_ctx_st;

c_typedef struct ssl_conf_ctx_st SSL_CONF_CTX;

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

c_proto int SSL_set0_tmp_dh_pkey(SSL * s, EVP_PKEY * dhpkey);

c_proto int SSL_CTX_set0_tmp_dh_pkey(SSL_CTX * ctx, EVP_PKEY * dhpkey);

c_proto int SSL_CTX_set_cipher_list(SSL_CTX * arg0, const char * str);

c_proto int SSL_set_cipher_list(SSL * s, const char * str);

c_proto int SSL_CTX_set_ciphersuites(SSL_CTX * ctx, const char * str);

c_proto int SSL_set_ciphersuites(SSL * s, const char * str);

c_proto int SSL_CTX_use_serverinfo_file(SSL_CTX * ctx, const char * file);

c_proto int SSL_use_PrivateKey_file(SSL * ssl, const char * file, int type);

c_proto int SSL_CTX_use_PrivateKey_file(SSL_CTX * ctx, const char * file, int type);

c_proto int SSL_CTX_use_certificate_chain_file(SSL_CTX * ctx, const char * file);

c_proto int SSL_use_certificate_chain_file(SSL * ssl, const char * file);

c_proto int SSL_add_file_cert_subjects_to_stack(struct stack_st_X509_NAME * stackCAs, const char * file);

c_proto int SSL_add_dir_cert_subjects_to_stack(struct stack_st_X509_NAME * stackCAs, const char * dir);

c_proto int SSL_add_store_cert_subjects_to_stack(struct stack_st_X509_NAME * stackCAs, const char * uri);

c_proto int SSL_is_quic(const SSL * s);

c_proto int SSL_CTX_is_quic(const SSL_CTX * c);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_proto long SSL_ctrl(SSL * ssl, int cmd, long larg, void * parg);

c_proto long SSL_CTX_ctrl(SSL_CTX * ctx, int cmd, long larg, void * parg);

c_proto void SSL_set0_CA_list(SSL * s, struct stack_st_X509_NAME * name_list);

c_proto void SSL_CTX_set0_CA_list(SSL_CTX * ctx, struct stack_st_X509_NAME * name_list);

c_proto int SSL_CTX_set_block_padding_ex(SSL_CTX * ctx, size_t app_block_size, size_t hs_block_size);

c_proto int SSL_set_block_padding_ex(SSL * ssl, size_t app_block_size, size_t hs_block_size);

c_proto int SSL_set_num_tickets(SSL * s, size_t num_tickets);

c_proto int SSL_CTX_set_num_tickets(SSL_CTX * ctx, size_t num_tickets);

c_proto int SSL_CONF_cmd(SSL_CONF_CTX * cctx, const char * cmd, const char * value);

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

c_proto int ssl_set_version_bound(int method_version, int version, int * bound);

c_proto void OSSL_DECODER_CTX_free(OSSL_DECODER_CTX * ctx);

c_proto int OSSL_DECODER_from_bio(OSSL_DECODER_CTX * ctx, BIO * in);

c_proto OSSL_DECODER_CTX * OSSL_DECODER_CTX_new_for_pkey(EVP_PKEY * * pkey, const char * input_type, const char * input_struct, const char * keytype, int selection, OSSL_LIB_CTX * libctx, const char * propquery);

c_proto struct ssl_connection_st * ossl_quic_obj_get0_handshake_layer(QUIC_OBJ * obj);

c_typedef struct {
  const char * name;
  int namelen;
  unsigned int name_flags;
  uint64_t option_value;
} ssl_flag_tbl;

c_typedef struct {
  uint64_t option_value;
  unsigned int name_flags;
} ssl_switch_tbl;

c_struct ssl_conf_ctx_st {
  unsigned int flags;
  char * prefix;
  size_t prefixlen;
  SSL_CTX * ctx;
  SSL * ssl;
  uint64_t * poptions;
  char * * cert_filename;
  size_t num_cert_filename;
  uint32_t * pcert_flags;
  uint32_t * pvfy_flags;
  int * min_version;
  int * max_version;
  const ssl_flag_tbl * tbl;
  size_t ntbl;
  struct stack_st_X509_NAME * canames;
};

c_fn static void ssl_set_option(SSL_CONF_CTX * cctx, unsigned int name_flags, uint64_t option_value, int onoff) {
  uint32_t * pflags;
  if (cctx->poptions == ((void *)0))
    return;
  if (name_flags & 1)
    onoff ^= 1;
  switch (name_flags & 3840) {
  case 256:
    pflags = cctx->pcert_flags;
  break;
  case 512:
    pflags = cctx->pvfy_flags;
  break;
  case 0:
    if (onoff)
      *cctx->poptions |= option_value;
    else
      *cctx->poptions &= ~option_value;
  return;
  default:
    return;
  }
  if (onoff)
    *pflags |= option_value;
  else
    *pflags &= ~option_value;
}

c_fn static int ssl_match_option(SSL_CONF_CTX * cctx, const ssl_flag_tbl * tbl, const char * name, int namelen, int onoff) {
  if (!(cctx->flags & tbl->name_flags & (4 | 8)))
    return 0;
  if (namelen == -1) {
    if (strcmp(tbl->name, name))
      return 0;
  } else
    if (tbl->namelen != namelen || OPENSSL_strncasecmp(tbl->name, name, namelen))
      return 0;
  ssl_set_option(cctx, tbl->name_flags, tbl->option_value, onoff);
  return 1;
}

c_fn static int ssl_set_option_list(const char * elem, int len, void * usr) {
  SSL_CONF_CTX * cctx = usr;
  size_t i;
  const ssl_flag_tbl * tbl;
  int onoff = 1;
  if (elem == ((void *)0))
    return 0;
  if (len != -1) {
    if (*elem == '+') {
      elem++;
      len.-;
      onoff = 1;
    } else
      if (*elem == '-') {
        elem++;
        len.-;
        onoff = 0;
      }
  }
  for (i = 0, tbl = cctx->tbl; i < cctx->ntbl; i++, tbl++) {
    if (ssl_match_option(cctx, tbl, elem, len, onoff))
      return 1;
  }
  return 0;
}

c_fn static int cmd_SignatureAlgorithms(SSL_CONF_CTX * cctx, const char * value) {
  int rv;
  if (cctx->ssl)
    rv = SSL_ctrl(cctx->ssl, 98, 0, (char *)(value));
  else
    rv = SSL_CTX_ctrl(cctx->ctx, 98, 0, (char *)(value));
  return rv > 0;
}

c_fn static int cmd_ClientSignatureAlgorithms(SSL_CONF_CTX * cctx, const char * value) {
  int rv;
  if (cctx->ssl)
    rv = SSL_ctrl(cctx->ssl, 102, 0, (char *)(value));
  else
    rv = SSL_CTX_ctrl(cctx->ctx, 102, 0, (char *)(value));
  return rv > 0;
}

c_fn static int cmd_Groups(SSL_CONF_CTX * cctx, const char * value) {
  int rv;
  if (cctx->ssl)
    rv = SSL_ctrl(cctx->ssl, 92, 0, (char *)(value));
  else
    rv = SSL_CTX_ctrl(cctx->ctx, 92, 0, (char *)(value));
  return rv > 0;
}

c_fn static int cmd_Curves(SSL_CONF_CTX * cctx, const char * value) {
  return cmd_Groups(cctx, value);
}

c_fn static int cmd_ECDHParameters(SSL_CONF_CTX * cctx, const char * value) {
  int rv = 1;
  if ((cctx->flags & 2) && (OPENSSL_strcasecmp(value, "+automatic") == 0 || OPENSSL_strcasecmp(value, "automatic") == 0))
    return 1;
  if ((cctx->flags & 1) && strcmp(value, "auto") == 0)
    return 1;
  if (strchr(value, ':') != ((void *)0))
    return 0;
  if (cctx->ctx)
    rv = SSL_CTX_ctrl(cctx->ctx, 92, 0, (char *)(value));
  else
    if (cctx->ssl)
      rv = SSL_ctrl(cctx->ssl, 92, 0, (char *)(value));
  return rv > 0;
}

c_fn static int cmd_CipherString(SSL_CONF_CTX * cctx, const char * value) {
  int rv = 1;
  if (cctx->ctx)
    rv = SSL_CTX_set_cipher_list(cctx->ctx, value);
  if (cctx->ssl)
    rv = SSL_set_cipher_list(cctx->ssl, value);
  return rv > 0;
}

c_fn static int cmd_Ciphersuites(SSL_CONF_CTX * cctx, const char * value) {
  int rv = 1;
  if (cctx->ctx)
    rv = SSL_CTX_set_ciphersuites(cctx->ctx, value);
  if (cctx->ssl)
    rv = SSL_set_ciphersuites(cctx->ssl, value);
  return rv > 0;
}

c_fn static int cmd_Protocol(SSL_CONF_CTX * cctx, const char * value) {
  static const ssl_flag_tbl ssl_protocol_list[10] = {
    { "ALL", (int)((sizeof(("ALL"))) - 1), 1 | (4 | 8), (((uint64_t)1 << (uint64_t)25) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)29)) }, { "SSLv2", (int)((sizeof(("SSLv2"))) - 1), 1 | (4 | 8), 0 }, { "SSLv3", (int)((sizeof(("SSLv3"))) - 1), 1 | (4 | 8), ((uint64_t)1 << (uint64_t)25) }, { "TLSv1", (int)((sizeof(("TLSv1"))) - 1), 1 | (4 | 8), ((uint64_t)1 << (uint64_t)26) }, { "TLSv1.1", (int)((sizeof(("TLSv1.1"))) - 1), 1 | (4 | 8), ((uint64_t)1 << (uint64_t)28) }, { "TLSv1.2", (int)((sizeof(("TLSv1.2"))) - 1), 1 | (4 | 8), ((uint64_t)1 << (uint64_t)27) }, { "TLSv1.3", (int)((sizeof(("TLSv1.3"))) - 1), 1 | (4 | 8), ((uint64_t)1 << (uint64_t)29) }, { "DTLSv1", (int)((sizeof(("DTLSv1"))) - 1), 1 | (4 | 8), ((uint64_t)1 << (uint64_t)26) },
    { "DTLSv1.2", (int)((sizeof(("DTLSv1.2"))) - 1), 1 | (4 | 8), ((uint64_t)1 << (uint64_t)27) }, { "DTLSv1.3", (int)((sizeof(("DTLSv1.3"))) - 1), 1 | (4 | 8), ((uint64_t)1 << (uint64_t)29) }
  };
  cctx->tbl = ssl_protocol_list;
  cctx->ntbl = ((sizeof((ssl_protocol_list))) / (sizeof(((ssl_protocol_list)[0]))));
  return CONF_parse_list(value, ',', 1, ssl_set_option_list, cctx);
}

c_fwd struct protocol_versions;

c_struct protocol_versions {
  const char * name;
  int version;
};

c_fn static int protocol_from_string(const char * value) {
  static const struct protocol_versions versions[9] = {
    { "None", 0 }, { "SSLv3", 768 }, { "TLSv1", 769 }, { "TLSv1.1", 770 }, { "TLSv1.2", 771 }, { "TLSv1.3", 772 }, { "DTLSv1", 65279 }, { "DTLSv1.2", 65277 },
    { "DTLSv1.3", 65276 }
  };
  size_t i;
  size_t n = ((sizeof((versions))) / (sizeof(((versions)[0]))));
  for (i = 0; i < n; i++)
    if (strcmp(versions[i].name, value) == 0)
      return versions[i].version;
  return -1;
}

c_fn static int min_max_proto(SSL_CONF_CTX * cctx, const char * value, int * bound) {
  int method_version;
  int new_version;
  if (bound == ((void *)0))
    return 0;
  if (cctx->ctx != ((void *)0))
    method_version = cctx->ctx->method->version;
  else
    if (cctx->ssl != ((void *)0))
      method_version = cctx->ssl->defltmeth->version;
    else
      return 0;
  if ((new_version = protocol_from_string(value)) < 0)
    return 0;
  return ssl_set_version_bound(method_version, new_version, bound);
}

c_fn static int cmd_MinProtocol(SSL_CONF_CTX * cctx, const char * value) {
  return min_max_proto(cctx, value, cctx->min_version);
}

c_fn static int cmd_MaxProtocol(SSL_CONF_CTX * cctx, const char * value) {
  return min_max_proto(cctx, value, cctx->max_version);
}

c_fn static int cmd_Options(SSL_CONF_CTX * cctx, const char * value) {
  static const ssl_flag_tbl ssl_option_list[27] = {
    { "SessionTicket", (int)((sizeof(("SessionTicket"))) - 1), 1 | (4 | 8), ((uint64_t)1 << (uint64_t)14) }, { "EmptyFragments", (int)((sizeof(("EmptyFragments"))) - 1), 1 | (4 | 8), ((uint64_t)1 << (uint64_t)11) }, { "Bugs", (int)((sizeof(("Bugs"))) - 1), (4 | 8), (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)6)) }, { "Compression", (int)((sizeof(("Compression"))) - 1), 1 | (4 | 8), ((uint64_t)1 << (uint64_t)17) }, { "ServerPreference", (int)((sizeof(("ServerPreference"))) - 1), 8, ((uint64_t)1 << (uint64_t)22) }, { "NoResumptionOnRenegotiation", (int)((sizeof(("NoResumptionOnRenegotiation"))) - 1), 8, ((uint64_t)1 << (uint64_t)16) }, { "DHSingle", (int)((sizeof(("DHSingle"))) - 1), 8, 0 }, { "ECDHSingle", (int)((sizeof(("ECDHSingle"))) - 1), 8, 0 },
    { "UnsafeLegacyRenegotiation", (int)((sizeof(("UnsafeLegacyRenegotiation"))) - 1), (4 | 8), ((uint64_t)1 << (uint64_t)18) }, { "UnsafeLegacyServerConnect", (int)((sizeof(("UnsafeLegacyServerConnect"))) - 1), (4 | 8), ((uint64_t)1 << (uint64_t)2) }, { "ClientRenegotiation", (int)((sizeof(("ClientRenegotiation"))) - 1), (4 | 8), ((uint64_t)1 << (uint64_t)8) }, { "EncryptThenMac", (int)((sizeof(("EncryptThenMac"))) - 1), 1 | (4 | 8), ((uint64_t)1 << (uint64_t)19) }, { "NoRenegotiation", (int)((sizeof(("NoRenegotiation"))) - 1), (4 | 8), ((uint64_t)1 << (uint64_t)30) }, { "AllowNoDHEKEX", (int)((sizeof(("AllowNoDHEKEX"))) - 1), (4 | 8), ((uint64_t)1 << (uint64_t)10) }, { "PreferNoDHEKEX", (int)((sizeof(("PreferNoDHEKEX"))) - 1), (4 | 8), ((uint64_t)1 << (uint64_t)35) }, { "PrioritizeChaCha", (int)((sizeof(("PrioritizeChaCha"))) - 1), (4 | 8), ((uint64_t)1 << (uint64_t)21) },
    { "MiddleboxCompat", (int)((sizeof(("MiddleboxCompat"))) - 1), (4 | 8), ((uint64_t)1 << (uint64_t)20) }, { "AntiReplay", (int)((sizeof(("AntiReplay"))) - 1), 1 | (4 | 8), ((uint64_t)1 << (uint64_t)24) }, { "ExtendedMasterSecret", (int)((sizeof(("ExtendedMasterSecret"))) - 1), 1 | (4 | 8), ((uint64_t)1 << (uint64_t)0) }, { "CANames", (int)((sizeof(("CANames"))) - 1), 1 | (4 | 8), ((uint64_t)1 << (uint64_t)9) }, { "KTLS", (int)((sizeof(("KTLS"))) - 1), (4 | 8), ((uint64_t)1 << (uint64_t)3) }, { "StrictCertCheck", (int)((sizeof(("StrictCertCheck"))) - 1), 256 | (4 | 8), 1U }, { "TxCertificateCompression", (int)((sizeof(("TxCertificateCompression"))) - 1), 1 | (4 | 8), ((uint64_t)1 << (uint64_t)32) }, { "RxCertificateCompression", (int)((sizeof(("RxCertificateCompression"))) - 1), 1 | (4 | 8), ((uint64_t)1 << (uint64_t)33) },
    { "KTLSTxZerocopySendfile", (int)((sizeof(("KTLSTxZerocopySendfile"))) - 1), (4 | 8), ((uint64_t)1 << (uint64_t)34) }, { "IgnoreUnexpectedEOF", (int)((sizeof(("IgnoreUnexpectedEOF"))) - 1), (4 | 8), ((uint64_t)1 << (uint64_t)7) }, { "LegacyECPointFormats", (int)((sizeof(("LegacyECPointFormats"))) - 1), (4 | 8), ((uint64_t)1 << (uint64_t)36) }
  };
  if (value == ((void *)0))
    return -3;
  cctx->tbl = ssl_option_list;
  cctx->ntbl = ((sizeof((ssl_option_list))) / (sizeof(((ssl_option_list)[0]))));
  return CONF_parse_list(value, ',', 1, ssl_set_option_list, cctx);
}

c_fn static int cmd_VerifyMode(SSL_CONF_CTX * cctx, const char * value) {
  static const ssl_flag_tbl ssl_vfy_list[6] = { { "Peer", (int)((sizeof(("Peer"))) - 1), 512 | 4, 1 }, { "Request", (int)((sizeof(("Request"))) - 1), 512 | 8, 1 }, { "Require", (int)((sizeof(("Require"))) - 1), 512 | 8, 1 | 2 }, { "Once", (int)((sizeof(("Once"))) - 1), 512 | 8, 1 | 4 }, { "RequestPostHandshake", (int)((sizeof(("RequestPostHandshake"))) - 1), 512 | 8, 1 | 8 }, { "RequirePostHandshake", (int)((sizeof(("RequirePostHandshake"))) - 1), 512 | 8, 1 | 8 | 2 } };
  if (value == ((void *)0))
    return -3;
  cctx->tbl = ssl_vfy_list;
  cctx->ntbl = ((sizeof((ssl_vfy_list))) / (sizeof(((ssl_vfy_list)[0]))));
  return CONF_parse_list(value, ',', 1, ssl_set_option_list, cctx);
}

c_fn static int cmd_Certificate(SSL_CONF_CTX * cctx, const char * value) {
  int rv = 1;
  CERT * c = ((void *)0);
  if (cctx->ctx != ((void *)0)) {
    rv = SSL_CTX_use_certificate_chain_file(cctx->ctx, value);
    c = cctx->ctx->cert;
  }
  if (cctx->ssl != ((void *)0)) {
    SSL_CONNECTION * sc = ((cctx->ssl) == ((void *)0) ? ((void *)0) : ((cctx->ssl)->type == 0 ? (SSL_CONNECTION *)(cctx->ssl) : (((((cctx->ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(cctx->ssl)) : ((void *)0))));
    if (sc != ((void *)0)) {
      rv = SSL_use_certificate_chain_file(cctx->ssl, value);
      c = sc->cert;
    } else {
      rv = 0;
    }
  }
  if (rv > 0 && c != ((void *)0) && cctx->flags & 64) {
    size_t fileidx = c->key - c->pkeys;
    if (fileidx >= cctx->num_cert_filename) {
      rv = 0;
    } else {
      char * * pfilename = &cctx->cert_filename[c->key - c->pkeys];
      CRYPTO_free(*pfilename, "ssl/ssl_conf.c", 469);
      *pfilename = CRYPTO_strdup(value, "ssl/ssl_conf.c", 470);
      if (*pfilename == ((void *)0))
        rv = 0;
    }
  }
  return rv > 0;
}

c_fn static int cmd_PrivateKey(SSL_CONF_CTX * cctx, const char * value) {
  int rv = 1;
  if (!(cctx->flags & 32))
    return -2;
  if (cctx->ctx)
    rv = SSL_CTX_use_PrivateKey_file(cctx->ctx, value, 1);
  if (cctx->ssl)
    rv = SSL_use_PrivateKey_file(cctx->ssl, value, 1);
  return rv > 0;
}

c_fn static int cmd_ServerInfoFile(SSL_CONF_CTX * cctx, const char * value) {
  int rv = 1;
  if (cctx->ctx)
    rv = SSL_CTX_use_serverinfo_file(cctx->ctx, value);
  return rv > 0;
}

c_fn static int do_store(SSL_CONF_CTX * cctx, const char * CAfile, const char * CApath, const char * CAstore, int verify_store) {
  CERT * cert;
  X509_STORE * * st;
  SSL_CTX * ctx;
  OSSL_LIB_CTX * libctx = ((void *)0);
  const char * propq = ((void *)0);
  if (cctx->ctx != ((void *)0)) {
    cert = cctx->ctx->cert;
    ctx = cctx->ctx;
  } else
    if (cctx->ssl != ((void *)0)) {
      SSL_CONNECTION * sc = ((cctx->ssl) == ((void *)0) ? ((void *)0) : ((cctx->ssl)->type == 0 ? (SSL_CONNECTION *)(cctx->ssl) : (((((cctx->ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(cctx->ssl)) : ((void *)0))));
      if (sc == ((void *)0))
        return 0;
      cert = sc->cert;
      ctx = cctx->ssl->ctx;
    } else {
      return 1;
    }
  if (ctx != ((void *)0)) {
    libctx = ctx->libctx;
    propq = ctx->propq;
  }
  st = verify_store ? &cert->verify_store : &cert->chain_store;
  if (*st == ((void *)0)) {
    *st = X509_STORE_new();
    if (*st == ((void *)0))
      return 0;
  }
  if (CAfile != ((void *)0) && !X509_STORE_load_file_ex(*st, CAfile, libctx, propq))
    return 0;
  if (CApath != ((void *)0) && !X509_STORE_load_path(*st, CApath))
    return 0;
  if (CAstore != ((void *)0) && !X509_STORE_load_store_ex(*st, CAstore, libctx, propq))
    return 0;
  return 1;
}

c_fn static int cmd_ChainCAPath(SSL_CONF_CTX * cctx, const char * value) {
  return do_store(cctx, ((void *)0), value, ((void *)0), 0);
}

c_fn static int cmd_ChainCAFile(SSL_CONF_CTX * cctx, const char * value) {
  return do_store(cctx, value, ((void *)0), ((void *)0), 0);
}

c_fn static int cmd_ChainCAStore(SSL_CONF_CTX * cctx, const char * value) {
  return do_store(cctx, ((void *)0), ((void *)0), value, 0);
}

c_fn static int cmd_VerifyCAPath(SSL_CONF_CTX * cctx, const char * value) {
  return do_store(cctx, ((void *)0), value, ((void *)0), 1);
}

c_fn static int cmd_VerifyCAFile(SSL_CONF_CTX * cctx, const char * value) {
  return do_store(cctx, value, ((void *)0), ((void *)0), 1);
}

c_fn static int cmd_VerifyCAStore(SSL_CONF_CTX * cctx, const char * value) {
  return do_store(cctx, ((void *)0), ((void *)0), value, 1);
}

c_fn static int cmd_RequestCAFile(SSL_CONF_CTX * cctx, const char * value) {
  if (cctx->canames == ((void *)0))
    cctx->canames = ((struct stack_st_X509_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_NAME_cmpfunc_thunk), sk_X509_NAME_copyfunc_thunk), sk_X509_NAME_freefunc_thunk));
  if (cctx->canames == ((void *)0))
    return 0;
  return SSL_add_file_cert_subjects_to_stack(cctx->canames, value);
}

c_fn static int cmd_ClientCAFile(SSL_CONF_CTX * cctx, const char * value) {
  return cmd_RequestCAFile(cctx, value);
}

c_fn static int cmd_RequestCAPath(SSL_CONF_CTX * cctx, const char * value) {
  if (cctx->canames == ((void *)0))
    cctx->canames = ((struct stack_st_X509_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_NAME_cmpfunc_thunk), sk_X509_NAME_copyfunc_thunk), sk_X509_NAME_freefunc_thunk));
  if (cctx->canames == ((void *)0))
    return 0;
  return SSL_add_dir_cert_subjects_to_stack(cctx->canames, value);
}

c_fn static int cmd_ClientCAPath(SSL_CONF_CTX * cctx, const char * value) {
  return cmd_RequestCAPath(cctx, value);
}

c_fn static int cmd_RequestCAStore(SSL_CONF_CTX * cctx, const char * value) {
  if (cctx->canames == ((void *)0))
    cctx->canames = ((struct stack_st_X509_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_NAME_cmpfunc_thunk), sk_X509_NAME_copyfunc_thunk), sk_X509_NAME_freefunc_thunk));
  if (cctx->canames == ((void *)0))
    return 0;
  return SSL_add_store_cert_subjects_to_stack(cctx->canames, value);
}

c_fn static int cmd_ClientCAStore(SSL_CONF_CTX * cctx, const char * value) {
  return cmd_RequestCAStore(cctx, value);
}

c_fn static int cmd_DHParameters(SSL_CONF_CTX * cctx, const char * value) {
  int rv = 0;
  EVP_PKEY * dhpkey = ((void *)0);
  BIO * in = ((void *)0);
  SSL_CTX * sslctx = (cctx->ssl != ((void *)0)) ? cctx->ssl->ctx : cctx->ctx;
  OSSL_DECODER_CTX * decoderctx = ((void *)0);
  if (cctx->ctx != ((void *)0) || cctx->ssl != ((void *)0)) {
    in = BIO_new(BIO_s_file());
    if (in == ((void *)0))
      goto end;
    if ((int)BIO_ctrl(in, 108, 1 | 2, (char *)(value)) <= 0)
      goto end;
    decoderctx = OSSL_DECODER_CTX_new_for_pkey(&dhpkey, "PEM", ((void *)0), "DH", 4, sslctx->libctx, sslctx->propq);
    if (decoderctx == ((void *)0))
      goto end;
    ERR_set_mark();
    while (!OSSL_DECODER_from_bio(decoderctx, in) && dhpkey == ((void *)0) && !BIO_eof(in))
      ;
    OSSL_DECODER_CTX_free(decoderctx);
    if (dhpkey == ((void *)0)) {
      ERR_clear_last_mark();
      goto end;
    }
    ERR_pop_to_mark();
  } else {
    return 1;
  }
  if (cctx->ctx != ((void *)0)) {
    if ((rv = SSL_CTX_set0_tmp_dh_pkey(cctx->ctx, dhpkey)) > 0)
      dhpkey = ((void *)0);
  }
  if (cctx->ssl != ((void *)0)) {
    if ((rv = SSL_set0_tmp_dh_pkey(cctx->ssl, dhpkey)) > 0)
      dhpkey = ((void *)0);
  }
  end:
  EVP_PKEY_free(dhpkey);
  BIO_free(in);
  return rv > 0;
}

c_fn static int cmd_RecordPadding(SSL_CONF_CTX * cctx, const char * value) {
  int rv = 0;
  unsigned long block_padding = 0;
  unsigned long hs_padding = 0;
  char * commap = ((void *)0);
  char * copy = ((void *)0);
  char * endptr = ((void *)0);
  copy = CRYPTO_strdup(value, "ssl/ssl_conf.c", 679);
  if (copy == ((void *)0))
    goto out;
  commap = strstr(copy, ",");
  if (commap != ((void *)0)) {
    *commap = '\x00';
    if (*(commap + 1) == '\x00')
      goto out;
    if (!OPENSSL_strtoul(commap + 1, &endptr, 0, &hs_padding))
      goto out;
  }
  if (!OPENSSL_strtoul(copy, &endptr, 0, &block_padding))
    goto out;
  if (commap == ((void *)0))
    hs_padding = block_padding;
  if (cctx->ctx) {
    if (SSL_CTX_is_quic(cctx->ctx))
      rv = 1;
    else
      rv = SSL_CTX_set_block_padding_ex(cctx->ctx, (size_t)block_padding, (size_t)hs_padding);
  }
  if (cctx->ssl) {
    if (SSL_is_quic(cctx->ssl))
      rv = 1;
    else
      rv = SSL_set_block_padding_ex(cctx->ssl, (size_t)block_padding, (size_t)hs_padding);
  }
  out:
  CRYPTO_free(copy, "ssl/ssl_conf.c", 724);
  return rv;
}

c_fn static int cmd_NumTickets(SSL_CONF_CTX * cctx, const char * value) {
  int rv = 0;
  unsigned long ul;
  if (OPENSSL_strtoul(value, ((void *)0), 10, &ul) && ul <= 2147483647) {
    int num_tickets = (int)ul;
    if (cctx->ctx)
      rv = SSL_CTX_set_num_tickets(cctx->ctx, num_tickets);
    if (cctx->ssl)
      rv = SSL_set_num_tickets(cctx->ssl, num_tickets);
  }
  return rv;
}

c_typedef struct {
  int (*cmd)(SSL_CONF_CTX *, const char *);
  const char * str_file;
  const char * str_cmdline;
  unsigned short flags;
  unsigned short value_type;
} ssl_conf_cmd_tbl;

c_global static const ssl_conf_cmd_tbl ssl_conf_cmds[61] = {
  { 0, ((void *)0), "no_ssl3", 0, 4 }, { 0, ((void *)0), "no_tls1", 0, 4 }, { 0, ((void *)0), "no_tls1_1", 0, 4 }, { 0, ((void *)0), "no_tls1_2", 0, 4 }, { 0, ((void *)0), "no_tls1_3", 0, 4 }, { 0, ((void *)0), "bugs", 0, 4 }, { 0, ((void *)0), "no_comp", 0, 4 }, { 0, ((void *)0), "comp", 0, 4 },
  { 0, ((void *)0), "no_tx_cert_comp", 0, 4 }, { 0, ((void *)0), "tx_cert_comp", 0, 4 }, { 0, ((void *)0), "no_rx_cert_comp", 0, 4 }, { 0, ((void *)0), "rx_cert_comp", 0, 4 }, { 0, ((void *)0), "ecdh_single", 8, 4 }, { 0, ((void *)0), "no_ticket", 0, 4 }, { 0, ((void *)0), "serverpref", 8, 4 }, { 0, ((void *)0), "legacy_renegotiation", 0, 4 },
  { 0, ((void *)0), "client_renegotiation", 8, 4 }, { 0, ((void *)0), "legacy_server_connect", 4, 4 }, { 0, ((void *)0), "no_renegotiation", 0, 4 }, { 0, ((void *)0), "no_resumption_on_reneg", 8, 4 }, { 0, ((void *)0), "no_legacy_server_connect", 4, 4 }, { 0, ((void *)0), "allow_no_dhe_kex", 0, 4 }, { 0, ((void *)0), "prefer_no_dhe_kex", 0, 4 }, { 0, ((void *)0), "prioritize_chacha", 8, 4 },
  { 0, ((void *)0), "strict", 0, 4 }, { 0, ((void *)0), "no_middlebox", 0, 4 }, { 0, ((void *)0), "anti_replay", 8, 4 }, { 0, ((void *)0), "no_anti_replay", 8, 4 }, { 0, ((void *)0), "no_etm", 0, 4 }, { 0, ((void *)0), "no_ems", 0, 4 }, { 0, ((void *)0), "legacy_ec_point_formats", 0, 4 }, { cmd_SignatureAlgorithms, "SignatureAlgorithms", "sigalgs", 0, 1 },
  { cmd_ClientSignatureAlgorithms, "ClientSignatureAlgorithms", "client_sigalgs", 0, 1 }, { cmd_Curves, "Curves", "curves", 0, 1 }, { cmd_Groups, "Groups", "groups", 0, 1 }, { cmd_ECDHParameters, "ECDHParameters", "named_curve", 8, 1 }, { cmd_CipherString, "CipherString", "cipher", 0, 1 }, { cmd_Ciphersuites, "Ciphersuites", "ciphersuites", 0, 1 }, { cmd_Protocol, "Protocol", ((void *)0), 0, 1 }, { cmd_MinProtocol, "MinProtocol", "min_protocol", 0, 1 },
  { cmd_MaxProtocol, "MaxProtocol", "max_protocol", 0, 1 }, { cmd_Options, "Options", ((void *)0), 0, 1 }, { cmd_VerifyMode, "VerifyMode", ((void *)0), 0, 1 }, { cmd_Certificate, "Certificate", "cert", 32, 2 }, { cmd_PrivateKey, "PrivateKey", "key", 32, 2 }, { cmd_ServerInfoFile, "ServerInfoFile", ((void *)0), 8 | 32, 2 }, { cmd_ChainCAPath, "ChainCAPath", "chainCApath", 32, 3 }, { cmd_ChainCAFile, "ChainCAFile", "chainCAfile", 32, 2 },
  { cmd_ChainCAStore, "ChainCAStore", "chainCAstore", 32, 5 }, { cmd_VerifyCAPath, "VerifyCAPath", "verifyCApath", 32, 3 }, { cmd_VerifyCAFile, "VerifyCAFile", "verifyCAfile", 32, 2 }, { cmd_VerifyCAStore, "VerifyCAStore", "verifyCAstore", 32, 5 }, { cmd_RequestCAFile, "RequestCAFile", "requestCAFile", 32, 2 }, { cmd_ClientCAFile, "ClientCAFile", ((void *)0), 8 | 32, 2 }, { cmd_RequestCAPath, "RequestCAPath", ((void *)0), 32, 3 }, { cmd_ClientCAPath, "ClientCAPath", ((void *)0), 8 | 32, 3 },
  { cmd_RequestCAStore, "RequestCAStore", "requestCAStore", 32, 5 }, { cmd_ClientCAStore, "ClientCAStore", ((void *)0), 8 | 32, 5 }, { cmd_DHParameters, "DHParameters", "dhparam", 8 | 32, 2 }, { cmd_RecordPadding, "RecordPadding", "record_padding", 0, 1 }, { cmd_NumTickets, "NumTickets", "num_tickets", 8, 1 }
};

c_global static const ssl_switch_tbl ssl_cmd_switches[31] = {
  { ((uint64_t)1 << (uint64_t)25), 0 }, { ((uint64_t)1 << (uint64_t)26), 0 }, { ((uint64_t)1 << (uint64_t)28), 0 }, { ((uint64_t)1 << (uint64_t)27), 0 }, { ((uint64_t)1 << (uint64_t)29), 0 }, { (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)6)), 0 }, { ((uint64_t)1 << (uint64_t)17), 0 }, { ((uint64_t)1 << (uint64_t)17), 1 },
  { ((uint64_t)1 << (uint64_t)32), 0 }, { ((uint64_t)1 << (uint64_t)32), 1 }, { ((uint64_t)1 << (uint64_t)33), 0 }, { ((uint64_t)1 << (uint64_t)33), 1 }, { 0, 0 }, { ((uint64_t)1 << (uint64_t)14), 0 }, { ((uint64_t)1 << (uint64_t)22), 0 }, { ((uint64_t)1 << (uint64_t)18), 0 },
  { ((uint64_t)1 << (uint64_t)8), 0 }, { ((uint64_t)1 << (uint64_t)2), 0 }, { ((uint64_t)1 << (uint64_t)30), 0 }, { ((uint64_t)1 << (uint64_t)16), 0 }, { ((uint64_t)1 << (uint64_t)2), 1 }, { ((uint64_t)1 << (uint64_t)10), 0 }, { ((uint64_t)1 << (uint64_t)35), 0 }, { ((uint64_t)1 << (uint64_t)21), 0 },
  { 1U, 256 }, { ((uint64_t)1 << (uint64_t)20), 1 }, { ((uint64_t)1 << (uint64_t)24), 1 }, { ((uint64_t)1 << (uint64_t)24), 0 }, { ((uint64_t)1 << (uint64_t)19), 0 }, { ((uint64_t)1 << (uint64_t)0), 0 }, { ((uint64_t)1 << (uint64_t)36), 0 }
};

c_fn static int ssl_conf_cmd_skip_prefix(SSL_CONF_CTX * cctx, const char * * pcmd) {
  if (pcmd == ((void *)0) || *pcmd == ((void *)0))
    return 0;
  if (cctx->prefix) {
    if (strlen(*pcmd) <= cctx->prefixlen)
      return 0;
    if (cctx->flags & 1 && strncmp(*pcmd, cctx->prefix, cctx->prefixlen))
      return 0;
    if (cctx->flags & 2 && OPENSSL_strncasecmp(*pcmd, cctx->prefix, cctx->prefixlen))
      return 0;
    *pcmd += cctx->prefixlen;
  } else
    if (cctx->flags & 1) {
      if (**pcmd != '-' || !(*pcmd)[1])
        return 0;
      *pcmd += 1;
    }
  return 1;
}

c_fn static int ssl_conf_cmd_allowed(SSL_CONF_CTX * cctx, const ssl_conf_cmd_tbl * t) {
  unsigned int tfl = t->flags;
  unsigned int cfl = cctx->flags;
  if ((tfl & 8) && !(cfl & 8))
    return 0;
  if ((tfl & 4) && !(cfl & 4))
    return 0;
  if ((tfl & 32) && !(cfl & 32))
    return 0;
  return 1;
}

c_fn static const ssl_conf_cmd_tbl * ssl_conf_cmd_lookup(SSL_CONF_CTX * cctx, const char * cmd) {
  const ssl_conf_cmd_tbl * t;
  size_t i;
  if (cmd == ((void *)0))
    return ((void *)0);
  for (i = 0, t = ssl_conf_cmds; i < ((sizeof((ssl_conf_cmds))) / (sizeof(((ssl_conf_cmds)[0])))); i++, t++) {
    if (ssl_conf_cmd_allowed(cctx, t)) {
      if (cctx->flags & 1) {
        if (t->str_cmdline && strcmp(t->str_cmdline, cmd) == 0)
          return t;
      }
      if (cctx->flags & 2) {
        if (t->str_file && OPENSSL_strcasecmp(t->str_file, cmd) == 0)
          return t;
      }
    }
  }
  return ((void *)0);
}

c_fn static int ctrl_switch_option(SSL_CONF_CTX * cctx, const ssl_conf_cmd_tbl * cmd) {
  size_t idx = cmd - ssl_conf_cmds;
  const ssl_switch_tbl * scmd;
  if (idx >= ((sizeof((ssl_cmd_switches))) / (sizeof(((ssl_cmd_switches)[0]))))) {
    (ERR_new(), ERR_set_debug("ssl/ssl_conf.c", 968, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  scmd = ssl_cmd_switches + idx;
  ssl_set_option(cctx, scmd->name_flags, scmd->option_value, 1);
  return 1;
}

c_fn int SSL_CONF_cmd(SSL_CONF_CTX * cctx, const char * cmd, const char * value) {
  const ssl_conf_cmd_tbl * runcmd;
  if (cmd == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_conf.c", 981, __func__), ERR_set_error)((20), (385), ((void *)0));
    return 0;
  }
  if (!ssl_conf_cmd_skip_prefix(cctx, &cmd))
    goto unknown_cmd;
  runcmd = ssl_conf_cmd_lookup(cctx, cmd);
  if (runcmd) {
    int rv = -3;
    if (runcmd->value_type == 4) {
      return ctrl_switch_option(cctx, runcmd);
    }
    if (value == ((void *)0))
      goto bad_value;
    rv = runcmd->cmd(cctx, value);
    if (rv > 0)
      return 2;
    if (rv != -2)
      rv = 0;
    bad_value:
    if (cctx->flags & 16)
      (ERR_new(), ERR_set_debug("ssl/ssl_conf.c", 1006, __func__), ERR_set_error)(20, 384, "cmd=%s, value=%s", cmd, value != ((void *)0) ? value : "<EMPTY>");
    return rv;
  }
  unknown_cmd:
  if (cctx->flags & 16)
    (ERR_new(), ERR_set_debug("ssl/ssl_conf.c", 1014, __func__), ERR_set_error)(20, 386, "cmd=%s", cmd);
  return -2;
}

c_fn int SSL_CONF_cmd_argv(SSL_CONF_CTX * cctx, int * pargc, char * * * pargv) {
  int rv;
  const char * arg = ((void *)0);
  const char * argn;
  if (pargc != ((void *)0) && *pargc == 0)
    return 0;
  if (pargc == ((void *)0) || *pargc > 0)
    arg = **pargv;
  if (arg == ((void *)0))
    return 0;
  if (pargc == ((void *)0) || *pargc > 1)
    argn = (*pargv)[1];
  else
    argn = ((void *)0);
  cctx->flags &= ~2;
  cctx->flags |= 1;
  rv = SSL_CONF_cmd(cctx, arg, argn);
  if (rv > 0) {
    (*pargv) += rv;
    if (pargc)
      (*pargc) -= rv;
    return rv;
  }
  if (rv == -2)
    return 0;
  if (rv == 0)
    return -1;
  return rv;
}

c_fn int SSL_CONF_cmd_value_type(SSL_CONF_CTX * cctx, const char * cmd) {
  if (ssl_conf_cmd_skip_prefix(cctx, &cmd)) {
    const ssl_conf_cmd_tbl * runcmd;
    runcmd = ssl_conf_cmd_lookup(cctx, cmd);
    if (runcmd)
      return runcmd->value_type;
  }
  return 0;
}

c_fn SSL_CONF_CTX * SSL_CONF_CTX_new(void) {
  SSL_CONF_CTX * ret = CRYPTO_zalloc((sizeof((*ret))), "ssl/ssl_conf.c", 1066);
  return ret;
}

c_fn int SSL_CONF_CTX_finish(SSL_CONF_CTX * cctx) {
  size_t i;
  CERT * c = ((void *)0);
  if (cctx->ctx != ((void *)0)) {
    c = cctx->ctx->cert;
  } else
    if (cctx->ssl != ((void *)0)) {
      SSL_CONNECTION * sc = ((cctx->ssl) == ((void *)0) ? ((void *)0) : ((cctx->ssl)->type == 0 ? (SSL_CONNECTION *)(cctx->ssl) : (((((cctx->ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(cctx->ssl)) : ((void *)0))));
      if (sc != ((void *)0))
        c = sc->cert;
    }
  if (c != ((void *)0) && cctx->flags & 64) {
    for (i = 0; i < cctx->num_cert_filename; i++) {
      const char * p = cctx->cert_filename[i];
      if (p != ((void *)0) && c->pkeys[i].privatekey == ((void *)0)) {
        if (!cmd_PrivateKey(cctx, p))
          return 0;
      }
    }
  }
  if (cctx->canames) {
    if (cctx->ssl)
      SSL_set0_CA_list(cctx->ssl, cctx->canames);
    else
      if (cctx->ctx)
        SSL_CTX_set0_CA_list(cctx->ctx, cctx->canames);
      else
        OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(cctx->canames), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
    cctx->canames = ((void *)0);
  }
  return 1;
}

c_fn static void free_cert_filename(SSL_CONF_CTX * cctx) {
  size_t i;
  for (i = 0; i < cctx->num_cert_filename; i++)
    CRYPTO_free(cctx->cert_filename[i], "ssl/ssl_conf.c", 1115);
  CRYPTO_free(cctx->cert_filename, "ssl/ssl_conf.c", 1116);
  cctx->cert_filename = ((void *)0);
  cctx->num_cert_filename = 0;
}

c_fn void SSL_CONF_CTX_free(SSL_CONF_CTX * cctx) {
  if (cctx) {
    free_cert_filename(cctx);
    CRYPTO_free(cctx->prefix, "ssl/ssl_conf.c", 1125);
    OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(cctx->canames), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
    CRYPTO_free(cctx, "ssl/ssl_conf.c", 1127);
  }
}

c_fn unsigned int SSL_CONF_CTX_set_flags(SSL_CONF_CTX * cctx, unsigned int flags) {
  if ((cctx->flags & 1) && (flags & 2))
    flags &= ~2;
  if ((cctx->flags & 2) && (flags & 1))
    flags &= ~1;
  cctx->flags |= flags;
  return cctx->flags;
}

c_fn unsigned int SSL_CONF_CTX_clear_flags(SSL_CONF_CTX * cctx, unsigned int flags) {
  cctx->flags &= ~flags;
  return cctx->flags;
}

c_fn int SSL_CONF_CTX_set1_prefix(SSL_CONF_CTX * cctx, const char * pre) {
  char * tmp = ((void *)0);
  if (pre) {
    tmp = CRYPTO_strdup(pre, "ssl/ssl_conf.c", 1155);
    if (tmp == ((void *)0))
      return 0;
  }
  CRYPTO_free(cctx->prefix, "ssl/ssl_conf.c", 1159);
  cctx->prefix = tmp;
  if (tmp)
    cctx->prefixlen = strlen(tmp);
  else
    cctx->prefixlen = 0;
  return 1;
}

c_fn void SSL_CONF_CTX_set_ssl(SSL_CONF_CTX * cctx, SSL * ssl) {
  if (cctx == ((void *)0))
    return;
  cctx->ssl = ssl;
  cctx->ctx = ((void *)0);
  free_cert_filename(cctx);
  if (ssl != ((void *)0)) {
    SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
    if (sc == ((void *)0)) {
      cctx->ssl = ((void *)0);
      cctx->poptions = ((void *)0);
      cctx->min_version = ((void *)0);
      cctx->max_version = ((void *)0);
      cctx->pcert_flags = ((void *)0);
      cctx->pvfy_flags = ((void *)0);
      return;
    }
    cctx->poptions = &sc->options;
    cctx->min_version = &sc->min_proto_version;
    cctx->max_version = &sc->max_proto_version;
    cctx->pcert_flags = &sc->cert->cert_flags;
    cctx->pvfy_flags = &sc->verify_mode;
    cctx->cert_filename = CRYPTO_zalloc(sc->ssl_pkey_num * (sizeof((*cctx->cert_filename))), "ssl/ssl_conf.c", 1193);
    if (cctx->cert_filename != ((void *)0))
      cctx->num_cert_filename = sc->ssl_pkey_num;
  } else {
    cctx->poptions = ((void *)0);
    cctx->min_version = ((void *)0);
    cctx->max_version = ((void *)0);
    cctx->pcert_flags = ((void *)0);
    cctx->pvfy_flags = ((void *)0);
  }
}

c_fn void SSL_CONF_CTX_set_ssl_ctx(SSL_CONF_CTX * cctx, SSL_CTX * ctx) {
  cctx->ctx = ctx;
  cctx->ssl = ((void *)0);
  free_cert_filename(cctx);
  if (ctx) {
    cctx->poptions = &ctx->options;
    cctx->min_version = &ctx->min_proto_version;
    cctx->max_version = &ctx->max_proto_version;
    cctx->pcert_flags = &ctx->cert->cert_flags;
    cctx->pvfy_flags = &ctx->verify_mode;
    cctx->cert_filename = CRYPTO_zalloc((9 + ctx->sigalg_list_len) * (sizeof((*cctx->cert_filename))), "ssl/ssl_conf.c", 1217);
    if (cctx->cert_filename != ((void *)0))
      cctx->num_cert_filename = 9 + ctx->sigalg_list_len;
  } else {
    cctx->poptions = ((void *)0);
    cctx->min_version = ((void *)0);
    cctx->max_version = ((void *)0);
    cctx->pcert_flags = ((void *)0);
    cctx->pvfy_flags = ((void *)0);
  }
}

c_tu_end sourceTU

end OpenSSL.Ssl.SslConf
