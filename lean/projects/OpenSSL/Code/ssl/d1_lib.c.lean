import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.D1Lib

open C99

c_tu_begin sourceTU "ssl/d1_lib.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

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

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_shift(OPENSSL_STACK * st);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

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

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto int BIO_test_flags(const BIO * b, int flags);

c_struct bio_poll_descriptor_st {
  uint32_t type;
  union {
    int fd;
    void * custom;
    uintptr_t custom_ui;
    SSL * ssl;
  } value;
};

c_typedef struct bio_poll_descriptor_st BIO_POLL_DESCRIPTOR;

c_proto int BIO_up_ref(BIO * a);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_get_rpoll_descriptor(BIO * b, BIO_POLL_DESCRIPTOR * desc);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto void BIO_free_all(BIO * a);

c_proto int BIO_socket_ready(int fd, int for_read);

c_proto BIO_ADDR * BIO_ADDR_new(void);

c_proto void BIO_ADDR_free(BIO_ADDR * arg0);

c_proto void BIO_ADDR_clear(BIO_ADDR * ap);

c_proto int BIO_ADDR_family(const BIO_ADDR * ap);

c_proto int BIO_ADDR_rawaddress(const BIO_ADDR * ap, void * p, size_t * l);

c_proto unsigned short BIO_ADDR_rawport(const BIO_ADDR * ap);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_new(EVP_MAC * mac);

c_proto void EVP_MAC_CTX_free(EVP_MAC_CTX * ctx);

c_proto int EVP_MAC_init(EVP_MAC_CTX * ctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto int EVP_MAC_update(EVP_MAC_CTX * ctx, const unsigned char * data, size_t datalen);

c_proto int EVP_MAC_final(EVP_MAC_CTX * ctx, unsigned char * out, size_t * outl, size_t outsize);

c_global extern const char *const OSSL_MAC_PARAM_digest;

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_clear_error(void);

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

c_proto uint64_t SSL_get_options(const SSL * s);

c_proto uint64_t SSL_set_options(SSL * s, uint64_t op);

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

c_proto int SSL_is_init_finished(const SSL * s);

c_proto int SSL_clear(SSL * s);

c_proto const SSL_CIPHER * SSL_get_current_cipher(const SSL * s);

c_proto void SSL_set0_rbio(SSL * s, BIO * rbio);

c_proto void SSL_set0_wbio(SSL * s, BIO * wbio);

c_proto BIO * SSL_get_rbio(const SSL * s);

c_proto BIO * SSL_get_wbio(const SSL * s);

c_proto SSL * SSL_new(SSL_CTX * ctx);

c_proto int SSL_up_ref(SSL * s);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_proto void SSL_free(SSL * ssl);

c_proto int SSL_accept(SSL * ssl);

c_proto long SSL_ctrl(SSL * ssl, int cmd, long larg, void * parg);

c_proto int SSL_get_error(const SSL * s, int ret_code);

c_proto void SSL_set_accept_state(SSL * s);

c_proto int SSL_get_shutdown(const SSL * ssl);

c_proto int SSL_version(const SSL * ssl);

c_proto OSSL_HANDSHAKE_STATE SSL_get_state(const SSL * ssl);

c_proto int SSL_handle_events(SSL * s);

c_proto int SSL_set1_initial_peer_addr(SSL * s, const BIO_ADDR * peer_addr);

c_proto size_t SSL_get_accept_connection_queue_len(SSL * ssl);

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

c_proto int ossl_statem_in_error(const SSL_CONNECTION * s);

c_proto void ossl_statem_set_hello_verify_done(SSL_CONNECTION * s);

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

c_fn static inline int PACKET_get_net_3_len(PACKET * pkt, size_t * data) {
  unsigned long i;
  int ret = PACKET_get_net_3(pkt, &i);
  if (ret)
    *data = (size_t)i;
  return ret;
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

c_fn static inline int PACKET_peek_copy_bytes(const PACKET * pkt, unsigned char * data, size_t len) {
  if (PACKET_remaining(pkt) < len)
    return 0;
  memcpy(data, pkt->curr, len);
  return 1;
}

c_fn static inline int PACKET_copy_bytes(PACKET * pkt, unsigned char * data, size_t len) {
  if (!PACKET_peek_copy_bytes(pkt, data, len))
    return 0;
  packet_forward(pkt, len);
  return 1;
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

c_fn static inline int WPACKET_init_static_len(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  return WPACKET_init_static_len_int(pkt, buf, len, lenbytes);
}

c_fn static inline int WPACKET_close(WPACKET * pkt) {
  return WPACKET_close_int(pkt);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline int WPACKET_start_sub_packet_len__(WPACKET * pkt, size_t lenbytes) {
  return WPACKET_start_sub_packet_len___int(pkt, lenbytes);
}

c_fn static inline int WPACKET_put_bytes__(WPACKET * pkt, uint64_t val, size_t bytes) {
  return WPACKET_put_bytes___int(pkt, val, bytes);
}

c_fn static inline int WPACKET_memcpy(WPACKET * pkt, const void * src, size_t len) {
  return WPACKET_memcpy_int(pkt, src, len);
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

c_pp "__attribute__((unused))"
c_fn static inline uint64_t ossl_time2ticks(OSSL_TIME t) {
  return t.t;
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
c_fn static inline struct timeval ossl_time_to_timeval(OSSL_TIME t) {
  struct timeval tv;
  int err = 0;
  t.t = safe_add_time(t.t, ((((uint64_t)1000000000) / 1000) / 1000) - 1, &err);
  if (err)
    t = ossl_time_infinite();
  tv.tv_sec = (time_t)(t.t / ((uint64_t)1000000000));
  tv.tv_usec = (t.t % ((uint64_t)1000000000)) / ((((uint64_t)1000000000) / 1000) / 1000);
  return tv;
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
c_fn static inline int ossl_time_is_zero(OSSL_TIME t) {
  return ossl_time_compare(t, ossl_time_zero()) == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_time_is_infinite(OSSL_TIME t) {
  return ossl_time_compare(t, ossl_time_infinite()) == 0;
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

c_proto int RECORD_LAYER_processed_read_pending(const RECORD_LAYER * rl);

c_proto int DTLS_RECORD_LAYER_new(RECORD_LAYER * rl);

c_proto void DTLS_RECORD_LAYER_free(RECORD_LAYER * rl);

c_proto void DTLS_RECORD_LAYER_clear(RECORD_LAYER * rl);

c_proto int DTLS_RECORD_LAYER_buffered_app_data_pending(const RECORD_LAYER * rl);

c_proto int ssl_set_new_record_layer(SSL_CONNECTION * s, int version, int direction, int level, unsigned char * secret, size_t secretlen, unsigned char * snkey, unsigned char * key, size_t keylen, unsigned char * iv, size_t ivlen, unsigned char * mackey, size_t mackeylen, const EVP_CIPHER * snciph, const EVP_CIPHER * ciph, size_t taglen, int mactype, const EVP_MD * md, const SSL_COMP * comp, const EVP_MD * kdfdigest);

c_fwd struct quic_tls_st;

c_typedef struct quic_tls_st QUIC_TLS;

c_fwd struct crypto_mutex_st;

c_typedef struct crypto_mutex_st CRYPTO_MUTEX;

c_fwd struct crypto_condvar_st;

c_typedef struct crypto_condvar_st CRYPTO_CONDVAR;

c_proto CRYPTO_MUTEX * ossl_crypto_mutex_new(void);

c_proto void ossl_crypto_mutex_lock(CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_mutex_unlock(CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_mutex_free(CRYPTO_MUTEX * * mutex);

c_proto CRYPTO_CONDVAR * ossl_crypto_condvar_new(void);

c_proto void ossl_crypto_condvar_wait(CRYPTO_CONDVAR * cv, CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_condvar_broadcast(CRYPTO_CONDVAR * cv);

c_proto void ossl_crypto_condvar_free(CRYPTO_CONDVAR * * cv);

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

c_pp "__attribute__((unused))"
c_fn static inline int ossl_list_urxe_is_empty(const OSSL_LIST_urxe * list) {
  return list->num_elems == 0;
}

c_typedef OSSL_LIST_urxe DGRAM_URXE_LIST;

c_typedef_fn void ossl_dgram_demux_cb_fn(DGRAM_URXE *, void *);

c_proto DGRAM_DEMUX * ossl_dgram_demux_new(BIO * net_bio, int threadsafe, OSSL_TIME (*now)(void *), void * now_arg);

c_proto void ossl_dgram_demux_free(DGRAM_DEMUX * demux);

c_proto void ossl_dgram_demux_set_bio(DGRAM_DEMUX * demux, BIO * net_bio);

c_proto int ossl_dgram_demux_set_mtu(DGRAM_DEMUX * demux, unsigned int mtu);

c_proto void ossl_dgram_demux_set_max_free_urxe(DGRAM_DEMUX * demux, size_t max_free);

c_proto void ossl_dgram_demux_set_default_handler(DGRAM_DEMUX * demux, ossl_dgram_demux_cb_fn * cb, void * cb_arg);

c_proto void ossl_dgram_demux_release_urxe(DGRAM_DEMUX * demux, DGRAM_URXE * e);

c_proto int ossl_dgram_demux_pump(DGRAM_DEMUX * demux);

c_struct dtls_rx_st {
  DGRAM_DEMUX * demux;
  DGRAM_URXE_LIST urxe_pending;
  CRYPTO_MUTEX * mutex;
};

c_typedef struct dtls_rx_st DTLS_RX;

c_proto DTLS_RX * ossl_dtls_rx_new(DGRAM_DEMUX * demux);

c_proto void ossl_dtls_rx_free(DTLS_RX * rx);

c_proto void ossl_dtls_rx_inject_urxe(DTLS_RX * rx, DGRAM_URXE * e);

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

c_proto DGRAM_CONN_LOOKUP * ossl_dgram_conn_lookup_new_addr(void);

c_proto SSL * ossl_dgram_conn_lookup_find(DGRAM_CONN_LOOKUP * lookup, const DGRAM_URXE * e);

c_proto int ossl_dgram_conn_lookup_register(DGRAM_CONN_LOOKUP * lookup, const DGRAM_URXE * e, SSL * ssl);

c_proto int ossl_dgram_conn_lookup_register_addr(DGRAM_CONN_LOOKUP * lookup, const BIO_ADDR * peer, SSL * ssl);

c_proto int ossl_dgram_conn_lookup_unregister(DGRAM_CONN_LOOKUP * lookup, const BIO_ADDR * peer);

c_proto void ossl_dgram_conn_lookup_foreach(DGRAM_CONN_LOOKUP * lookup, ossl_dgram_conn_lookup_iter_fn cb, void * arg);

c_proto void ossl_dgram_conn_lookup_free(DGRAM_CONN_LOOKUP * lookup);

c_proto size_t ossl_dgram_conn_lookup_num_items(const DGRAM_CONN_LOOKUP * lookup);

c_struct rio_notifier_st {
  int rfd;
  int wfd;
};

c_typedef struct rio_notifier_st RIO_NOTIFIER;

c_proto int ossl_rio_notifier_init(RIO_NOTIFIER * nfy);

c_proto void ossl_rio_notifier_cleanup(RIO_NOTIFIER * nfy);

c_proto int ossl_rio_notifier_signal(RIO_NOTIFIER * nfy);

c_proto int ossl_rio_notifier_unsignal(RIO_NOTIFIER * nfy);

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

c_struct dtls1_retransmit_state {
  const OSSL_RECORD_METHOD * wrlmethod;
  OSSL_RECORD_LAYER * wrl;
};

c_struct hm_header_st {
  unsigned char type;
  size_t msg_len;
  unsigned short seq;
  size_t frag_off;
  size_t frag_len;
};

c_struct hm_fragment_st {
  struct hm_header_st msg_header;
  unsigned char * fragment;
  unsigned char * reassembly;
};

c_typedef struct hm_fragment_st hm_fragment;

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

c_typedef struct pitem_st * piterator;

c_proto void pitem_free(pitem * item);

c_proto pitem * pqueue_insert(pqueue * pq, pitem * item);

c_proto pitem * pqueue_pop(pqueue * pq);

c_proto pitem * pqueue_iterator(pqueue * pq);

c_proto pitem * pqueue_next(piterator * iter);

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

c_pp "__attribute__((unused))"
c_fn static inline int ossl_list_record_number_is_empty(const OSSL_LIST_record_number * list) {
  return list->num_elems == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline DTLS1_RECORD_NUMBER * ossl_list_record_number_head(const OSSL_LIST_record_number * list) {
  ((void)(0));
  return list->alpha;
}

c_pp "__attribute__((unused))"
c_fn static inline DTLS1_RECORD_NUMBER * ossl_list_record_number_next(const DTLS1_RECORD_NUMBER * elem) {
  ((void)(0));
  return elem->ossl_list_record_number.next;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_record_number_remove(OSSL_LIST_record_number * list, DTLS1_RECORD_NUMBER * elem) {
  ((void)(0));
  if (list->alpha == elem)
    list->alpha = elem->ossl_list_record_number.next;
  if (list->omega == elem)
    list->omega = elem->ossl_list_record_number.prev;
  if (elem->ossl_list_record_number.prev != ((void *)0))
    elem->ossl_list_record_number.prev->ossl_list_record_number.next = elem->ossl_list_record_number.next;
  if (elem->ossl_list_record_number.next != ((void *)0))
    elem->ossl_list_record_number.next->ossl_list_record_number.prev = elem->ossl_list_record_number.prev;
  list->num_elems.-;
  memset(&elem->ossl_list_record_number, 0, (sizeof((elem->ossl_list_record_number))));
}

c_proto void ossl_list_record_number_elem_free(OSSL_LIST_record_number * p_list);

c_struct dtls_sent_msg_st {
  dtls_msg_info msg_info;
  OSSL_LIST_record_number rec_nums;
  unsigned char * msg_buf;
  unsigned char * covered;
  struct dtls1_retransmit_state saved_retransmit_state;
};

c_typedef struct dtls_sent_msg_st dtls_sent_msg;

c_proto int dtls_any_sent_messages_are_missing_acknowledge(SSL_CONNECTION * s);

c_proto int dtls1_check_deferred_write_key(SSL_CONNECTION * s);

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

c_typedef struct dtls1_state_st DTLS1_STATE;

c_enum { DTLS_BLOCKING_MODE_INHERIT, DTLS_BLOCKING_MODE_NONBLOCKING, DTLS_BLOCKING_MODE_BLOCKING };

c_fwd struct stack_st_SSL;

c_typedef void (*sk_SSL_freefunc)(SSL *);

c_typedef SSL * (*sk_SSL_copyfunc)(const SSL *);

c_fn static inline void sk_SSL_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_SSL_freefunc freefunc = (sk_SSL_freefunc)freefunc_arg;
  freefunc((SSL *)ptr);
}

c_fn static inline void * sk_SSL_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_SSL_copyfunc copyfunc = (sk_SSL_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const SSL *)ptr);
}

c_fn static inline int sk_SSL_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const SSL *const *, const SSL *const *) = (int (*)(const SSL *const *, const SSL *const *))(cmp);
  const SSL *const * at = (const SSL *const *)a;
  const SSL *const * bt = (const SSL *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_SSL_num(const struct stack_st_SSL * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline SSL * sk_SSL_value(const struct stack_st_SSL * sk, int idx) {
  return (SSL *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_SSL * sk_SSL_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_SSL_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_SSL_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_SSL_copyfunc_thunk);
  return (struct stack_st_SSL *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_SSL_free(struct stack_st_SSL * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_SSL_push(struct stack_st_SSL * sk, SSL * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline SSL * sk_SSL_pop(struct stack_st_SSL * sk) {
  return (SSL *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline SSL * sk_SSL_shift(struct stack_st_SSL * sk) {
  return (SSL *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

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

c_typedef struct ssl3_enc_method SSL3_ENC_METHOD;

c_proto int ossl_ssl_init(SSL * ssl, SSL_CTX * ctx, const SSL_METHOD * method, int type);

c_proto int ssl_cipher_get_overhead(const SSL_CIPHER * c, int version, size_t * mac_overhead, size_t * int_overhead, size_t * blocksize, size_t * ext_overhead);

c_proto unsigned int ssl_get_max_send_fragment(const SSL_CONNECTION * sc);

c_proto int ssl3_new(SSL * s);

c_proto void ssl3_free(SSL * s);

c_proto int ssl3_shutdown(SSL * s);

c_proto int ssl3_clear(SSL * s);

c_proto long ssl3_ctrl(SSL * s, int cmd, long larg, void * parg);

c_proto int dtls1_set_handshake_header(SSL_CONNECTION * s, WPACKET * pkt, int htype);

c_proto int dtls1_close_construct_packet(SSL_CONNECTION * s, WPACKET * pkt, int htype);

c_proto int dtls1_do_write(SSL_CONNECTION * s, uint8_t recordtype);

c_proto int dtls1_retransmit_sent_messages(SSL_CONNECTION * s);

c_proto void dtls1_clear_received_buffer(SSL_CONNECTION * s);

c_proto void dtls1_clear_sent_buffer(SSL_CONNECTION * s, int keep_unacked_msgs);

c_proto int dtls1_get_timeout(const SSL_CONNECTION * s, OSSL_TIME * timeleft);

c_proto int dtls1_check_timeout_num(SSL_CONNECTION * s);

c_proto int dtls1_handle_timeout(SSL_CONNECTION * s);

c_proto void dtls1_start_timer(SSL_CONNECTION * s);

c_proto void dtls1_stop_timer(SSL_CONNECTION * s);

c_proto int dtls1_is_timer_expired(SSL_CONNECTION * s);

c_proto int dtls_raw_hello_verify_request(WPACKET * pkt, unsigned char * cookie, size_t cookie_len);

c_proto size_t dtls1_min_mtu(SSL_CONNECTION * s);

c_proto void dtls1_hm_fragment_free(hm_fragment * frag);

c_proto void dtls1_sent_msg_free(dtls_sent_msg * msg);

c_proto void ossl_dtls_listener_free(SSL * ssl);

c_proto int ossl_dtls_listen(SSL * ssl);

c_proto void ossl_dtls_listener_unregister_established_conn(SSL * s, const BIO_ADDR * peer_addr);

c_proto int ossl_dtls_listener_deregister_blocking_section(SSL * s, uint64_t * generation);

c_proto void ossl_dtls_listener_wait_for_notifier_clear(SSL * s, uint64_t generation);

c_proto int ossl_dtls_block_until_ready(SSL * ssl, uint64_t events, OSSL_TIME deadline, int bound_by_event_timeout);

c_proto int ossl_dtls_blocking(const SSL * s);

c_proto int ossl_dtls_tick(DTLS_LISTENER * dl);

c_proto int dtls_listener_cookie_hmac(SSL * ssl, uint64_t timestamp, unsigned char * hmac_out);

c_proto int tls1_change_cipher_state(SSL_CONNECTION * s, int which);

c_proto int tls1_setup_key_block(SSL_CONNECTION * s);

c_proto size_t tls1_final_finish_mac(SSL_CONNECTION * s, const char * str, size_t slen, unsigned char * p);

c_proto int tls1_generate_master_secret(SSL_CONNECTION * s, unsigned char * out, unsigned char * p, size_t len, size_t * secret_size);

c_proto int tls13_setup_key_block(SSL_CONNECTION * s);

c_proto size_t tls13_final_finish_mac(SSL_CONNECTION * s, const char * str, size_t slen, unsigned char * p);

c_proto int tls13_change_cipher_state(SSL_CONNECTION * s, int which);

c_proto int tls13_generate_master_secret(SSL_CONNECTION * s, unsigned char * out, unsigned char * prev, size_t prevlen, size_t * secret_size);

c_proto int tls1_export_keying_material(SSL_CONNECTION * s, unsigned char * out, size_t olen, const char * label, size_t llen, const unsigned char * p, size_t plen, int use_context);

c_proto int tls13_export_keying_material(SSL_CONNECTION * s, unsigned char * out, size_t olen, const char * label, size_t llen, const unsigned char * context, size_t contextlen, int use_context);

c_proto int tls1_alert_code(int code);

c_proto int tls13_alert_code(int code);

c_proto struct ssl_connection_st * ossl_quic_obj_get0_handshake_layer(QUIC_OBJ * obj);

c_proto static int dtls1_handshake_write(SSL_CONNECTION * s);

c_global static const size_t dtls1_link_min_mtu = 256;

c_proto static OSSL_TIME dtls_listener_get_time_direct(DTLS_LISTENER * dl);

c_global const SSL3_ENC_METHOD DTLSv1_enc_data = {
  tls1_setup_key_block, tls1_generate_master_secret, tls1_change_cipher_state, tls1_final_finish_mac, "client finished", 15, "server finished", 15,
  tls1_alert_code, tls1_export_keying_material, 8, dtls1_set_handshake_header, dtls1_close_construct_packet, dtls1_handshake_write
};

c_global const SSL3_ENC_METHOD DTLSv1_2_enc_data = {
  tls1_setup_key_block, tls1_generate_master_secret, tls1_change_cipher_state, tls1_final_finish_mac, "client finished", 15, "server finished", 15,
  tls1_alert_code, tls1_export_keying_material, 8 | 2 | 4 | 16, dtls1_set_handshake_header, dtls1_close_construct_packet, dtls1_handshake_write
};

c_global const SSL3_ENC_METHOD DTLSv1_3_enc_data = {
  tls13_setup_key_block, tls13_generate_master_secret, tls13_change_cipher_state, tls13_final_finish_mac, "client finished", 15, "server finished", 15,
  tls13_alert_code, tls13_export_keying_material, 8 | 2 | 4, dtls1_set_handshake_header, dtls1_close_construct_packet, dtls1_handshake_write
};

c_fn OSSL_TIME dtls1_default_timeout(void) {
  return ossl_ticks2time((60 * 60 * 2) * ((uint64_t)1000000000));
}

c_fn int dtls1_new(SSL * ssl) {
  DTLS1_STATE * d1;
  SSL_CONNECTION * s = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (s == ((void *)0))
    return 0;
  if (!DTLS_RECORD_LAYER_new(&s->rlayer)) {
    return 0;
  }
  if (!ssl3_new(ssl))
    return 0;
  if ((d1 = CRYPTO_zalloc((sizeof((*d1))), "ssl/d1_lib.c", 101)) == ((void *)0)) {
    ssl3_free(ssl);
    return 0;
  }
  d1->hello_verify_request = SSL_HVR_NONE;
  s->d1 = d1;
  if (!ssl->method->ssl_clear(ssl))
    return 0;
  return 1;
}

c_fn static void dtls1_clear_queues(SSL_CONNECTION * s) {
  dtls1_clear_received_buffer(s);
  dtls1_clear_sent_buffer(s, 0);
  ossl_list_record_number_elem_free(&s->d1->ack_rec_num);
}

c_fn void dtls1_clear_received_buffer(SSL_CONNECTION * s) {
  pitem * item = ((void *)0);
  hm_fragment * frag = ((void *)0);
  pqueue * rcvd_messages = &s->d1->rcvd_messages;
  while ((item = pqueue_pop(rcvd_messages)) != ((void *)0)) {
    frag = (hm_fragment *)item->data;
    dtls1_hm_fragment_free(frag);
    pitem_free(item);
  }
  s->d1->has_change_cipher_spec = 0;
}

c_fn void dtls13_hellos_done(SSL_CONNECTION * s) {
  s->dtls13_process_hello = 1;
  dtls1_clear_received_buffer(s);
  if (s->rlayer.rrlmethod->set_plain_alerts != ((void *)0))
    s->rlayer.rrlmethod->set_plain_alerts(s->rlayer.rrl, 1);
}

c_fn void ossl_list_record_number_elem_free(OSSL_LIST_record_number * p_list) {
  DTLS1_RECORD_NUMBER * p_elem;
  DTLS1_RECORD_NUMBER * p_elem_next = ((void *)0);
  if (p_list != ((void *)0))
    p_elem_next = ossl_list_record_number_head(p_list);
  while ((p_elem = p_elem_next) != ((void *)0)) {
    p_elem_next = ossl_list_record_number_next(p_elem_next);
    ossl_list_record_number_remove(p_list, p_elem);
    CRYPTO_free(p_elem, "ssl/d1_lib.c", 162);
  }
}

c_fn DTLS1_RECORD_NUMBER * dtls1_record_number_new(uint64_t epoch, uint64_t seqnum, size_t frag_off, size_t frag_len) {
  DTLS1_RECORD_NUMBER * recnum = CRYPTO_zalloc((sizeof((*recnum))), "ssl/d1_lib.c", 169);
  if (recnum != ((void *)0)) {
    recnum->epoch = epoch;
    recnum->seqnum = seqnum;
    recnum->frag_off = frag_off;
    recnum->frag_len = frag_len;
  }
  return recnum;
}

c_fn void dtls1_acknowledge_sent_buffer(SSL_CONNECTION * s, uint64_t before_epoch) {
  pitem * item = ((void *)0);
  piterator iter = pqueue_iterator(&s->d1->sent_messages);
  while ((item = pqueue_next(&iter)) != ((void *)0)) {
    dtls_sent_msg * sent_msg = (dtls_sent_msg *)item->data;
    DTLS1_RECORD_NUMBER * recnum;
    DTLS1_RECORD_NUMBER * recnum_next = ossl_list_record_number_head(&sent_msg->rec_nums);
    while ((recnum = recnum_next) != ((void *)0)) {
      recnum_next = ossl_list_record_number_next(recnum_next);
      if (recnum->epoch < before_epoch) {
        ossl_list_record_number_remove(&sent_msg->rec_nums, recnum);
        CRYPTO_free(recnum, "ssl/d1_lib.c", 196);
      }
    }
  }
}

c_fn static int dtls1_wrl_has_other_owner(const OSSL_RECORD_LAYER * wrl, pqueue * queue1, pqueue * queue2) {
  piterator iter;
  pitem * item;
  iter = pqueue_iterator(queue1);
  while ((item = pqueue_next(&iter)) != ((void *)0)) {
    dtls_sent_msg * msg = (dtls_sent_msg *)item->data;
    if (msg->saved_retransmit_state.wrl == wrl)
      return 1;
  }
  iter = pqueue_iterator(queue2);
  while ((item = pqueue_next(&iter)) != ((void *)0)) {
    dtls_sent_msg * msg = (dtls_sent_msg *)item->data;
    if (msg->saved_retransmit_state.wrl == wrl)
      return 1;
  }
  return 0;
}

c_fn void dtls1_clear_sent_buffer(SSL_CONNECTION * s, int keep_unacked_msgs) {
  pitem * item = ((void *)0);
  pqueue remaining_sent_messages_buf = { ((void *)0), 0 };
  pqueue * remaining_sent_messages = &remaining_sent_messages_buf;
  pqueue * sent_messages = &s->d1->sent_messages;
  while ((item = pqueue_pop(sent_messages)) != ((void *)0)) {
    dtls_sent_msg * sent_msg = (dtls_sent_msg *)item->data;
    unsigned char record_type = sent_msg->msg_info.record_type;
    if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && !ossl_list_record_number_is_empty(&sent_msg->rec_nums) && keep_unacked_msgs) {
      pqueue_insert(remaining_sent_messages, item);
      continue;
    }
    if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || record_type == 20 || record_type == 22) && sent_msg->saved_retransmit_state.wrlmethod != ((void *)0) && s->rlayer.wrl != sent_msg->saved_retransmit_state.wrl && !dtls1_wrl_has_other_owner(sent_msg->saved_retransmit_state.wrl, sent_messages, remaining_sent_messages)) {
      sent_msg->saved_retransmit_state.wrlmethod->free(sent_msg->saved_retransmit_state.wrl);
    }
    dtls1_sent_msg_free(sent_msg);
    pitem_free(item);
  }
  if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071))
    while ((item = pqueue_pop(remaining_sent_messages)) != ((void *)0))
      pqueue_insert(&s->d1->sent_messages, item);
}

c_fn static int dtls1_retire_sent_certificate_request_messages(SSL_CONNECTION * s) {
  pitem * item = ((void *)0);
  pqueue remaining_sent_messages_buf = { ((void *)0), 0 };
  pqueue * remaining_sent_messages = &remaining_sent_messages_buf;
  pqueue * sent_messages = &s->d1->sent_messages;
  int retired = 0;
  while ((item = pqueue_pop(sent_messages)) != ((void *)0)) {
    dtls_sent_msg * sent_msg = (dtls_sent_msg *)item->data;
    if (sent_msg->msg_info.msg_type != 13) {
      pqueue_insert(remaining_sent_messages, item);
      continue;
    }
    if (sent_msg->saved_retransmit_state.wrlmethod != ((void *)0) && s->rlayer.wrl != sent_msg->saved_retransmit_state.wrl && !dtls1_wrl_has_other_owner(sent_msg->saved_retransmit_state.wrl, sent_messages, remaining_sent_messages))
      sent_msg->saved_retransmit_state.wrlmethod->free(sent_msg->saved_retransmit_state.wrl);
    dtls1_sent_msg_free(sent_msg);
    pitem_free(item);
    retired = 1;
  }
  while ((item = pqueue_pop(remaining_sent_messages)) != ((void *)0))
    pqueue_insert(sent_messages, item);
  return retired;
}

c_fn void dtls1_clear_current_wrl_from_sent_buffer(SSL_CONNECTION * s) {
  pitem * item;
  piterator iter = pqueue_iterator(&s->d1->sent_messages);
  while ((item = pqueue_next(&iter)) != ((void *)0)) {
    dtls_sent_msg * sent_msg = (dtls_sent_msg *)item->data;
    if (sent_msg->saved_retransmit_state.wrl == s->rlayer.wrl) {
      sent_msg->saved_retransmit_state.wrl = ((void *)0);
      sent_msg->saved_retransmit_state.wrlmethod = ((void *)0);
    }
  }
}

c_fn int dtls1_sent_buffer_uses_current_wrl(SSL_CONNECTION * s) {
  pitem * item;
  piterator iter = pqueue_iterator(&s->d1->sent_messages);
  while ((item = pqueue_next(&iter)) != ((void *)0)) {
    dtls_sent_msg * sent_msg = (dtls_sent_msg *)item->data;
    if (sent_msg->saved_retransmit_state.wrl == s->rlayer.wrl)
      return 1;
  }
  return 0;
}

c_fn int dtls_any_sent_messages_are_missing_acknowledge(SSL_CONNECTION * s) {
  pitem * item;
  piterator iter = pqueue_iterator(&s->d1->sent_messages);
  while ((item = pqueue_next(&iter)) != ((void *)0)) {
    dtls_sent_msg * msg = (dtls_sent_msg *)item->data;
    if (!ossl_list_record_number_is_empty(&msg->rec_nums))
      return 1;
  }
  return 0;
}

c_fn int dtls_has_unacked_key_update(SSL_CONNECTION * s) {
  pitem * item;
  piterator iter = pqueue_iterator(&s->d1->sent_messages);
  while ((item = pqueue_next(&iter)) != ((void *)0)) {
    dtls_sent_msg * msg = (dtls_sent_msg *)item->data;
    if (msg->msg_info.msg_type == 24 && !ossl_list_record_number_is_empty(&msg->rec_nums))
      return 1;
  }
  return 0;
}

c_fn void dtls1_free(SSL * ssl) {
  SSL_CONNECTION * s;
  if (((ssl) != ((void *)0) && (ssl)->type == 1)) {
    ossl_dtls_listener_free(ssl);
    return;
  }
  s = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (s == ((void *)0))
    return;
  if (s->d1 != ((void *)0) && s->d1->listener != ((void *)0))
    ossl_dtls_listener_unregister_established_conn(s->d1->listener, &s->d1->peer_addr);
  if (s->d1 != ((void *)0))
    dtls1_clear_queues(s);
  if (s->d1 != ((void *)0)) {
    DTLS_RX * rx = s->d1->rx;
    if (s->listener_rx == rx)
      s->listener_rx = ((void *)0);
    ossl_dtls_rx_free(rx);
    if (s->d1->listener != ((void *)0))
      SSL_free(s->d1->listener);
  }
  DTLS_RECORD_LAYER_free(&s->rlayer);
  ssl3_free(ssl);
  CRYPTO_free(s->d1, "ssl/d1_lib.c", 449);
  s->d1 = ((void *)0);
}

c_fn int dtls1_clear(SSL * ssl) {
  size_t mtu;
  size_t link_mtu;
  SSL_CONNECTION * s;
  if (((ssl) != ((void *)0) && (ssl)->type == 1))
    return 1;
  s = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (s == ((void *)0))
    return 0;
  DTLS_RECORD_LAYER_clear(&s->rlayer);
  if (s->d1) {
    DTLS_timer_cb timer_cb = s->d1->timer_cb;
    BIO_ADDR peer_addr = s->d1->peer_addr;
    DTLS_RX * rx = s->d1->rx;
    SSL * listener = s->d1->listener;
    OSSL_TIME created_at = s->d1->created_at;
    unsigned int req_blocking_mode = s->d1->req_blocking_mode;
    mtu = s->d1->mtu;
    link_mtu = s->d1->link_mtu;
    dtls1_clear_queues(s);
    memset(s->d1, 0, (sizeof((*s->d1))));
    s->d1->timer_cb = timer_cb;
    s->d1->peer_addr = peer_addr;
    s->d1->rx = rx;
    s->d1->listener = listener;
    s->d1->req_blocking_mode = req_blocking_mode;
    s->d1->created_at = created_at;
    if (SSL_get_options(ssl) & ((uint64_t)1 << (uint64_t)12)) {
      s->d1->mtu = mtu;
      s->d1->link_mtu = link_mtu;
    }
  }
  if (!ssl3_clear(ssl))
    return 0;
  if (ssl->method->version == 131071)
    s->version = 65276;
  else
    if (s->options & ((uint64_t)1 << (uint64_t)15))
      s->client_version = s->version = 256;
    else
      s->version = ssl->method->version;
  return 1;
}

c_fn long dtls1_ctrl(SSL * ssl, int cmd, long larg, void * parg) {
  int ret = 0;
  OSSL_TIME t;
  SSL_CONNECTION * s;
  if (((ssl) != ((void *)0) && (ssl)->type == 1))
    return 0;
  s = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (s == ((void *)0))
    return 0;
  switch (cmd) {
  case 73:
    if (dtls1_get_timeout(s, &t)) {
      *(struct timeval *)parg = ossl_time_to_timeval(t);
      ret = 1;
    }
  break;
  case 74:
    ret = dtls1_handle_timeout(s);
  break;
  case 120:
    if (larg < (long)dtls1_link_min_mtu)
      return 0;
  s->d1->link_mtu = larg;
  return 1;
  case 121:
    return (long)dtls1_link_min_mtu;
  case 17:
    if (larg < (long)dtls1_link_min_mtu - 48)
      return 0;
  s->d1->mtu = larg;
  return larg;
  default:
    ret = ssl3_ctrl(ssl, cmd, larg, parg);
  break;
  }
  return ret;
}

c_fn static void dtls1_bio_set_next_timeout(BIO * bio, const DTLS1_STATE * d1) {
  struct timeval tv = ossl_time_to_timeval(d1->next_timeout);
  BIO_ctrl(bio, 45, 0, &tv);
}

c_fn void dtls1_start_timer(SSL_CONNECTION * s) {
  OSSL_TIME duration;
  SSL * ssl = (&(s)->ssl);
  if (ossl_time_is_zero(s->d1->next_timeout)) {
    if (s->d1->timer_cb != ((void *)0))
      s->d1->timeout_duration_us = s->d1->timer_cb(ssl, 0);
    else
      s->d1->timeout_duration_us = 1000000;
  }
  duration = ossl_ticks2time((s->d1->timeout_duration_us) * ((((uint64_t)1000000000) / 1000) / 1000));
  s->d1->next_timeout = ossl_time_add(ossl_time_now(), duration);
  dtls1_bio_set_next_timeout(SSL_get_rbio(ssl), s->d1);
}

c_fn int dtls1_get_timeout(const SSL_CONNECTION * s, OSSL_TIME * timeleft) {
  OSSL_TIME timenow;
  if (ossl_time_is_zero(s->d1->next_timeout))
    return 0;
  timenow = ossl_time_now();
  *timeleft = ossl_time_subtract(s->d1->next_timeout, timenow);
  if (ossl_time_compare(*timeleft, ossl_ticks2time((15) * (((uint64_t)1000000000) / 1000))) <= 0)
    *timeleft = ossl_time_zero();
  return 1;
}

c_fn int dtls1_is_timer_expired(SSL_CONNECTION * s) {
  OSSL_TIME timeleft;
  if (!dtls1_get_timeout(s, &timeleft))
    return 0;
  if (!ossl_time_is_zero(timeleft))
    return 0;
  return 1;
}

c_fn static void dtls1_double_timeout(SSL_CONNECTION * s) {
  s->d1->timeout_duration_us *= 2;
  if (s->d1->timeout_duration_us > 60000000)
    s->d1->timeout_duration_us = 60000000;
}

c_fn void dtls1_stop_timer(SSL_CONNECTION * s) {
  s->d1->timeout_num_alerts = 0;
  s->d1->next_timeout = ossl_time_zero();
  s->d1->timeout_duration_us = 1000000;
  dtls1_bio_set_next_timeout(s->rbio, s->d1);
  dtls1_clear_sent_buffer(s, 0);
}

c_fn int dtls1_stop_timer_for_read_flight(SSL_CONNECTION * s) {
  if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && s->statem.hand_state == TLS_ST_SR_FINISHED && s->post_handshake_auth == SSL_PHA_REQUESTED) {
    dtls1_retire_sent_certificate_request_messages(s);
    if (dtls_any_sent_messages_are_missing_acknowledge(s)) {
      dtls1_clear_sent_buffer(s, 1);
      return dtls1_check_deferred_write_key(s);
    }
  }
  if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && (s->statem.hand_state == TLS_ST_SR_KEY_UPDATE || s->statem.hand_state == TLS_ST_CR_KEY_UPDATE || s->statem.hand_state == TLS_ST_CR_SESSION_TICKET || (s->statem.hand_state == TLS_ST_CR_CERT_REQ && s->post_handshake_auth == SSL_PHA_REQUESTED)) && dtls_any_sent_messages_are_missing_acknowledge(s)) {
    dtls1_clear_sent_buffer(s, 1);
    return dtls1_check_deferred_write_key(s);
  }
  dtls1_stop_timer(s);
  return dtls1_check_deferred_write_key(s);
}

c_fn int dtls1_check_timeout_num(SSL_CONNECTION * s) {
  size_t mtu;
  SSL * ssl = (&(s)->ssl);
  s->d1->timeout_num_alerts++;
  if (s->d1->timeout_num_alerts > 2 && !(SSL_get_options(ssl) & ((uint64_t)1 << (uint64_t)12))) {
    mtu = BIO_ctrl(SSL_get_wbio(ssl), 47, 0, ((void *)0));
    if (mtu < s->d1->mtu)
      s->d1->mtu = mtu;
  }
  if (s->d1->timeout_num_alerts > 12) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 757, __func__), ossl_statem_fatal)((s), (-1), (312), ((void *)0));
    return -1;
  }
  return 0;
}

c_fn int dtls1_handle_timeout(SSL_CONNECTION * s) {
  if (!dtls1_is_timer_expired(s)) {
    return 0;
  }
  if (s->d1->timer_cb != ((void *)0))
    s->d1->timeout_duration_us = s->d1->timer_cb(((s)->user_ssl), s->d1->timeout_duration_us);
  else
    dtls1_double_timeout(s);
  if (dtls1_check_timeout_num(s) < 0) {
    dtls1_stop_timer(s);
    return -1;
  }
  dtls1_start_timer(s);
  if (s->statem.state == MSG_FLOW_WRITING && s->statem.write_state != WRITE_STATE_TRANSITION)
    return 0;
  return dtls1_retransmit_sent_messages(s);
}

c_fn int DTLSv1_listen(SSL * ssl, BIO_ADDR * client) {
  int next;
  int n;
  int ret = 0;
  unsigned char cookie[255];
  unsigned char seq[8];
  const unsigned char * data;
  unsigned char * buf = ((void *)0);
  unsigned char * wbuf;
  size_t fragoff;
  size_t fraglen;
  size_t msglen;
  uint64_t record_sequence = 0;
  unsigned int rectype;
  unsigned int versmajor;
  unsigned int versminor;
  unsigned int msgseq;
  unsigned int msgtype;
  unsigned int clientvers;
  unsigned int cookielen;
  BIO * rbio;
  BIO * wbio;
  BIO_ADDR * tmpclient = ((void *)0);
  PACKET pkt;
  PACKET msgpkt;
  PACKET msgpayload;
  PACKET session;
  PACKET cookiepkt;
  SSL_CONNECTION * s = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (s == ((void *)0))
    return -1;
  if (s->handshake_func == ((void *)0)) {
    SSL_set_accept_state(ssl);
  }
  if (!SSL_clear(ssl))
    return -1;
  ERR_clear_error();
  rbio = SSL_get_rbio(ssl);
  wbio = SSL_get_wbio(ssl);
  if (!rbio || !wbio) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 846, __func__), ERR_set_error)((20), (128), ((void *)0));
    return -1;
  }
  if ((s->version & 65280) != (65279 & 65280)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 858, __func__), ERR_set_error)((20), (259), ((void *)0));
    return -1;
  }
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    int min_version = s->min_proto_version;
    int max_version = s->max_proto_version;
    if (min_version == 65276 && (max_version == 0 || max_version == 65276)) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 883, __func__), ERR_set_error)((20), (259), ((void *)0));
      return -1;
    }
    if (max_version == 0 || ((((max_version) == 256) ? 65280 : (max_version)) <= (((65276) == 256) ? 65280 : (65276)))) {
      if (!SSL_ctrl(ssl, 124, 65277, ((void *)0))) {
        (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 890, __func__), ERR_set_error)((20), (259), ((void *)0));
        return -1;
      }
    }
  }
  buf = CRYPTO_malloc(13 + 16384, "ssl/d1_lib.c", 896);
  if (buf == ((void *)0))
    return -1;
  wbuf = CRYPTO_malloc(13 + 16384, "ssl/d1_lib.c", 899);
  if (wbuf == ((void *)0)) {
    CRYPTO_free(buf, "ssl/d1_lib.c", 901);
    return -1;
  }
  do {
    (*__errno_location()) = 0;
    n = BIO_read(rbio, buf, 16384 + 13);
    if (n <= 0) {
      if (BIO_test_flags(rbio, 8)) {
        goto end;
      }
      ret = -1;
      goto end;
    }
    if (!PACKET_buf_init(&pkt, buf, n)) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 920, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      ret = -1;
      goto end;
    }
    if (n < 13) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 936, __func__), ERR_set_error)((20), (298), ((void *)0));
      goto end;
    }
    if (!PACKET_get_1(&pkt, &rectype) || !PACKET_get_1(&pkt, &versmajor) || !PACKET_get_1(&pkt, &versminor)) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 944, __func__), ERR_set_error)((20), (159), ((void *)0));
      goto end;
    }
    if (s->msg_callback)
      s->msg_callback(0, (versmajor << 8) | versminor, 256, buf, 13, ssl, s->msg_callback_arg);
    if (rectype != 22) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 953, __func__), ERR_set_error)((20), (244), ((void *)0));
      goto end;
    }
    if (versmajor != 254) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 962, __func__), ERR_set_error)((20), (116), ((void *)0));
      goto end;
    }
    if (!PACKET_copy_bytes(&pkt, seq, 8) || !PACKET_get_length_prefixed_2(&pkt, &msgpkt)) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 969, __func__), ERR_set_error)((20), (159), ((void *)0));
      goto end;
    }
    if (seq[0] != 0 || seq[1] != 0) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 979, __func__), ERR_set_error)((20), (244), ((void *)0));
      goto end;
    }
    record_sequence = ((uint64_t)seq[2]) << 40;
    record_sequence |= ((uint64_t)seq[3]) << 32;
    record_sequence |= ((uint64_t)seq[4]) << 24;
    record_sequence |= ((uint64_t)seq[5]) << 16;
    record_sequence |= ((uint64_t)seq[6]) << 8;
    record_sequence |= ((uint64_t)seq[7]);
    data = PACKET_data(&msgpkt);
    if (!PACKET_get_1(&msgpkt, &msgtype) || !PACKET_get_net_3_len(&msgpkt, &msglen) || !PACKET_get_net_2(&msgpkt, &msgseq) || !PACKET_get_net_3_len(&msgpkt, &fragoff) || !PACKET_get_net_3_len(&msgpkt, &fraglen) || !PACKET_get_sub_packet(&msgpkt, &msgpayload, fraglen) || PACKET_remaining(&msgpkt) != 0) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 1000, __func__), ERR_set_error)((20), (159), ((void *)0));
      goto end;
    }
    if (msgtype != 1) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 1005, __func__), ERR_set_error)((20), (244), ((void *)0));
      goto end;
    }
    if (msgseq > 1) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 1011, __func__), ERR_set_error)((20), (402), ((void *)0));
      goto end;
    }
    if (fragoff != 0 || fraglen > msglen) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 1024, __func__), ERR_set_error)((20), (401), ((void *)0));
      goto end;
    }
    if (s->msg_callback)
      s->msg_callback(0, s->version, 22, data, fraglen + 12, ssl, s->msg_callback_arg);
    if (!PACKET_get_net_2(&msgpayload, &clientvers)) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 1034, __func__), ERR_set_error)((20), (159), ((void *)0));
      goto end;
    }
    if (((((clientvers) == 256) ? 65280 : (clientvers)) > ((((unsigned int)ssl->method->version) == 256) ? 65280 : ((unsigned int)ssl->method->version))) && ssl->method->version != 131071) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 1042, __func__), ERR_set_error)((20), (267), ((void *)0));
      goto end;
    }
    if (!PACKET_forward(&msgpayload, 32) || !PACKET_get_length_prefixed_1(&msgpayload, &session) || !PACKET_get_length_prefixed_1(&msgpayload, &cookiepkt)) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 1053, __func__), ERR_set_error)((20), (159), ((void *)0));
      goto end;
    }
    if (PACKET_remaining(&cookiepkt) == 0) {
      next = 1;
    } else {
      if (ssl->ctx->app_verify_cookie_cb == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 1068, __func__), ERR_set_error)((20), (403), ((void *)0));
        ret = -1;
        goto end;
      }
      if (ssl->ctx->app_verify_cookie_cb(ssl, PACKET_data(&cookiepkt), (unsigned int)PACKET_remaining(&cookiepkt)) == 0) {
        next = 1;
      } else {
        next = 2;
      }
    }
    if (next == 1) {
      WPACKET wpkt;
      unsigned int version;
      size_t wreclen;
      if (ssl->ctx->app_gen_cookie_cb == ((void *)0) || ssl->ctx->app_gen_cookie_cb(ssl, cookie, &cookielen) == 0 || cookielen > 255) {
        (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 1100, __func__), ERR_set_error)((20), (400), ((void *)0));
        ret = -1;
        goto end;
      }
      version = (ssl->method->version == 131071) ? 65279 : s->version;
      if (!WPACKET_init_static_len(&wpkt, wbuf, ssl_get_max_send_fragment(s) + 13, 0) || !WPACKET_put_bytes__((&wpkt), (22), 1) || !WPACKET_put_bytes__((&wpkt), (version), 2) || !WPACKET_memcpy(&wpkt, seq, 8) || !WPACKET_start_sub_packet_len__((&wpkt), 2) || !WPACKET_put_bytes__((&wpkt), (3), 1) || !WPACKET_put_bytes__((&wpkt), (0), 3) || !WPACKET_put_bytes__((&wpkt), (0), 2) || !WPACKET_put_bytes__((&wpkt), (0), 3) || !WPACKET_start_sub_packet_len__((&wpkt), 3) || !dtls_raw_hello_verify_request(&wpkt, cookie, cookielen) || !WPACKET_close(&wpkt) || !WPACKET_close(&wpkt) || !WPACKET_get_total_written(&wpkt, &wreclen) || !WPACKET_finish(&wpkt)) {
        (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 1164, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        WPACKET_cleanup(&wpkt);
        ret = -1;
        goto end;
      }
      memcpy(&wbuf[13 + 1], &wbuf[13 + 12 - 3], 3);
      if (s->msg_callback) {
        s->msg_callback(1, (int)version, 256, wbuf, 13, ssl, s->msg_callback_arg);
        s->msg_callback(1, (int)version, 22, wbuf + 13, wreclen - 13, ssl, s->msg_callback_arg);
      }
      if ((tmpclient = BIO_ADDR_new()) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 1195, __func__), ERR_set_error)((20), ((32 | (2 << 18L))), ((void *)0));
        goto end;
      }
      if ((int)BIO_ctrl(rbio, 46, 0, (char *)(tmpclient)) > 0) {
        (void)(int)BIO_ctrl(wbio, 44, 0, (char *)(tmpclient));
      }
      BIO_ADDR_free(tmpclient);
      tmpclient = ((void *)0);
      if (BIO_write(wbio, wbuf, (int)wreclen) < (int)wreclen) {
        if (BIO_test_flags(wbio, 8)) {
          goto end;
        }
        ret = -1;
        goto end;
      }
      if ((int)BIO_ctrl(wbio, 11, 0, ((void *)0)) <= 0) {
        if (BIO_test_flags(wbio, 8)) {
          goto end;
        }
        ret = -1;
        goto end;
      }
    }
  } while (next != 2);
  s->d1->handshake_read_seq = 1;
  s->d1->handshake_write_seq = 1;
  s->d1->next_handshake_write_seq = 1;
  if (s->rlayer.wrlmethod->set_sequence == ((void *)0) || !s->rlayer.wrlmethod->set_sequence(s->rlayer.wrl, record_sequence)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 1245, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    ret = -1;
    goto end;
  }
  SSL_set_options(ssl, ((uint64_t)1 << (uint64_t)13));
  ossl_statem_set_hello_verify_done(s);
  if ((int)BIO_ctrl(rbio, 46, 0, (char *)(client)) <= 0)
    BIO_ADDR_clear(client);
  if (BIO_write(s->rlayer.rrlnext, buf, n) != n) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 1270, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    ret = -1;
    goto end;
  }
  if (!ssl_set_new_record_layer(s, 131071, 0, 0, ((void *)0), 0, ((void *)0), ((void *)0), 0, ((void *)0), 0, ((void *)0), 0, ((void *)0), ((void *)0), 0, 0, ((void *)0), ((void *)0), ((void *)0))) {
    ret = -1;
    goto end;
  }
  ret = 1;
  end:
  BIO_ADDR_free(tmpclient);
  CRYPTO_free(buf, "ssl/d1_lib.c", 1292);
  CRYPTO_free(wbuf, "ssl/d1_lib.c", 1293);
  return ret;
}

c_fn static int dtls1_handshake_write(SSL_CONNECTION * s) {
  return dtls1_do_write(s, 22);
}

c_fn int dtls1_shutdown(SSL * s) {
  int ret;
  ret = ssl3_shutdown(s);
  return ret;
}

c_fn int dtls1_query_mtu(SSL_CONNECTION * s) {
  SSL * ssl = (&(s)->ssl);
  if (s->d1->link_mtu) {
    s->d1->mtu = s->d1->link_mtu - (unsigned int)BIO_ctrl((SSL_get_wbio(ssl)), 49, 0, ((void *)0));
    s->d1->link_mtu = 0;
  }
  if (s->d1->mtu < dtls1_min_mtu(s)) {
    if (!(SSL_get_options(ssl) & ((uint64_t)1 << (uint64_t)12))) {
      s->d1->mtu = BIO_ctrl(SSL_get_wbio(ssl), 40, 0, ((void *)0));
      if (s->d1->mtu < dtls1_min_mtu(s)) {
        s->d1->mtu = dtls1_min_mtu(s);
        BIO_ctrl(SSL_get_wbio(ssl), 42, (long)s->d1->mtu, ((void *)0));
      }
    } else
      return 0;
  }
  return 1;
}

c_fn size_t dtls1_min_mtu(SSL_CONNECTION * s) {
  SSL * ssl = (&(s)->ssl);
  return dtls1_link_min_mtu - (unsigned int)BIO_ctrl((SSL_get_wbio(ssl)), 49, 0, ((void *)0));
}

c_fn size_t DTLS_get_data_mtu(const SSL * ssl) {
  size_t mac_overhead;
  size_t int_overhead;
  size_t blocksize;
  size_t ext_overhead;
  size_t rechdrlen = 0;
  const SSL_CIPHER * ciph = SSL_get_current_cipher(ssl);
  size_t mtu;
  const SSL_CONNECTION * s = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (const SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (s == ((void *)0))
    return 0;
  mtu = s->d1->mtu;
  if (ciph == ((void *)0))
    return 0;
  if (!ssl_cipher_get_overhead(ciph, SSL_version(ssl), &mac_overhead, &int_overhead, &blocksize, &ext_overhead))
    return 0;
  if ((s->s3.flags & 256))
    ext_overhead += mac_overhead;
  else
    int_overhead += mac_overhead;
  if (SSL_version(ssl) == 65276) {
    switch (SSL_get_state(ssl)) {
    case TLS_ST_BEFORE:
    case DTLS_ST_CR_HELLO_VERIFY_REQUEST:
    case TLS_ST_CR_SRVR_HELLO:
    case TLS_ST_CW_CLNT_HELLO:
    case TLS_ST_CW_COMP_CERT:
    case TLS_ST_CW_KEY_EXCH:
    case TLS_ST_SW_HELLO_REQ:
    case TLS_ST_SR_CLNT_HELLO:
    case DTLS_ST_SW_HELLO_VERIFY_REQUEST:
    case TLS_ST_SW_SRVR_HELLO:
    case TLS_ST_CR_HELLO_REQ:
      rechdrlen = 13;
    break;
    default:
      rechdrlen = 5;
    break;
    }
    int_overhead++;
  } else {
    rechdrlen = 13;
  }
  if (ext_overhead + rechdrlen >= mtu)
    return 0;
  mtu -= ext_overhead + rechdrlen;
  if (blocksize)
    mtu -= (mtu % blocksize);
  if (int_overhead >= mtu)
    return 0;
  mtu -= int_overhead;
  return mtu;
}

c_fn void DTLS_set_timer_cb(SSL * ssl, DTLS_timer_cb cb) {
  SSL_CONNECTION * s = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (s == ((void *)0))
    return;
  s->d1->timer_cb = cb;
}

c_fn static void dtls_listener_connection_free(SSL * ssl) {
  SSL_CONNECTION * sc;
  if (ssl == ((void *)0))
    return;
  sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc != ((void *)0) && sc->d1 != ((void *)0)) {
    sc->d1->listener = ((void *)0);
  }
  SSL_free(ssl);
}

c_fn static SSL * dtls_listener_create_conn_ssl(DTLS_LISTENER * dl, const BIO_ADDR * peer) {
  SSL * ssl = ((void *)0);
  SSL_CONNECTION * sc = ((void *)0);
  BIO * wbio = ((void *)0);
  ssl = SSL_new(dl->ssl.ctx);
  if (ssl == ((void *)0))
    goto err;
  sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (sc == ((void *)0) || sc->d1 == ((void *)0))
    goto err;
  SSL_set_accept_state(ssl);
  sc->d1->rx = ossl_dtls_rx_new(dl->demux);
  if (sc->d1->rx == ((void *)0))
    goto err;
  sc->listener_rx = sc->d1->rx;
  if (sc->rlayer.rrlmethod != ((void *)0) && sc->rlayer.rrl != ((void *)0) && sc->rlayer.rrlmethod->set_use_urxe != ((void *)0))
    sc->rlayer.rrlmethod->set_use_urxe(sc->rlayer.rrl, 1);
  sc->d1->listener = &dl->ssl;
  sc->d1->created_at = dtls_listener_get_time_direct(dl);
  wbio = dl->net_wbio;
  if (wbio == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 1558, __func__), ERR_set_error)((20), (128), ((void *)0));
    goto err;
  }
  if (!BIO_up_ref(wbio))
    goto err;
  SSL_set0_rbio(ssl, ((void *)0));
  SSL_set0_wbio(ssl, wbio);
  wbio = ((void *)0);
  if (!SSL_set1_initial_peer_addr(ssl, peer))
    goto err;
  if (dl->require_hvr_cookie || dl->require_hrr_cookie)
    SSL_set_options(ssl, ((uint64_t)1 << (uint64_t)13));
  return ssl;
  err:
  dtls_listener_connection_free(ssl);
  return ((void *)0);
}

c_fn static void dtls_listener_signal_notifier(DTLS_LISTENER * dl) {
  if (dl->have_notifier && dl->cur_blocking_waiters > 0 && !dl->signalled_notifier) {
    ossl_rio_notifier_signal(&dl->notifier);
    dl->signalled_notifier = 1;
  }
}

c_fn static void dtls_listener_packet_handler(DGRAM_URXE * urxe, void * arg) {
  DTLS_LISTENER * dl = arg;
  SSL * conn_ssl = ((void *)0);
  SSL_CONNECTION * sc = ((void *)0);
  int pending = 0;
  ossl_crypto_mutex_lock(dl->mutex);
  if (dl->established_conns != ((void *)0))
    conn_ssl = ossl_dgram_conn_lookup_find(dl->established_conns, urxe);
  if (conn_ssl == ((void *)0)) {
    conn_ssl = ossl_dgram_conn_lookup_find(dl->pending_conns, urxe);
    pending = 1;
  }
  if (conn_ssl == ((void *)0)) {
    if (ossl_dgram_conn_lookup_num_items(dl->pending_conns) + (size_t)sk_SSL_num(dl->incoming_connections) >= dl->max_pending_conns)
      goto release;
    conn_ssl = dtls_listener_create_conn_ssl(dl, &urxe->peer);
    if (conn_ssl == ((void *)0))
      goto release;
    if (!ossl_dgram_conn_lookup_register(dl->pending_conns, urxe, conn_ssl)) {
      dtls_listener_connection_free(conn_ssl);
      goto release;
    }
    if (dl->ssl.ctx->new_pending_conn_cb != ((void *)0)) {
      int keep;
      sc = ((conn_ssl) == ((void *)0) ? ((void *)0) : ((conn_ssl)->type == 0 ? (SSL_CONNECTION *)(conn_ssl) : ((void *)0)));
      if (sc == ((void *)0) || sc->d1 == ((void *)0)) {
        ossl_dgram_conn_lookup_unregister(dl->pending_conns, &urxe->peer);
        dtls_listener_connection_free(conn_ssl);
        goto release;
      }
      sc->listener_being_driven = 1;
      ossl_crypto_mutex_unlock(dl->mutex);
      keep = dl->ssl.ctx->new_pending_conn_cb(dl->ssl.ctx, conn_ssl, dl->ssl.ctx->new_pending_conn_arg);
      ossl_crypto_mutex_lock(dl->mutex);
      if (!keep) {
        ossl_dgram_conn_lookup_unregister(dl->pending_conns, &urxe->peer);
        dtls_listener_connection_free(conn_ssl);
        goto release;
      }
      sc->listener_being_driven = 0;
    }
  }
  sc = ((conn_ssl) == ((void *)0) ? ((void *)0) : ((conn_ssl)->type == 0 ? (SSL_CONNECTION *)(conn_ssl) : ((void *)0)));
  if (sc == ((void *)0) || sc->listener_rx == ((void *)0))
    goto release;
  ossl_dtls_rx_inject_urxe(sc->listener_rx, urxe);
  if (pending && !sc->listener_being_driven)
    dl->pending_input = 1;
  dtls_listener_signal_notifier(dl);
  ossl_crypto_mutex_unlock(dl->mutex);
  return;
  release:
  ossl_crypto_mutex_unlock(dl->mutex);
  ossl_dgram_demux_release_urxe(dl->demux, urxe);
}

c_fn static OSSL_TIME dtls_listener_get_time(SSL * ssl) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  DTLS_LISTENER * dl;
  if (sc == ((void *)0) || sc->d1 == ((void *)0) || sc->d1->listener == ((void *)0))
    return ossl_time_now();
  dl = (DTLS_LISTENER *)sc->d1->listener;
  if (dl->now_cb == ((void *)0))
    return ossl_time_now();
  return dl->now_cb(dl->now_cb_arg);
}

c_fn static OSSL_TIME dtls_listener_get_time_direct(DTLS_LISTENER * dl) {
  if (dl == ((void *)0))
    return ossl_time_now();
  if (dl->now_cb == ((void *)0))
    return ossl_time_now();
  return dl->now_cb(dl->now_cb_arg);
}

c_fn int dtls_listener_cookie_hmac(SSL * ssl, uint64_t timestamp, unsigned char * hmac_out) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  SSL_CTX * ctx;
  EVP_MAC_CTX * mctx = ((void *)0);
  OSSL_PARAM params[2];
  unsigned char data[122];
  unsigned char addr_buf[112];
  size_t data_len = 0;
  size_t addr_len = 0;
  size_t hmac_len = 32;
  uint16_t port;
  WPACKET pkt;
  int ret = 0;
  if (sc == ((void *)0) || sc->d1 == ((void *)0))
    return 0;
  ctx = ((sc)->ssl.ctx);
  if (ctx == ((void *)0))
    return 0;
  port = BIO_ADDR_rawport(&sc->d1->peer_addr);
  if (!BIO_ADDR_rawaddress(&sc->d1->peer_addr, addr_buf, &addr_len))
    return 0;
  if (!WPACKET_init_static_len(&pkt, data, (sizeof((data))), 0) || !WPACKET_put_bytes__((&pkt), (timestamp), 8) || !WPACKET_put_bytes__((&pkt), (port), 2) || !WPACKET_memcpy(&pkt, addr_buf, addr_len) || !WPACKET_get_total_written(&pkt, &data_len) || !WPACKET_finish(&pkt)) {
    WPACKET_cleanup(&pkt);
    return 0;
  }
  mctx = EVP_MAC_CTX_new(ctx->hmac);
  if (mctx == ((void *)0))
    goto err;
  params[0] = OSSL_PARAM_construct_utf8_string(OSSL_MAC_PARAM_digest, "SHA2-256", 0);
  params[1] = OSSL_PARAM_construct_end();
  if (!EVP_MAC_init(mctx, ctx->ext.cookie_hmac_key, (sizeof((ctx->ext.cookie_hmac_key))), params))
    goto err;
  if (!EVP_MAC_update(mctx, data, data_len))
    goto err;
  if (!EVP_MAC_final(mctx, hmac_out, &hmac_len, hmac_len))
    goto err;
  ret = 1;
  err:
  EVP_MAC_CTX_free(mctx);
  return ret;
}

c_fn int ossl_dtls_listener_gen_cookie_cb(SSL * ssl, unsigned char * cookie, unsigned int * cookie_len) {
  uint64_t now = (ossl_time2ticks(dtls_listener_get_time(ssl)) / ((uint64_t)1000000000));
  cookie[0] = (unsigned char)(now >> 56);
  cookie[1] = (unsigned char)(now >> 48);
  cookie[2] = (unsigned char)(now >> 40);
  cookie[3] = (unsigned char)(now >> 32);
  cookie[4] = (unsigned char)(now >> 24);
  cookie[5] = (unsigned char)(now >> 16);
  cookie[6] = (unsigned char)(now >> 8);
  cookie[7] = (unsigned char)(now);
  if (!dtls_listener_cookie_hmac(ssl, now, cookie + 8))
    return 0;
  *cookie_len = (8 + 32);
  return 1;
}

c_fn int ossl_dtls_listener_verify_cookie_cb(SSL * ssl, const unsigned char * cookie, unsigned int cookie_len) {
  uint64_t cookie_time;
  uint64_t now;
  unsigned char expected_hmac[32];
  if (cookie_len != (8 + 32))
    return 0;
  cookie_time = ((uint64_t)cookie[0] << 56) | ((uint64_t)cookie[1] << 48) | ((uint64_t)cookie[2] << 40) | ((uint64_t)cookie[3] << 32) | ((uint64_t)cookie[4] << 24) | ((uint64_t)cookie[5] << 16) | ((uint64_t)cookie[6] << 8) | ((uint64_t)cookie[7]);
  now = (ossl_time2ticks(dtls_listener_get_time(ssl)) / ((uint64_t)1000000000));
  if (now > cookie_time && (now - cookie_time) > 60)
    return 0;
  if (!dtls_listener_cookie_hmac(ssl, cookie_time, expected_hmac))
    return 0;
  if (CRYPTO_memcmp(cookie + 8, expected_hmac, 32) != 0)
    return 0;
  return 1;
}

c_fn int ossl_dtls_listener_gen_stateless_cookie_cb(SSL * ssl, unsigned char * cookie, size_t * cookie_len) {
  uint64_t now = (ossl_time2ticks(dtls_listener_get_time(ssl)) / ((uint64_t)1000000000));
  cookie[0] = (unsigned char)(now >> 56);
  cookie[1] = (unsigned char)(now >> 48);
  cookie[2] = (unsigned char)(now >> 40);
  cookie[3] = (unsigned char)(now >> 32);
  cookie[4] = (unsigned char)(now >> 24);
  cookie[5] = (unsigned char)(now >> 16);
  cookie[6] = (unsigned char)(now >> 8);
  cookie[7] = (unsigned char)(now);
  if (!dtls_listener_cookie_hmac(ssl, now, cookie + 8))
    return 0;
  *cookie_len = (8 + 32);
  return 1;
}

c_fn int ossl_dtls_listener_verify_stateless_cookie_cb(SSL * ssl, const unsigned char * cookie, size_t cookie_len) {
  uint64_t cookie_time;
  uint64_t now;
  unsigned char expected_hmac[32];
  if (cookie_len != (8 + 32))
    return 0;
  cookie_time = ((uint64_t)cookie[0] << 56) | ((uint64_t)cookie[1] << 48) | ((uint64_t)cookie[2] << 40) | ((uint64_t)cookie[3] << 32) | ((uint64_t)cookie[4] << 24) | ((uint64_t)cookie[5] << 16) | ((uint64_t)cookie[6] << 8) | ((uint64_t)cookie[7]);
  now = (ossl_time2ticks(dtls_listener_get_time(ssl)) / ((uint64_t)1000000000));
  if (now > cookie_time && (now - cookie_time) > 60)
    return 0;
  if (!dtls_listener_cookie_hmac(ssl, cookie_time, expected_hmac))
    return 0;
  if (CRYPTO_memcmp(cookie + 8, expected_hmac, 32) != 0)
    return 0;
  return 1;
}

c_fn SSL * ossl_dtls_new_listener(SSL_CTX * ctx, uint64_t flags) {
  DTLS_LISTENER * dl = ((void *)0);
  int ssl_init_done = 0;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 2026, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if ((dl = CRYPTO_zalloc((sizeof((*dl))), "ssl/d1_lib.c", 2030)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 2031, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ossl_ssl_init(&dl->ssl, ctx, ctx->method, 1)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 2040, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ssl_init_done = 1;
  dl->mutex = ossl_crypto_mutex_new();
  if (dl->mutex == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 2048, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  dl->demux = ossl_dgram_demux_new(((void *)0), 1, ((void *)0), ((void *)0));
  if (dl->demux == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 2056, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ossl_dgram_demux_set_max_free_urxe(dl->demux, (2 * 32));
  ossl_dgram_demux_set_default_handler(dl->demux, dtls_listener_packet_handler, dl);
  dl->incoming_connections = sk_SSL_new_null();
  if (dl->incoming_connections == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 2067, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  dl->pending_conns = ossl_dgram_conn_lookup_new_addr();
  if (dl->pending_conns == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 2073, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  dl->established_conns = ossl_dgram_conn_lookup_new_addr();
  if (dl->established_conns == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 2079, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  dl->net_rbio = ((void *)0);
  dl->net_wbio = ((void *)0);
  __c11_atomic_store((&dl->listening), (0), memory_order_relaxed);
  dl->fatal = 0;
  dl->pending_timeout = ossl_ticks2time((30) * ((uint64_t)1000000000));
  dl->max_pending_conns = 256;
  dl->max_dgram_size = 2000;
  ossl_dgram_demux_set_mtu(dl->demux, (unsigned int)dl->max_dgram_size);
  if ((flags & (1UL << 1)) == 0 || (flags & (1UL << 2)) != 0) {
    dl->require_hvr_cookie = 1;
    dl->require_hrr_cookie = 1;
  }
  dl->have_notifier = 0;
  dl->signalled_notifier = 0;
  dl->cur_blocking_waiters = 0;
  if ((flags & (1UL << 3)) == 0) {
    if (!ossl_rio_notifier_init(&dl->notifier))
      goto err;
    dl->notifier_cv = ossl_crypto_condvar_new();
    if (dl->notifier_cv == ((void *)0)) {
      ossl_rio_notifier_cleanup(&dl->notifier);
      goto err;
    }
    dl->have_notifier = 1;
  }
  return &dl->ssl;
  err:
  if (dl == ((void *)0))
    return ((void *)0);
  if (ssl_init_done)
    SSL_free(&dl->ssl);
  else
    CRYPTO_free(dl, "ssl/d1_lib.c", 2147);
  return ((void *)0);
}

c_fn static void dtls_free_pending_ssl_cb(SSL * ssl, const BIO_ADDR * peer, void * arg) {
  dtls_listener_connection_free(ssl);
}

c_fn void ossl_dtls_listener_free(SSL * s) {
  DTLS_LISTENER * dl;
  if (!((s) != ((void *)0) && (s)->type == 1))
    return;
  dl = (DTLS_LISTENER *)s;
  if (dl->incoming_connections != ((void *)0)) {
    while (sk_SSL_num(dl->incoming_connections) > 0) {
      SSL * conn = sk_SSL_pop(dl->incoming_connections);
      dtls_listener_connection_free(conn);
    }
    sk_SSL_free(dl->incoming_connections);
    dl->incoming_connections = ((void *)0);
  }
  if (dl->pending_conns != ((void *)0)) {
    ossl_dgram_conn_lookup_foreach(dl->pending_conns, dtls_free_pending_ssl_cb, ((void *)0));
    ossl_dgram_conn_lookup_free(dl->pending_conns);
    dl->pending_conns = ((void *)0);
  }
  if (dl->established_conns != ((void *)0)) {
    ossl_dgram_conn_lookup_free(dl->established_conns);
    dl->established_conns = ((void *)0);
  }
  ossl_crypto_mutex_free(&dl->mutex);
  if (dl->demux != ((void *)0))
    ossl_dgram_demux_free(dl->demux);
  BIO_free_all(dl->net_wbio);
  BIO_free_all(dl->net_rbio);
  if (dl->have_notifier) {
    ossl_crypto_condvar_free(&dl->notifier_cv);
    ossl_rio_notifier_cleanup(&dl->notifier);
  }
}

c_fn SSL * ossl_dtls_get0_listener(const SSL * ssl) {
  if (!((ssl) != ((void *)0) && (ssl)->type == 1))
    return ((void *)0);
  return (SSL *)ssl;
}

c_fn int ossl_dtls_listen(SSL * ssl) {
  DTLS_LISTENER * dl;
  if (!((ssl) != ((void *)0) && (ssl)->type == 1)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 2227, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  dl = (DTLS_LISTENER *)ssl;
  if (__c11_atomic_load((&dl->listening), memory_order_relaxed))
    return 1;
  __c11_atomic_store((&dl->listening), (1), memory_order_relaxed);
  return 1;
}

c_fn static int dtls_listener_conn_ready(SSL * ssl, DTLS_LISTENER * dl) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  if (!dl->require_hrr_cookie && !dl->require_hvr_cookie)
    return 1;
  if (dl->require_hrr_cookie && sc->ext.cookieok)
    return 1;
  if (dl->require_hvr_cookie && sc->d1 != ((void *)0) && sc->d1->cookie_verified)
    return 1;
  return 0;
}

c_fn static int dtls_listener_conn_needs_retry(SSL * ssl) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  if (sc->hello_retry_request == SSL_HRR_PENDING && !ossl_statem_in_error(sc))
    return 1;
  if (sc->statem.hand_state == DTLS_ST_SW_HELLO_VERIFY_REQUEST && !ossl_statem_in_error(sc))
    return 1;
  return 0;
}

c_typedef struct {
  DTLS_LISTENER * dl;
  int ready_count;
  int error_count;
  struct stack_st_SSL * to_drive;
  struct stack_st_SSL * ready_conns;
  struct stack_st_SSL * failed_conns;
} DRIVE_PENDING_CTX;

c_fn static void collect_pending_cb(SSL * ssl, const BIO_ADDR * peer, void * arg) {
  DRIVE_PENDING_CTX * ctx = arg;
  DTLS_LISTENER * dl = ctx->dl;
  SSL_CONNECTION * sc;
  sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (sc == ((void *)0))
    return;
  if (sc->listener_being_driven)
    return;
  if (sc->listener_rx == ((void *)0) || sc->d1 == ((void *)0))
    return;
  if (!ossl_time_is_infinite(dl->pending_timeout)) {
    OSSL_TIME now = dtls_listener_get_time_direct(dl);
    OSSL_TIME age = ossl_time_subtract(now, sc->d1->created_at);
    if (ossl_time_compare(age, dl->pending_timeout) > 0) {
      if (ctx->failed_conns != ((void *)0) && sk_SSL_push(ctx->failed_conns, ssl) > 0) {
        sc->listener_being_driven = 1;
        ctx->error_count++;
      }
      return;
    }
  }
  if (sc->listener_idle && !dtls1_is_timer_expired(sc)) {
    int empty;
    ossl_crypto_mutex_lock(sc->listener_rx->mutex);
    empty = ossl_list_urxe_is_empty(&sc->listener_rx->urxe_pending);
    ossl_crypto_mutex_unlock(sc->listener_rx->mutex);
    if (empty)
      return;
  }
  if (!SSL_up_ref(ssl))
    return;
  if (sk_SSL_push(ctx->to_drive, ssl) <= 0) {
    SSL_free(ssl);
    return;
  }
  sc->listener_being_driven = 1;
}

c_fn static void drive_single_connection(SSL * ssl, DTLS_LISTENER * dl, DRIVE_PENDING_CTX * ctx) {
  SSL_CONNECTION * sc;
  int ret;
  int ssl_err;
  sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (sc == ((void *)0))
    return;
  if (dl->require_hrr_cookie || dl->require_hvr_cookie)
    sc->s3.flags |= 2048;
  sc->listener_force_nonblocking = 1;
  ret = SSL_accept(ssl);
  sc->listener_force_nonblocking = 0;
  ssl_err = SSL_get_error(ssl, ret);
  sc->listener_idle = ssl_err == 2;
  if (dl->require_hrr_cookie || dl->require_hvr_cookie)
    sc->s3.flags &= ~2048;
  if (dtls_listener_conn_ready(ssl, dl)) {
    if (ctx->ready_conns != ((void *)0) && sk_SSL_push(ctx->ready_conns, ssl) > 0)
      ctx->ready_count++;
    return;
  }
  if (dtls_listener_conn_needs_retry(ssl))
    return;
  if (ssl_err == 2 || ssl_err == 3) {
    return;
  }
  if (ssl_err == 5 || ssl_err == 1) {
    if (ctx->failed_conns != ((void *)0) && sk_SSL_push(ctx->failed_conns, ssl) > 0)
      ctx->error_count++;
  }
}

c_fn static int dtls_listener_drive_pass(DTLS_LISTENER * dl, int last_pass, int * again) {
  DRIVE_PENDING_CTX ctx;
  SSL * ssl;
  SSL_CONNECTION * sc;
  int i;
  int result = 0;
  memset(&ctx, 0, (sizeof((ctx))));
  ctx.dl = dl;
  ctx.to_drive = sk_SSL_new_null();
  ctx.ready_conns = sk_SSL_new_null();
  ctx.failed_conns = sk_SSL_new_null();
  if (ctx.to_drive == ((void *)0) || ctx.ready_conns == ((void *)0) || ctx.failed_conns == ((void *)0)) {
    sk_SSL_free(ctx.to_drive);
    sk_SSL_free(ctx.ready_conns);
    sk_SSL_free(ctx.failed_conns);
    return -1;
  }
  ossl_crypto_mutex_lock(dl->mutex);
  dl->pending_input = 0;
  ossl_dgram_conn_lookup_foreach(dl->pending_conns, collect_pending_cb, &ctx);
  ossl_crypto_mutex_unlock(dl->mutex);
  for (i = 0; i < sk_SSL_num(ctx.to_drive); i++) {
    ssl = sk_SSL_value(ctx.to_drive, i);
    drive_single_connection(ssl, dl, &ctx);
  }
  ossl_crypto_mutex_lock(dl->mutex);
  for (i = 0; i < sk_SSL_num(ctx.to_drive); i++) {
    ssl = sk_SSL_value(ctx.to_drive, i);
    sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
    if (sc != ((void *)0)) {
      sc->listener_being_driven = 0;
      if (sc->listener_idle && sc->listener_rx != ((void *)0)) {
        ossl_crypto_mutex_lock(sc->listener_rx->mutex);
        if (!ossl_list_urxe_is_empty(&sc->listener_rx->urxe_pending))
          dl->pending_input = 1;
        ossl_crypto_mutex_unlock(sc->listener_rx->mutex);
      }
    }
    SSL_free(ssl);
  }
  for (i = 0; i < sk_SSL_num(ctx.ready_conns); i++) {
    ssl = sk_SSL_value(ctx.ready_conns, i);
    sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
    if (sc == ((void *)0) || sc->d1 == ((void *)0))
      continue;
    if (BIO_ADDR_family(&sc->d1->peer_addr) != 0) {
      ossl_dgram_conn_lookup_unregister(dl->pending_conns, &sc->d1->peer_addr);
      if (dl->established_conns == ((void *)0) || !ossl_dgram_conn_lookup_register_addr(dl->established_conns, &sc->d1->peer_addr, ssl)) {
        dtls_listener_connection_free(ssl);
        continue;
      }
      if (sk_SSL_push(dl->incoming_connections, ssl) > 0) {
        result = 1;
      } else {
        ossl_dgram_conn_lookup_unregister(dl->established_conns, &sc->d1->peer_addr);
        dtls_listener_connection_free(ssl);
      }
    }
  }
  if (result)
    dtls_listener_signal_notifier(dl);
  for (i = 0; i < sk_SSL_num(ctx.failed_conns); i++) {
    ssl = sk_SSL_value(ctx.failed_conns, i);
    sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
    if (sc != ((void *)0) && sc->d1 != ((void *)0))
      ossl_dgram_conn_lookup_unregister(dl->pending_conns, &sc->d1->peer_addr);
    dtls_listener_connection_free(ssl);
  }
  *again = dl->pending_input;
  if (*again && last_pass)
    dtls_listener_signal_notifier(dl);
  ossl_crypto_mutex_unlock(dl->mutex);
  sk_SSL_free(ctx.to_drive);
  sk_SSL_free(ctx.ready_conns);
  sk_SSL_free(ctx.failed_conns);
  return result;
}

c_fn static int dtls_listener_drive_pending(DTLS_LISTENER * dl) {
  int pass;
  int ret;
  int again = 0;
  int result = 0;
  for (pass = 0; pass < 4; pass++) {
    ret = dtls_listener_drive_pass(dl, pass == 4 - 1, &again);
    if (ret < 0)
      return -1;
    if (ret > 0)
      result = 1;
    if (!again)
      break;
  }
  return result;
}

c_fn int ossl_dtls_tick(DTLS_LISTENER * dl) {
  int pump_ret;
  if (dl == ((void *)0) || dl->net_rbio == ((void *)0))
    return 0;
  pump_ret = ossl_dgram_demux_pump(dl->demux);
  if (pump_ret == (-2)) {
    ossl_crypto_mutex_lock(dl->mutex);
    dl->fatal = 1;
    ossl_crypto_mutex_unlock(dl->mutex);
    return -1;
  }
  return dtls_listener_drive_pending(dl);
}

c_fn int ossl_dtls_listener_has_pending_input(SSL * s) {
  DTLS_LISTENER * dl;
  int ret;
  if (!((s) != ((void *)0) && (s)->type == 1))
    return 0;
  dl = (DTLS_LISTENER *)s;
  ossl_crypto_mutex_lock(dl->mutex);
  ret = dl->pending_input && !dl->fatal;
  ossl_crypto_mutex_unlock(dl->mutex);
  return ret;
}

c_fn SSL * ossl_dtls_accept_connection(SSL * ssl, uint64_t flags) {
  DTLS_LISTENER * dl;
  SSL * conn = ((void *)0);
  SSL_CONNECTION * sc = ((void *)0);
  int no_block = ((flags & (1UL << 0)) != 0);
  if (!((ssl) != ((void *)0) && (ssl)->type == 1)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 2738, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  dl = (DTLS_LISTENER *)ssl;
  if (!ossl_dtls_listen(ssl))
    return ((void *)0);
  ossl_crypto_mutex_lock(dl->mutex);
  if (dl->fatal) {
    ossl_crypto_mutex_unlock(dl->mutex);
    return ((void *)0);
  }
  conn = sk_SSL_shift(dl->incoming_connections);
  ossl_crypto_mutex_unlock(dl->mutex);
  if (conn != ((void *)0))
    goto end;
  if (!no_block && !ossl_dtls_blocking(ssl) && dl->net_rbio != ((void *)0))
    no_block = 1;
  if (no_block) {
    if (dl->net_rbio != ((void *)0)) {
      if (ossl_dtls_tick(dl) < 0) {
        (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 2775, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return ((void *)0);
      }
    }
    ossl_crypto_mutex_lock(dl->mutex);
    conn = sk_SSL_shift(dl->incoming_connections);
    ossl_crypto_mutex_unlock(dl->mutex);
    goto end;
  }
  if (dl->net_rbio == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 2787, __func__), ERR_set_error)((20), (128), ((void *)0));
    return ((void *)0);
  }
  for (; ; ) {
    if (ossl_dtls_tick(dl) < 0) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 2803, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      break;
    }
    ossl_crypto_mutex_lock(dl->mutex);
    conn = sk_SSL_shift(dl->incoming_connections);
    ossl_crypto_mutex_unlock(dl->mutex);
    if (conn != ((void *)0))
      break;
    if (!ossl_dtls_block_until_ready(ssl, (1U << 8), ossl_time_infinite(), 1))
      break;
  }
  end:
  if (conn != ((void *)0)) {
    sc = ((conn) == ((void *)0) ? ((void *)0) : ((conn)->type == 0 ? (SSL_CONNECTION *)(conn) : (((((conn)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(conn)) : ((void *)0))));
    if (sc == ((void *)0) || sc->d1 == ((void *)0) || sc->d1->listener == ((void *)0) || !SSL_up_ref(sc->d1->listener)) {
      if (sc != ((void *)0) && sc->d1 != ((void *)0))
        ossl_dtls_listener_unregister_established_conn(ssl, &sc->d1->peer_addr);
      dtls_listener_connection_free(conn);
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 2844, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return ((void *)0);
    }
  }
  return conn;
}

c_fn void ossl_dtls_listener_set0_net_rbio(SSL * s, BIO * bio) {
  DTLS_LISTENER * dl;
  BIO * old_rbio;
  if (!((s) != ((void *)0) && (s)->type == 1)) {
    BIO_free_all(bio);
    return;
  }
  dl = (DTLS_LISTENER *)s;
  if (bio != ((void *)0))
    BIO_ctrl(bio, 102, (1), ((void *)0));
  ossl_crypto_mutex_lock(dl->mutex);
  ossl_dgram_demux_set_bio(dl->demux, bio);
  ossl_dgram_demux_set_mtu(dl->demux, (unsigned int)dl->max_dgram_size);
  old_rbio = dl->net_rbio;
  dl->net_rbio = bio;
  ossl_crypto_mutex_unlock(dl->mutex);
  BIO_free_all(old_rbio);
}

c_fn static void update_conn_wbio(SSL * ssl, const BIO_ADDR * peer, void * arg) {
  BIO * new_wbio = arg;
  if (SSL_get_wbio(ssl) == new_wbio)
    return;
  if (new_wbio != ((void *)0) && !BIO_up_ref(new_wbio))
    return;
  SSL_set0_wbio(ssl, new_wbio);
}

c_fn void ossl_dtls_listener_set0_net_wbio(SSL * s, BIO * bio) {
  DTLS_LISTENER * dl;
  BIO * old_wbio;
  if (!((s) != ((void *)0) && (s)->type == 1)) {
    BIO_free_all(bio);
    return;
  }
  dl = (DTLS_LISTENER *)s;
  if (bio != ((void *)0))
    BIO_ctrl(bio, 102, (1), ((void *)0));
  old_wbio = dl->net_wbio;
  if (old_wbio == bio) {
    BIO_free_all(bio);
    return;
  }
  if (dl->pending_conns != ((void *)0))
    ossl_dgram_conn_lookup_foreach(dl->pending_conns, update_conn_wbio, bio);
  if (dl->established_conns != ((void *)0))
    ossl_dgram_conn_lookup_foreach(dl->established_conns, update_conn_wbio, bio);
  dl->net_wbio = bio;
  BIO_free_all(old_wbio);
}

c_fn BIO * ossl_dtls_listener_get_net_rbio(const SSL * s) {
  const DTLS_LISTENER * dl;
  if (!((s) != ((void *)0) && (s)->type == 1))
    return ((void *)0);
  dl = (const DTLS_LISTENER *)s;
  return dl->net_rbio;
}

c_fn BIO * ossl_dtls_listener_get_net_wbio(const SSL * s) {
  const DTLS_LISTENER * dl;
  if (!((s) != ((void *)0) && (s)->type == 1))
    return ((void *)0);
  dl = (const DTLS_LISTENER *)s;
  return dl->net_wbio;
}

c_fn SSL * ossl_dtls_listener_find_established_conn(DTLS_LISTENER * dl, const DGRAM_URXE * urxe) {
  SSL * result = ((void *)0);
  if (dl == ((void *)0) || urxe == ((void *)0))
    return ((void *)0);
  ossl_crypto_mutex_lock(dl->mutex);
  if (dl->established_conns != ((void *)0))
    result = ossl_dgram_conn_lookup_find(dl->established_conns, urxe);
  ossl_crypto_mutex_unlock(dl->mutex);
  return result;
}

c_fn void ossl_dtls_listener_unregister_established_conn(SSL * s, const BIO_ADDR * peer_addr) {
  DTLS_LISTENER * dl;
  if (!((s) != ((void *)0) && (s)->type == 1))
    return;
  if (peer_addr == ((void *)0) || BIO_ADDR_family(peer_addr) == 0)
    return;
  dl = (DTLS_LISTENER *)s;
  ossl_crypto_mutex_lock(dl->mutex);
  if (dl->established_conns != ((void *)0))
    ossl_dgram_conn_lookup_unregister(dl->established_conns, peer_addr);
  ossl_crypto_mutex_unlock(dl->mutex);
}

c_fn void ossl_dtls_listener_clear_established_conns(DTLS_LISTENER * dl) {
  if (dl == ((void *)0))
    return;
  ossl_crypto_mutex_lock(dl->mutex);
  if (dl->established_conns != ((void *)0))
    ossl_dgram_conn_lookup_free(dl->established_conns);
  dl->established_conns = ossl_dgram_conn_lookup_new_addr();
  ossl_crypto_mutex_unlock(dl->mutex);
}

c_fn size_t ossl_dtls_get_accept_connection_queue_len(SSL * ssl) {
  DTLS_LISTENER * dl;
  size_t len;
  if (!((ssl) != ((void *)0) && (ssl)->type == 1))
    return 0;
  dl = (DTLS_LISTENER *)ssl;
  ossl_crypto_mutex_lock(dl->mutex);
  len = (size_t)sk_SSL_num(dl->incoming_connections);
  ossl_crypto_mutex_unlock(dl->mutex);
  return len;
}

c_fn int ossl_dtls_listener_set_override_now_cb(SSL * s, OSSL_TIME (*now_cb)(void *), void * now_cb_arg) {
  DTLS_LISTENER * dl;
  if (!((s) != ((void *)0) && (s)->type == 1))
    return 0;
  dl = (DTLS_LISTENER *)s;
  dl->now_cb = now_cb;
  dl->now_cb_arg = now_cb_arg;
  return 1;
}

c_fn int ossl_dtls_get_value_uint(SSL * s, uint32_t class_, uint32_t id, uint64_t * value) {
  DTLS_LISTENER * dl;
  int ret = 1;
  if (!((s) != ((void *)0) && (s)->type == 1)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 3164, __func__), ERR_set_error)((20), (421), ((void *)0));
    return 0;
  }
  if (class_ != 0) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 3168, __func__), ERR_set_error)((20), (415), ((void *)0));
    return 0;
  }
  if (value == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 3172, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  dl = (DTLS_LISTENER *)s;
  ossl_crypto_mutex_lock(dl->mutex);
  switch (id) {
  case 17:
    *value = (uint64_t)dl->max_pending_conns;
  break;
  case 18:
    if (ossl_time_is_infinite(dl->pending_timeout))
      *value = (18446744073709551615UL);
    else
      *value = (ossl_time2ticks(dl->pending_timeout) / (((uint64_t)1000000000) / 1000));
  break;
  case 19:
    *value = (uint64_t)dl->max_dgram_size;
  break;
  default:
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 3194, __func__), ERR_set_error)((20), (414), ((void *)0));
  ret = 0;
  break;
  }
  ossl_crypto_mutex_unlock(dl->mutex);
  return ret;
}

c_fn int ossl_dtls_set_value_uint(SSL * s, uint32_t class_, uint32_t id, uint64_t value) {
  DTLS_LISTENER * dl;
  int ret = 1;
  if (!((s) != ((void *)0) && (s)->type == 1)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 3244, __func__), ERR_set_error)((20), (421), ((void *)0));
    return 0;
  }
  if (class_ != 0) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 3248, __func__), ERR_set_error)((20), (415), ((void *)0));
    return 0;
  }
  dl = (DTLS_LISTENER *)s;
  ossl_crypto_mutex_lock(dl->mutex);
  switch (id) {
  case 17:
    if (value == 0) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 3260, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
      ret = 0;
      break;
    }
  dl->max_pending_conns = (value > (18446744073709551615UL)) ? (18446744073709551615UL) : (size_t)value;
  break;
  case 18:
    if (value == 0) {
      (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 3273, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
      ret = 0;
      break;
    }
  if (value > (18446744073709551615UL) / (((uint64_t)1000000000) / 1000))
    dl->pending_timeout = ossl_time_infinite();
  else
    dl->pending_timeout = ossl_ticks2time((value) * (((uint64_t)1000000000) / 1000));
  break;
  case 19:
    if (value > 65535)
      value = 65535;
  if (!ossl_dgram_demux_set_mtu(dl->demux, (unsigned int)value)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 3294, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    ret = 0;
  } else {
    dl->max_dgram_size = (size_t)value;
  }
  break;
  default:
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 3301, __func__), ERR_set_error)((20), (414), ((void *)0));
  ret = 0;
  break;
  }
  ossl_crypto_mutex_unlock(dl->mutex);
  return ret;
}

c_fn static int ossl_dtls_desires_blocking(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : ((void *)0)));
  const DTLS_LISTENER * dl = ((void *)0);
  if (sc != ((void *)0) && sc->d1 != ((void *)0)) {
    if (sc->listener_force_nonblocking)
      return 0;
    if (sc->d1->req_blocking_mode != DTLS_BLOCKING_MODE_INHERIT)
      return sc->d1->req_blocking_mode == DTLS_BLOCKING_MODE_BLOCKING;
    dl = (const DTLS_LISTENER *)sc->d1->listener;
  } else
    if (((s) != ((void *)0) && (s)->type == 1)) {
      dl = (const DTLS_LISTENER *)s;
    }
  if (dl == ((void *)0))
    return 0;
  return dl->req_blocking_mode != DTLS_BLOCKING_MODE_NONBLOCKING;
}

c_fn static int ossl_dtls_can_support_blocking(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : ((void *)0)));
  const SSL * listener = ((void *)0);
  BIO_POLL_DESCRIPTOR desc;
  BIO * rbio;
  if (sc != ((void *)0) && sc->d1 != ((void *)0))
    listener = sc->d1->listener;
  else
    if (((s) != ((void *)0) && (s)->type == 1))
      listener = s;
  if (listener == ((void *)0))
    return 0;
  rbio = SSL_get_rbio(listener);
  if (rbio == ((void *)0))
    return 0;
  return BIO_get_rpoll_descriptor(rbio, &desc) != 0 && desc.type == 1;
}

c_fn int ossl_dtls_blocking(const SSL * s) {
  return ossl_dtls_desires_blocking(s) && ossl_dtls_can_support_blocking(s);
}

c_fn int ossl_dtls_set_blocking_mode(SSL * s, int blocking) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  unsigned int mode = (blocking != 0) ? DTLS_BLOCKING_MODE_BLOCKING : DTLS_BLOCKING_MODE_NONBLOCKING;
  if (!((s) != ((void *)0) && (s)->type == 1) && (sc == ((void *)0) || sc->d1 == ((void *)0) || sc->d1->listener == ((void *)0))) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 3400, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (blocking && !ossl_dtls_can_support_blocking(s)) {
    (ERR_new(), ERR_set_debug("ssl/d1_lib.c", 3406, __func__), ERR_set_error)((20), ((268 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (((s) != ((void *)0) && (s)->type == 1))
    ((DTLS_LISTENER *)s)->req_blocking_mode = mode;
  else
    sc->d1->req_blocking_mode = mode;
  return 1;
}

c_fn int ossl_dtls_get_blocking_mode(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : ((void *)0)));
  if (!((s) != ((void *)0) && (s)->type == 1) && (sc == ((void *)0) || sc->d1 == ((void *)0) || sc->d1->listener == ((void *)0)))
    return -1;
  return ossl_dtls_blocking(s);
}

c_fn int ossl_dtls_conn_wait_for_datagram(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  DTLS_LISTENER * dl;
  int empty;
  if (sc == ((void *)0) || sc->d1 == ((void *)0) || sc->d1->rx == ((void *)0) || sc->d1->listener == ((void *)0))
    return 0;
  dl = (DTLS_LISTENER *)sc->d1->listener;
  for (; ; ) {
    ossl_crypto_mutex_lock(dl->mutex);
    if (dl->fatal) {
      ossl_crypto_mutex_unlock(dl->mutex);
      return 0;
    }
    ossl_crypto_mutex_unlock(dl->mutex);
    if (!ossl_dtls_block_until_ready(s, (1U << 6), ossl_time_infinite(), 1))
      return 0;
    if (!SSL_handle_events(s))
      return 0;
    ossl_dgram_demux_pump(sc->d1->rx->demux);
    ossl_crypto_mutex_lock(sc->d1->rx->mutex);
    empty = ossl_list_urxe_is_empty(&sc->d1->rx->urxe_pending);
    ossl_crypto_mutex_unlock(sc->d1->rx->mutex);
    if (!empty)
      return 1;
  }
}

c_fn int ossl_dtls_conn_wait_for_write(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  DTLS_LISTENER * dl;
  int fatal;
  if (sc == ((void *)0) || sc->d1 == ((void *)0) || sc->d1->listener == ((void *)0))
    return 0;
  dl = (DTLS_LISTENER *)sc->d1->listener;
  ossl_crypto_mutex_lock(dl->mutex);
  fatal = dl->fatal;
  ossl_crypto_mutex_unlock(dl->mutex);
  if (fatal)
    return 0;
  return ossl_dtls_block_until_ready(s, (1U << 7), ossl_time_infinite(), 0);
}

c_fn void ossl_dtls_listener_enter_blocking_section(SSL * s) {
  DTLS_LISTENER * dl;
  if (!((s) != ((void *)0) && (s)->type == 1))
    return;
  dl = (DTLS_LISTENER *)s;
  if (dl->have_notifier) {
    ossl_crypto_mutex_lock(dl->mutex);
    dl->cur_blocking_waiters++;
    ossl_crypto_mutex_unlock(dl->mutex);
  }
}

c_fn int ossl_dtls_listener_deregister_blocking_section(SSL * s, uint64_t * generation) {
  DTLS_LISTENER * dl;
  int need_wait = 0;
  if (!((s) != ((void *)0) && (s)->type == 1))
    return 0;
  dl = (DTLS_LISTENER *)s;
  if (dl->have_notifier) {
    ossl_crypto_mutex_lock(dl->mutex);
    ((void)(0));
    .-dl->cur_blocking_waiters;
    if (dl->signalled_notifier) {
      if (dl->cur_blocking_waiters == 0) {
        ossl_rio_notifier_unsignal(&dl->notifier);
        dl->signalled_notifier = 0;
        ++dl->notify_generation;
        ossl_crypto_condvar_broadcast(dl->notifier_cv);
      } else {
        *generation = dl->notify_generation;
        need_wait = 1;
      }
    }
    ossl_crypto_mutex_unlock(dl->mutex);
  }
  return need_wait;
}

c_fn void ossl_dtls_listener_wait_for_notifier_clear(SSL * s, uint64_t generation) {
  DTLS_LISTENER * dl;
  if (!((s) != ((void *)0) && (s)->type == 1))
    return;
  dl = (DTLS_LISTENER *)s;
  if (dl->have_notifier) {
    ossl_crypto_mutex_lock(dl->mutex);
    while (dl->signalled_notifier && dl->notify_generation == generation)
      ossl_crypto_condvar_wait(dl->notifier_cv, dl->mutex);
    ossl_crypto_mutex_unlock(dl->mutex);
  }
}

c_fn void ossl_dtls_listener_leave_blocking_section(SSL * s) {
  uint64_t generation;
  if (ossl_dtls_listener_deregister_blocking_section(s, &generation))
    ossl_dtls_listener_wait_for_notifier_clear(s, generation);
}

c_fn int ossl_dtls_listener_poll_events(SSL * s, uint64_t events, int do_tick, uint64_t * revents) {
  DTLS_LISTENER * dl;
  uint64_t result = 0;
  if (!__builtin_expect(!!((((s) != ((void *)0) && (s)->type == 1)) != 0), 1))
    return 0;
  dl = (DTLS_LISTENER *)s;
  if (do_tick)
    ossl_dtls_tick(dl);
  if ((events & (1U << 8)) != 0) {
    if (SSL_get_accept_connection_queue_len(s) > 0)
      result |= (1U << 8);
  }
  if ((events & (1U << 6)) != 0) {
    BIO * rbio = SSL_get_rbio(s);
    if (rbio != ((void *)0) && (int)BIO_ctrl(rbio, 10, 0, ((void *)0)) > 0)
      result |= (1U << 6);
  }
  *revents = result;
  return 1;
}

c_fn int ossl_dtls_conn_poll_events(SSL * s, uint64_t events, int do_tick, uint64_t * revents) {
  SSL_CONNECTION * sc;
  uint64_t result = 0;
  BIO_POLL_DESCRIPTOR desc;
  int has_pending;
  sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0) || sc->d1 == ((void *)0))
    return 0;
  if (do_tick && sc->d1->listener != ((void *)0)) {
    DTLS_LISTENER * dl = (DTLS_LISTENER *)sc->d1->listener;
    ossl_dtls_tick(dl);
  }
  if (do_tick)
    SSL_handle_events(s);
  if ((events & (1U << 6)) != 0) {
    if (RECORD_LAYER_processed_read_pending(&sc->rlayer) || RECORD_LAYER_read_pending(&sc->rlayer) || (SSL_is_init_finished(s) && DTLS_RECORD_LAYER_buffered_app_data_pending(&sc->rlayer))) {
      result |= (1U << 6);
    } else
      if (sc->d1->rx != ((void *)0)) {
        ossl_crypto_mutex_lock(sc->d1->rx->mutex);
        has_pending = !ossl_list_urxe_is_empty(&sc->d1->rx->urxe_pending);
        ossl_crypto_mutex_unlock(sc->d1->rx->mutex);
        if (has_pending)
          result |= (1U << 6);
      } else {
        BIO * rbio = SSL_get_rbio(s);
        if (rbio != ((void *)0)) {
          if (BIO_get_rpoll_descriptor(rbio, &desc) && desc.type == 1 && desc.value.fd >= 0) {
            if (BIO_socket_ready(desc.value.fd, 1) > 0)
              result |= (1U << 6);
          } else {
            if ((int)BIO_ctrl(rbio, 10, 0, ((void *)0)) > 0)
              result |= (1U << 6);
          }
        }
      }
  }
  if ((events & (1U << 7)) != 0) {
    result |= (1U << 7);
  }
  if ((events & ((1U << 2) | (1U << 0))) != 0) {
    if (SSL_get_error(s, 0) == 1 || SSL_get_shutdown(s) != 0)
      result |= (1U << 2);
  }
  *revents = result;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.Ssl.D1Lib
