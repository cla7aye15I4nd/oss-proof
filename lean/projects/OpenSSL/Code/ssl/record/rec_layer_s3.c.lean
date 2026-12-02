import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslRecord.RecLayerS3

open C99

c_tu_begin sourceTU "ssl/record/rec_layer_s3.c"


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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto void BIO_set_flags(BIO * b, int flags);

c_proto void BIO_clear_flags(BIO * b, int flags);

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

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_proto const BIO_METHOD * BIO_s_dgram_mem(void);

c_proto int BIO_ADDR_family(const BIO_ADDR * ap);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_uint(const char * key, unsigned int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_uint32(const char * key, uint32_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_uint64(const char * key, uint64_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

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

c_typedef enum { TLS_ST_BEFORE, TLS_ST_OK, DTLS_ST_CR_HELLO_VERIFY_REQUEST, TLS_ST_CR_SRVR_HELLO, TLS_ST_CR_CERT, TLS_ST_CR_COMP_CERT, TLS_ST_CR_CERT_STATUS, TLS_ST_CR_KEY_EXCH, TLS_ST_CR_CERT_REQ, TLS_ST_CR_SRVR_DONE, TLS_ST_CR_SESSION_TICKET, TLS_ST_CR_CHANGE, TLS_ST_CR_FINISHED, TLS_ST_CW_CLNT_HELLO, TLS_ST_CW_CERT, TLS_ST_CW_COMP_CERT, TLS_ST_CW_KEY_EXCH, TLS_ST_CW_CERT_VRFY, TLS_ST_CW_CHANGE, TLS_ST_CW_NEXT_PROTO, TLS_ST_CW_FINISHED, TLS_ST_SW_HELLO_REQ, TLS_ST_SR_CLNT_HELLO, DTLS_ST_SW_HELLO_VERIFY_REQUEST, TLS_ST_SW_SRVR_HELLO, TLS_ST_SW_CERT, TLS_ST_SW_COMP_CERT, TLS_ST_SW_KEY_EXCH, TLS_ST_SW_CERT_REQ, TLS_ST_SW_SRVR_DONE, TLS_ST_SR_CERT, TLS_ST_SR_COMP_CERT, TLS_ST_SR_KEY_EXCH, TLS_ST_SR_CERT_VRFY, TLS_ST_SR_NEXT_PROTO, TLS_ST_SR_CHANGE, TLS_ST_SR_FINISHED, TLS_ST_SW_SESSION_TICKET, TLS_ST_SW_CERT_STATUS, TLS_ST_SW_CHANGE, TLS_ST_SW_FINISHED, TLS_ST_SW_ENCRYPTED_EXTENSIONS, TLS_ST_CR_ENCRYPTED_EXTENSIONS, TLS_ST_CR_CERT_VRFY, TLS_ST_SW_CERT_VRFY, TLS_ST_CR_HELLO_REQ, TLS_ST_SW_KEY_UPDATE, TLS_ST_CW_KEY_UPDATE, TLS_ST_SR_KEY_UPDATE, TLS_ST_CR_KEY_UPDATE, TLS_ST_EARLY_DATA, TLS_ST_PENDING_EARLY_DATA_END, TLS_ST_CW_END_OF_EARLY_DATA, TLS_ST_SR_END_OF_EARLY_DATA, TLS_ST_CR_ACK, TLS_ST_CW_ACK, TLS_ST_SR_ACK, TLS_ST_SW_ACK } OSSL_HANDSHAKE_STATE;

c_proto int SSL_in_init(const SSL * s);

c_proto BIO * SSL_get_rbio(const SSL * s);

c_proto int SSL_CTX_remove_session(SSL_CTX * ctx, SSL_SESSION * session);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_proto void SSL_set_shutdown(SSL * ssl, int mode);

c_proto int SSL_version(const SSL * ssl);

c_proto OSSL_HANDSHAKE_STATE SSL_get_state(const SSL * ssl);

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

c_global extern const OSSL_RECORD_METHOD ossl_tls_record_method;

c_global extern const OSSL_RECORD_METHOD ossl_dtls_record_method;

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

c_proto void ossl_statem_send_fatal(SSL_CONNECTION * s, int al);

c_proto void ossl_statem_fatal(SSL_CONNECTION * s, int al, int reason, const char * fmt, ...);

c_proto void ossl_statem_set_in_init(SSL_CONNECTION * s, int init);

c_proto int ossl_statem_get_in_handshake(SSL_CONNECTION * s);

c_proto int ossl_statem_skip_early_data(SSL_CONNECTION * s);

c_proto int ossl_statem_app_data_allowed(SSL_CONNECTION * s);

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

c_fn static inline void packet_forward(PACKET * pkt, size_t len) {
  pkt->curr += len;
  pkt->remaining -= len;
}

c_fn static inline size_t PACKET_remaining(const PACKET * pkt) {
  return pkt->remaining;
}

c_fn static inline int PACKET_buf_init(PACKET * pkt, const unsigned char * buf, size_t len) {
  if (len > (size_t)((18446744073709551615UL) / 2))
    return 0;
  pkt->curr = pkt->msgstart = buf;
  pkt->remaining = len;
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

c_fwd struct quic_port_st;

c_typedef struct quic_port_st QUIC_PORT;

c_fwd struct quic_engine_st;

c_typedef struct quic_engine_st QUIC_ENGINE;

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

c_proto int RECORD_LAYER_clear(RECORD_LAYER * rl);

c_proto int RECORD_LAYER_read_pending(const RECORD_LAYER * rl);

c_proto void DTLS_RECORD_LAYER_clear(RECORD_LAYER * rl);

c_proto uint64_t dtls1_get_epoch(SSL_CONNECTION * s, int rw);

c_proto int ssl_release_record(SSL_CONNECTION * s, TLS_RECORD * rr, size_t length);

c_proto int ossl_tls_handle_rlayer_return(SSL_CONNECTION * s, int writing, int ret, char * file, int line);

c_proto int ssl_set_new_record_layer(SSL_CONNECTION * s, int version, int direction, int level, unsigned char * secret, size_t secretlen, unsigned char * snkey, unsigned char * key, size_t keylen, unsigned char * iv, size_t ivlen, unsigned char * mackey, size_t mackeylen, const EVP_CIPHER * snciph, const EVP_CIPHER * ciph, size_t taglen, int mactype, const EVP_MD * md, const SSL_COMP * comp, const EVP_MD * kdfdigest);

c_typedef_fn void OSSL_FUNC_rlayer_msg_callback_fn(int, int, int, const void *, size_t, void *);

c_typedef_fn int OSSL_FUNC_rlayer_security_fn(void *, int, int, int, void *);

c_typedef_fn size_t OSSL_FUNC_rlayer_padding_fn(void *, int, size_t);

c_typedef_fn int OSSL_FUNC_rlayer_get_urxe_packet_fn(void *, unsigned char * *, size_t *, void * *);

c_typedef_fn void OSSL_FUNC_rlayer_release_urxe_packet_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_rlayer_block_for_write_fn(void *);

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

c_proto int ossl_dgram_demux_pump(DGRAM_DEMUX * demux);

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * ossl_dgram_urxe_data(const DGRAM_URXE * e) {
  return (unsigned char *)&e[1];
}

c_struct dtls_rx_st {
  DGRAM_DEMUX * demux;
  DGRAM_URXE_LIST urxe_pending;
  CRYPTO_MUTEX * mutex;
};

c_typedef struct dtls_rx_st DTLS_RX;

c_proto void ossl_dtls_rx_release_urxe(DTLS_RX * rx, DGRAM_URXE * e);

c_proto DGRAM_URXE * ossl_dtls_read_datagram(DTLS_RX * rx);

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

c_typedef void (*c2lean_fp_1)(void);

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
  long (*ssl_callback_ctrl)(SSL *, int, c2lean_fp_1);
  long (*ssl_ctx_callback_ctrl)(SSL_CTX *, int, c2lean_fp_1);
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

c_typedef struct pitem_st * piterator;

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

c_proto int ssl_security(const SSL_CONNECTION * s, int op, int bits, int nid, void * other);

c_proto unsigned int ssl_get_max_send_fragment(const SSL_CONNECTION * sc);

c_proto unsigned int ssl_get_split_send_fragment(const SSL_CONNECTION * sc);

c_proto int ssl_get_min_max_version(const SSL_CONNECTION * s, int * min_version, int * max_version, int * real_max);

c_proto void dtls1_stop_timer(SSL_CONNECTION * s);

c_proto int dtls1_sent_buffer_uses_current_wrl(SSL_CONNECTION * s);

c_proto int ossl_dtls_blocking(const SSL * s);

c_proto int ossl_dtls_conn_wait_for_datagram(SSL * s);

c_proto int ossl_dtls_conn_wait_for_write(SSL * s);

c_struct quic_obj_st {
  struct ssl_st ssl;
  QUIC_OBJ * parent_obj;
  QUIC_OBJ * cached_event_leader;
  QUIC_OBJ * cached_port_leader;
  QUIC_ENGINE * engine;
  QUIC_PORT * port;
  uint64_t domain_flags;
  unsigned int init_done : 1;
  unsigned int is_event_leader : 1;
  unsigned int is_port_leader : 1;
  unsigned int req_blocking_mode : 2;
  unsigned int event_handling_mode : 2;
};

c_proto SSL_CONNECTION * ossl_quic_obj_get0_handshake_layer(QUIC_OBJ * obj);

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_block_padding;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_hs_padding;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_max_early_data;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_max_frag_len;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_mode;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_options;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_read_ahead;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_stream_mac;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_tlstree;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_use_etm;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_read_buffer_len;

c_struct ssl_comp_st {
  int id;
  const char * name;
  COMP_METHOD * method;
};

c_fn void RECORD_LAYER_init(RECORD_LAYER * rl, SSL_CONNECTION * s) {
  rl->s = s;
}

c_fn int RECORD_LAYER_clear(RECORD_LAYER * rl) {
  int ret = 1;
  while (rl->curr_rec < rl->num_recs)
    ret &= ssl_release_record(rl->s, &(rl->tlsrecs[rl->curr_rec++]), 0);
  rl->wnum = 0;
  memset(rl->handshake_fragment, 0, (sizeof((rl->handshake_fragment))));
  rl->handshake_fragment_len = 0;
  rl->wpend_tot = 0;
  rl->wpend_type = 0;
  rl->wpend_buf = ((void *)0);
  rl->alert_count = 0;
  rl->num_recs = 0;
  rl->curr_rec = 0;
  BIO_free(rl->rrlnext);
  rl->rrlnext = ((void *)0);
  if (rl->rrlmethod != ((void *)0))
    rl->rrlmethod->free(rl->rrl);
  if (rl->wrlmethod != ((void *)0))
    rl->wrlmethod->free(rl->wrl);
  rl->rrlmethod = ((void *)0);
  rl->wrlmethod = ((void *)0);
  rl->rrl = ((void *)0);
  rl->wrl = ((void *)0);
  if (rl->d)
    DTLS_RECORD_LAYER_clear(rl);
  return ret;
}

c_fn int RECORD_LAYER_reset(RECORD_LAYER * rl) {
  int ret;
  if (rl->s->d1 != ((void *)0))
    dtls1_stop_timer(rl->s);
  ret = RECORD_LAYER_clear(rl);
  ret &= ssl_set_new_record_layer(rl->s, ((&(rl->s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 131071 : 65536, 0, 0, ((void *)0), 0, ((void *)0), ((void *)0), 0, ((void *)0), 0, ((void *)0), 0, ((void *)0), ((void *)0), 0, 0, ((void *)0), ((void *)0), ((void *)0));
  ret &= ssl_set_new_record_layer(rl->s, ((&(rl->s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 131071 : 65536, 1, 0, ((void *)0), 0, ((void *)0), ((void *)0), 0, ((void *)0), 0, ((void *)0), 0, ((void *)0), ((void *)0), 0, 0, ((void *)0), ((void *)0), ((void *)0));
  return ret;
}

c_fn int RECORD_LAYER_read_pending(const RECORD_LAYER * rl) {
  return rl->rrlmethod->unprocessed_read_pending(rl->rrl);
}

c_fn int RECORD_LAYER_processed_read_pending(const RECORD_LAYER * rl) {
  return (rl->curr_rec < rl->num_recs) || rl->rrlmethod->processed_read_pending(rl->rrl);
}

c_fn int RECORD_LAYER_write_pending(const RECORD_LAYER * rl) {
  return rl->wpend_tot > 0;
}

c_fn static uint32_t ossl_get_max_early_data(SSL_CONNECTION * s) {
  uint32_t max_early_data;
  SSL_SESSION * sess = s->session;
  if (!s->server && s->ext.early_data_session != ((void *)0))
    sess = s->ext.early_data_session;
  if (!s->server)
    max_early_data = sess->ext.max_early_data;
  else
    if (s->ext.early_data != 2)
      max_early_data = s->recv_max_early_data;
    else
      max_early_data = s->recv_max_early_data < sess->ext.max_early_data ? s->recv_max_early_data : sess->ext.max_early_data;
  return max_early_data;
}

c_fn static int ossl_early_data_count_ok(SSL_CONNECTION * s, size_t length, size_t overhead, int send) {
  uint64_t max_early_data;
  max_early_data = ossl_get_max_early_data(s);
  if (max_early_data == 0) {
    (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 164, __func__), ossl_statem_fatal)((s), (send ? 80 : 10), (164), ((void *)0));
    return 0;
  }
  max_early_data += overhead;
  if (s->early_data_count + length > max_early_data) {
    (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 173, __func__), ossl_statem_fatal)((s), (send ? 80 : 10), (164), ((void *)0));
    return 0;
  }
  s->early_data_count += (uint32_t)length;
  return 1;
}

c_fn size_t ssl3_pending(const SSL * s) {
  size_t i;
  size_t num = 0;
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    TLS_RECORD * rdata;
    pitem * item;
    pitem * iter;
    iter = pqueue_iterator(sc->rlayer.d->buffered_app_data);
    while ((item = pqueue_next(&iter)) != ((void *)0)) {
      rdata = item->data;
      num += rdata->length;
    }
  }
  for (i = 0; i < sc->rlayer.num_recs; i++) {
    if (sc->rlayer.tlsrecs[i].type != 23)
      return num;
    num += sc->rlayer.tlsrecs[i].length;
  }
  num += sc->rlayer.rrlmethod->app_data_pending(sc->rlayer.rrl);
  return num;
}

c_fn void SSL_CTX_set_default_read_buffer_len(SSL_CTX * ctx, size_t len) {
  ctx->default_read_buf_len = len;
}

c_fn void SSL_set_default_read_buffer_len(SSL * s, size_t len) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0) || ((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return;
  sc->rlayer.default_read_buf_len = len;
}

c_fn const char * SSL_rstate_string_long(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  const char * lng;
  if (sc == ((void *)0))
    return ((void *)0);
  if (sc->rlayer.rrlmethod == ((void *)0) || sc->rlayer.rrl == ((void *)0))
    return "unknown";
  sc->rlayer.rrlmethod->get_state(sc->rlayer.rrl, ((void *)0), &lng);
  return lng;
}

c_fn const char * SSL_rstate_string(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  const char * shrt;
  if (sc == ((void *)0))
    return ((void *)0);
  if (sc->rlayer.rrlmethod == ((void *)0) || sc->rlayer.rrl == ((void *)0))
    return "unknown";
  sc->rlayer.rrlmethod->get_state(sc->rlayer.rrl, &shrt, ((void *)0));
  return shrt;
}

c_fn static int tls_write_check_pending(SSL_CONNECTION * s, uint8_t type, const unsigned char * buf, size_t len) {
  if (s->rlayer.wpend_tot == 0)
    return 0;
  if ((s->rlayer.wpend_tot > len) || (!(s->mode & 2U) && (s->rlayer.wpend_buf != buf)) || (s->rlayer.wpend_type != type)) {
    (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 268, __func__), ossl_statem_fatal)((s), (80), (127), ((void *)0));
    return -1;
  }
  return 1;
}

c_fn int ssl3_write_bytes(SSL * ssl, uint8_t type, const void * buf_, size_t len, size_t * written) {
  const unsigned char * buf = buf_;
  size_t tot;
  size_t n;
  size_t max_send_fragment;
  size_t split_send_fragment;
  size_t maxpipes;
  int i;
  SSL_CONNECTION * s = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  OSSL_RECORD_TEMPLATE tmpls[32];
  unsigned int recversion;
  if (s == ((void *)0))
    return -1;
  s->rwstate = 1;
  tot = s->rlayer.wnum;
  if ((len < s->rlayer.wnum) || ((s->rlayer.wpend_tot != 0) && (len < (s->rlayer.wnum + s->rlayer.wpend_tot)))) {
    (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 306, __func__), ossl_statem_fatal)((s), (80), (271), ((void *)0));
    return -1;
  }
  if (s->early_data_state == SSL_EARLY_DATA_WRITING && !ossl_early_data_count_ok(s, len, 0, 1)) {
    return -1;
  }
  s->rlayer.wnum = 0;
  if (s->rlayer.wpend_tot == 0 && (s->key_update != -1 || s->ext.extra_tickets_expected > 0))
    ossl_statem_set_in_init(s, 1);
  if (SSL_in_init(ssl) && !ossl_statem_get_in_handshake(s) && s->early_data_state != SSL_EARLY_DATA_UNAUTH_WRITING) {
    i = s->handshake_func(ssl);
    if (i < 0)
      return i;
    if (i == 0) {
      return -1;
    }
  }
  i = tls_write_check_pending(s, type, buf, len);
  if (i < 0) {
    return i;
  } else
    if (i > 0) {
      i = ossl_tls_handle_rlayer_return(s, 1, s->rlayer.wrlmethod->retry_write_records(s->rlayer.wrl), "ssl/record/rec_layer_s3.c", 349);
      if (i <= 0) {
        s->rlayer.wnum = tot;
        return i;
      }
      tot += s->rlayer.wpend_tot;
      s->rlayer.wpend_tot = 0;
    }
  if (tot == 0) {
    s->rlayer.wpend_tot = 0;
    s->rlayer.wpend_type = type;
    s->rlayer.wpend_buf = buf;
  }
  if (tot == len) {
    *written = tot;
    return 1;
  }
  if (s->s3.alert_dispatch != 0) {
    i = ssl->method->ssl_dispatch_alert(ssl);
    if (i <= 0) {
      s->rlayer.wnum = tot;
      return i;
    }
  }
  n = (len - tot);
  max_send_fragment = ssl_get_max_send_fragment(s);
  split_send_fragment = ssl_get_split_send_fragment(s);
  if (max_send_fragment == 0 || split_send_fragment == 0 || split_send_fragment > max_send_fragment) {
    (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 396, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  recversion = (s->version == 772) ? 771 : s->version;
  if (SSL_get_state(ssl) == TLS_ST_CW_CLNT_HELLO && !s->renegotiate && ((SSL_version(ssl) >> 8) == 3 ? SSL_version(ssl) : 0) > 769 && s->hello_retry_request == SSL_HRR_NONE)
    recversion = 769;
  for (; ; ) {
    size_t tmppipelen;
    size_t remain;
    size_t j;
    size_t lensofar = 0;
    maxpipes = s->rlayer.wrlmethod->get_max_records(s->rlayer.wrl, type, n, max_send_fragment, &split_send_fragment);
    if (s->max_pipelines > 0 && maxpipes > s->max_pipelines)
      maxpipes = s->max_pipelines;
    if (maxpipes > 32)
      maxpipes = 32;
    if (split_send_fragment > max_send_fragment) {
      (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 435, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return -1;
    }
    if (n / maxpipes >= split_send_fragment) {
      for (j = 0; j < maxpipes; j++) {
        tmpls[j].type = type;
        tmpls[j].version = recversion;
        tmpls[j].buf = &(buf[tot]) + (j * split_send_fragment);
        tmpls[j].buflen = split_send_fragment;
      }
      s->rlayer.wpend_tot = maxpipes * split_send_fragment;
    } else {
      tmppipelen = n / maxpipes;
      remain = n % maxpipes;
      if (remain > 0)
        tmppipelen++;
      for (j = 0; j < maxpipes; j++) {
        tmpls[j].type = type;
        tmpls[j].version = recversion;
        tmpls[j].buf = &(buf[tot]) + lensofar;
        tmpls[j].buflen = tmppipelen;
        lensofar += tmppipelen;
        if (j + 1 == remain)
          tmppipelen.-;
      }
      s->rlayer.wpend_tot = n;
    }
    i = ossl_tls_handle_rlayer_return(s, 1, s->rlayer.wrlmethod->write_records(s->rlayer.wrl, tmpls, maxpipes), "ssl/record/rec_layer_s3.c", 476);
    if (i <= 0) {
      s->rlayer.wnum = tot;
      return i;
    }
    if (s->rlayer.wpend_tot == n || (type == 23 && (s->mode & 1U) != 0)) {
      *written = tot + s->rlayer.wpend_tot;
      s->rlayer.wpend_tot = 0;
      return 1;
    }
    n -= s->rlayer.wpend_tot;
    tot += s->rlayer.wpend_tot;
  }
}

c_fn int ossl_tls_handle_rlayer_return(SSL_CONNECTION * s, int writing, int ret, char * file, int line) {
  SSL * ssl = (&(s)->ssl);
  if (ret == 0) {
    s->rwstate = writing ? 2 : 3;
    ret = -1;
  } else {
    s->rwstate = 1;
    if (ret == -3) {
      if (writing) {
        ERR_new();
        ERR_set_debug(file, line, 0);
        ossl_statem_fatal(s, 80, (259 | ((1 << 18L) | (2 << 18L))), ((void *)0));
        ret = -2;
      } else
        if ((s->options & ((uint64_t)1 << (uint64_t)7)) != 0) {
          SSL_set_shutdown(ssl, 2);
          s->s3.warn_alert = 0;
        } else {
          ERR_new();
          ERR_set_debug(file, line, 0);
          ossl_statem_fatal(s, 50, 294, ((void *)0));
        }
    } else
      if (ret == -2) {
        int al = s->rlayer.rrlmethod->get_alert_code(s->rlayer.rrl);
        if (al != -1) {
          ERR_new();
          ERR_set_debug(file, line, 0);
          ossl_statem_fatal(s, al, 313, ((void *)0));
        } else {
          ossl_statem_send_fatal(s, -1);
        }
      }
    if (ret == -1 || ret == -3)
      ret = 0;
    else
      if (ret < -1)
        ret = -1;
  }
  return ret;
}

c_fn int ssl_release_record(SSL_CONNECTION * s, TLS_RECORD * rr, size_t length) {
  ((void)(0));
  if (rr->rechandle != ((void *)0)) {
    if (length == 0)
      length = rr->length;
    if (ossl_tls_handle_rlayer_return(s, 0, s->rlayer.rrlmethod->release_record(s->rlayer.rrl, rr->rechandle, length), "ssl/record/rec_layer_s3.c", 579) <= 0) {
      return 0;
    }
    if (length == rr->length)
      s->rlayer.curr_rec++;
  } else
    if (length == 0 || length == rr->length) {
      CRYPTO_free(rr->allocdata, "ssl/record/rec_layer_s3.c", 589);
      rr->allocdata = ((void *)0);
      s->rlayer.curr_rec++;
    }
  rr->length -= length;
  if (rr->length > 0)
    rr->off += length;
  else
    rr->off = 0;
  return 1;
}

c_fn int ssl3_read_bytes(SSL * ssl, uint8_t type, uint8_t * recvd_type, unsigned char * buf, size_t len, int peek, size_t * readbytes) {
  int i;
  int j;
  int ret;
  size_t n;
  size_t curr_rec;
  size_t totalbytes;
  TLS_RECORD * rr;
  void (*cb)(const SSL *, int, int) = ((void *)0);
  int is_tls13;
  SSL_CONNECTION * s = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  is_tls13 = (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536);
  if ((type != 0 && (type != 23) && (type != 22)) || (peek && (type != 23))) {
    (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 649, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if ((type == 22) && (s->rlayer.handshake_fragment_len > 0)) {
    unsigned char * src = s->rlayer.handshake_fragment;
    unsigned char * dst = buf;
    unsigned int k;
    n = 0;
    while ((len > 0) && (s->rlayer.handshake_fragment_len > 0)) {
      *dst++ = *src++;
      len.-;
      s->rlayer.handshake_fragment_len.-;
      n++;
    }
    for (k = 0; k < s->rlayer.handshake_fragment_len; k++)
      s->rlayer.handshake_fragment[k] = *src++;
    if (recvd_type != ((void *)0))
      *recvd_type = 22;
    *readbytes = n;
    return 1;
  }
  if (!ossl_statem_get_in_handshake(s) && SSL_in_init(ssl)) {
    i = s->handshake_func(ssl);
    if (i < 0)
      return i;
    if (i == 0)
      return -1;
  }
  start:
  s->rwstate = 1;
  if (s->rlayer.curr_rec >= s->rlayer.num_recs) {
    s->rlayer.curr_rec = s->rlayer.num_recs = 0;
    do {
      rr = &s->rlayer.tlsrecs[s->rlayer.num_recs];
      ret = ossl_tls_handle_rlayer_return(s, 0, s->rlayer.rrlmethod->read_record(s->rlayer.rrl, &rr->rechandle, &rr->version, &rr->type, &rr->data, &rr->length, ((void *)0), ((void *)0)), "ssl/record/rec_layer_s3.c", 713);
      if (ret <= 0) {
        return ret;
      }
      rr->off = 0;
      s->rlayer.num_recs++;
    } while (s->rlayer.rrlmethod->processed_read_pending(s->rlayer.rrl) && s->rlayer.num_recs < 32);
  }
  rr = &s->rlayer.tlsrecs[s->rlayer.curr_rec];
  if (s->rlayer.handshake_fragment_len > 0 && rr->type != 22 && (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) {
    (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 729, __func__), ossl_statem_fatal)((s), (10), (293), ((void *)0));
    return -1;
  }
  if (rr->type != 21 && rr->length != 0)
    s->rlayer.alert_count = 0;
  if (s->s3.change_cipher_spec && (rr->type != 22)) {
    (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 746, __func__), ossl_statem_fatal)((s), (10), (145), ((void *)0));
    return -1;
  }
  if (s->shutdown & 2) {
    s->rlayer.curr_rec++;
    s->rwstate = 1;
    return 0;
  }
  if (type == rr->type || (rr->type == 20 && type == 22 && recvd_type != ((void *)0) && !is_tls13)) {
    if (SSL_in_init(ssl) && type == 23 && ((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0)) {
      (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 775, __func__), ossl_statem_fatal)((s), (10), (100), ((void *)0));
      return -1;
    }
    if (type == 22 && rr->type == 20 && s->rlayer.handshake_fragment_len > 0) {
      (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 782, __func__), ossl_statem_fatal)((s), (10), (133), ((void *)0));
      return -1;
    }
    if (recvd_type != ((void *)0))
      *recvd_type = rr->type;
    if (len == 0) {
      if (rr->length == 0 && !ssl_release_record(s, rr, 0))
        return -1;
      return 0;
    }
    totalbytes = 0;
    curr_rec = s->rlayer.curr_rec;
    do {
      if (len - totalbytes > rr->length)
        n = rr->length;
      else
        n = len - totalbytes;
      memcpy(buf, &(rr->data[rr->off]), n);
      buf += n;
      if (peek) {
        if (rr->length == 0 && !ssl_release_record(s, rr, 0))
          return -1;
      } else {
        if (!ssl_release_record(s, rr, n))
          return -1;
      }
      if (rr->length == 0 || (peek && n == rr->length)) {
        rr++;
        curr_rec++;
      }
      totalbytes += n;
    } while (type == 23 && curr_rec < s->rlayer.num_recs && totalbytes < len);
    if (totalbytes == 0) {
      goto start;
    }
    *readbytes = totalbytes;
    return 1;
  }
  if (ssl->method->version == 65536 && (s->server || rr->type != 21)) {
    int min_version;
    int max_version;
    if (ssl_get_min_max_version(s, &min_version, &max_version, ((void *)0)) != 0) {
      (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 853, __func__), ossl_statem_fatal)((s), (40), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return -1;
    }
    s->version = min_version;
    (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 858, __func__), ossl_statem_fatal)((s), (10), (244), ((void *)0));
    return -1;
  }
  if (rr->type == 21) {
    unsigned int alert_level;
    unsigned int alert_descr;
    const unsigned char * alert_bytes = rr->data + rr->off;
    PACKET alert;
    if (!PACKET_buf_init(&alert, alert_bytes, rr->length) || !PACKET_get_1(&alert, &alert_level) || !PACKET_get_1(&alert, &alert_descr) || PACKET_remaining(&alert) != 0) {
      (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 876, __func__), ossl_statem_fatal)((s), (10), (205), ((void *)0));
      return -1;
    }
    if (s->msg_callback)
      s->msg_callback(0, s->version, 21, alert_bytes, 2, ssl, s->msg_callback_arg);
    if (s->info_callback != ((void *)0))
      cb = s->info_callback;
    else
      if (ssl->ctx->info_callback != ((void *)0))
        cb = ssl->ctx->info_callback;
    if (cb != ((void *)0)) {
      j = (alert_level << 8) | alert_descr;
      cb(ssl, (16384 | 4), j);
    }
    if ((!is_tls13 && alert_level == 1) || (is_tls13 && alert_descr == 90)) {
      s->s3.warn_alert = alert_descr;
      if (!ssl_release_record(s, rr, 0))
        return -1;
      s->rlayer.alert_count++;
      if (s->rlayer.alert_count == 5) {
        (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 903, __func__), ossl_statem_fatal)((s), (10), (409), ((void *)0));
        return -1;
      }
    }
    if (is_tls13 && alert_descr == 90) {
      goto start;
    } else
      if (alert_descr == 0 && (is_tls13 || alert_level == 1)) {
        s->shutdown |= 2;
        return 0;
      } else
        if (alert_level == 2 || is_tls13) {
          s->rwstate = 1;
          s->s3.fatal_alert = alert_descr;
          (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 921, __func__), ossl_statem_fatal)(s, -1, 1000 + alert_descr, "SSL alert number %d", alert_descr);
          s->shutdown |= 2;
          if (!ssl_release_record(s, rr, 0))
            return -1;
          SSL_CTX_remove_session(s->session_ctx, s->session);
          return 0;
        } else
          if (alert_descr == 100) {
            (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 938, __func__), ossl_statem_fatal)((s), (40), (339), ((void *)0));
            return -1;
          } else
            if (alert_level == 1) {
              goto start;
            }
    (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 945, __func__), ossl_statem_fatal)((s), (47), (246), ((void *)0));
    return -1;
  }
  if ((s->shutdown & 1) != 0) {
    if (rr->type == 22) {
      BIO * rbio;
      if (!(!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) {
        if (!ssl_release_record(s, rr, 0))
          return -1;
        if ((s->mode & 4U) != 0)
          goto start;
        s->rwstate = 3;
        rbio = SSL_get_rbio(ssl);
        BIO_clear_flags(rbio, ((1 | 2 | 4) | 8));
        BIO_set_flags(rbio, (1 | 8));
        return -1;
      }
    } else {
      if (!ssl_release_record(s, rr, 0))
        return -1;
      (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 984, __func__), ossl_statem_fatal)((s), (-1), (291), ((void *)0));
      return -1;
    }
  }
  if (rr->type == 22) {
    size_t dest_maxlen = (sizeof((s->rlayer.handshake_fragment)));
    unsigned char * dest = s->rlayer.handshake_fragment;
    size_t * dest_len = &s->rlayer.handshake_fragment_len;
    n = dest_maxlen - *dest_len;
    if (rr->length < n)
      n = rr->length;
    if (n > 0) {
      memcpy(dest + *dest_len, rr->data + rr->off, n);
      *dest_len += n;
    }
    if ((n > 0 || rr->length == 0) && !ssl_release_record(s, rr, n))
      return -1;
    if (*dest_len < dest_maxlen)
      goto start;
  }
  if (rr->type == 20) {
    (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 1021, __func__), ossl_statem_fatal)((s), (10), (133), ((void *)0));
    return -1;
  }
  if ((s->rlayer.handshake_fragment_len >= 4) && !ossl_statem_get_in_handshake(s)) {
    int ined = (s->early_data_state == SSL_EARLY_DATA_READING);
    ossl_statem_set_in_init(s, 1);
    i = s->handshake_func(ssl);
    if (i < 0)
      return i;
    if (i == 0) {
      return -1;
    }
    if (ined)
      return -1;
    if (!(s->mode & 4U)) {
      if (!RECORD_LAYER_read_pending(&s->rlayer)) {
        BIO * bio;
        s->rwstate = 3;
        bio = SSL_get_rbio(ssl);
        BIO_clear_flags(bio, ((1 | 2 | 4) | 8));
        BIO_set_flags(bio, (1 | 8));
        return -1;
      }
    }
    goto start;
  }
  switch (rr->type) {
  default:
    (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 1080, __func__), ossl_statem_fatal)((s), (10), (245), ((void *)0));
  return -1;
  case 20:
  case 21:
  case 22:
    (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 1090, __func__), ossl_statem_fatal)((s), (10), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return -1;
  case 23:
    if (ossl_statem_app_data_allowed(s)) {
      s->s3.in_read_app_data = 2;
      return -1;
    } else
      if (ossl_statem_skip_early_data(s)) {
        if (!ossl_early_data_count_ok(s, rr->length, ((6 * (16 + 1)) + 2), 0)) {
          return -1;
        }
        if (!ssl_release_record(s, rr, 0))
          return -1;
        goto start;
      } else {
        (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 1122, __func__), ossl_statem_fatal)((s), (10), (245), ((void *)0));
        return -1;
      }
  }
}

c_proto static void rlayer_msg_callback_wrapper(int arg0, int arg1, int arg2, const void * arg3, size_t arg4, void * arg5);

c_fn static void rlayer_msg_callback_wrapper(int write_p, int version, int content_type, const void * buf, size_t len, void * cbarg) {
  SSL_CONNECTION * s = cbarg;
  SSL * ssl = ((s)->user_ssl);
  if (s->msg_callback != ((void *)0))
    s->msg_callback(write_p, version, content_type, buf, len, ssl, s->msg_callback_arg);
}

c_proto static int rlayer_security_wrapper(void * arg0, int arg1, int arg2, int arg3, void * arg4);

c_fn static int rlayer_security_wrapper(void * cbarg, int op, int bits, int nid, void * other) {
  SSL_CONNECTION * s = cbarg;
  return ssl_security(s, op, bits, nid, other);
}

c_proto static size_t rlayer_padding_wrapper(void * arg0, int arg1, size_t arg2);

c_fn static size_t rlayer_padding_wrapper(void * cbarg, int type, size_t len) {
  SSL_CONNECTION * s = cbarg;
  SSL * ssl = ((s)->user_ssl);
  return s->rlayer.record_padding_cb(ssl, type, len, s->rlayer.record_padding_arg);
}

c_proto static int rlayer_dtls_get_urxe_packet(void * arg0, unsigned char * * arg1, size_t * arg2, void * * arg3);

c_fn static int rlayer_dtls_get_urxe_packet(void * cbarg, unsigned char * * data, size_t * len, void * * packet_handle) {
  SSL_CONNECTION * s = cbarg;
  DGRAM_URXE * urxe;
  if (s == ((void *)0) || s->d1 == ((void *)0) || s->d1->rx == ((void *)0))
    return 0;
  urxe = ossl_dtls_read_datagram(s->d1->rx);
  if (urxe == ((void *)0) && s->d1->listener != ((void *)0)) {
    ossl_dgram_demux_pump(s->d1->rx->demux);
    urxe = ossl_dtls_read_datagram(s->d1->rx);
  }
  if (urxe == ((void *)0) && s->d1->listener != ((void *)0) && ossl_dtls_blocking((&(s)->ssl)) && ossl_dtls_conn_wait_for_datagram((&(s)->ssl)))
    urxe = ossl_dtls_read_datagram(s->d1->rx);
  if (urxe == ((void *)0))
    return 0;
  *data = ossl_dgram_urxe_data(urxe);
  *len = urxe->data_len;
  *packet_handle = urxe;
  return 1;
}

c_proto static void rlayer_dtls_release_urxe_packet(void * arg0, void * arg1);

c_fn static void rlayer_dtls_release_urxe_packet(void * cbarg, void * packet_handle) {
  SSL_CONNECTION * s = cbarg;
  DGRAM_URXE * urxe = packet_handle;
  if (s != ((void *)0) && s->d1 != ((void *)0) && s->d1->rx != ((void *)0) && urxe != ((void *)0))
    ossl_dtls_rx_release_urxe(s->d1->rx, urxe);
}

c_proto static int rlayer_dtls_block_for_write(void * arg0);

c_fn static int rlayer_dtls_block_for_write(void * cbarg) {
  SSL_CONNECTION * s = cbarg;
  if (s == ((void *)0) || s->d1 == ((void *)0) || s->d1->listener == ((void *)0) || !ossl_dtls_blocking((&(s)->ssl)))
    return 0;
  return ossl_dtls_conn_wait_for_write((&(s)->ssl));
}

c_global static const OSSL_DISPATCH rlayer_dispatch[8] = { { 1, (void (*)(void))ossl_statem_skip_early_data }, { 2, (void (*)(void))rlayer_msg_callback_wrapper }, { 3, (void (*)(void))rlayer_security_wrapper }, { 4, (void (*)(void))rlayer_padding_wrapper }, { 5, (void (*)(void))rlayer_dtls_get_urxe_packet }, { 6, (void (*)(void))rlayer_dtls_release_urxe_packet }, { 7, (void (*)(void))rlayer_dtls_block_for_write }, { 0, ((void *)0) } };

c_fn void ossl_ssl_set_custom_record_layer(SSL_CONNECTION * s, const OSSL_RECORD_METHOD * meth, void * rlarg) {
  s->rlayer.custom_rlmethod = meth;
  s->rlayer.rlarg = rlarg;
}

c_fn static const OSSL_RECORD_METHOD * ssl_select_next_record_layer(SSL_CONNECTION * s, int direction, int level) {
  if (s->rlayer.custom_rlmethod != ((void *)0))
    return s->rlayer.custom_rlmethod;
  if (level == 0) {
    if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8))
      return &ossl_dtls_record_method;
    return &ossl_tls_record_method;
  }
  return direction == 0 ? s->rlayer.rrlmethod : s->rlayer.wrlmethod;
}

c_fn static int ssl_post_record_layer_select(SSL_CONNECTION * s, int direction) {
  const OSSL_RECORD_METHOD * thismethod;
  OSSL_RECORD_LAYER * thisrl;
  if (direction == 0) {
    thismethod = s->rlayer.rrlmethod;
    thisrl = s->rlayer.rrl;
  } else {
    thismethod = s->rlayer.wrlmethod;
    thisrl = s->rlayer.wrl;
  }
  if (((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0) && thismethod->set_first_handshake != ((void *)0))
    thismethod->set_first_handshake(thisrl, 1);
  if (s->max_pipelines != 0 && thismethod->set_max_pipelines != ((void *)0))
    thismethod->set_max_pipelines(thisrl, s->max_pipelines);
  return 1;
}

c_fn int ssl_set_new_record_layer(SSL_CONNECTION * s, int version, int direction, int level, unsigned char * secret, size_t secretlen, unsigned char * snkey, unsigned char * key, size_t keylen, unsigned char * iv, size_t ivlen, unsigned char * mackey, size_t mackeylen, const EVP_CIPHER * snciph, const EVP_CIPHER * ciph, size_t taglen, int mactype, const EVP_MD * md, const SSL_COMP * comp, const EVP_MD * kdfdigest) {
  OSSL_PARAM options[5];
  OSSL_PARAM * opts = options;
  OSSL_PARAM settings[6];
  OSSL_PARAM * set = settings;
  const OSSL_RECORD_METHOD * * thismethod;
  OSSL_RECORD_LAYER * * thisrl;
  OSSL_RECORD_LAYER * newrl = ((void *)0);
  BIO * thisbio;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  const OSSL_RECORD_METHOD * meth;
  int use_etm;
  int stream_mac = 0;
  int tlstree = 0;
  unsigned int maxfrag = (direction == 1) ? ssl_get_max_send_fragment(s) : 16384;
  int use_early_data = 0;
  uint32_t max_early_data;
  COMP_METHOD * compm = (comp == ((void *)0)) ? ((void *)0) : comp->method;
  uint64_t epoch_zero;
  uint64_t seq;
  int use_urxe = 0;
  if (direction == 0) {
    if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
      if (s->rlayer.curr_rec < s->rlayer.num_recs) {
        (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 1352, __func__), ossl_statem_fatal)((s), (10), (244), ((void *)0));
        return 0;
      }
    } else {
      if (!__builtin_expect(!!((s->rlayer.curr_rec == s->rlayer.num_recs) != 0), 1)) {
        (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 1362, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
    }
  }
  meth = ssl_select_next_record_layer(s, direction, level);
  if (direction == 0) {
    thismethod = &s->rlayer.rrlmethod;
    thisrl = &s->rlayer.rrl;
    thisbio = s->rbio;
  } else {
    thismethod = &s->rlayer.wrlmethod;
    thisrl = &s->rlayer.wrl;
    thisbio = s->wbio;
  }
  if (meth == ((void *)0))
    meth = *thismethod;
  if (!__builtin_expect(!!((meth != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 1384, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  *opts++ = OSSL_PARAM_construct_uint64(OSSL_LIBSSL_RECORD_LAYER_PARAM_options, &s->options);
  *opts++ = OSSL_PARAM_construct_uint32(OSSL_LIBSSL_RECORD_LAYER_PARAM_mode, &s->mode);
  if (direction == 0) {
    *opts++ = OSSL_PARAM_construct_size_t(OSSL_LIBSSL_RECORD_LAYER_read_buffer_len, &s->rlayer.default_read_buf_len);
    *opts++ = OSSL_PARAM_construct_int(OSSL_LIBSSL_RECORD_LAYER_PARAM_read_ahead, &s->rlayer.read_ahead);
  } else {
    *opts++ = OSSL_PARAM_construct_size_t(OSSL_LIBSSL_RECORD_LAYER_PARAM_block_padding, &s->rlayer.block_padding);
    *opts++ = OSSL_PARAM_construct_size_t(OSSL_LIBSSL_RECORD_LAYER_PARAM_hs_padding, &s->rlayer.hs_padding);
  }
  *opts = OSSL_PARAM_construct_end();
  if (direction == 0) {
    use_etm = (s->s3.flags & 256) ? 1 : 0;
    if ((s->mac_flags & 1) != 0)
      stream_mac = 1;
    if ((s->mac_flags & 4) != 0)
      tlstree = 1;
  } else {
    use_etm = (s->s3.flags & 1024) ? 1 : 0;
    if ((s->mac_flags & 2) != 0)
      stream_mac = 1;
    if ((s->mac_flags & 8) != 0)
      tlstree = 1;
  }
  if (use_etm)
    *set++ = OSSL_PARAM_construct_int(OSSL_LIBSSL_RECORD_LAYER_PARAM_use_etm, &use_etm);
  if (stream_mac)
    *set++ = OSSL_PARAM_construct_int(OSSL_LIBSSL_RECORD_LAYER_PARAM_stream_mac, &stream_mac);
  if (tlstree)
    *set++ = OSSL_PARAM_construct_int(OSSL_LIBSSL_RECORD_LAYER_PARAM_tlstree, &tlstree);
  if (direction == 0 && s->session != ((void *)0) && (((s->session->ext.max_fragment_len_mode) >= 1) && ((s->session->ext.max_fragment_len_mode) <= 4)))
    maxfrag = (512U << (s->session->ext.max_fragment_len_mode - 1));
  if (maxfrag != 16384)
    *set++ = OSSL_PARAM_construct_uint(OSSL_LIBSSL_RECORD_LAYER_PARAM_max_frag_len, &maxfrag);
  if (s->server && direction == 0) {
    use_early_data = (level == 1 || level == 2);
  } else
    if (!s->server && direction == 1) {
      use_early_data = (level == 1);
    }
  if (use_early_data) {
    max_early_data = ossl_get_max_early_data(s);
    if (max_early_data != 0)
      *set++ = OSSL_PARAM_construct_uint32(OSSL_LIBSSL_RECORD_LAYER_PARAM_max_early_data, &max_early_data);
  }
  *set = OSSL_PARAM_construct_end();
  if (direction == 1 && ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && s->rlayer.wrl != ((void *)0) && meth->get_epoch(s->rlayer.wrl, &epoch_zero) == 1 && epoch_zero == 0) {
    if (meth->get_sequence(s->rlayer.wrl, &seq) != 1) {
      (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 1482, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    s->rlayer.wlayer_epoch_zero_sequence = seq;
  }
  for (; ; ) {
    int rlret;
    BIO * prev = ((void *)0);
    BIO * next = ((void *)0);
    uint64_t epoch = 0;
    OSSL_DISPATCH rlayer_dispatch_tmp[8];
    size_t i;
    size_t j;
    if (direction == 0) {
      prev = s->rlayer.rrlnext;
      if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && level != 0)
        epoch = dtls1_get_epoch(s, 1);
      if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8))
        next = BIO_new(BIO_s_dgram_mem());
      else
        next = BIO_new(BIO_s_mem());
      if (next == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 1510, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
      s->rlayer.rrlnext = next;
    } else {
      if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && level != 0)
        epoch = dtls1_get_epoch(s, 2);
    }
    for (i = 0, j = 0; i < ((sizeof((rlayer_dispatch))) / (sizeof(((rlayer_dispatch)[0])))); i++) {
      switch (rlayer_dispatch[i].function_id) {
      case 2:
        if (s->msg_callback == ((void *)0))
          continue;
      break;
      case 4:
        if (s->rlayer.record_padding_cb == ((void *)0))
          continue;
      break;
      default:
        break;
      }
      rlayer_dispatch_tmp[j++] = rlayer_dispatch[i];
    }
    if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && s->d1 != ((void *)0)) {
      if (direction == 0 && s->d1->rx != ((void *)0))
        use_urxe = 1;
    }
    rlret = meth->new_record_layer(sctx->libctx, sctx->propq, version, s->server, direction, level, epoch, secret, secretlen, snkey, key, keylen, iv, ivlen, mackey, mackeylen, snciph, ciph, taglen, mactype, md, compm, kdfdigest, prev, thisbio, next, use_urxe, settings, options, rlayer_dispatch_tmp, s, s->rlayer.rlarg, &newrl);
    BIO_free(prev);
    switch (rlret) {
    case -2:
      (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 1564, __func__), ossl_statem_fatal)((s), (80), (313), ((void *)0));
    return 0;
    case -1:
      if (*thismethod != meth && *thismethod != ((void *)0)) {
        meth = *thismethod;
        continue;
      }
    (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 1576, __func__), ossl_statem_fatal)((s), (80), (322), ((void *)0));
    return 0;
    case 1:
      break;
    default:
      (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 1584, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
    }
    break;
  }
  if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && direction == 0 && *thismethod != ((void *)0) && meth->set_prev_epoch_rl != ((void *)0)) {
    if (!meth->set_prev_epoch_rl(newrl, *thisrl)) {
      (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 1610, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  } else
    if (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) || direction == 0 || !dtls1_sent_buffer_uses_current_wrl(s)) {
      if (*thismethod != ((void *)0) && !(*thismethod)->free(*thisrl)) {
        (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 1617, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
    }
  if (direction == 1 && ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && meth->get_epoch(newrl, &epoch_zero) == 1 && epoch_zero == 0) {
    if (meth->set_sequence(newrl, s->rlayer.wlayer_epoch_zero_sequence) != 1) {
      (ERR_new(), ERR_set_debug("ssl/record/rec_layer_s3.c", 1635, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  }
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && s->d1 != ((void *)0) && meth->set1_peer != ((void *)0) && BIO_ADDR_family(&s->d1->peer_addr) != 0)
    meth->set1_peer(newrl, &s->d1->peer_addr);
  *thisrl = newrl;
  *thismethod = meth;
  return ssl_post_record_layer_select(s, direction);
}

c_fn int ssl_set_record_protocol_version(SSL_CONNECTION * s, int vers) {
  if ((s->negotiated_version != 0 && s->negotiated_version != vers) || !__builtin_expect(!!((s->rlayer.rrlmethod != ((void *)0)) != 0), 1) || !__builtin_expect(!!((s->rlayer.wrlmethod != ((void *)0)) != 0), 1) || !s->rlayer.rrlmethod->set_protocol_version(s->rlayer.rrl, vers) || !s->rlayer.wrlmethod->set_protocol_version(s->rlayer.wrl, vers))
    return 0;
  s->negotiated_version = vers;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.SslRecord.RecLayerS3
