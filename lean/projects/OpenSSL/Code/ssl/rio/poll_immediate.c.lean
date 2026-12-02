import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslRio.PollImmediate

open C99

c_tu_begin sourceTU "ssl/rio/poll_immediate.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef __int32_t int32_t;

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OSSL_sleep(uint64_t millis);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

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

c_proto int BIO_get_rpoll_descriptor(BIO * b, BIO_POLL_DESCRIPTOR * desc);

c_proto int BIO_get_wpoll_descriptor(BIO * b, BIO_POLL_DESCRIPTOR * desc);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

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

c_proto BIO * SSL_get_rbio(const SSL * s);

c_proto BIO * SSL_get_wbio(const SSL * s);

c_proto int SSL_is_dtls(const SSL * s);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_proto int SSL_get_event_timeout(SSL * s, struct timeval * tv, int * is_infinite);

c_proto int SSL_get_rpoll_descriptor(SSL * s, BIO_POLL_DESCRIPTOR * desc);

c_proto int SSL_get_wpoll_descriptor(SSL * s, BIO_POLL_DESCRIPTOR * desc);

c_proto int SSL_net_read_desired(SSL * s);

c_proto int SSL_net_write_desired(SSL * s);

c_struct ssl_poll_item_st {
  BIO_POLL_DESCRIPTOR desc;
  uint64_t events;
  uint64_t revents;
};

c_typedef struct ssl_poll_item_st SSL_POLL_ITEM;

c_typedef int (*ssl_ct_validation_cb)(const CT_POLICY_EVAL_CTX *, const struct stack_st_SCT *, void *);

c_typedef int SSL_TICKET_STATUS;

c_typedef int SSL_TICKET_RETURN;

c_typedef int (*SSL_CTX_generate_session_ticket_fn)(SSL *, void *);

c_typedef SSL_TICKET_RETURN (*SSL_CTX_decrypt_session_ticket_fn)(SSL *, SSL_SESSION *, const unsigned char *, size_t, SSL_TICKET_STATUS, void *);

c_typedef unsigned int (*DTLS_timer_cb)(SSL *, unsigned int);

c_typedef int (*SSL_allow_early_data_cb_fn)(SSL *, void *);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_typedef void (*ossl_msg_cb)(int, int, int, const void *, size_t, SSL *, void *);

c_fwd struct ssl_token_store_st;

c_typedef struct ssl_token_store_st SSL_TOKEN_STORE;

c_fwd struct quic_reactor_wait_ctx_st;

c_typedef struct quic_reactor_wait_ctx_st QUIC_REACTOR_WAIT_CTX;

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

c_struct pollfd {
  int fd;
  short events;
  short revents;
};

c_union bio_addr_st {
  struct sockaddr sa;
  struct sockaddr_in6 s_in6;
  struct sockaddr_in s_in;
  struct sockaddr_un s_un;
};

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
c_fn static inline OSSL_TIME ossl_time_from_timeval(struct timeval tv) {
  OSSL_TIME t;
  if (tv.tv_sec < 0)
    return ossl_time_zero();
  t.t = tv.tv_sec * ((uint64_t)1000000000) + tv.tv_usec * ((((uint64_t)1000000000) / 1000) / 1000);
  return t;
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
c_fn static inline OSSL_TIME ossl_time_add(OSSL_TIME a, OSSL_TIME b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_add_time(a.t, b.t, &err);
  return err ? ossl_time_infinite() : r;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_min(OSSL_TIME a, OSSL_TIME b) {
  return a.t < b.t ? a : b;
}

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

c_fwd struct crypto_mutex_st;

c_typedef struct crypto_mutex_st CRYPTO_MUTEX;

c_fwd struct crypto_condvar_st;

c_typedef struct crypto_condvar_st CRYPTO_CONDVAR;

c_proto void ossl_crypto_mutex_lock(CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_mutex_unlock(CRYPTO_MUTEX * mutex);

c_proto int ossl_quic_conn_poll_events(SSL * ssl, uint64_t events, int do_tick, uint64_t * revents);

c_proto int ossl_quic_get_notifier_fd(SSL * ssl);

c_proto void ossl_quic_enter_blocking_section(SSL * ssl, QUIC_REACTOR_WAIT_CTX * wctx);

c_proto void ossl_quic_deregister_blocking_section(SSL * ssl, QUIC_REACTOR_WAIT_CTX * wctx);

c_struct rio_notifier_st {
  int rfd;
  int wfd;
};

c_typedef struct rio_notifier_st RIO_NOTIFIER;

c_pp "__attribute__((unused))"
c_fn static inline int ossl_rio_notifier_as_fd(RIO_NOTIFIER * nfy) {
  return nfy->rfd;
}

c_fwd struct quic_reactor_wait_slot_st;

c_typedef struct quic_reactor_wait_slot_st QUIC_REACTOR_WAIT_SLOT;

c_fwd struct ossl_list_st_quic_reactor_wait_slot;

c_typedef struct ossl_list_st_quic_reactor_wait_slot OSSL_LIST_quic_reactor_wait_slot;

c_struct ossl_list_st_quic_reactor_wait_slot {
  QUIC_REACTOR_WAIT_SLOT * alpha;
  QUIC_REACTOR_WAIT_SLOT * omega;
  size_t num_elems;
};

c_struct quic_reactor_wait_ctx_st {
  OSSL_LIST_quic_reactor_wait_slot slots;
};

c_proto void ossl_quic_reactor_wait_ctx_init(QUIC_REACTOR_WAIT_CTX * ctx);

c_proto void ossl_quic_reactor_wait_ctx_cleanup(QUIC_REACTOR_WAIT_CTX * ctx);

c_proto void ossl_quic_reactor_wait_ctx_drain(QUIC_REACTOR_WAIT_CTX * ctx);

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

c_proto int ossl_dtls_listener_poll_events(SSL * s, uint64_t events, int do_tick, uint64_t * revents);

c_proto int ossl_dtls_conn_poll_events(SSL * s, uint64_t events, int do_tick, uint64_t * revents);

c_proto void ossl_dtls_listener_enter_blocking_section(SSL * s);

c_proto int ossl_dtls_listener_deregister_blocking_section(SSL * s, uint64_t * generation);

c_proto void ossl_dtls_listener_wait_for_notifier_clear(SSL * s, uint64_t generation);

c_proto int ossl_dtls_tick(DTLS_LISTENER * dl);

c_proto int ossl_dtls_listener_has_pending_input(SSL * s);

c_struct rio_poll_builder_st {
  struct pollfd * pfd_heap;
  struct pollfd pfds[32];
  size_t pfd_num;
  size_t pfd_alloc;
};

c_typedef struct rio_poll_builder_st RIO_POLL_BUILDER;

c_proto int ossl_rio_poll_builder_init(RIO_POLL_BUILDER * rpb);

c_proto void ossl_rio_poll_builder_cleanup(RIO_POLL_BUILDER * rpb);

c_proto int ossl_rio_poll_builder_add_fd(RIO_POLL_BUILDER * rpb, int fd, int want_read, int want_write);

c_proto int ossl_rio_poll_builder_poll(RIO_POLL_BUILDER * rpb, OSSL_TIME deadline);

c_global extern void (*ossl_quic_poll_translate_test_step_cb)(size_t, void *);

c_global extern void * ossl_quic_poll_translate_test_step_cb_arg;

c_struct dtls_poll_wait_slot_st {
  struct dtls_poll_wait_slot_st * next;
  SSL * listener;
  uint64_t generation;
  int need_wait;
};

c_typedef struct dtls_poll_wait_slot_st DTLS_POLL_WAIT_SLOT;

c_struct poll_wait_ctx_st {
  QUIC_REACTOR_WAIT_CTX quic;
  DTLS_POLL_WAIT_SLOT * dtls;
};

c_typedef struct poll_wait_ctx_st POLL_WAIT_CTX;

c_global void (*ossl_quic_poll_translate_test_step_cb)(size_t, void *) = ((void *)0);

c_global void * ossl_quic_poll_translate_test_step_cb_arg = ((void *)0);

c_fn static int poll_translate_ssl_quic(SSL * ssl, QUIC_REACTOR_WAIT_CTX * wctx, RIO_POLL_BUILDER * rpb, uint64_t events, int * abort_blocking) {
  BIO_POLL_DESCRIPTOR rd;
  BIO_POLL_DESCRIPTOR wd;
  int fd1 = -1;
  int fd2 = -1;
  int fd_nfy = -1;
  int fd1_r = 0;
  int fd1_w = 0;
  int fd2_w = 0;
  if (SSL_net_read_desired(ssl)) {
    if (!SSL_get_rpoll_descriptor(ssl, &rd)) {
      (ERR_new(), ERR_set_debug("ssl/rio/poll_immediate.c", 92, __func__), ERR_set_error)(20, 418, "SSL_poll requires the network BIOs underlying a QUIC SSL object provide poll descriptors");
      return 0;
    }
    if (rd.type != 1) {
      (ERR_new(), ERR_set_debug("ssl/rio/poll_immediate.c", 99, __func__), ERR_set_error)(20, 418, "SSL_poll requires the poll descriptors of the network BIOs underlying a QUIC SSL object be of socket type");
      return 0;
    }
    fd1 = rd.value.fd;
    fd1_r = 1;
  }
  if (SSL_net_write_desired(ssl)) {
    if (!SSL_get_wpoll_descriptor(ssl, &wd)) {
      (ERR_new(), ERR_set_debug("ssl/rio/poll_immediate.c", 112, __func__), ERR_set_error)(20, 418, "SSL_poll requires the network BIOs underlying a QUIC SSL object provide poll descriptors");
      return 0;
    }
    if (wd.type != 1) {
      (ERR_new(), ERR_set_debug("ssl/rio/poll_immediate.c", 119, __func__), ERR_set_error)(20, 418, "SSL_poll requires the poll descriptors of the network BIOs underlying a QUIC SSL object be of socket type");
      return 0;
    }
    fd2 = wd.value.fd;
    fd2_w = 1;
  }
  if (fd2 == fd1) {
    fd2 = -1;
    fd1_w = fd2_w;
  }
  if (fd1 != -1)
    if (!ossl_rio_poll_builder_add_fd(rpb, fd1, fd1_r, fd1_w))
      return 0;
  if (fd2 != -1 && fd2_w)
    if (!ossl_rio_poll_builder_add_fd(rpb, fd2, 0, fd2_w))
      return 0;
  fd_nfy = ossl_quic_get_notifier_fd(ssl);
  if (fd_nfy != -1) {
    uint64_t revents = 0;
    if (!ossl_rio_poll_builder_add_fd(rpb, fd_nfy, 1, 0))
      return 0;
    ossl_quic_enter_blocking_section(ssl, wctx);
    if (!ossl_quic_conn_poll_events(ssl, events, 0, &revents)) {
      ossl_quic_deregister_blocking_section(ssl, wctx);
      return 0;
    }
    if (revents != 0) {
      ossl_quic_deregister_blocking_section(ssl, wctx);
      *abort_blocking = 1;
      return 1;
    }
  }
  return 1;
}

c_fn static void postpoll_translation_deregister_ssl_quic(SSL * ssl, QUIC_REACTOR_WAIT_CTX * wctx) {
  if (ossl_quic_get_notifier_fd(ssl) != -1)
    ossl_quic_deregister_blocking_section(ssl, wctx);
}

c_fn static int poll_register_dtls_listener(POLL_WAIT_CTX * wctx, SSL * listener) {
  DTLS_POLL_WAIT_SLOT * slot;
  for (slot = wctx->dtls; slot != ((void *)0); slot = slot->next)
    if (slot->listener == listener)
      return 1;
  if ((slot = CRYPTO_zalloc((sizeof((*slot))), "ssl/rio/poll_immediate.c", 202)) == ((void *)0))
    return 0;
  slot->listener = listener;
  slot->next = wctx->dtls;
  wctx->dtls = slot;
  ossl_dtls_listener_enter_blocking_section(listener);
  return 1;
}

c_fn static int poll_translate_ssl_dtls_listener(SSL * ssl, POLL_WAIT_CTX * wctx, RIO_POLL_BUILDER * rpb, uint64_t events, int * abort_blocking) {
  BIO * rbio;
  BIO_POLL_DESCRIPTOR desc;
  DTLS_LISTENER * dl = (DTLS_LISTENER *)ssl;
  uint64_t revents = 0;
  int nfd;
  rbio = SSL_get_rbio(ssl);
  if (rbio == ((void *)0))
    return 0;
  if (!BIO_get_rpoll_descriptor(rbio, &desc) || desc.type != 1) {
    (ERR_new(), ERR_set_debug("ssl/rio/poll_immediate.c", 230, __func__), ERR_set_error)(20, 418, "DTLS listener requires a socket BIO for blocking poll");
    return 0;
  }
  if (ossl_dtls_listener_has_pending_input(ssl)) {
    *abort_blocking = 1;
    return 1;
  }
  if (!ossl_rio_poll_builder_add_fd(rpb, desc.value.fd, 1, 0))
    return 0;
  if (dl->have_notifier) {
    nfd = ossl_rio_notifier_as_fd(&dl->notifier);
    if (nfd != -1) {
      if (!ossl_rio_poll_builder_add_fd(rpb, nfd, 1, 0))
        return 0;
      if (!poll_register_dtls_listener(wctx, ssl))
        return 0;
      if (!ossl_dtls_listener_poll_events(ssl, events, 0, &revents))
        return 0;
      if (revents != 0 || ossl_dtls_listener_has_pending_input(ssl)) {
        *abort_blocking = 1;
        return 1;
      }
    }
  }
  return 1;
}

c_fn static int poll_translate_ssl_dtls_conn(SSL * ssl, POLL_WAIT_CTX * wctx, RIO_POLL_BUILDER * rpb, uint64_t events, int * abort_blocking) {
  BIO * rbio;
  BIO * wbio;
  BIO_POLL_DESCRIPTOR rdesc;
  BIO_POLL_DESCRIPTOR wdesc;
  int rfd = -1;
  int wfd = -1;
  int nfd = -1;
  SSL_CONNECTION * sc;
  DTLS_LISTENER * dl = ((void *)0);
  int has_pending;
  sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (sc != ((void *)0) && sc->d1 != ((void *)0) && sc->d1->listener != ((void *)0))
    dl = (DTLS_LISTENER *)sc->d1->listener;
  if ((events & (1U << 6)) != 0) {
    rbio = SSL_get_rbio(ssl);
    if (rbio == ((void *)0) && dl != ((void *)0)) {
      ossl_dtls_tick(dl);
      if (ossl_dtls_listener_has_pending_input(sc->d1->listener)) {
        *abort_blocking = 1;
        return 1;
      }
      if (sc->d1->rx != ((void *)0)) {
        ossl_crypto_mutex_lock(sc->d1->rx->mutex);
        has_pending = !ossl_list_urxe_is_empty(&sc->d1->rx->urxe_pending);
        ossl_crypto_mutex_unlock(sc->d1->rx->mutex);
        if (has_pending) {
          *abort_blocking = 1;
          return 1;
        }
      }
      if (dl->have_notifier) {
        nfd = ossl_rio_notifier_as_fd(&dl->notifier);
        if (nfd != -1) {
          if (!ossl_rio_poll_builder_add_fd(rpb, nfd, 1, 0))
            return 0;
          if (!poll_register_dtls_listener(wctx, sc->d1->listener))
            return 0;
          has_pending = ossl_dtls_listener_has_pending_input(sc->d1->listener);
          if (!has_pending && sc->d1->rx != ((void *)0)) {
            ossl_crypto_mutex_lock(sc->d1->rx->mutex);
            has_pending = !ossl_list_urxe_is_empty(&sc->d1->rx->urxe_pending);
            ossl_crypto_mutex_unlock(sc->d1->rx->mutex);
          }
          if (has_pending) {
            *abort_blocking = 1;
            return 1;
          }
        }
      }
      rbio = SSL_get_rbio(sc->d1->listener);
    }
    if (rbio != ((void *)0)) {
      if (BIO_get_rpoll_descriptor(rbio, &rdesc) && rdesc.type == 1)
        rfd = rdesc.value.fd;
    }
  }
  if ((events & (1U << 7)) != 0) {
    wbio = SSL_get_wbio(ssl);
    if (wbio != ((void *)0)) {
      if (BIO_get_wpoll_descriptor(wbio, &wdesc) && wdesc.type == 1)
        wfd = wdesc.value.fd;
    }
  }
  if (rfd != -1 && wfd == rfd) {
    if (!ossl_rio_poll_builder_add_fd(rpb, rfd, 1, 1))
      return 0;
  } else {
    if (rfd != -1)
      if (!ossl_rio_poll_builder_add_fd(rpb, rfd, 1, 0))
        return 0;
    if (wfd != -1)
      if (!ossl_rio_poll_builder_add_fd(rpb, wfd, 0, 1))
        return 0;
  }
  return 1;
}

c_fn static void postpoll_translation_cleanup(SSL_POLL_ITEM * items, size_t num_items, size_t stride, POLL_WAIT_CTX * wctx) {
  DTLS_POLL_WAIT_SLOT * slot;
  DTLS_POLL_WAIT_SLOT * next;
  SSL_POLL_ITEM * item;
  SSL * ssl;
  size_t i;
  for (slot = wctx->dtls; slot != ((void *)0); slot = slot->next)
    slot->need_wait = ossl_dtls_listener_deregister_blocking_section(slot->listener, &slot->generation);
  for (i = 0; i < num_items; ++i) {
    item = &(*(SSL_POLL_ITEM *)((char *)(items) + (i) * (stride)));
    switch (item->desc.type) {
    case 2:
      ssl = item->desc.value.ssl;
    if (ssl == ((void *)0))
      break;
    switch (ssl->type) {
    case 130:
    case 128:
    case 129:
      postpoll_translation_deregister_ssl_quic(ssl, &wctx->quic);
    break;
    default:
      break;
    }
    break;
    default:
      break;
    }
  }
  ossl_quic_reactor_wait_ctx_drain(&wctx->quic);
  for (slot = wctx->dtls; slot != ((void *)0); slot = next) {
    next = slot->next;
    if (slot->need_wait)
      ossl_dtls_listener_wait_for_notifier_clear(slot->listener, slot->generation);
    CRYPTO_free(slot, "ssl/rio/poll_immediate.c", 488);
  }
  wctx->dtls = ((void *)0);
}

c_fn static int poll_translate(SSL_POLL_ITEM * items, size_t num_items, size_t stride, POLL_WAIT_CTX * wctx, RIO_POLL_BUILDER * rpb, OSSL_TIME * p_earliest_wakeup_deadline, int * abort_blocking, int bound_by_event_timeout, size_t * p_result_count) {
  int ok = 1;
  SSL_POLL_ITEM * item;
  size_t result_count = 0;
  SSL * ssl;
  OSSL_TIME earliest_wakeup_deadline = ossl_time_infinite();
  struct timeval timeout;
  int is_infinite = 0;
  size_t i;
  for (i = 0; i < num_items; ++i) {
    item = &(*(SSL_POLL_ITEM *)((char *)(items) + (i) * (stride)));
    if (ossl_quic_poll_translate_test_step_cb != ((void *)0))
      ossl_quic_poll_translate_test_step_cb(i, ossl_quic_poll_translate_test_step_cb_arg);
    switch (item->desc.type) {
    case 2:
      ssl = item->desc.value.ssl;
    if (ssl == ((void *)0))
      break;
    switch (ssl->type) {
    case 130:
    case 128:
    case 129:
      if (!poll_translate_ssl_quic(ssl, &wctx->quic, rpb, item->events, abort_blocking))
        do {
          size_t idx_ = (i);
          (*(SSL_POLL_ITEM *)((char *)(items) + (idx_) * (stride))).revents = (1U << 0);
          ++result_count;
          do {
            size_t j;
            for (j = (idx_ + 1); j < num_items; ++j)
              (*(SSL_POLL_ITEM *)((char *)(items) + (j) * (stride))).revents = 0;
            ok = 0;
            goto out;
          } while (0);
        } while (0);
    if (*abort_blocking)
      goto out;
    if (!SSL_get_event_timeout(ssl, &timeout, &is_infinite))
      do {
        size_t idx_ = (i++);
        (*(SSL_POLL_ITEM *)((char *)(items) + (idx_) * (stride))).revents = (1U << 0);
        ++result_count;
        do {
          size_t j;
          for (j = (idx_ + 1); j < num_items; ++j)
            (*(SSL_POLL_ITEM *)((char *)(items) + (j) * (stride))).revents = 0;
          ok = 0;
          goto out;
        } while (0);
      } while (0);
    if (!is_infinite)
      earliest_wakeup_deadline = ossl_time_min(earliest_wakeup_deadline, ossl_time_add(ossl_time_now(), ossl_time_from_timeval(timeout)));
    break;
    case 1:
      if (!poll_translate_ssl_dtls_listener(ssl, wctx, rpb, item->events, abort_blocking))
        do {
          size_t idx_ = (i);
          (*(SSL_POLL_ITEM *)((char *)(items) + (idx_) * (stride))).revents = (1U << 0);
          ++result_count;
          do {
            size_t j;
            for (j = (idx_ + 1); j < num_items; ++j)
              (*(SSL_POLL_ITEM *)((char *)(items) + (j) * (stride))).revents = 0;
            ok = 0;
            goto out;
          } while (0);
        } while (0);
    if (*abort_blocking)
      goto out;
    break;
    case 0:
      if (SSL_is_dtls(ssl)) {
        if (!poll_translate_ssl_dtls_conn(ssl, wctx, rpb, item->events, abort_blocking))
          do {
            size_t idx_ = (i);
            (*(SSL_POLL_ITEM *)((char *)(items) + (idx_) * (stride))).revents = (1U << 0);
            ++result_count;
            do {
              size_t j;
              for (j = (idx_ + 1); j < num_items; ++j)
                (*(SSL_POLL_ITEM *)((char *)(items) + (j) * (stride))).revents = 0;
              ok = 0;
              goto out;
            } while (0);
          } while (0);
        if (*abort_blocking)
          goto out;
        if (bound_by_event_timeout) {
          if (!SSL_get_event_timeout(ssl, &timeout, &is_infinite))
            do {
              size_t idx_ = (i++);
              (*(SSL_POLL_ITEM *)((char *)(items) + (idx_) * (stride))).revents = (1U << 0);
              ++result_count;
              do {
                size_t j;
                for (j = (idx_ + 1); j < num_items; ++j)
                  (*(SSL_POLL_ITEM *)((char *)(items) + (j) * (stride))).revents = 0;
                ok = 0;
                goto out;
              } while (0);
            } while (0);
          if (!is_infinite)
            earliest_wakeup_deadline = ossl_time_min(earliest_wakeup_deadline, ossl_time_add(ossl_time_now(), ossl_time_from_timeval(timeout)));
        }
      } else {
        (ERR_new(), ERR_set_debug("ssl/rio/poll_immediate.c", 596, __func__), ERR_set_error)(20, 418, "SSL_poll currently only supports DTLS listeners for DTLS connections");
      }
    break;
    default:
      (ERR_new(), ERR_set_debug("ssl/rio/poll_immediate.c", 603, __func__), ERR_set_error)(20, 418, "SSL_poll currently only supports QUIC SSL objects");
    do {
      size_t idx_ = (i);
      (*(SSL_POLL_ITEM *)((char *)(items) + (idx_) * (stride))).revents = (1U << 0);
      ++result_count;
      do {
        size_t j;
        for (j = (idx_ + 1); j < num_items; ++j)
          (*(SSL_POLL_ITEM *)((char *)(items) + (j) * (stride))).revents = 0;
        ok = 0;
        goto out;
      } while (0);
    } while (0);
    }
    break;
    case 1:
      (ERR_new(), ERR_set_debug("ssl/rio/poll_immediate.c", 611, __func__), ERR_set_error)(20, 418, "SSL_poll currently does not support polling sockets");
    do {
      size_t idx_ = (i);
      (*(SSL_POLL_ITEM *)((char *)(items) + (idx_) * (stride))).revents = (1U << 0);
      ++result_count;
      do {
        size_t j;
        for (j = (idx_ + 1); j < num_items; ++j)
          (*(SSL_POLL_ITEM *)((char *)(items) + (j) * (stride))).revents = 0;
        ok = 0;
        goto out;
      } while (0);
    } while (0);
    default:
      (ERR_new(), ERR_set_debug("ssl/rio/poll_immediate.c", 617, __func__), ERR_set_error)(20, 418, "SSL_poll does not support unknown poll descriptor type %d", item->desc.type);
    do {
      size_t idx_ = (i);
      (*(SSL_POLL_ITEM *)((char *)(items) + (idx_) * (stride))).revents = (1U << 0);
      ++result_count;
      do {
        size_t j;
        for (j = (idx_ + 1); j < num_items; ++j)
          (*(SSL_POLL_ITEM *)((char *)(items) + (j) * (stride))).revents = 0;
        ok = 0;
        goto out;
      } while (0);
    } while (0);
    }
  }
  out:
  if (!ok || *abort_blocking)
    postpoll_translation_cleanup(items, i, stride, wctx);
  *p_earliest_wakeup_deadline = earliest_wakeup_deadline;
  *p_result_count = result_count;
  return ok;
}

c_fn static int poll_block(SSL_POLL_ITEM * items, size_t num_items, size_t stride, OSSL_TIME user_deadline, int bound_by_event_timeout, size_t * p_result_count) {
  int ok = 0;
  int abort_blocking = 0;
  RIO_POLL_BUILDER rpb;
  POLL_WAIT_CTX wctx;
  OSSL_TIME earliest_wakeup_deadline;
  ossl_quic_reactor_wait_ctx_init(&wctx.quic);
  wctx.dtls = ((void *)0);
  ossl_rio_poll_builder_init(&rpb);
  if (!poll_translate(items, num_items, stride, &wctx, &rpb, &earliest_wakeup_deadline, &abort_blocking, bound_by_event_timeout, p_result_count))
    goto out;
  if (abort_blocking) {
    ok = 1;
    goto out;
  }
  earliest_wakeup_deadline = ossl_time_min(earliest_wakeup_deadline, user_deadline);
  ok = ossl_rio_poll_builder_poll(&rpb, earliest_wakeup_deadline);
  postpoll_translation_cleanup(items, num_items, stride, &wctx);
  out:
  ossl_rio_poll_builder_cleanup(&rpb);
  ossl_quic_reactor_wait_ctx_cleanup(&wctx.quic);
  return ok;
}

c_fn int ossl_dtls_block_until_ready(SSL * ssl, uint64_t events, OSSL_TIME deadline, int bound_by_event_timeout) {
  SSL_POLL_ITEM item;
  size_t result_count = 0;
  item.desc.type = 2;
  item.desc.value.ssl = ssl;
  item.events = events;
  item.revents = 0;
  return poll_block(&item, 1, (sizeof((item))), deadline, bound_by_event_timeout, &result_count);
}

c_fn static int poll_readout(SSL_POLL_ITEM * items, size_t num_items, size_t stride, int do_tick, size_t * p_result_count) {
  int ok = 1;
  size_t i;
  size_t result_count = 0;
  SSL_POLL_ITEM * item;
  SSL * ssl;
  uint64_t events;
  uint64_t revents;
  for (i = 0; i < num_items; ++i) {
    item = &(*(SSL_POLL_ITEM *)((char *)(items) + (i) * (stride)));
    events = item->events;
    revents = 0;
    switch (item->desc.type) {
    case 2:
      ssl = item->desc.value.ssl;
    if (ssl == ((void *)0))
      break;
    switch (ssl->type) {
    case 130:
    case 128:
    case 129:
      if (!ossl_quic_conn_poll_events(ssl, events, do_tick, &revents))
        do {
          size_t idx_ = (i);
          (*(SSL_POLL_ITEM *)((char *)(items) + (idx_) * (stride))).revents = (1U << 0);
          ++result_count;
          do {
            size_t j;
            for (j = (idx_ + 1); j < num_items; ++j)
              (*(SSL_POLL_ITEM *)((char *)(items) + (j) * (stride))).revents = 0;
            ok = 0;
            goto out;
          } while (0);
        } while (0);
    if (revents != 0)
      ++result_count;
    break;
    case 1:
      if (!ossl_dtls_listener_poll_events(ssl, events, do_tick, &revents))
        do {
          size_t idx_ = (i);
          (*(SSL_POLL_ITEM *)((char *)(items) + (idx_) * (stride))).revents = (1U << 0);
          ++result_count;
          do {
            size_t j;
            for (j = (idx_ + 1); j < num_items; ++j)
              (*(SSL_POLL_ITEM *)((char *)(items) + (j) * (stride))).revents = 0;
            ok = 0;
            goto out;
          } while (0);
        } while (0);
    if (revents != 0)
      ++result_count;
    break;
    case 0:
      if (SSL_is_dtls(ssl)) {
        if (!ossl_dtls_conn_poll_events(ssl, events, do_tick, &revents))
          do {
            size_t idx_ = (i);
            (*(SSL_POLL_ITEM *)((char *)(items) + (idx_) * (stride))).revents = (1U << 0);
            ++result_count;
            do {
              size_t j;
              for (j = (idx_ + 1); j < num_items; ++j)
                (*(SSL_POLL_ITEM *)((char *)(items) + (j) * (stride))).revents = 0;
              ok = 0;
              goto out;
            } while (0);
          } while (0);
        if (revents != 0)
          ++result_count;
      } else {
        (ERR_new(), ERR_set_debug("ssl/rio/poll_immediate.c", 819, __func__), ERR_set_error)(20, 418, "SSL_poll currently only supports QUIC and DTLS SSL objects");
        do {
          size_t idx_ = (i);
          (*(SSL_POLL_ITEM *)((char *)(items) + (idx_) * (stride))).revents = (1U << 0);
          ++result_count;
          do {
            size_t j;
            for (j = (idx_ + 1); j < num_items; ++j)
              (*(SSL_POLL_ITEM *)((char *)(items) + (j) * (stride))).revents = 0;
            ok = 0;
            goto out;
          } while (0);
        } while (0);
      }
    break;
    default:
      (ERR_new(), ERR_set_debug("ssl/rio/poll_immediate.c", 827, __func__), ERR_set_error)(20, 418, "SSL_poll currently only supports QUIC and DTLS SSL objects");
    do {
      size_t idx_ = (i);
      (*(SSL_POLL_ITEM *)((char *)(items) + (idx_) * (stride))).revents = (1U << 0);
      ++result_count;
      do {
        size_t j;
        for (j = (idx_ + 1); j < num_items; ++j)
          (*(SSL_POLL_ITEM *)((char *)(items) + (j) * (stride))).revents = 0;
        ok = 0;
        goto out;
      } while (0);
    } while (0);
    }
    break;
    case 1:
      (ERR_new(), ERR_set_debug("ssl/rio/poll_immediate.c", 833, __func__), ERR_set_error)(20, 418, "SSL_poll currently does not support polling sockets");
    do {
      size_t idx_ = (i);
      (*(SSL_POLL_ITEM *)((char *)(items) + (idx_) * (stride))).revents = (1U << 0);
      ++result_count;
      do {
        size_t j;
        for (j = (idx_ + 1); j < num_items; ++j)
          (*(SSL_POLL_ITEM *)((char *)(items) + (j) * (stride))).revents = 0;
        ok = 0;
        goto out;
      } while (0);
    } while (0);
    default:
      (ERR_new(), ERR_set_debug("ssl/rio/poll_immediate.c", 838, __func__), ERR_set_error)(20, 418, "SSL_poll does not support unknown poll descriptor type %d", item->desc.type);
    do {
      size_t idx_ = (i);
      (*(SSL_POLL_ITEM *)((char *)(items) + (idx_) * (stride))).revents = (1U << 0);
      ++result_count;
      do {
        size_t j;
        for (j = (idx_ + 1); j < num_items; ++j)
          (*(SSL_POLL_ITEM *)((char *)(items) + (j) * (stride))).revents = 0;
        ok = 0;
        goto out;
      } while (0);
    } while (0);
    }
    item->revents = revents;
  }
  out:
  if (p_result_count != ((void *)0))
    *p_result_count = result_count;
  return ok;
}

c_fn int SSL_poll(SSL_POLL_ITEM * items, size_t num_items, size_t stride, const struct timeval * timeout, uint64_t flags, size_t * p_result_count) {
  int ok = 1;
  size_t result_count = 0;
  int do_tick = ((flags & (1U << 0)) == 0);
  OSSL_TIME deadline;
  if (num_items == 0) {
    if (timeout == ((void *)0))
      goto out;
    OSSL_sleep((ossl_time2ticks(ossl_time_from_timeval(*timeout)) / (((uint64_t)1000000000) / 1000)));
    goto out;
  }
  if (timeout == ((void *)0))
    deadline = ossl_time_infinite();
  else
    if (timeout->tv_sec == 0 && timeout->tv_usec == 0)
      deadline = ossl_time_zero();
    else
      deadline = ossl_time_add(ossl_time_now(), ossl_time_from_timeval(*timeout));
  for (; ; ) {
    if (!poll_readout(items, num_items, stride, do_tick, &result_count)) {
      ok = 0;
      goto out;
    }
    if (result_count > 0 || ossl_time_is_zero(deadline) || ossl_time_compare(ossl_time_now(), deadline) >= 0)
      goto out;
    do_tick = 1;
    if (!poll_block(items, num_items, stride, deadline, 1, &result_count)) {
      ok = 0;
      goto out;
    }
  }
  out:
  if (p_result_count != ((void *)0))
    *p_result_count = result_count;
  return ok;
}

c_tu_end sourceTU

end OpenSSL.SslRio.PollImmediate
