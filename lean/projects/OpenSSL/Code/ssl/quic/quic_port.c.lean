import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicPort

open C99

c_tu_begin sourceTU "ssl/quic/quic_port.c"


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

c_typedef unsigned long size_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct err_state_st;

c_typedef struct err_state_st ERR_STATE;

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

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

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

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_struct bio_msg_st {
  void * data;
  size_t data_len;
  BIO_ADDR * peer;
  BIO_ADDR * local;
  uint64_t flags;
};

c_typedef struct bio_msg_st BIO_MSG;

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

c_proto int BIO_sendmmsg(BIO * b, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * msgs_processed);

c_proto int BIO_get_rpoll_descriptor(BIO * b, BIO_POLL_DESCRIPTOR * desc);

c_proto int BIO_get_wpoll_descriptor(BIO * b, BIO_POLL_DESCRIPTOR * desc);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto int BIO_ADDR_family(const BIO_ADDR * ap);

c_proto int BIO_ADDR_rawaddress(const BIO_ADDR * ap, void * p, size_t * l);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto BUF_MEM * BUF_MEM_new(void);

c_proto void BUF_MEM_free(BUF_MEM * a);

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_CTX_get_key_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_iv_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_tag_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_EncryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_EncryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_EncryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl);

c_proto int EVP_DecryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_DecryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_DecryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * outm, int * outl);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int EVP_CIPHER_CTX_ctrl(EVP_CIPHER_CTX * ctx, int type, int arg, void * ptr);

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

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_proto void SSL_free(SSL * ssl);

c_proto const SSL_METHOD * TLS_method(void);

c_typedef int (*ssl_ct_validation_cb)(const CT_POLICY_EVAL_CTX *, const struct stack_st_SCT *, void *);

c_typedef int SSL_TICKET_STATUS;

c_typedef int SSL_TICKET_RETURN;

c_typedef int (*SSL_CTX_generate_session_ticket_fn)(SSL *, void *);

c_typedef SSL_TICKET_RETURN (*SSL_CTX_decrypt_session_ticket_fn)(SSL *, SSL_SESSION *, const unsigned char *, size_t, SSL_TICKET_STATUS, void *);

c_typedef unsigned int (*DTLS_timer_cb)(SSL *, unsigned int);

c_typedef int (*SSL_allow_early_data_cb_fn)(SSL *, void *);

c_typedef void (*ossl_msg_cb)(int, int, int, const void *, size_t, SSL *, void *);

c_typedef uint64_t QUIC_PN;

c_struct quic_conn_id_st {
  unsigned char id_len;
  unsigned char id[20];
};

c_typedef struct quic_conn_id_st QUIC_CONN_ID;

c_typedef struct {
  unsigned char token[16];
} QUIC_STATELESS_RESET_TOKEN;

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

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
c_fn static inline int ossl_time_compare(OSSL_TIME a, OSSL_TIME b) {
  if (a.t > b.t)
    return 1;
  if (a.t < b.t)
    return -1;
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_subtract(OSSL_TIME a, OSSL_TIME b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_sub_time(a.t, b.t, &err);
  return err ? ossl_time_zero() : r;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_abs_difference(OSSL_TIME a, OSSL_TIME b) {
  return a.t > b.t ? ossl_time_subtract(a, b) : ossl_time_subtract(b, a);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_min(OSSL_TIME a, OSSL_TIME b) {
  return a.t < b.t ? a : b;
}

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

c_fwd struct ssl_token_store_st;

c_typedef struct ssl_token_store_st SSL_TOKEN_STORE;

c_fwd struct quic_port_st;

c_typedef struct quic_port_st QUIC_PORT;

c_fwd struct quic_channel_st;

c_typedef struct quic_channel_st QUIC_CHANNEL;

c_fwd struct quic_txpim_st;

c_typedef struct quic_txpim_st QUIC_TXPIM;

c_fwd struct quic_cfq_st;

c_typedef struct quic_cfq_st QUIC_CFQ;

c_fwd struct ossl_quic_tx_packetiser_st;

c_typedef struct ossl_quic_tx_packetiser_st OSSL_QUIC_TX_PACKETISER;

c_fwd struct ossl_ackm_st;

c_typedef struct ossl_ackm_st OSSL_ACKM;

c_fwd struct ossl_cc_data_st;

c_typedef struct ossl_cc_data_st OSSL_CC_DATA;

c_fwd struct ossl_cc_method_st;

c_typedef struct ossl_cc_method_st OSSL_CC_METHOD;

c_fwd struct quic_stream_map_st;

c_typedef struct quic_stream_map_st QUIC_STREAM_MAP;

c_fwd struct quic_stream_st;

c_typedef struct quic_stream_st QUIC_STREAM;

c_fwd struct quic_sstream_st;

c_typedef struct quic_sstream_st QUIC_SSTREAM;

c_fwd struct quic_rstream_st;

c_typedef struct quic_rstream_st QUIC_RSTREAM;

c_fwd struct quic_reactor_st;

c_typedef struct quic_reactor_st QUIC_REACTOR;

c_fwd struct ossl_statm_st;

c_typedef struct ossl_statm_st OSSL_STATM;

c_fwd struct quic_demux_st;

c_typedef struct quic_demux_st QUIC_DEMUX;

c_fwd struct ossl_qrx_st;

c_typedef struct ossl_qrx_st OSSL_QRX;

c_fwd struct ossl_qrx_pkt_st;

c_typedef struct ossl_qrx_pkt_st OSSL_QRX_PKT;

c_fwd struct quic_tick_result_st;

c_typedef struct quic_tick_result_st QUIC_TICK_RESULT;

c_fwd struct quic_srtm_st;

c_typedef struct quic_srtm_st QUIC_SRTM;

c_fwd struct quic_lcidm_st;

c_typedef struct quic_lcidm_st QUIC_LCIDM;

c_fwd struct quic_engine_st;

c_typedef struct quic_engine_st QUIC_ENGINE;

c_fwd struct quic_obj_st;

c_typedef struct quic_obj_st QUIC_OBJ;

c_fwd struct quic_conn_st;

c_typedef struct quic_conn_st QUIC_CONNECTION;

c_fwd struct quic_xso_st;

c_typedef struct quic_xso_st QUIC_XSO;

c_fwd struct quic_listener_st;

c_typedef struct quic_listener_st QUIC_LISTENER;

c_fwd struct quic_domain_st;

c_typedef struct quic_domain_st QUIC_DOMAIN;

c_fwd struct quic_rstream_qparm_st;

c_typedef struct quic_rstream_qparm_st QUIC_RSTREAM_QPARM;

c_fwd struct crypto_mutex_st;

c_typedef struct crypto_mutex_st CRYPTO_MUTEX;

c_fwd struct crypto_condvar_st;

c_typedef struct crypto_condvar_st CRYPTO_CONDVAR;

c_typedef uint32_t CRYPTO_THREAD_RETVAL;

c_typedef CRYPTO_THREAD_RETVAL (*CRYPTO_THREAD_ROUTINE)(void *);

c_struct crypto_thread_st {
  uint32_t state;
  void * data;
  CRYPTO_THREAD_ROUTINE routine;
  CRYPTO_THREAD_RETVAL retval;
  void * handle;
  CRYPTO_MUTEX * lock;
  CRYPTO_MUTEX * statelock;
  CRYPTO_CONDVAR * condvar;
  unsigned long thread_id;
  int joinable;
  OSSL_LIB_CTX * ctx;
};

c_typedef struct crypto_thread_st CRYPTO_THREAD;

c_struct rio_notifier_st {
  int rfd;
  int wfd;
};

c_typedef struct rio_notifier_st RIO_NOTIFIER;

c_struct quic_tick_result_st {
  OSSL_TIME tick_deadline;
  char net_read_desired;
  char net_write_desired;
  char notify_other_threads;
};

c_pp "__attribute__((unused))"
c_fn static inline void ossl_quic_tick_result_merge_into(QUIC_TICK_RESULT * r, const QUIC_TICK_RESULT * src) {
  r->net_read_desired = r->net_read_desired || src->net_read_desired;
  r->net_write_desired = r->net_write_desired || src->net_write_desired;
  r->notify_other_threads = r->notify_other_threads || src->notify_other_threads;
  r->tick_deadline = ossl_time_min(r->tick_deadline, src->tick_deadline);
}

c_struct quic_reactor_st {
  BIO_POLL_DESCRIPTOR poll_r;
  BIO_POLL_DESCRIPTOR poll_w;
  OSSL_TIME tick_deadline;
  void (*tick_cb)(QUIC_TICK_RESULT *, void *, uint32_t);
  void * tick_cb_arg;
  CRYPTO_MUTEX * mutex;
  RIO_NOTIFIER notifier;
  CRYPTO_CONDVAR * notifier_cv;
  size_t cur_blocking_waiters;
  unsigned int net_read_desired : 1;
  unsigned int net_write_desired : 1;
  unsigned int can_poll_r : 1;
  unsigned int can_poll_w : 1;
  unsigned int have_notifier : 1;
  unsigned int signalled_notifier : 1;
  uint64_t notify_generation;
};

c_proto void ossl_quic_reactor_set_poll_r(QUIC_REACTOR * rtor, const BIO_POLL_DESCRIPTOR * r);

c_proto void ossl_quic_reactor_set_poll_w(QUIC_REACTOR * rtor, const BIO_POLL_DESCRIPTOR * w);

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

c_typedef DGRAM_URXE QUIC_URXE;

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * ossl_quic_urxe_data(const QUIC_URXE * e) {
  return (unsigned char *)&e[1];
}

c_typedef_fn void ossl_quic_demux_cb_fn(QUIC_URXE *, void *, const QUIC_CONN_ID *);

c_proto QUIC_DEMUX * ossl_quic_demux_new(BIO * net_bio, size_t short_conn_id_len, OSSL_TIME (*now)(void *), void * now_arg);

c_proto void ossl_quic_demux_free(QUIC_DEMUX * demux);

c_proto void ossl_quic_demux_set_bio(QUIC_DEMUX * demux, BIO * net_bio);

c_proto void ossl_quic_demux_set_default_handler(QUIC_DEMUX * demux, ossl_quic_demux_cb_fn * cb, void * cb_arg);

c_proto void ossl_quic_demux_release_urxe(QUIC_DEMUX * demux, QUIC_URXE * e);

c_proto int ossl_quic_demux_pump(QUIC_DEMUX * demux);

c_struct quic_port_args_st {
  QUIC_ENGINE * engine;
  SSL * (*get_conn_user_ssl)(QUIC_CHANNEL *, QUIC_LISTENER *);
  QUIC_LISTENER * ql;
  SSL_CTX * channel_ctx;
  int is_multi_conn;
  int do_addr_validation;
};

c_typedef struct quic_port_args_st QUIC_PORT_ARGS;

c_proto QUIC_CHANNEL * ossl_quic_port_pop_incoming(QUIC_PORT * port);

c_proto QUIC_CHANNEL * ossl_quic_port_peek_incoming(QUIC_PORT * port);

c_proto OSSL_TIME ossl_quic_port_get_time(QUIC_PORT * port);

c_proto int ossl_quic_port_is_running(const QUIC_PORT * port);

c_proto int ossl_quic_port_test_and_set_peeloff(QUIC_PORT * port, int using_peeloff);

c_proto int ossl_quic_port_is_addressed_r(const QUIC_PORT * port);

c_proto int ossl_quic_port_is_addressed_w(const QUIC_PORT * port);

c_proto void ossl_quic_port_raise_net_error(QUIC_PORT * port, QUIC_CHANNEL * triggering_ch);

c_typedef void (*ossl_quic_port_new_channel_cb_fn)(SSL *, QUIC_CHANNEL *, void *);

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
c_fn static inline int WPACKET_init_len_int(WPACKET * pkt, BUF_MEM * buf, size_t lenbytes) {
  if (!__builtin_expect(!!((buf != ((void *)0)) != 0), 1))
    return 0;
  pkt->staticbuf = ((void *)0);
  pkt->buf = buf;
  pkt->maxsize = maxmaxsize(lenbytes);
  pkt->endfirst = 0;
  return wpacket_intern_init_len(pkt, lenbytes);
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_init_int(WPACKET * pkt, BUF_MEM * buf) {
  return WPACKET_init_len_int(pkt, buf, 0);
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

c_fn static inline int WPACKET_init(WPACKET * pkt, BUF_MEM * buf) {
  return WPACKET_init_int(pkt, buf);
}

c_fn static inline int WPACKET_init_static_len(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  return WPACKET_init_static_len_int(pkt, buf, len, lenbytes);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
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

c_fwd struct quic_pkt_hdr_ptrs_st;

c_typedef struct quic_pkt_hdr_ptrs_st QUIC_PKT_HDR_PTRS;

c_struct quic_pkt_hdr_st {
  unsigned int type : 8;
  unsigned int spin_bit : 1;
  unsigned int key_phase : 1;
  unsigned int pn_len : 4;
  unsigned int partial : 1;
  unsigned int fixed : 1;
  unsigned int unused : 4;
  unsigned int reserved : 2;
  uint32_t version;
  QUIC_CONN_ID dst_conn_id;
  QUIC_CONN_ID src_conn_id;
  unsigned char pn[4];
  const unsigned char * token;
  size_t token_len;
  size_t len;
  const unsigned char * data;
};

c_typedef struct quic_pkt_hdr_st QUIC_PKT_HDR;

c_struct quic_pkt_hdr_ptrs_st {
  unsigned char * raw_start;
  unsigned char * raw_sample;
  size_t raw_sample_len;
  unsigned char * raw_pn;
};

c_proto int ossl_quic_wire_decode_pkt_hdr(PACKET * pkt, size_t short_conn_id_len, int partial, int nodata, QUIC_PKT_HDR * hdr, QUIC_PKT_HDR_PTRS * ptrs, uint64_t * fail_cause);

c_proto int ossl_quic_wire_encode_pkt_hdr(WPACKET * pkt, size_t short_conn_id_len, const QUIC_PKT_HDR * hdr, QUIC_PKT_HDR_PTRS * ptrs);

c_proto int ossl_quic_calculate_retry_integrity_tag(OSSL_LIB_CTX * libctx, const char * propq, const QUIC_PKT_HDR * hdr, const QUIC_CONN_ID * client_initial_dcid, unsigned char * tag);

c_fwd struct ossl_qtx_st;

c_proto int ossl_quic_provide_initial_secret(OSSL_LIB_CTX * libctx, const char * propq, const QUIC_CONN_ID * dst_conn_id, int is_server, struct ossl_qrx_st * qrx, struct ossl_qtx_st * qtx);

c_fwd struct qlog_st;

c_typedef struct qlog_st QLOG;

c_typedef struct ossl_qtx_st OSSL_QTX;

c_proto void ossl_qtx_set_bio(OSSL_QTX * qtx, BIO * bio);

c_struct ossl_quic_ack_range_st {
  QUIC_PN start;
  QUIC_PN end;
};

c_typedef struct ossl_quic_ack_range_st OSSL_QUIC_ACK_RANGE;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_clear_error(void);

c_proto ERR_STATE * OSSL_ERR_STATE_new(void);

c_proto void OSSL_ERR_STATE_save(ERR_STATE * es);

c_proto void OSSL_ERR_STATE_restore(const ERR_STATE * es);

c_proto void OSSL_ERR_STATE_free(ERR_STATE * es);

c_struct quic_channel_args_st {
  QUIC_PORT * port;
  QUIC_LCIDM * lcidm;
  QUIC_SRTM * srtm;
  OSSL_QRX * qrx;
  int is_server;
  SSL * tls;
  int use_qlog;
  int is_tserver_ch;
  const char * qlog_title;
  uint64_t max_idle_timeout;
  uint64_t max_udp_payload_size;
  uint64_t init_max_data;
  uint64_t init_max_stream_data_bidi_local;
  uint64_t init_max_stream_data_bidi_remote;
  uint64_t init_max_stream_data_uni;
  uint64_t init_max_streams_bidi;
  uint64_t init_max_streams_uni;
  uint64_t max_ack_delay;
  uint64_t active_conn_id_limit;
  unsigned char ack_delay_exponent;
  unsigned char disable_active_migration;
};

c_typedef struct quic_channel_args_st QUIC_CHANNEL_ARGS;

c_struct quic_terminate_cause_st {
  uint64_t error_code;
  uint64_t frame_type;
  const char * reason;
  size_t reason_len;
  unsigned int app : 1;
  unsigned int remote : 1;
};

c_typedef struct quic_terminate_cause_st QUIC_TERMINATE_CAUSE;

c_proto QUIC_CHANNEL * ossl_quic_channel_alloc(const QUIC_CHANNEL_ARGS * args);

c_proto int ossl_quic_channel_init(QUIC_CHANNEL * ch);

c_proto void ossl_quic_channel_bind_qrx(QUIC_CHANNEL * tserver_ch, OSSL_QRX * qrx);

c_proto void ossl_quic_channel_free(QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_on_new_conn(QUIC_CHANNEL * ch, const BIO_ADDR * peer, const QUIC_CONN_ID * peer_dcid);

c_proto void ossl_quic_channel_subtick(QUIC_CHANNEL * ch, QUIC_TICK_RESULT * r, uint32_t flags);

c_proto void ossl_quic_channel_raise_net_error(QUIC_CHANNEL * ch);

c_proto void ossl_quic_channel_on_stateless_reset(QUIC_CHANNEL * ch);

c_proto void ossl_quic_channel_inject(QUIC_CHANNEL * ch, QUIC_URXE * e);

c_proto void ossl_quic_channel_inject_pkt(QUIC_CHANNEL * ch, OSSL_QRX_PKT * qpkt);

c_proto SSL * ossl_quic_channel_get0_tls(QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_set_peer_addr(QUIC_CHANNEL * ch, const BIO_ADDR * peer_addr);

c_proto int ossl_quic_bind_channel(QUIC_CHANNEL * ch, const BIO_ADDR * peer, const QUIC_CONN_ID * dcid, const QUIC_CONN_ID * odcid);

c_proto QUIC_LCIDM * ossl_quic_lcidm_new(OSSL_LIB_CTX * libctx, size_t lcid_len);

c_proto void ossl_quic_lcidm_free(QUIC_LCIDM * lcidm);

c_proto int ossl_quic_lcidm_lookup(QUIC_LCIDM * lcidm, const QUIC_CONN_ID * lcid, uint64_t * seq_num, void * * opaque);

c_proto int ossl_quic_lcidm_get_unused_cid(QUIC_LCIDM * lcidm, QUIC_CONN_ID * cid);

c_proto QUIC_SRTM * ossl_quic_srtm_new(OSSL_LIB_CTX * libctx, const char * propq);

c_proto void ossl_quic_srtm_free(QUIC_SRTM * srtm);

c_proto int ossl_quic_srtm_lookup(QUIC_SRTM * srtm, const QUIC_STATELESS_RESET_TOKEN * token, size_t idx, void * * opaque, uint64_t * seq_num);

c_struct ossl_statm_st {
  OSSL_TIME smoothed_rtt;
  OSSL_TIME latest_rtt;
  OSSL_TIME min_rtt;
  OSSL_TIME rtt_variance;
  char have_first_sample;
};

c_struct ossl_cc_ack_info_st {
  OSSL_TIME tx_time;
  size_t tx_size;
};

c_typedef struct ossl_cc_ack_info_st OSSL_CC_ACK_INFO;

c_struct ossl_cc_loss_info_st {
  OSSL_TIME tx_time;
  size_t tx_size;
};

c_typedef struct ossl_cc_loss_info_st OSSL_CC_LOSS_INFO;

c_struct ossl_cc_ecn_info_st {
  OSSL_TIME largest_acked_time;
};

c_typedef struct ossl_cc_ecn_info_st OSSL_CC_ECN_INFO;

c_typedef OSSL_TIME (*c2lean_fp_1)(void *);

c_struct ossl_cc_method_st {
  OSSL_CC_DATA * (*new)(c2lean_fp_1, void *);
  void (*free)(OSSL_CC_DATA *);
  void (*reset)(OSSL_CC_DATA *);
  int (*set_input_params)(OSSL_CC_DATA *, const OSSL_PARAM *);
  int (*bind_diagnostics)(OSSL_CC_DATA *, OSSL_PARAM *);
  int (*unbind_diagnostics)(OSSL_CC_DATA *, OSSL_PARAM *);
  uint64_t (*get_tx_allowance)(OSSL_CC_DATA *);
  OSSL_TIME (*get_wakeup_deadline)(OSSL_CC_DATA *);
  int (*on_data_sent)(OSSL_CC_DATA *, uint64_t);
  int (*on_data_acked)(OSSL_CC_DATA *, const OSSL_CC_ACK_INFO *);
  int (*on_data_lost)(OSSL_CC_DATA *, const OSSL_CC_LOSS_INFO *);
  int (*on_data_lost_finished)(OSSL_CC_DATA *, uint32_t);
  int (*on_data_invalidated)(OSSL_CC_DATA *, uint64_t);
  int (*on_ecn)(OSSL_CC_DATA *, const OSSL_CC_ECN_INFO *);
};

c_struct ossl_qrx_args_st {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  QUIC_DEMUX * demux;
  size_t short_conn_id_len;
  size_t max_deferred;
  QUIC_PN init_largest_pn[3];
  unsigned char init_key_phase_bit;
};

c_typedef struct ossl_qrx_args_st OSSL_QRX_ARGS;

c_proto OSSL_QRX * ossl_qrx_new(const OSSL_QRX_ARGS * args);

c_proto void ossl_qrx_free(OSSL_QRX * qrx);

c_proto OSSL_QRX * ossl_qrx_newref(OSSL_QRX * qrx);

c_proto void ossl_qrx_set_msg_callback(OSSL_QRX * qrx, ossl_msg_cb msg_callback, SSL * msg_callback_ssl);

c_proto void ossl_qrx_set_msg_callback_arg(OSSL_QRX * qrx, void * msg_callback_arg);

c_proto void ossl_qrx_update_pn_space(OSSL_QRX * src, OSSL_QRX * dst);

c_struct ossl_qrx_pkt_st {
  QUIC_PKT_HDR * hdr;
  const BIO_ADDR * peer;
  const BIO_ADDR * local;
  size_t datagram_len;
  QUIC_PN pn;
  OSSL_TIME time;
  OSSL_QRX * qrx;
  uint64_t key_epoch;
  uint64_t datagram_id;
};

c_proto int ossl_qrx_read_pkt(OSSL_QRX * qrx, OSSL_QRX_PKT * * pkt);

c_proto int ossl_qrx_validate_initial_packet(OSSL_QRX * qrx, QUIC_URXE * urxe, const QUIC_CONN_ID * dcid);

c_fwd struct quic_txfc_st;

c_typedef struct quic_txfc_st QUIC_TXFC;

c_struct quic_txfc_st {
  QUIC_TXFC * parent;
  uint64_t swm;
  uint64_t cwm;
  char has_become_blocked;
};

c_fwd struct quic_rxfc_st;

c_typedef struct quic_rxfc_st QUIC_RXFC;

c_struct quic_rxfc_st {
  uint64_t cwm;
  uint64_t swm;
  uint64_t rwm;
  uint64_t esrwm;
  uint64_t hwm;
  uint64_t cur_window_size;
  uint64_t max_window_size;
  OSSL_TIME epoch_start;
  OSSL_TIME (*now)(void *);
  void * now_arg;
  QUIC_RXFC * parent;
  unsigned char error_code;
  unsigned char has_cwm_changed;
  unsigned char is_fin;
  unsigned char standalone;
};

c_fwd struct quic_stream_list_node_st;

c_typedef struct quic_stream_list_node_st QUIC_STREAM_LIST_NODE;

c_struct quic_stream_list_node_st {
  QUIC_STREAM_LIST_NODE * prev;
  QUIC_STREAM_LIST_NODE * next;
};

c_struct quic_stream_st {
  QUIC_STREAM_LIST_NODE active_node;
  QUIC_STREAM_LIST_NODE accept_node;
  QUIC_STREAM_LIST_NODE ready_for_gc_node;
  QUIC_STREAM * txp_next;
  uint64_t id;
  uint64_t stop_sending_aec;
  uint64_t reset_stream_aec;
  uint64_t peer_stop_sending_aec;
  uint64_t peer_reset_stream_aec;
  uint64_t txp_txfc_new_credit_consumed;
  uint64_t send_final_size;
  QUIC_SSTREAM * sstream;
  QUIC_RSTREAM * rstream;
  QUIC_TXFC txfc;
  QUIC_RXFC rxfc;
  unsigned int type : 8;
  unsigned int send_state : 8;
  unsigned int recv_state : 8;
  unsigned int active : 1;
  unsigned int as_server : 1;
  unsigned int stop_sending : 1;
  unsigned int peer_stop_sending : 1;
  unsigned int txp_sent_fc : 1;
  unsigned int txp_sent_stop_sending : 1;
  unsigned int txp_sent_reset_stream : 1;
  unsigned int txp_drained : 1;
  unsigned int txp_blocked : 1;
  unsigned int want_max_stream_data : 1;
  unsigned int want_stop_sending : 1;
  unsigned int want_reset_stream : 1;
  unsigned int acked_stop_sending : 1;
  unsigned int deleted : 1;
  unsigned int ready_for_gc : 1;
  unsigned int shutdown_flush : 1;
  unsigned int have_final_size : 1;
};

c_fwd struct lhash_st_QUIC_STREAM;

c_struct quic_stream_map_st {
  struct lhash_st_QUIC_STREAM * map;
  QUIC_CHANNEL * ch;
  QUIC_STREAM_LIST_NODE active_list;
  QUIC_STREAM_LIST_NODE accept_list;
  QUIC_STREAM_LIST_NODE ready_for_gc_list;
  size_t rr_stepping;
  size_t rr_counter;
  size_t num_accept_bidi;
  size_t num_accept_uni;
  size_t num_shutdown_flush;
  QUIC_STREAM * rr_cur;
  uint64_t (*get_stream_limit_cb)(int, void *);
  void * get_stream_limit_cb_arg;
  QUIC_RXFC * max_streams_bidi_rxfc;
  QUIC_RXFC * max_streams_uni_rxfc;
};

c_proto void ossl_quic_tx_packetiser_set_validated(OSSL_QUIC_TX_PACKETISER * txp);

c_proto void ossl_quic_tx_packetiser_add_unvalidated_credit(OSSL_QUIC_TX_PACKETISER * txp, size_t credit);

c_fwd struct ssl_connection_st;

c_proto struct ssl_connection_st * ossl_quic_obj_get0_handshake_layer(QUIC_OBJ * obj);

c_fwd struct ossl_list_st_ch;

c_typedef struct ossl_list_st_ch OSSL_LIST_ch;

c_struct ossl_list_st_ch {
  QUIC_CHANNEL * alpha;
  QUIC_CHANNEL * omega;
  size_t num_elems;
};

c_fwd struct ossl_list_st_incoming_ch;

c_typedef struct ossl_list_st_incoming_ch OSSL_LIST_incoming_ch;

c_struct ossl_list_st_incoming_ch {
  QUIC_CHANNEL * alpha;
  QUIC_CHANNEL * omega;
  size_t num_elems;
};

c_enum { QUIC_PORT_STATE_RUNNING, QUIC_PORT_STATE_FAILED };

c_struct quic_port_st {
  QUIC_ENGINE * engine;
  struct {
    QUIC_PORT * next;
    QUIC_PORT * prev;
  } ossl_list_port;
  SSL * (*get_conn_user_ssl)(QUIC_CHANNEL *, QUIC_LISTENER *);
  QUIC_LISTENER * ql;
  SSL_CTX * channel_ctx;
  BIO * net_rbio;
  BIO * net_wbio;
  QUIC_DEMUX * demux;
  OSSL_LIST_ch channel_list;
  OSSL_LIST_incoming_ch incoming_channel_list;
  QUIC_CHANNEL * tserver_ch;
  ossl_quic_port_new_channel_cb_fn new_channel_cb;
  void * new_channel_cb_arg;
  QUIC_LCIDM * lcidm;
  QUIC_SRTM * srtm;
  ERR_STATE * err_state;
  unsigned char rx_short_dcid_len;
  unsigned char tx_init_dcid_len;
  unsigned int state : 1;
  unsigned int is_multi_conn : 1;
  unsigned int validate_addr : 1;
  unsigned int have_sent_any_pkt : 1;
  unsigned int allow_incoming : 1;
  unsigned int on_engine_list : 1;
  unsigned int addressed_mode_w : 1;
  unsigned int addressed_mode_r : 1;
  unsigned int bio_changed : 1;
  int peeloff_mode;
  EVP_CIPHER_CTX * token_ctx;
  uint64_t max_idle_timeout;
  uint64_t max_udp_payload_size;
  uint64_t init_max_data;
  uint64_t init_max_stream_data_bidi_local;
  uint64_t init_max_stream_data_bidi_remote;
  uint64_t init_max_stream_data_uni;
  uint64_t init_max_streams_bidi;
  uint64_t init_max_streams_uni;
  uint64_t max_ack_delay;
  uint64_t active_conn_id_limit;
  unsigned char ack_delay_exponent;
  unsigned char disable_active_migration;
  uint64_t max_pending_channels;
};

c_fwd struct quic_tls_st;

c_typedef struct quic_tls_st QUIC_TLS;

c_struct quic_channel_st {
  QUIC_PORT * port;
  struct {
    QUIC_CHANNEL * next;
    QUIC_CHANNEL * prev;
  } ossl_list_ch;
  struct {
    QUIC_CHANNEL * next;
    QUIC_CHANNEL * prev;
  } ossl_list_incoming_ch;
  QUIC_TLS * qtls;
  SSL * tls;
  QUIC_LCIDM * lcidm;
  QUIC_SRTM * srtm;
  QLOG * qlog;
  unsigned char * local_transport_params;
  uint8_t * pending_new_token;
  size_t pending_new_token_len;
  BIO_ADDR cur_peer_addr;
  OSSL_QUIC_TX_PACKETISER * txp;
  QUIC_TXPIM * txpim;
  QUIC_CFQ * cfq;
  QUIC_TXFC conn_txfc;
  QUIC_RXFC conn_rxfc;
  QUIC_RXFC crypto_rxfc[3];
  QUIC_RXFC max_streams_bidi_rxfc;
  QUIC_RXFC max_streams_uni_rxfc;
  QUIC_STREAM_MAP qsm;
  OSSL_STATM statm;
  OSSL_CC_DATA * cc_data;
  const OSSL_CC_METHOD * cc_method;
  OSSL_ACKM * ackm;
  OSSL_QTX * qtx;
  OSSL_QRX * qrx;
  ossl_msg_cb msg_callback;
  void * msg_callback_arg;
  SSL * msg_callback_ssl;
  QUIC_SSTREAM * crypto_send[3];
  QUIC_RSTREAM * crypto_recv[3];
  QUIC_CONN_ID init_dcid;
  QUIC_CONN_ID odcid;
  QUIC_CONN_ID init_scid;
  QUIC_CONN_ID retry_scid;
  QUIC_CONN_ID cur_local_cid;
  QUIC_CONN_ID cur_remote_dcid;
  uint64_t cur_remote_seq_num;
  uint64_t cur_retire_prior_to;
  uint64_t tx_init_max_data;
  uint64_t tx_init_max_stream_data_bidi_local;
  uint64_t tx_init_max_stream_data_bidi_remote;
  uint64_t tx_init_max_stream_data_uni;
  uint64_t tx_init_max_streams_bidi;
  uint64_t tx_init_max_streams_uni;
  uint64_t tx_max_ack_delay;
  unsigned char tx_ack_delay_exp;
  unsigned char tx_disable_active_migration;
  uint64_t tx_active_conn_id_limit;
  uint64_t rx_init_max_data;
  uint64_t rx_init_max_stream_data_bidi_local;
  uint64_t rx_init_max_stream_data_bidi_remote;
  uint64_t rx_init_max_stream_data_uni;
  uint64_t rx_init_max_streams_bidi;
  uint64_t rx_init_max_streams_uni;
  uint64_t rx_max_ack_delay;
  unsigned char rx_ack_delay_exp;
  unsigned char rx_disable_active_migration;
  uint16_t diag_num_rx_ack;
  OSSL_QRX_PKT * qrx_pkt;
  uint64_t max_local_streams_bidi;
  uint64_t max_local_streams_uni;
  uint64_t max_idle_timeout_local_req;
  uint64_t max_idle_timeout_remote_req;
  uint64_t max_idle_timeout;
  uint64_t rx_max_udp_payload_size;
  uint64_t tx_max_udp_payload_size;
  uint64_t rx_active_conn_id_limit;
  uint64_t next_local_stream_ordinal_bidi;
  uint64_t next_local_stream_ordinal_uni;
  uint64_t next_remote_stream_ordinal_bidi;
  uint64_t next_remote_stream_ordinal_uni;
  uint64_t incoming_stream_auto_reject_aec;
  uint64_t txku_threshold_override;
  QUIC_TERMINATE_CAUSE terminate_cause;
  OSSL_TIME terminate_deadline;
  OSSL_TIME idle_deadline;
  OSSL_TIME ping_deadline;
  OSSL_TIME txku_cooldown_deadline;
  OSSL_TIME rxku_update_end_deadline;
  QUIC_PN txku_pn;
  QUIC_PN rxku_trigger_pn;
  unsigned int state : 3;
  unsigned int have_received_enc_pkt : 1;
  unsigned int have_processed_any_pkt : 1;
  unsigned int have_sent_any_pkt : 1;
  unsigned int doing_proactive_ver_neg : 1;
  unsigned int got_remote_transport_params : 1;
  unsigned int got_local_transport_params : 1;
  unsigned int handshake_complete : 1;
  unsigned int handshake_confirmed : 1;
  unsigned int doing_retry : 1;
  unsigned int have_statm : 1;
  unsigned int have_qsm : 1;
  unsigned int tx_enc_level : 3;
  unsigned int rx_enc_level : 3;
  unsigned int el_discarded : 4;
  unsigned int conn_close_queued : 1;
  unsigned int is_server : 1;
  unsigned int have_new_rx_secret : 1;
  unsigned int did_tls_tick : 1;
  unsigned int did_crypto_frame : 1;
  unsigned int have_sent_ack_eliciting_since_rx : 1;
  unsigned int incoming_stream_auto_reject : 1;
  unsigned int ku_locally_initiated : 1;
  unsigned int txku_in_progress : 1;
  unsigned int rxku_in_progress : 1;
  unsigned int rxku_pending_confirm : 1;
  unsigned int rxku_pending_confirm_done : 1;
  unsigned int rxku_expected : 1;
  unsigned int net_error : 1;
  unsigned int protocol_error : 1;
  unsigned int addressed_mode : 1;
  unsigned int on_port_list : 1;
  unsigned int use_qlog : 1;
  unsigned int is_tserver_ch : 1;
  unsigned int seen_path_challenge : 1;
  ERR_STATE * err_state;
  OSSL_QUIC_ACK_RANGE * ack_range_scratch;
  size_t num_ack_range_scratch;
  char * qlog_title;
  QUIC_RSTREAM_QPARM * rsqp;
  unsigned int path_response_limit;
  unsigned int path_challenge_rx;
  unsigned int path_response_tx;
  uint64_t on_new_conn_id_handled;
};

c_proto CRYPTO_MUTEX * ossl_quic_engine_get0_mutex(QUIC_ENGINE * qeng);

c_proto OSSL_TIME ossl_quic_engine_get_time(QUIC_ENGINE * qeng);

c_proto QUIC_REACTOR * ossl_quic_engine_get0_reactor(QUIC_ENGINE * qeng);

c_fwd struct ossl_list_st_port;

c_typedef struct ossl_list_st_port OSSL_LIST_port;

c_struct ossl_list_st_port {
  QUIC_PORT * alpha;
  QUIC_PORT * omega;
  size_t num_elems;
};

c_struct quic_engine_st {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  CRYPTO_MUTEX * mutex;
  OSSL_TIME (*now_cb)(void *);
  void * now_cb_arg;
  QUIC_REACTOR rtor;
  OSSL_LIST_port port_list;
  unsigned int inhibit_tick : 1;
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct quic_thread_assist_st {
  QUIC_CHANNEL * ch;
  CRYPTO_CONDVAR * cv;
  CRYPTO_THREAD * t;
  int teardown;
  int joined;
};

c_typedef struct quic_thread_assist_st QUIC_THREAD_ASSIST;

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

c_proto SSL * ossl_ssl_connection_new_int(SSL_CTX * ctx, SSL * user_ssl, const SSL_METHOD * method);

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

c_struct quic_xso_st {
  QUIC_OBJ obj;
  QUIC_CONNECTION * conn;
  QUIC_STREAM * stream;
  unsigned int retired_fin : 1;
  unsigned int requested_reset : 1;
  unsigned int aon_write_in_progress : 1;
  const unsigned char * aon_buf_base;
  size_t aon_buf_len;
  size_t aon_buf_pos;
  uint32_t ssl_mode;
  uint64_t ssl_options;
  int last_error;
};

c_struct quic_conn_st {
  QUIC_OBJ obj;
  SSL * tls;
  QUIC_LISTENER * listener;
  QUIC_DOMAIN * domain;
  QUIC_ENGINE * engine;
  QUIC_PORT * port;
  QUIC_CHANNEL * ch;
  CRYPTO_MUTEX * mutex;
  QUIC_XSO * default_xso;
  BIO_ADDR init_peer_addr;
  QUIC_THREAD_ASSIST thread_assist;
  size_t num_xso;
  unsigned int started : 1;
  unsigned int as_server : 1;
  unsigned int as_server_state : 1;
  unsigned int is_thread_assisted : 1;
  unsigned int default_xso_created : 1;
  unsigned int shutting_down : 1;
  unsigned int addressing_probe_done : 1;
  unsigned int addressed_mode_w : 1;
  unsigned int addressed_mode_r : 1;
  unsigned int pending : 1;
  uint32_t default_stream_mode;
  uint32_t default_ssl_mode;
  uint64_t default_ssl_options;
  int incoming_stream_policy;
  uint64_t incoming_stream_aec;
  int last_error;
};

c_struct quic_listener_st {
  QUIC_OBJ obj;
  QUIC_DOMAIN * domain;
  QUIC_ENGINE * engine;
  QUIC_PORT * port;
  CRYPTO_MUTEX * mutex;
  unsigned int listening : 1;
};

c_struct quic_domain_st {
  QUIC_OBJ obj;
  QUIC_ENGINE * engine;
  CRYPTO_MUTEX * mutex;
};

c_proto int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto static int port_init(QUIC_PORT * port);

c_proto static void port_cleanup(QUIC_PORT * port);

c_proto static OSSL_TIME get_time(void * arg);

c_proto static void port_default_packet_handler(QUIC_URXE * e, void * arg, const QUIC_CONN_ID * dcid);

c_proto static void port_rx_pre(QUIC_PORT * port);

c_struct validation_token {
  OSSL_TIME timestamp;
  QUIC_CONN_ID odcid;
  QUIC_CONN_ID rscid;
  size_t remote_addr_len;
  unsigned char * remote_addr;
  unsigned char is_retry;
};

c_typedef struct validation_token QUIC_VALIDATION_TOKEN;

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_ch_init(OSSL_LIST_ch * list) {
  memset(list, 0, (sizeof((*list))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_ch_init_elem(QUIC_CHANNEL * elem) {
  memset(&elem->ossl_list_ch, 0, (sizeof((elem->ossl_list_ch))));
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_list_ch_is_empty(const OSSL_LIST_ch * list) {
  return list->num_elems == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_list_ch_num(const OSSL_LIST_ch * list) {
  return list->num_elems;
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_CHANNEL * ossl_list_ch_head(const OSSL_LIST_ch * list) {
  ((void)(0));
  return list->alpha;
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_CHANNEL * ossl_list_ch_tail(const OSSL_LIST_ch * list) {
  ((void)(0));
  return list->omega;
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_CHANNEL * ossl_list_ch_next(const QUIC_CHANNEL * elem) {
  ((void)(0));
  return elem->ossl_list_ch.next;
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_CHANNEL * ossl_list_ch_prev(const QUIC_CHANNEL * elem) {
  ((void)(0));
  return elem->ossl_list_ch.prev;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_ch_remove(OSSL_LIST_ch * list, QUIC_CHANNEL * elem) {
  ((void)(0));
  if (list->alpha == elem)
    list->alpha = elem->ossl_list_ch.next;
  if (list->omega == elem)
    list->omega = elem->ossl_list_ch.prev;
  if (elem->ossl_list_ch.prev != ((void *)0))
    elem->ossl_list_ch.prev->ossl_list_ch.next = elem->ossl_list_ch.next;
  if (elem->ossl_list_ch.next != ((void *)0))
    elem->ossl_list_ch.next->ossl_list_ch.prev = elem->ossl_list_ch.prev;
  list->num_elems.-;
  memset(&elem->ossl_list_ch, 0, (sizeof((elem->ossl_list_ch))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_ch_insert_head(OSSL_LIST_ch * list, QUIC_CHANNEL * elem) {
  ((void)(0));
  if (list->alpha != ((void *)0))
    list->alpha->ossl_list_ch.prev = elem;
  elem->ossl_list_ch.next = list->alpha;
  elem->ossl_list_ch.prev = ((void *)0);
  list->alpha = elem;
  if (list->omega == ((void *)0))
    list->omega = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_ch_insert_tail(OSSL_LIST_ch * list, QUIC_CHANNEL * elem) {
  ((void)(0));
  if (list->omega != ((void *)0))
    list->omega->ossl_list_ch.next = elem;
  elem->ossl_list_ch.prev = list->omega;
  elem->ossl_list_ch.next = ((void *)0);
  list->omega = elem;
  if (list->alpha == ((void *)0))
    list->alpha = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_ch_insert_before(OSSL_LIST_ch * list, QUIC_CHANNEL * e, QUIC_CHANNEL * elem) {
  ((void)(0));
  elem->ossl_list_ch.next = e;
  elem->ossl_list_ch.prev = e->ossl_list_ch.prev;
  if (e->ossl_list_ch.prev != ((void *)0))
    e->ossl_list_ch.prev->ossl_list_ch.next = elem;
  e->ossl_list_ch.prev = elem;
  if (list->alpha == e)
    list->alpha = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_ch_insert_after(OSSL_LIST_ch * list, QUIC_CHANNEL * e, QUIC_CHANNEL * elem) {
  ((void)(0));
  elem->ossl_list_ch.prev = e;
  elem->ossl_list_ch.next = e->ossl_list_ch.next;
  if (e->ossl_list_ch.next != ((void *)0))
    e->ossl_list_ch.next->ossl_list_ch.prev = elem;
  e->ossl_list_ch.next = elem;
  if (list->omega == e)
    list->omega = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_ch_join(OSSL_LIST_ch * lh, OSSL_LIST_ch * lt) {
  ;
  if (lt == ((void *)0) || lh == ((void *)0) || lt->num_elems == 0 || lh == lt)
    return;
  lh->num_elems += lt->num_elems;
  if (lh->omega == ((void *)0)) {
    ((void)(0));
    lh->omega = lt->omega;
    lh->alpha = lt->alpha;
  } else {
    if (lt->alpha != ((void *)0))
      ((QUIC_CHANNEL *)lt->alpha)->ossl_list_ch.prev = lh->omega;
    ((QUIC_CHANNEL *)lh->omega)->ossl_list_ch.next = lt->alpha;
  }
  ;
  lh->omega = lt->omega;
  lt->alpha = ((void *)0);
  lt->omega = ((void *)0);
  lt->num_elems = 0;
}

c_fwd struct ossl_list_st_ch;

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_incoming_ch_init(OSSL_LIST_incoming_ch * list) {
  memset(list, 0, (sizeof((*list))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_incoming_ch_init_elem(QUIC_CHANNEL * elem) {
  memset(&elem->ossl_list_incoming_ch, 0, (sizeof((elem->ossl_list_incoming_ch))));
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_list_incoming_ch_is_empty(const OSSL_LIST_incoming_ch * list) {
  return list->num_elems == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_list_incoming_ch_num(const OSSL_LIST_incoming_ch * list) {
  return list->num_elems;
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_CHANNEL * ossl_list_incoming_ch_head(const OSSL_LIST_incoming_ch * list) {
  ((void)(0));
  return list->alpha;
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_CHANNEL * ossl_list_incoming_ch_tail(const OSSL_LIST_incoming_ch * list) {
  ((void)(0));
  return list->omega;
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_CHANNEL * ossl_list_incoming_ch_next(const QUIC_CHANNEL * elem) {
  ((void)(0));
  return elem->ossl_list_incoming_ch.next;
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_CHANNEL * ossl_list_incoming_ch_prev(const QUIC_CHANNEL * elem) {
  ((void)(0));
  return elem->ossl_list_incoming_ch.prev;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_incoming_ch_remove(OSSL_LIST_incoming_ch * list, QUIC_CHANNEL * elem) {
  ((void)(0));
  if (list->alpha == elem)
    list->alpha = elem->ossl_list_incoming_ch.next;
  if (list->omega == elem)
    list->omega = elem->ossl_list_incoming_ch.prev;
  if (elem->ossl_list_incoming_ch.prev != ((void *)0))
    elem->ossl_list_incoming_ch.prev->ossl_list_incoming_ch.next = elem->ossl_list_incoming_ch.next;
  if (elem->ossl_list_incoming_ch.next != ((void *)0))
    elem->ossl_list_incoming_ch.next->ossl_list_incoming_ch.prev = elem->ossl_list_incoming_ch.prev;
  list->num_elems.-;
  memset(&elem->ossl_list_incoming_ch, 0, (sizeof((elem->ossl_list_incoming_ch))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_incoming_ch_insert_head(OSSL_LIST_incoming_ch * list, QUIC_CHANNEL * elem) {
  ((void)(0));
  if (list->alpha != ((void *)0))
    list->alpha->ossl_list_incoming_ch.prev = elem;
  elem->ossl_list_incoming_ch.next = list->alpha;
  elem->ossl_list_incoming_ch.prev = ((void *)0);
  list->alpha = elem;
  if (list->omega == ((void *)0))
    list->omega = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_incoming_ch_insert_tail(OSSL_LIST_incoming_ch * list, QUIC_CHANNEL * elem) {
  ((void)(0));
  if (list->omega != ((void *)0))
    list->omega->ossl_list_incoming_ch.next = elem;
  elem->ossl_list_incoming_ch.prev = list->omega;
  elem->ossl_list_incoming_ch.next = ((void *)0);
  list->omega = elem;
  if (list->alpha == ((void *)0))
    list->alpha = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_incoming_ch_insert_before(OSSL_LIST_incoming_ch * list, QUIC_CHANNEL * e, QUIC_CHANNEL * elem) {
  ((void)(0));
  elem->ossl_list_incoming_ch.next = e;
  elem->ossl_list_incoming_ch.prev = e->ossl_list_incoming_ch.prev;
  if (e->ossl_list_incoming_ch.prev != ((void *)0))
    e->ossl_list_incoming_ch.prev->ossl_list_incoming_ch.next = elem;
  e->ossl_list_incoming_ch.prev = elem;
  if (list->alpha == e)
    list->alpha = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_incoming_ch_insert_after(OSSL_LIST_incoming_ch * list, QUIC_CHANNEL * e, QUIC_CHANNEL * elem) {
  ((void)(0));
  elem->ossl_list_incoming_ch.prev = e;
  elem->ossl_list_incoming_ch.next = e->ossl_list_incoming_ch.next;
  if (e->ossl_list_incoming_ch.next != ((void *)0))
    e->ossl_list_incoming_ch.next->ossl_list_incoming_ch.prev = elem;
  e->ossl_list_incoming_ch.next = elem;
  if (list->omega == e)
    list->omega = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_incoming_ch_join(OSSL_LIST_incoming_ch * lh, OSSL_LIST_incoming_ch * lt) {
  ;
  if (lt == ((void *)0) || lh == ((void *)0) || lt->num_elems == 0 || lh == lt)
    return;
  lh->num_elems += lt->num_elems;
  if (lh->omega == ((void *)0)) {
    ((void)(0));
    lh->omega = lt->omega;
    lh->alpha = lt->alpha;
  } else {
    if (lt->alpha != ((void *)0))
      ((QUIC_CHANNEL *)lt->alpha)->ossl_list_incoming_ch.prev = lh->omega;
    ((QUIC_CHANNEL *)lh->omega)->ossl_list_incoming_ch.next = lt->alpha;
  }
  ;
  lh->omega = lt->omega;
  lt->alpha = ((void *)0);
  lt->omega = ((void *)0);
  lt->num_elems = 0;
}

c_fwd struct ossl_list_st_incoming_ch;

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_port_init(OSSL_LIST_port * list) {
  memset(list, 0, (sizeof((*list))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_port_init_elem(QUIC_PORT * elem) {
  memset(&elem->ossl_list_port, 0, (sizeof((elem->ossl_list_port))));
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_list_port_is_empty(const OSSL_LIST_port * list) {
  return list->num_elems == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_list_port_num(const OSSL_LIST_port * list) {
  return list->num_elems;
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_PORT * ossl_list_port_head(const OSSL_LIST_port * list) {
  ((void)(0));
  return list->alpha;
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_PORT * ossl_list_port_tail(const OSSL_LIST_port * list) {
  ((void)(0));
  return list->omega;
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_PORT * ossl_list_port_next(const QUIC_PORT * elem) {
  ((void)(0));
  return elem->ossl_list_port.next;
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_PORT * ossl_list_port_prev(const QUIC_PORT * elem) {
  ((void)(0));
  return elem->ossl_list_port.prev;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_port_remove(OSSL_LIST_port * list, QUIC_PORT * elem) {
  ((void)(0));
  if (list->alpha == elem)
    list->alpha = elem->ossl_list_port.next;
  if (list->omega == elem)
    list->omega = elem->ossl_list_port.prev;
  if (elem->ossl_list_port.prev != ((void *)0))
    elem->ossl_list_port.prev->ossl_list_port.next = elem->ossl_list_port.next;
  if (elem->ossl_list_port.next != ((void *)0))
    elem->ossl_list_port.next->ossl_list_port.prev = elem->ossl_list_port.prev;
  list->num_elems.-;
  memset(&elem->ossl_list_port, 0, (sizeof((elem->ossl_list_port))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_port_insert_head(OSSL_LIST_port * list, QUIC_PORT * elem) {
  ((void)(0));
  if (list->alpha != ((void *)0))
    list->alpha->ossl_list_port.prev = elem;
  elem->ossl_list_port.next = list->alpha;
  elem->ossl_list_port.prev = ((void *)0);
  list->alpha = elem;
  if (list->omega == ((void *)0))
    list->omega = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_port_insert_tail(OSSL_LIST_port * list, QUIC_PORT * elem) {
  ((void)(0));
  if (list->omega != ((void *)0))
    list->omega->ossl_list_port.next = elem;
  elem->ossl_list_port.prev = list->omega;
  elem->ossl_list_port.next = ((void *)0);
  list->omega = elem;
  if (list->alpha == ((void *)0))
    list->alpha = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_port_insert_before(OSSL_LIST_port * list, QUIC_PORT * e, QUIC_PORT * elem) {
  ((void)(0));
  elem->ossl_list_port.next = e;
  elem->ossl_list_port.prev = e->ossl_list_port.prev;
  if (e->ossl_list_port.prev != ((void *)0))
    e->ossl_list_port.prev->ossl_list_port.next = elem;
  e->ossl_list_port.prev = elem;
  if (list->alpha == e)
    list->alpha = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_port_insert_after(OSSL_LIST_port * list, QUIC_PORT * e, QUIC_PORT * elem) {
  ((void)(0));
  elem->ossl_list_port.prev = e;
  elem->ossl_list_port.next = e->ossl_list_port.next;
  if (e->ossl_list_port.next != ((void *)0))
    e->ossl_list_port.next->ossl_list_port.prev = elem;
  e->ossl_list_port.next = elem;
  if (list->omega == e)
    list->omega = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_port_join(OSSL_LIST_port * lh, OSSL_LIST_port * lt) {
  ;
  if (lt == ((void *)0) || lh == ((void *)0) || lt->num_elems == 0 || lh == lt)
    return;
  lh->num_elems += lt->num_elems;
  if (lh->omega == ((void *)0)) {
    ((void)(0));
    lh->omega = lt->omega;
    lh->alpha = lt->alpha;
  } else {
    if (lt->alpha != ((void *)0))
      ((QUIC_PORT *)lt->alpha)->ossl_list_port.prev = lh->omega;
    ((QUIC_PORT *)lh->omega)->ossl_list_port.next = lt->alpha;
  }
  ;
  lh->omega = lt->omega;
  lt->alpha = ((void *)0);
  lt->omega = ((void *)0);
  lt->num_elems = 0;
}

c_fwd struct ossl_list_st_port;

c_fn QUIC_PORT * ossl_quic_port_new(const QUIC_PORT_ARGS * args) {
  QUIC_PORT * port;
  if ((port = CRYPTO_zalloc((sizeof(QUIC_PORT)), "ssl/quic/quic_port.c", 114)) == ((void *)0))
    return ((void *)0);
  port->engine = args->engine;
  port->channel_ctx = args->channel_ctx;
  port->is_multi_conn = args->is_multi_conn;
  port->validate_addr = args->do_addr_validation;
  port->get_conn_user_ssl = args->get_conn_user_ssl;
  port->ql = args->ql;
  port->max_pending_channels = 256;
  if (!port_init(port)) {
    CRYPTO_free(port, "ssl/quic/quic_port.c", 126);
    return ((void *)0);
  }
  return port;
}

c_fn void ossl_quic_port_free(QUIC_PORT * port) {
  if (port == ((void *)0))
    return;
  port_cleanup(port);
  CRYPTO_free(port, "ssl/quic/quic_port.c", 139);
}

c_fn static int port_init(QUIC_PORT * port) {
  size_t rx_short_dcid_len = (port->is_multi_conn ? 8 : 0);
  int key_len = -1;
  EVP_CIPHER * cipher = ((void *)0);
  unsigned char * token_key = ((void *)0);
  int ret = 0;
  if (port->engine == ((void *)0) || port->channel_ctx == ((void *)0))
    goto err;
  if ((port->err_state = OSSL_ERR_STATE_new()) == ((void *)0))
    goto err;
  if ((port->demux = ossl_quic_demux_new(((void *)0), rx_short_dcid_len, get_time, port)) == ((void *)0))
    goto err;
  ossl_quic_demux_set_default_handler(port->demux, port_default_packet_handler, port);
  if ((port->srtm = ossl_quic_srtm_new(port->engine->libctx, port->engine->propq)) == ((void *)0))
    goto err;
  if ((port->lcidm = ossl_quic_lcidm_new(port->engine->libctx, rx_short_dcid_len)) == ((void *)0))
    goto err;
  port->rx_short_dcid_len = (unsigned char)rx_short_dcid_len;
  port->tx_init_dcid_len = 8;
  port->max_idle_timeout = 30000;
  port->max_udp_payload_size = 1200;
  port->init_max_data = (768 * 1024);
  port->init_max_stream_data_bidi_local = (512 * 1024);
  port->init_max_stream_data_bidi_remote = (512 * 1024);
  port->init_max_stream_data_uni = (512 * 1024);
  port->init_max_streams_bidi = 100;
  port->init_max_streams_uni = 100;
  port->ack_delay_exponent = 3;
  port->max_ack_delay = 25;
  port->disable_active_migration = 1;
  port->active_conn_id_limit = 2;
  port->state = QUIC_PORT_STATE_RUNNING;
  ossl_list_port_insert_tail(&port->engine->port_list, port);
  port->on_engine_list = 1;
  port->bio_changed = 1;
  if ((port->token_ctx = EVP_CIPHER_CTX_new()) == ((void *)0) || (cipher = EVP_CIPHER_fetch(port->engine->libctx, "AES-256-GCM", ((void *)0))) == ((void *)0) || !EVP_EncryptInit_ex(port->token_ctx, cipher, ((void *)0), ((void *)0), ((void *)0)) || (key_len = EVP_CIPHER_CTX_get_key_length(port->token_ctx)) <= 0 || (token_key = CRYPTO_malloc(key_len, "ssl/quic/quic_port.c", 218)) == ((void *)0) || !RAND_priv_bytes_ex(port->engine->libctx, token_key, key_len, 0) || !EVP_EncryptInit_ex(port->token_ctx, ((void *)0), ((void *)0), token_key, ((void *)0)))
    goto err;
  ret = 1;
  err:
  EVP_CIPHER_free(cipher);
  if (key_len >= 1)
    CRYPTO_clear_free(token_key, key_len, "ssl/quic/quic_port.c", 227);
  else
    CRYPTO_free(token_key, "ssl/quic/quic_port.c", 229);
  if (!ret)
    port_cleanup(port);
  return ret;
}

c_fn static void port_cleanup(QUIC_PORT * port) {
  ((void)(0));
  ossl_quic_demux_free(port->demux);
  port->demux = ((void *)0);
  ossl_quic_srtm_free(port->srtm);
  port->srtm = ((void *)0);
  ossl_quic_lcidm_free(port->lcidm);
  port->lcidm = ((void *)0);
  OSSL_ERR_STATE_free(port->err_state);
  port->err_state = ((void *)0);
  if (port->on_engine_list) {
    ossl_list_port_remove(&port->engine->port_list, port);
    port->on_engine_list = 0;
  }
  EVP_CIPHER_CTX_free(port->token_ctx);
  port->token_ctx = ((void *)0);
}

c_fn static void port_transition_failed(QUIC_PORT * port) {
  if (port->state == QUIC_PORT_STATE_FAILED)
    return;
  port->state = QUIC_PORT_STATE_FAILED;
}

c_fn int ossl_quic_port_is_running(const QUIC_PORT * port) {
  return port->state == QUIC_PORT_STATE_RUNNING;
}

c_fn QUIC_ENGINE * ossl_quic_port_get0_engine(QUIC_PORT * port) {
  return port->engine;
}

c_fn QUIC_REACTOR * ossl_quic_port_get0_reactor(QUIC_PORT * port) {
  return ossl_quic_engine_get0_reactor(port->engine);
}

c_fn QUIC_DEMUX * ossl_quic_port_get0_demux(QUIC_PORT * port) {
  return port->demux;
}

c_fn CRYPTO_MUTEX * ossl_quic_port_get0_mutex(QUIC_PORT * port) {
  return ossl_quic_engine_get0_mutex(port->engine);
}

c_fn OSSL_TIME ossl_quic_port_get_time(QUIC_PORT * port) {
  return ossl_quic_engine_get_time(port->engine);
}

c_fn static OSSL_TIME get_time(void * port) {
  return ossl_quic_port_get_time((QUIC_PORT *)port);
}

c_fn int ossl_quic_port_get_rx_short_dcid_len(const QUIC_PORT * port) {
  return port->rx_short_dcid_len;
}

c_fn int ossl_quic_port_get_tx_init_dcid_len(const QUIC_PORT * port) {
  return port->tx_init_dcid_len;
}

c_fn size_t ossl_quic_port_get_num_incoming_channels(const QUIC_PORT * port) {
  return ossl_list_incoming_ch_num(&port->incoming_channel_list);
}

c_fn static int validate_poll_descriptor(const BIO_POLL_DESCRIPTOR * d) {
  if (d->type == 1 && d->value.fd < 0) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_port.c", 327, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn BIO * ossl_quic_port_get_net_rbio(QUIC_PORT * port) {
  return port->net_rbio;
}

c_fn BIO * ossl_quic_port_get_net_wbio(QUIC_PORT * port) {
  return port->net_wbio;
}

c_fn static int port_update_poll_desc(QUIC_PORT * port, BIO * net_bio, int for_write) {
  BIO_POLL_DESCRIPTOR d = { 0 };
  if (net_bio == ((void *)0) || (!for_write && !BIO_get_rpoll_descriptor(net_bio, &d)) || (for_write && !BIO_get_wpoll_descriptor(net_bio, &d)))
    d.type = 0;
  if (!validate_poll_descriptor(&d))
    return 0;
  if (for_write)
    ossl_quic_reactor_set_poll_w(&port->engine->rtor, &d);
  else
    ossl_quic_reactor_set_poll_r(&port->engine->rtor, &d);
  return 1;
}

c_fn int ossl_quic_port_update_poll_descriptors(QUIC_PORT * port, int force) {
  int ok = 1;
  if (!force && !port->bio_changed)
    return 0;
  if (!port_update_poll_desc(port, port->net_rbio, 0))
    ok = 0;
  if (!port_update_poll_desc(port, port->net_wbio, 1))
    ok = 0;
  port->bio_changed = 0;
  return ok;
}

c_fn static void port_update_addressing_mode(QUIC_PORT * port) {
  long rcaps = 0;
  long wcaps = 0;
  if (port->net_rbio != ((void *)0))
    rcaps = (uint32_t)BIO_ctrl((port->net_rbio), 85, 0, ((void *)0));
  if (port->net_wbio != ((void *)0))
    wcaps = (uint32_t)BIO_ctrl((port->net_wbio), 85, 0, ((void *)0));
  port->addressed_mode_r = ((rcaps & (1U << 2)) != 0);
  port->addressed_mode_w = ((wcaps & (1U << 1)) != 0);
  port->bio_changed = 1;
}

c_fn int ossl_quic_port_is_addressed_r(const QUIC_PORT * port) {
  return port->addressed_mode_r;
}

c_fn int ossl_quic_port_is_addressed_w(const QUIC_PORT * port) {
  return port->addressed_mode_w;
}

c_fn int ossl_quic_port_is_addressed(const QUIC_PORT * port) {
  return ossl_quic_port_is_addressed_r(port) && ossl_quic_port_is_addressed_w(port);
}

c_fn int ossl_quic_port_set_net_rbio(QUIC_PORT * port, BIO * net_rbio) {
  if (port->net_rbio == net_rbio)
    return 1;
  if (!port_update_poll_desc(port, net_rbio, 0))
    return 0;
  ossl_quic_demux_set_bio(port->demux, net_rbio);
  port->net_rbio = net_rbio;
  port_update_addressing_mode(port);
  return 1;
}

c_fn int ossl_quic_port_set_net_wbio(QUIC_PORT * port, BIO * net_wbio) {
  QUIC_CHANNEL * ch;
  if (port->net_wbio == net_wbio)
    return 1;
  if (!port_update_poll_desc(port, net_wbio, 1))
    return 0;
  for ((ch) = (ossl_list_ch_head(&port->channel_list)); (ch) != ((void *)0); (ch) = ossl_list_ch_next(ch))
    ossl_qtx_set_bio(ch->qtx, net_wbio);
  port->net_wbio = net_wbio;
  port_update_addressing_mode(port);
  return 1;
}

c_fn SSL_CTX * ossl_quic_port_get_channel_ctx(QUIC_PORT * port) {
  return port->channel_ctx;
}

c_fn static SSL * port_new_handshake_layer(QUIC_PORT * port, QUIC_CHANNEL * ch, SSL * * user_sslp) {
  SSL * tls = ((void *)0);
  SSL_CONNECTION * tls_conn = ((void *)0);
  SSL * user_ssl = ((void *)0);
  QUIC_CONNECTION * qc = ((void *)0);
  QUIC_LISTENER * ql = ((void *)0);
  if (!__builtin_expect(!!((port->get_conn_user_ssl != ((void *)0)) != 0), 1))
    return ((void *)0);
  user_ssl = port->get_conn_user_ssl(ch, port->ql);
  if (user_ssl == ((void *)0))
    return ((void *)0);
  qc = (QUIC_CONNECTION *)user_ssl;
  ql = port->ql;
  if (!__builtin_expect(!!((qc->tls == ((void *)0)) != 0), 1))
    goto err;
  tls = ossl_ssl_connection_new_int(port->channel_ctx, user_ssl, TLS_method());
  if (tls == ((void *)0) || (tls_conn = ((tls) == ((void *)0) ? ((void *)0) : ((tls)->type == 0 ? (SSL_CONNECTION *)(tls) : (((((tls)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(tls)) : ((void *)0))))) == ((void *)0))
    goto err;
  if (ql != ((void *)0) && ql->obj.ssl.ctx->new_pending_conn_cb != ((void *)0))
    if (!ql->obj.ssl.ctx->new_pending_conn_cb(ql->obj.ssl.ctx, user_ssl, ql->obj.ssl.ctx->new_pending_conn_arg))
      goto err;
  qc->tls = tls;
  qc->ch = ch;
  *user_sslp = user_ssl;
  tls_conn->s3.flags |= 8192 | 16384;
  tls_conn->options &= ((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)22) | ((uint64_t)1 << (uint64_t)9) | ((uint64_t)1 << (uint64_t)32) | ((uint64_t)1 << (uint64_t)33) | ((uint64_t)1 << (uint64_t)21) | ((uint64_t)1 << (uint64_t)12) | ((uint64_t)1 << (uint64_t)14) | ((uint64_t)1 << (uint64_t)24));
  tls_conn->pha_enabled = 0;
  return qc->tls;
  err:
  SSL_free(tls);
  SSL_free(user_ssl);
  *user_sslp = ((void *)0);
  return ((void *)0);
}

c_fn static QUIC_CHANNEL * port_make_channel(QUIC_PORT * port, SSL * tls, OSSL_QRX * qrx, int is_server, int is_tserver) {
  QUIC_CHANNEL_ARGS args = { 0 };
  QUIC_CHANNEL * ch;
  SSL * user_ssl = ((void *)0);
  SSL_CTX * qlog_ctx;
  args.port = port;
  args.is_server = is_server;
  args.lcidm = port->lcidm;
  args.srtm = port->srtm;
  args.qrx = qrx;
  args.is_tserver_ch = is_tserver;
  args.max_idle_timeout = port->max_idle_timeout;
  args.max_udp_payload_size = port->max_udp_payload_size;
  args.init_max_data = port->init_max_data;
  args.init_max_stream_data_bidi_local = port->init_max_stream_data_bidi_local;
  args.init_max_stream_data_bidi_remote = port->init_max_stream_data_bidi_remote;
  args.init_max_stream_data_uni = port->init_max_stream_data_uni;
  args.init_max_streams_bidi = port->init_max_streams_bidi;
  args.init_max_streams_uni = port->init_max_streams_uni;
  args.ack_delay_exponent = port->ack_delay_exponent;
  args.max_ack_delay = port->max_ack_delay;
  args.disable_active_migration = port->disable_active_migration;
  args.active_conn_id_limit = port->active_conn_id_limit;
  ch = ossl_quic_channel_alloc(&args);
  if (ch == ((void *)0)) {
    ossl_qrx_free(qrx);
    return ((void *)0);
  }
  if (tls != ((void *)0)) {
    ch->tls = tls;
  } else {
    if (ossl_quic_port_test_and_set_peeloff(port, 1)) {
      tls = port_new_handshake_layer(port, ch, &user_ssl);
      if (tls == ((void *)0))
        goto err;
      ch->tls = tls;
    } else {
      ch->tls = ((void *)0);
    }
  }
  ch->use_qlog = 1;
  qlog_ctx = ch->tls != ((void *)0) ? ch->tls->ctx : port->channel_ctx;
  if (qlog_ctx != ((void *)0) && qlog_ctx->qlog_title != ((void *)0)) {
    CRYPTO_free(ch->qlog_title, "ssl/quic/quic_port.c", 662);
    if ((ch->qlog_title = CRYPTO_strdup(qlog_ctx->qlog_title, "ssl/quic/quic_port.c", 663)) == ((void *)0))
      goto err;
  }
  if (!ossl_quic_channel_init(ch))
    goto err;
  ossl_qtx_set_bio(ch->qtx, port->net_wbio);
  return ch;
  err:
  if (user_ssl != ((void *)0))
    ((QUIC_CONNECTION *)user_ssl)->ch = ((void *)0);
  ossl_quic_channel_free(ch);
  SSL_free(user_ssl);
  return ((void *)0);
}

c_fn QUIC_CHANNEL * ossl_quic_port_create_outgoing(QUIC_PORT * port, SSL * tls) {
  return port_make_channel(port, tls, ((void *)0), 0, 0);
}

c_fn QUIC_CHANNEL * ossl_quic_port_create_incoming(QUIC_PORT * port, SSL * tls) {
  QUIC_CHANNEL * ch;
  ((void)(0));
  ch = port_make_channel(port, tls, ((void *)0), 1, 1);
  port->tserver_ch = ch;
  port->allow_incoming = 1;
  return ch;
}

c_fn QUIC_CHANNEL * ossl_quic_port_pop_incoming(QUIC_PORT * port) {
  QUIC_CHANNEL * ch;
  ch = ossl_list_incoming_ch_head(&port->incoming_channel_list);
  if (ch == ((void *)0))
    return ((void *)0);
  ossl_list_incoming_ch_remove(&port->incoming_channel_list, ch);
  return ch;
}

c_fn QUIC_CHANNEL * ossl_quic_port_peek_incoming(QUIC_PORT * port) {
  return ossl_list_incoming_ch_head(&port->incoming_channel_list);
}

c_fn int ossl_quic_port_have_incoming(QUIC_PORT * port) {
  return ossl_quic_port_peek_incoming(port) != ((void *)0);
}

c_fn void ossl_quic_port_drop_incoming(QUIC_PORT * port) {
  QUIC_CHANNEL * ch;
  SSL * tls;
  SSL * user_ssl;
  SSL_CONNECTION * sc;
  for (; ; ) {
    ch = ossl_quic_port_pop_incoming(port);
    if (ch == ((void *)0))
      break;
    tls = ossl_quic_channel_get0_tls(ch);
    if (tls == ((void *)0)) {
      ossl_quic_channel_free(ch);
      continue;
    }
    sc = ((tls) == ((void *)0) ? ((void *)0) : ((tls)->type == 0 ? (SSL_CONNECTION *)(tls) : (((((tls)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(tls)) : ((void *)0))));
    if (sc == ((void *)0))
      break;
    user_ssl = ((sc)->user_ssl);
    if (user_ssl == tls) {
      ossl_quic_channel_free(ch);
      SSL_free(tls);
    } else {
      SSL_free(user_ssl);
    }
  }
}

c_fn void ossl_quic_port_set_allow_incoming(QUIC_PORT * port, int allow_incoming) {
  port->allow_incoming = allow_incoming;
}

c_fn int ossl_quic_port_test_and_set_peeloff(QUIC_PORT * port, int using_peeloff) {
  if (using_peeloff != -1 && using_peeloff != 1)
    return 0;
  if (port->peeloff_mode != using_peeloff && port->peeloff_mode != 0)
    return 0;
  port->peeloff_mode = using_peeloff;
  return 1;
}

c_fn void ossl_quic_port_subtick(QUIC_PORT * port, QUIC_TICK_RESULT * res, uint32_t flags) {
  QUIC_CHANNEL * ch;
  res->net_read_desired = ossl_quic_port_is_running(port);
  res->net_write_desired = 0;
  res->notify_other_threads = 0;
  res->tick_deadline = ossl_time_infinite();
  if (!port->engine->inhibit_tick) {
    if (ossl_quic_port_is_running(port))
      port_rx_pre(port);
    for ((ch) = (ossl_list_ch_head(&port->channel_list)); (ch) != ((void *)0); (ch) = ossl_list_ch_next(ch)) {
      QUIC_TICK_RESULT subr = { { 0 } };
      ossl_quic_channel_subtick(ch, &subr, flags);
      ossl_quic_tick_result_merge_into(res, &subr);
    }
  }
}

c_fn static void port_rx_pre(QUIC_PORT * port) {
  int ret;
  if (!port->allow_incoming && !port->have_sent_any_pkt)
    return;
  ret = ossl_quic_demux_pump(port->demux);
  if (ret == (-2))
    ossl_quic_port_raise_net_error(port, ((void *)0));
}

c_fn static void port_bind_channel(QUIC_PORT * port, const BIO_ADDR * peer, const QUIC_CONN_ID * dcid, const QUIC_CONN_ID * odcid, OSSL_QRX * qrx, QUIC_CHANNEL * * new_ch) {
  QUIC_CHANNEL * ch;
  if (port->tserver_ch != ((void *)0)) {
    ch = port->tserver_ch;
    port->tserver_ch = ((void *)0);
    if (peer != ((void *)0) && BIO_ADDR_family(peer) != 0)
      ossl_quic_channel_set_peer_addr(ch, peer);
    ossl_quic_channel_bind_qrx(ch, qrx);
    ossl_qrx_set_msg_callback(ch->qrx, ch->msg_callback, ch->msg_callback_ssl);
    ossl_qrx_set_msg_callback_arg(ch->qrx, ch->msg_callback_arg);
  } else {
    ch = port_make_channel(port, ((void *)0), qrx, 1, 0);
  }
  if (ch == ((void *)0))
    return;
  if (qrx == ((void *)0))
    if (!ossl_quic_provide_initial_secret(ch->port->engine->libctx, ch->port->engine->propq, dcid, 1, ch->qrx, ((void *)0))) {
      ossl_quic_channel_free(ch);
      return;
    }
  if (odcid->id_len != 0) {
    ossl_quic_tx_packetiser_set_validated(ch->txp);
    if (!ossl_quic_bind_channel(ch, peer, dcid, odcid)) {
      ossl_quic_channel_free(ch);
      return;
    }
  } else {
    if (!ossl_quic_channel_on_new_conn(ch, peer, dcid)) {
      ossl_quic_channel_free(ch);
      return;
    }
  }
  if (port->new_channel_cb != ((void *)0) && ch->tls != ((void *)0))
    port->new_channel_cb(((ch->tls) == ((void *)0) ? ((void *)0) : ((ch->tls)->type == 0 ? (SSL_CONNECTION *)(ch->tls) : (((((ch->tls)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ch->tls)) : ((void *)0))))->user_ssl, ch, port->new_channel_cb_arg);
  ossl_list_incoming_ch_insert_tail(&port->incoming_channel_list, ch);
  *new_ch = ch;
}

c_fn static int port_try_handle_stateless_reset(QUIC_PORT * port, const QUIC_URXE * e) {
  size_t i;
  const unsigned char * data = ossl_quic_urxe_data(e);
  void * opaque = ((void *)0);
  if (e->data_len < 16 + 5 || (64 & *data) != 64)
    return 0;
  for (i = 0; ; ++i) {
    if (!ossl_quic_srtm_lookup(port->srtm, (const QUIC_STATELESS_RESET_TOKEN *)(data + e->data_len - (sizeof(QUIC_STATELESS_RESET_TOKEN))), i, &opaque, ((void *)0)))
      break;
    ((void)(0));
    ossl_quic_channel_on_stateless_reset((QUIC_CHANNEL *)opaque);
  }
  return i > 0;
}

c_fn static void cleanup_validation_token(QUIC_VALIDATION_TOKEN * token) {
  CRYPTO_free(token->remote_addr, "ssl/quic/quic_port.c", 1001);
}

c_fn static int generate_token(BIO_ADDR * peer, QUIC_CONN_ID odcid, QUIC_CONN_ID rscid, QUIC_VALIDATION_TOKEN * token, int is_retry) {
  token->is_retry = is_retry;
  token->timestamp = ossl_time_now();
  token->remote_addr = ((void *)0);
  token->odcid = odcid;
  token->rscid = rscid;
  if (!BIO_ADDR_rawaddress(peer, ((void *)0), &token->remote_addr_len) || token->remote_addr_len == 0 || (token->remote_addr = CRYPTO_malloc(token->remote_addr_len, "ssl/quic/quic_port.c", 1027)) == ((void *)0) || !BIO_ADDR_rawaddress(peer, token->remote_addr, &token->remote_addr_len)) {
    cleanup_validation_token(token);
    return 0;
  }
  return 1;
}

c_fn static int marshal_validation_token(QUIC_VALIDATION_TOKEN * token, unsigned char * buffer, size_t * buffer_len) {
  WPACKET wpkt = { 0 };
  BUF_MEM * buf_mem = BUF_MEM_new();
  if (buffer == ((void *)0) || buf_mem == ((void *)0) || (token->is_retry != 0 && token->is_retry != 1)) {
    BUF_MEM_free(buf_mem);
    return 0;
  }
  if (!WPACKET_init(&wpkt, buf_mem) || !WPACKET_put_bytes__((&wpkt), (token->is_retry), 1) || !WPACKET_memcpy(&wpkt, &token->timestamp, (sizeof((token->timestamp)))) || (token->is_retry && (!WPACKET_sub_memcpy__((&wpkt), (&token->odcid.id), (token->odcid.id_len), 1) || !WPACKET_sub_memcpy__((&wpkt), (&token->rscid.id), (token->rscid.id_len), 1))) || !WPACKET_sub_memcpy__((&wpkt), (token->remote_addr), (token->remote_addr_len), 1) || !WPACKET_get_total_written(&wpkt, buffer_len) || *buffer_len > 169 || !WPACKET_finish(&wpkt)) {
    WPACKET_cleanup(&wpkt);
    BUF_MEM_free(buf_mem);
    return 0;
  }
  memcpy(buffer, buf_mem->data, *buffer_len);
  BUF_MEM_free(buf_mem);
  return 1;
}

c_fn static int encrypt_validation_token(const QUIC_PORT * port, const unsigned char * plaintext, size_t pt_len, unsigned char * ciphertext, size_t * ct_len) {
  int iv_len;
  int len;
  int ret = 0;
  int tag_len;
  unsigned char * iv = ciphertext;
  unsigned char * data;
  unsigned char * tag;
  if ((tag_len = EVP_CIPHER_CTX_get_tag_length(port->token_ctx)) <= 0 || (iv_len = EVP_CIPHER_CTX_get_iv_length(port->token_ctx)) <= 0)
    goto err;
  *ct_len = iv_len + pt_len + tag_len + 16;
  if (ciphertext == ((void *)0)) {
    ret = 1;
    goto err;
  }
  data = ciphertext + iv_len;
  tag = data + pt_len;
  if (!RAND_bytes_ex(port->engine->libctx, ciphertext, iv_len, 0) || !EVP_EncryptInit_ex(port->token_ctx, ((void *)0), ((void *)0), ((void *)0), iv) || !EVP_EncryptUpdate(port->token_ctx, data, &len, plaintext, (int)pt_len) || !EVP_EncryptFinal_ex(port->token_ctx, data + pt_len, &len) || !EVP_CIPHER_CTX_ctrl(port->token_ctx, 16, tag_len, tag))
    goto err;
  ret = 1;
  err:
  return ret;
}

c_fn static int decrypt_validation_token(const QUIC_PORT * port, const unsigned char * ciphertext, size_t ct_len, unsigned char * plaintext, size_t * pt_len) {
  int iv_len;
  int len = 0;
  int ret = 0;
  int tag_len;
  const unsigned char * iv = ciphertext;
  const unsigned char * data;
  const unsigned char * tag;
  if ((tag_len = EVP_CIPHER_CTX_get_tag_length(port->token_ctx)) <= 0 || (iv_len = EVP_CIPHER_CTX_get_iv_length(port->token_ctx)) <= 0)
    goto err;
  if (ct_len < (size_t)iv_len + tag_len || ct_len > (169 + 16 + 12))
    goto err;
  *pt_len = ct_len - iv_len - tag_len;
  if (plaintext == ((void *)0)) {
    ret = 1;
    goto err;
  }
  data = ciphertext + iv_len;
  tag = ciphertext + ct_len - tag_len;
  if (!EVP_DecryptInit_ex(port->token_ctx, ((void *)0), ((void *)0), ((void *)0), iv) || !EVP_DecryptUpdate(port->token_ctx, plaintext, &len, data, (int)(ct_len - iv_len - tag_len)) || !EVP_CIPHER_CTX_ctrl(port->token_ctx, 17, tag_len, (void *)tag) || !EVP_DecryptFinal_ex(port->token_ctx, plaintext + len, &len))
    goto err;
  ret = 1;
  err:
  return ret;
}

c_fn static int parse_validation_token(QUIC_VALIDATION_TOKEN * token, const unsigned char * buf, size_t buf_len) {
  PACKET pkt;
  PACKET subpkt;
  if (buf == ((void *)0) || token == ((void *)0))
    return 0;
  token->remote_addr = ((void *)0);
  if (!PACKET_buf_init(&pkt, buf, buf_len) || !PACKET_copy_bytes(&pkt, &token->is_retry, (sizeof((token->is_retry)))) || !(token->is_retry == 0 || token->is_retry == 1) || !PACKET_copy_bytes(&pkt, (unsigned char *)&token->timestamp, (sizeof((token->timestamp)))) || (token->is_retry && (!PACKET_get_length_prefixed_1(&pkt, &subpkt) || (token->odcid.id_len = (unsigned char)PACKET_remaining(&subpkt)) > 20 || !PACKET_copy_bytes(&subpkt, (unsigned char *)&token->odcid.id, token->odcid.id_len) || !PACKET_get_length_prefixed_1(&pkt, &subpkt) || (token->rscid.id_len = (unsigned char)PACKET_remaining(&subpkt)) > 20 || !PACKET_copy_bytes(&subpkt, (unsigned char *)&token->rscid.id, token->rscid.id_len))) || !PACKET_get_length_prefixed_1(&pkt, &subpkt) || (token->remote_addr_len = PACKET_remaining(&subpkt)) == 0 || (token->remote_addr = CRYPTO_malloc(token->remote_addr_len, "ssl/quic/quic_port.c", 1228)) == ((void *)0) || !PACKET_copy_bytes(&subpkt, token->remote_addr, token->remote_addr_len) || PACKET_remaining(&pkt) != 0) {
    cleanup_validation_token(token);
    return 0;
  }
  return 1;
}

c_fn static void port_send_retry(QUIC_PORT * port, BIO_ADDR * peer, QUIC_PKT_HDR * client_hdr) {
  BIO_MSG msg[1];
  unsigned char buffer[512];
  unsigned char ct_buf[197];
  WPACKET wpkt = { 0 };
  size_t written;
  size_t token_buf_len;
  size_t ct_len;
  QUIC_PKT_HDR hdr = { 0 };
  QUIC_VALIDATION_TOKEN token = { { 0 } };
  int ok;
  if (!__builtin_expect(!!(((sizeof((buffer))) >= 169) != 0), 1))
    return;
  memset(&hdr, 0, (sizeof(QUIC_PKT_HDR)));
  hdr.dst_conn_id = client_hdr->src_conn_id;
  ok = ossl_quic_lcidm_get_unused_cid(port->lcidm, &hdr.src_conn_id);
  if (ok == 0)
    goto err;
  memset(&token, 0, (sizeof(QUIC_VALIDATION_TOKEN)));
  if (!generate_token(peer, client_hdr->dst_conn_id, hdr.src_conn_id, &token, 1) || !marshal_validation_token(&token, buffer, &token_buf_len) || !encrypt_validation_token(port, buffer, token_buf_len, ((void *)0), &ct_len) || ct_len > (169 + 16 + 12) || !encrypt_validation_token(port, buffer, token_buf_len, ct_buf, &ct_len) || !__builtin_expect(!!((ct_len >= 16) != 0), 1))
    goto err;
  hdr.dst_conn_id = client_hdr->src_conn_id;
  hdr.type = 4;
  hdr.fixed = 1;
  hdr.version = 1;
  hdr.len = ct_len;
  hdr.data = ct_buf;
  ok = ossl_quic_calculate_retry_integrity_tag(port->engine->libctx, port->engine->propq, &hdr, &client_hdr->dst_conn_id, ct_buf + ct_len - 16);
  if (ok == 0)
    goto err;
  hdr.token = hdr.data;
  hdr.token_len = hdr.len;
  msg[0].data = buffer;
  msg[0].peer = peer;
  msg[0].local = ((void *)0);
  msg[0].flags = 0;
  ok = WPACKET_init_static_len(&wpkt, buffer, (sizeof((buffer))), 0);
  if (ok == 0)
    goto err;
  ok = ossl_quic_wire_encode_pkt_hdr(&wpkt, client_hdr->dst_conn_id.id_len, &hdr, ((void *)0));
  if (ok == 0)
    goto err;
  ok = WPACKET_get_total_written(&wpkt, &msg[0].data_len);
  if (ok == 0)
    goto err;
  ok = WPACKET_finish(&wpkt);
  if (ok == 0)
    goto err;
  if (!BIO_sendmmsg(port->net_wbio, msg, (sizeof(BIO_MSG)), 1, 0, &written))
    (ERR_new(), ERR_set_debug("ssl/quic/quic_port.c", 1354, __func__), ERR_set_error)(20, 387, "port retry send failed due to network BIO I/O error");
  err:
  WPACKET_cleanup(&wpkt);
  cleanup_validation_token(&token);
}

c_fn static void port_send_version_negotiation(QUIC_PORT * port, BIO_ADDR * peer, QUIC_PKT_HDR * client_hdr) {
  BIO_MSG msg[1];
  unsigned char buffer[1024];
  QUIC_PKT_HDR hdr;
  WPACKET wpkt;
  uint32_t supported_versions[1];
  size_t written;
  size_t i;
  memset(&hdr, 0, (sizeof(QUIC_PKT_HDR)));
  hdr.dst_conn_id = client_hdr->src_conn_id;
  hdr.src_conn_id = client_hdr->dst_conn_id;
  supported_versions[0] = ((uint32_t)1);
  hdr.type = 6;
  hdr.version = 0;
  hdr.token = 0;
  hdr.token_len = 0;
  hdr.len = (sizeof((supported_versions)));
  hdr.data = (unsigned char *)supported_versions;
  msg[0].data = buffer;
  msg[0].peer = peer;
  msg[0].local = ((void *)0);
  msg[0].flags = 0;
  if (!WPACKET_init_static_len(&wpkt, buffer, (sizeof((buffer))), 0))
    return;
  if (!ossl_quic_wire_encode_pkt_hdr(&wpkt, client_hdr->dst_conn_id.id_len, &hdr, ((void *)0)))
    goto err;
  for (i = 0; i < ((sizeof((supported_versions))) / (sizeof(((supported_versions)[0])))); i++) {
    if (!WPACKET_put_bytes__((&wpkt), (supported_versions[i]), 4))
      goto err;
  }
  if (!WPACKET_get_total_written(&wpkt, &msg[0].data_len))
    goto err;
  if (!WPACKET_finish(&wpkt))
    goto err;
  if (!BIO_sendmmsg(port->net_wbio, msg, (sizeof(BIO_MSG)), 1, 0, &written))
    (ERR_new(), ERR_set_debug("ssl/quic/quic_port.c", 1447, __func__), ERR_set_error)(20, 387, "port version negotiation send failed");
  return;
  err:
  WPACKET_cleanup(&wpkt);
  return;
}

c_fn static int port_validate_token(QUIC_PKT_HDR * hdr, QUIC_PORT * port, BIO_ADDR * peer, QUIC_CONN_ID * odcid, uint8_t * gen_new_token, uint8_t * is_retry) {
  int ret = 0;
  QUIC_VALIDATION_TOKEN token = { { 0 } };
  uint64_t time_diff;
  size_t remote_addr_len;
  size_t dec_token_len;
  unsigned char * remote_addr = ((void *)0);
  unsigned char dec_token[169];
  OSSL_TIME now = ossl_time_now();
  *gen_new_token = 0;
  *is_retry = 0;
  if (!decrypt_validation_token(port, hdr->token, hdr->token_len, ((void *)0), &dec_token_len) || dec_token_len > 169 || !decrypt_validation_token(port, hdr->token, hdr->token_len, dec_token, &dec_token_len) || !parse_validation_token(&token, dec_token, dec_token_len))
    goto err;
  *is_retry = token.is_retry;
  if (ossl_time_compare(now, token.timestamp) < 0)
    goto err;
  time_diff = (ossl_time2ticks(ossl_time_abs_difference(token.timestamp, now)) / ((uint64_t)1000000000));
  if ((token.is_retry && time_diff > 10) || (!token.is_retry && time_diff > 3600))
    goto err;
  if (!BIO_ADDR_rawaddress(peer, ((void *)0), &remote_addr_len) || remote_addr_len != token.remote_addr_len || (remote_addr = CRYPTO_malloc(remote_addr_len, "ssl/quic/quic_port.c", 1537)) == ((void *)0) || !BIO_ADDR_rawaddress(peer, remote_addr, &remote_addr_len) || memcmp(remote_addr, token.remote_addr, remote_addr_len) != 0)
    goto err;
  if (token.is_retry) {
    if (token.rscid.id_len != hdr->dst_conn_id.id_len || memcmp(&token.rscid.id, &hdr->dst_conn_id.id, token.rscid.id_len) != 0)
      goto err;
    *odcid = token.odcid;
  } else {
    if (!ossl_quic_lcidm_get_unused_cid(port->lcidm, odcid))
      goto err;
  }
  if (token.is_retry) {
    *gen_new_token = 1;
  } else {
    if (time_diff > ((3600 * 9) / 10))
      *gen_new_token = 1;
  }
  ret = 1;
  err:
  cleanup_validation_token(&token);
  CRYPTO_free(remote_addr, "ssl/quic/quic_port.c", 1589);
  return ret;
}

c_fn static void generate_new_token(QUIC_CHANNEL * ch, BIO_ADDR * peer) {
  QUIC_CONN_ID rscid = { 0 };
  QUIC_VALIDATION_TOKEN token;
  unsigned char buffer[197];
  unsigned char * ct_buf;
  size_t ct_len;
  size_t token_buf_len = 0;
  if (!ch->is_server)
    return;
  ct_buf = CRYPTO_zalloc((169 + 16 + 12), "ssl/quic/quic_port.c", 1606);
  if (ct_buf == ((void *)0))
    return;
  rscid.id_len = 8;
  if (!RAND_bytes_ex(ch->port->engine->libctx, rscid.id, 8, 0)) {
    CRYPTO_free(ct_buf, "ssl/quic/quic_port.c", 1618);
    return;
  }
  memset(&token, 0, (sizeof(QUIC_VALIDATION_TOKEN)));
  if (!generate_token(peer, ch->init_dcid, rscid, &token, 0) || !marshal_validation_token(&token, buffer, &token_buf_len) || !encrypt_validation_token(ch->port, buffer, token_buf_len, ((void *)0), &ct_len) || ct_len > (169 + 16 + 12) || !encrypt_validation_token(ch->port, buffer, token_buf_len, ct_buf, &ct_len) || !__builtin_expect(!!((ct_len >= 16) != 0), 1)) {
    CRYPTO_free(ct_buf, "ssl/quic/quic_port.c", 1632);
    cleanup_validation_token(&token);
    return;
  }
  ch->pending_new_token = ct_buf;
  ch->pending_new_token_len = ct_len;
  cleanup_validation_token(&token);
}

c_fn static void port_default_packet_handler(QUIC_URXE * e, void * arg, const QUIC_CONN_ID * dcid) {
  QUIC_PORT * port = arg;
  PACKET pkt;
  QUIC_PKT_HDR hdr;
  QUIC_CHANNEL * ch = ((void *)0);
  QUIC_CHANNEL * new_ch = ((void *)0);
  QUIC_CONN_ID odcid;
  uint8_t gen_new_token = 0;
  uint8_t is_retry_token = 0;
  OSSL_QRX * qrx = ((void *)0);
  OSSL_QRX * qrx_ref;
  OSSL_QRX * qrx_src = ((void *)0);
  OSSL_QRX_ARGS qrx_args = { 0 };
  uint64_t cause_flags = 0;
  OSSL_QRX_PKT * qrx_pkt = ((void *)0);
  if (!ossl_quic_port_is_running(port))
    goto undesirable;
  if (port_try_handle_stateless_reset(port, e))
    goto undesirable;
  if (dcid != ((void *)0) && ossl_quic_lcidm_lookup(port->lcidm, dcid, ((void *)0), (void * *)&ch)) {
    ((void)(0));
    ossl_quic_tx_packetiser_add_unvalidated_credit(ch->txp, e->data_len);
    ossl_quic_channel_inject(ch, e);
    return;
  }
  if (!port->allow_incoming)
    goto undesirable;
  if (dcid == ((void *)0))
    goto undesirable;
  if (e->data_len < 1200)
    goto undesirable;
  if (!PACKET_buf_init(&pkt, ossl_quic_urxe_data(e), e->data_len))
    goto undesirable;
  if (!ossl_quic_wire_decode_pkt_hdr(&pkt, (18446744073709551615UL), 1, 0, &hdr, ((void *)0), &cause_flags)) {
    if ((cause_flags & (1 << 1)) == 0)
      goto undesirable;
  }
  switch (hdr.version) {
  case ((uint32_t)1):
    break;
  case ((uint32_t)0):
  default:
    if (e->data_len < 1200)
      goto undesirable;
  port_send_version_negotiation(port, &e->peer, &hdr);
  goto undesirable;
  }
  if (hdr.type != 1)
    goto undesirable;
  if (port->max_pending_channels > 0 && ossl_list_incoming_ch_num(&port->incoming_channel_list) >= port->max_pending_channels)
    goto undesirable;
  odcid.id_len = 0;
  qrx_args.libctx = port->engine->libctx;
  qrx_args.demux = port->demux;
  qrx_args.short_conn_id_len = dcid->id_len;
  qrx_args.max_deferred = 32;
  qrx = ossl_qrx_new(&qrx_args);
  if (qrx == ((void *)0))
    goto undesirable;
  if (!ossl_quic_provide_initial_secret(port->engine->libctx, port->engine->propq, &hdr.dst_conn_id, 1, qrx, ((void *)0)))
    goto undesirable;
  if (ossl_qrx_validate_initial_packet(qrx, e, (const QUIC_CONN_ID *)dcid) == 0)
    goto undesirable;
  if (port->validate_addr == 0) {
    qrx_src = qrx;
    qrx = ((void *)0);
  }
  if (port->validate_addr == 1 && hdr.token == ((void *)0)) {
    port_send_retry(port, &e->peer, &hdr);
    goto undesirable;
  }
  if (hdr.token != ((void *)0) && port_validate_token(&hdr, port, &e->peer, &odcid, &gen_new_token, &is_retry_token) == 0) {
    if (port->validate_addr == 1) {
      if (is_retry_token)
        goto undesirable;
      port_send_retry(port, &e->peer, &hdr);
      goto undesirable;
    }
    if (qrx != ((void *)0)) {
      qrx_src = qrx;
      qrx = ((void *)0);
    }
  }
  qrx_ref = ((void *)0);
  if (qrx != ((void *)0)) {
    qrx_ref = ossl_qrx_newref(qrx);
    if (qrx_ref == ((void *)0))
      goto undesirable;
  }
  port_bind_channel(port, &e->peer, &hdr.dst_conn_id, &odcid, qrx_ref, &new_ch);
  if (new_ch == ((void *)0))
    goto undesirable;
  if (gen_new_token == 1)
    generate_new_token(new_ch, &e->peer);
  if (qrx_src != ((void *)0)) {
    ossl_quic_tx_packetiser_add_unvalidated_credit(new_ch->txp, e->data_len);
    while (ossl_qrx_read_pkt(qrx_src, &qrx_pkt) == 1)
      ossl_quic_channel_inject_pkt(new_ch, qrx_pkt);
    ossl_qrx_update_pn_space(qrx_src, new_ch->qrx);
    qrx = qrx_src;
    qrx_src = ((void *)0);
  }
  undesirable:
  ossl_qrx_free(qrx);
  ossl_qrx_free(qrx_src);
  ossl_quic_demux_release_urxe(port->demux, e);
}

c_fn void ossl_quic_port_raise_net_error(QUIC_PORT * port, QUIC_CHANNEL * triggering_ch) {
  QUIC_CHANNEL * ch;
  if (!ossl_quic_port_is_running(port))
    return;
  (ERR_new(), ERR_set_debug("ssl/quic/quic_port.c", 1940, __func__), ERR_set_error)(20, 387, "port failed due to network BIO I/O error");
  OSSL_ERR_STATE_save(port->err_state);
  port_transition_failed(port);
  if (triggering_ch != ((void *)0))
    ossl_quic_channel_raise_net_error(triggering_ch);
  for ((ch) = (ossl_list_ch_head(&port->channel_list)); (ch) != ((void *)0); (ch) = ossl_list_ch_next(ch))
    if (ch != triggering_ch)
      ossl_quic_channel_raise_net_error(ch);
}

c_fn void ossl_quic_port_restore_err_state(const QUIC_PORT * port) {
  ERR_clear_error();
  OSSL_ERR_STATE_restore(port->err_state);
}

c_fn void ossl_quic_port_set_max_idle_timeout(QUIC_PORT * port, uint64_t ms) {
  port->max_idle_timeout = ms;
}

c_fn uint64_t ossl_quic_port_get_max_idle_timeout(const QUIC_PORT * port) {
  return port->max_idle_timeout;
}

c_fn void ossl_quic_port_set_max_udp_payload_size(QUIC_PORT * port, uint64_t size) {
  port->max_udp_payload_size = size;
}

c_fn uint64_t ossl_quic_port_get_max_udp_payload_size(const QUIC_PORT * port) {
  return port->max_udp_payload_size;
}

c_fn void ossl_quic_port_set_init_max_data(QUIC_PORT * port, uint64_t max_data) {
  port->init_max_data = max_data;
}

c_fn uint64_t ossl_quic_port_get_init_max_data(const QUIC_PORT * port) {
  return port->init_max_data;
}

c_fn void ossl_quic_port_set_init_max_stream_data(QUIC_PORT * port, uint64_t max_data, int is_uni, int is_remote) {
  if (is_uni) {
    port->init_max_stream_data_uni = max_data;
  } else {
    if (is_remote)
      port->init_max_stream_data_bidi_remote = max_data;
    else
      port->init_max_stream_data_bidi_local = max_data;
  }
}

c_fn uint64_t ossl_quic_port_get_init_max_stream_data(const QUIC_PORT * port, int is_uni, int is_remote) {
  if (is_uni)
    return port->init_max_stream_data_uni;
  else
    return is_remote ? port->init_max_stream_data_bidi_remote : port->init_max_stream_data_bidi_local;
}

c_fn void ossl_quic_port_set_init_max_streams(QUIC_PORT * port, uint64_t max_streams, int is_uni) {
  if (is_uni) {
    port->init_max_streams_uni = max_streams;
  } else {
    port->init_max_streams_bidi = max_streams;
  }
}

c_fn uint64_t ossl_quic_port_get_init_max_streams(const QUIC_PORT * port, int is_uni) {
  return is_uni ? port->init_max_streams_uni : port->init_max_streams_bidi;
}

c_fn void ossl_quic_port_set_ack_delay_exponent(QUIC_PORT * port, uint64_t exp) {
  port->ack_delay_exponent = (unsigned char)exp;
}

c_fn uint64_t ossl_quic_port_get_ack_delay_exponent(const QUIC_PORT * port) {
  return port->ack_delay_exponent;
}

c_fn void ossl_quic_port_set_max_ack_delay(QUIC_PORT * port, uint64_t ms) {
  port->max_ack_delay = ms;
}

c_fn uint64_t ossl_quic_port_get_max_ack_delay(const QUIC_PORT * port) {
  return port->max_ack_delay;
}

c_fn void ossl_quic_port_set_disable_active_migration(QUIC_PORT * port, uint64_t disable) {
  port->disable_active_migration = (unsigned char)disable;
}

c_fn uint64_t ossl_quic_port_get_disable_active_migration(const QUIC_PORT * port) {
  return port->disable_active_migration;
}

c_fn void ossl_quic_port_set_active_conn_id_limit(QUIC_PORT * port, uint64_t limit) {
  port->active_conn_id_limit = limit;
}

c_fn uint64_t ossl_quic_port_get_active_conn_id_limit(const QUIC_PORT * port) {
  return port->active_conn_id_limit;
}

c_fn uint64_t ossl_quic_port_get_max_pending_channels(const QUIC_PORT * port) {
  return port->max_pending_channels;
}

c_fn void ossl_quic_port_set_max_pending_channels(QUIC_PORT * port, uint64_t max_pending_channels) {
  port->max_pending_channels = max_pending_channels;
}

c_fn void ossl_quic_port_set_new_channel_cb(QUIC_PORT * port, ossl_quic_port_new_channel_cb_fn cb, void * arg) {
  port->new_channel_cb = cb;
  port->new_channel_cb_arg = arg;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicPort
