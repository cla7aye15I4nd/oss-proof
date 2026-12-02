import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicImpl

open C99

c_tu_begin sourceTU "ssl/quic/quic_impl.c"

c_include "stdarg.h"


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

c_fwd struct __va_list_tag;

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

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto void BIO_free_all(BIO * a);

c_proto int BIO_ADDR_copy(BIO_ADDR * dst, const BIO_ADDR * src);

c_proto void BIO_ADDR_clear(BIO_ADDR * ap);

c_proto int BIO_ADDR_family(const BIO_ADDR * ap);

c_proto int BIO_ADDR_rawaddress(const BIO_ADDR * ap, void * p, size_t * l);

c_proto unsigned short BIO_ADDR_rawport(const BIO_ADDR * ap);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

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

c_proto int OPENSSL_LH_error(OPENSSL_LHASH * lh);

c_proto OPENSSL_LHASH * OPENSSL_LH_new(OPENSSL_LH_HASHFUNC h, OPENSSL_LH_COMPFUNC c);

c_proto OPENSSL_LHASH * OPENSSL_LH_set_thunks(OPENSSL_LHASH * lh, OPENSSL_LH_HASHFUNCTHUNK hw, OPENSSL_LH_COMPFUNCTHUNK cw, OPENSSL_LH_DOALL_FUNC_THUNK daw, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw);

c_proto void OPENSSL_LH_free(OPENSSL_LHASH * lh);

c_proto void OPENSSL_LH_flush(OPENSSL_LHASH * lh);

c_proto void * OPENSSL_LH_insert(OPENSSL_LHASH * lh, void * data);

c_proto void * OPENSSL_LH_delete(OPENSSL_LHASH * lh, const void * data);

c_proto void * OPENSSL_LH_retrieve(OPENSSL_LHASH * lh, const void * data);

c_proto void OPENSSL_LH_doall(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNC func);

c_proto void OPENSSL_LH_doall_arg(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNCARG func, void * arg);

c_proto unsigned long OPENSSL_LH_num_items(const OPENSSL_LHASH * lh);

c_proto unsigned long OPENSSL_LH_get_down_load(const OPENSSL_LHASH * lh);

c_proto void OPENSSL_LH_set_down_load(OPENSSL_LHASH * lh, unsigned long down_load);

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

c_proto uint64_t SSL_clear_options(SSL * s, uint64_t op);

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

c_proto const SSL_METHOD * OSSL_QUIC_server_method(void);

c_typedef enum { TLS_ST_BEFORE, TLS_ST_OK, DTLS_ST_CR_HELLO_VERIFY_REQUEST, TLS_ST_CR_SRVR_HELLO, TLS_ST_CR_CERT, TLS_ST_CR_COMP_CERT, TLS_ST_CR_CERT_STATUS, TLS_ST_CR_KEY_EXCH, TLS_ST_CR_CERT_REQ, TLS_ST_CR_SRVR_DONE, TLS_ST_CR_SESSION_TICKET, TLS_ST_CR_CHANGE, TLS_ST_CR_FINISHED, TLS_ST_CW_CLNT_HELLO, TLS_ST_CW_CERT, TLS_ST_CW_COMP_CERT, TLS_ST_CW_KEY_EXCH, TLS_ST_CW_CERT_VRFY, TLS_ST_CW_CHANGE, TLS_ST_CW_NEXT_PROTO, TLS_ST_CW_FINISHED, TLS_ST_SW_HELLO_REQ, TLS_ST_SR_CLNT_HELLO, DTLS_ST_SW_HELLO_VERIFY_REQUEST, TLS_ST_SW_SRVR_HELLO, TLS_ST_SW_CERT, TLS_ST_SW_COMP_CERT, TLS_ST_SW_KEY_EXCH, TLS_ST_SW_CERT_REQ, TLS_ST_SW_SRVR_DONE, TLS_ST_SR_CERT, TLS_ST_SR_COMP_CERT, TLS_ST_SR_KEY_EXCH, TLS_ST_SR_CERT_VRFY, TLS_ST_SR_NEXT_PROTO, TLS_ST_SR_CHANGE, TLS_ST_SR_FINISHED, TLS_ST_SW_SESSION_TICKET, TLS_ST_SW_CERT_STATUS, TLS_ST_SW_CHANGE, TLS_ST_SW_FINISHED, TLS_ST_SW_ENCRYPTED_EXTENSIONS, TLS_ST_CR_ENCRYPTED_EXTENSIONS, TLS_ST_CR_CERT_VRFY, TLS_ST_SW_CERT_VRFY, TLS_ST_CR_HELLO_REQ, TLS_ST_SW_KEY_UPDATE, TLS_ST_CW_KEY_UPDATE, TLS_ST_SR_KEY_UPDATE, TLS_ST_CR_KEY_UPDATE, TLS_ST_EARLY_DATA, TLS_ST_PENDING_EARLY_DATA_END, TLS_ST_CW_END_OF_EARLY_DATA, TLS_ST_SR_END_OF_EARLY_DATA, TLS_ST_CR_ACK, TLS_ST_CW_ACK, TLS_ST_SR_ACK, TLS_ST_SW_ACK } OSSL_HANDSHAKE_STATE;

c_proto int SSL_want(const SSL * s);

c_proto int SSL_up_ref(SSL * s);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_proto void SSL_free(SSL * ssl);

c_proto long SSL_ctrl(SSL * ssl, int cmd, long larg, void * parg);

c_proto int SSL_get_error(const SSL * s, int ret_code);

c_proto const SSL_METHOD * TLS_method(void);

c_proto void SSL_set_shutdown(SSL * ssl, int mode);

c_struct ssl_shutdown_ex_args_st {
  uint64_t quic_error_code;
  const char * quic_reason;
};

c_typedef struct ssl_shutdown_ex_args_st SSL_SHUTDOWN_EX_ARGS;

c_struct ssl_stream_reset_args_st {
  uint64_t quic_error_code;
};

c_typedef struct ssl_stream_reset_args_st SSL_STREAM_RESET_ARGS;

c_struct ssl_conn_close_info_st {
  uint64_t error_code;
  uint64_t frame_type;
  const char * reason;
  size_t reason_len;
  uint32_t flags;
};

c_typedef struct ssl_conn_close_info_st SSL_CONN_CLOSE_INFO;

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

c_proto void ERR_vset_error(int lib, int reason, const char * fmt, va_list args);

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

c_fn static inline _Bool CRYPTO_UP_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_add(&refcnt->val, 1, memory_order_relaxed) + 1;
  return 1;
}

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

c_fwd struct quic_port_st;

c_typedef struct quic_port_st QUIC_PORT;

c_fwd struct quic_channel_st;

c_typedef struct quic_channel_st QUIC_CHANNEL;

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

c_fwd struct quic_reactor_wait_ctx_st;

c_typedef struct quic_reactor_wait_ctx_st QUIC_REACTOR_WAIT_CTX;

c_fwd struct ossl_statm_st;

c_typedef struct ossl_statm_st OSSL_STATM;

c_fwd struct quic_demux_st;

c_typedef struct quic_demux_st QUIC_DEMUX;

c_fwd struct quic_tick_result_st;

c_typedef struct quic_tick_result_st QUIC_TICK_RESULT;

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
c_fn static inline int ossl_time_is_infinite(OSSL_TIME t) {
  return ossl_time_compare(t, ossl_time_infinite()) == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_subtract(OSSL_TIME a, OSSL_TIME b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_sub_time(a.t, b.t, &err);
  return err ? ossl_time_zero() : r;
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

c_typedef OSSL_LIST_urxe DGRAM_URXE_LIST;

c_proto int ossl_quic_demux_inject(QUIC_DEMUX * demux, const unsigned char * buf, size_t buf_len, const BIO_ADDR * peer, const BIO_ADDR * local);

c_struct ossl_statm_st {
  OSSL_TIME smoothed_rtt;
  OSSL_TIME latest_rtt;
  OSSL_TIME min_rtt;
  OSSL_TIME rtt_variance;
  char have_first_sample;
};

c_struct ossl_rtt_info_st {
  OSSL_TIME smoothed_rtt;
  OSSL_TIME latest_rtt;
  OSSL_TIME rtt_variance;
  OSSL_TIME min_rtt;
};

c_typedef struct ossl_rtt_info_st OSSL_RTT_INFO;

c_proto void ossl_statm_get_rtt_info(OSSL_STATM * statm, OSSL_RTT_INFO * rtt_info);

c_fwd struct crypto_mutex_st;

c_typedef struct crypto_mutex_st CRYPTO_MUTEX;

c_fwd struct crypto_condvar_st;

c_typedef struct crypto_condvar_st CRYPTO_CONDVAR;

c_proto CRYPTO_MUTEX * ossl_crypto_mutex_new(void);

c_proto void ossl_crypto_mutex_lock(CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_mutex_unlock(CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_mutex_free(CRYPTO_MUTEX * * mutex);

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

c_struct quic_terminate_cause_st {
  uint64_t error_code;
  uint64_t frame_type;
  const char * reason;
  size_t reason_len;
  unsigned int app : 1;
  unsigned int remote : 1;
};

c_typedef struct quic_terminate_cause_st QUIC_TERMINATE_CAUSE;

c_proto void ossl_quic_channel_free(QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_start(QUIC_CHANNEL * ch);

c_proto void ossl_quic_channel_local_close(QUIC_CHANNEL * ch, uint64_t app_error_code, const char * app_reason);

c_proto int ossl_quic_channel_net_error(QUIC_CHANNEL * ch);

c_proto void ossl_quic_channel_restore_err_state(QUIC_CHANNEL * ch);

c_proto QUIC_REACTOR * ossl_quic_channel_get_reactor(QUIC_CHANNEL * ch);

c_proto QUIC_STREAM_MAP * ossl_quic_channel_get_qsm(QUIC_CHANNEL * ch);

c_proto OSSL_STATM * ossl_quic_channel_get_statm(QUIC_CHANNEL * ch);

c_proto SSL * ossl_quic_channel_get0_tls(QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_set0_tls(QUIC_CHANNEL * ch, SSL * ssl);

c_proto int ossl_quic_channel_get_peer_addr(QUIC_CHANNEL * ch, BIO_ADDR * peer_addr);

c_proto int ossl_quic_channel_set_peer_addr(QUIC_CHANNEL * ch, const BIO_ADDR * peer_addr);

c_proto int ossl_quic_channel_is_term_any(const QUIC_CHANNEL * ch);

c_proto const QUIC_TERMINATE_CAUSE * ossl_quic_channel_get_terminate_cause(const QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_is_closing(const QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_is_terminated(const QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_is_active(const QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_is_handshake_complete(const QUIC_CHANNEL * ch);

c_proto QUIC_STREAM * ossl_quic_channel_new_stream_local(QUIC_CHANNEL * ch, int is_uni);

c_proto void ossl_quic_channel_set_incoming_stream_auto_reject(QUIC_CHANNEL * ch, int enable, uint64_t aec);

c_proto void ossl_quic_channel_set_msg_callback(QUIC_CHANNEL * ch, ossl_msg_cb msg_callback, SSL * msg_callback_ssl);

c_proto void ossl_quic_channel_set_msg_callback_arg(QUIC_CHANNEL * ch, void * msg_callback_arg);

c_proto int ossl_quic_channel_trigger_txku(QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_has_pending(const QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_is_new_local_stream_admissible(QUIC_CHANNEL * ch, int is_uni);

c_proto uint64_t ossl_quic_channel_get_local_stream_count_avail(const QUIC_CHANNEL * ch, int is_uni);

c_proto uint64_t ossl_quic_channel_get_remote_stream_count_avail(const QUIC_CHANNEL * ch, int is_uni);

c_proto int ossl_quic_channel_set_max_idle_timeout_request(QUIC_CHANNEL * ch, uint64_t ms);

c_proto uint64_t ossl_quic_channel_get_max_idle_timeout_request(const QUIC_CHANNEL * ch);

c_proto uint64_t ossl_quic_channel_get_max_idle_timeout_peer_request(const QUIC_CHANNEL * ch);

c_proto uint64_t ossl_quic_channel_get_max_idle_timeout_actual(const QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_set_max_udp_payload_size_request(QUIC_CHANNEL * ch, uint64_t size);

c_proto uint64_t ossl_quic_channel_get_max_udp_payload_size_request(const QUIC_CHANNEL * ch);

c_proto uint64_t ossl_quic_channel_get_max_udp_payload_size_peer_request(const QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_set_max_data_request(QUIC_CHANNEL * ch, uint64_t max_data);

c_proto uint64_t ossl_quic_channel_get_max_data_request(const QUIC_CHANNEL * ch);

c_proto uint64_t ossl_quic_channel_get_max_data_peer_request(const QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_set_max_stream_data_request(QUIC_CHANNEL * ch, uint64_t max_data, int is_uni, int is_remote);

c_proto uint64_t ossl_quic_channel_get_max_stream_data_request(const QUIC_CHANNEL * ch, int is_uni, int is_remote);

c_proto uint64_t ossl_quic_channel_get_max_stream_data_peer_request(const QUIC_CHANNEL * ch, int is_uni, int is_remote);

c_proto int ossl_quic_channel_set_ack_delay_exponent_request(QUIC_CHANNEL * ch, uint64_t exp);

c_proto uint64_t ossl_quic_channel_get_ack_delay_exponent_request(const QUIC_CHANNEL * ch);

c_proto uint64_t ossl_quic_channel_get_ack_delay_exponent_peer_request(const QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_set_max_ack_delay_request(QUIC_CHANNEL * ch, uint64_t ms);

c_proto uint64_t ossl_quic_channel_get_max_ack_delay_request(const QUIC_CHANNEL * ch);

c_proto uint64_t ossl_quic_channel_get_max_ack_delay_peer_request(const QUIC_CHANNEL * ch);

c_proto void ossl_quic_channel_set_tcause(QUIC_CHANNEL * ch, uint64_t app_error_code, const char * app_reason);

c_struct quic_token_st {
  CRYPTO_REF_COUNT references;
  uint8_t * hashkey;
  size_t hashkey_len;
  uint8_t * token;
  size_t token_len;
};

c_typedef struct quic_token_st QUIC_TOKEN;

c_proto SSL_TOKEN_STORE * ossl_quic_new_token_store(void);

c_proto void ossl_quic_free_token_store(SSL_TOKEN_STORE * hdl);

c_proto void ossl_quic_free_peer_token(QUIC_TOKEN * token);

c_proto int ossl_quic_clear(SSL * s);

c_proto int ossl_quic_write_flags(SSL * s, const void * buf, size_t len, uint64_t flags, size_t * written);

c_proto int ossl_quic_do_handshake(SSL * s);

c_proto int ossl_quic_set_connect_state(SSL * s, int raiseerrs);

c_proto int ossl_quic_set_accept_state(SSL * s, int raiseerrs);

c_proto int ossl_quic_handle_events(SSL * s);

c_proto int ossl_quic_get_event_timeout(SSL * s, struct timeval * tv, int * is_infinite);

c_fwd struct quic_txfc_st;

c_typedef struct quic_txfc_st QUIC_TXFC;

c_struct quic_txfc_st {
  QUIC_TXFC * parent;
  uint64_t swm;
  uint64_t cwm;
  char has_become_blocked;
};

c_proto uint64_t ossl_quic_txfc_get_cwm(QUIC_TXFC * txfc);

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

c_proto int ossl_quic_rxfc_on_retire(QUIC_RXFC * rxfc, uint64_t num_bytes, OSSL_TIME rtt);

c_proto uint64_t ossl_quic_sstream_get_cur_size(QUIC_SSTREAM * qss);

c_proto int ossl_quic_sstream_append(QUIC_SSTREAM * qss, const unsigned char * buf, size_t buf_len, size_t * consumed);

c_proto void ossl_quic_sstream_fin(QUIC_SSTREAM * qss);

c_proto int ossl_quic_sstream_get_final_size(QUIC_SSTREAM * qss, uint64_t * final_size);

c_proto int ossl_quic_sstream_set_buffer_size(QUIC_SSTREAM * qss, size_t num_bytes);

c_proto size_t ossl_quic_sstream_get_buffer_size(QUIC_SSTREAM * qss);

c_proto size_t ossl_quic_sstream_get_buffer_used(QUIC_SSTREAM * qss);

c_proto size_t ossl_quic_sstream_get_buffer_avail(QUIC_SSTREAM * qss);

c_proto void ossl_quic_sstream_set_cleanse(QUIC_SSTREAM * qss, int cleanse);

c_proto int ossl_quic_rstream_read(QUIC_RSTREAM * qrs, unsigned char * buf, size_t size, size_t * readbytes, int * fin);

c_proto int ossl_quic_rstream_peek(QUIC_RSTREAM * qrs, unsigned char * buf, size_t size, size_t * readbytes, int * fin);

c_proto int ossl_quic_rstream_available(QUIC_RSTREAM * qrs, size_t * avail, int * fin);

c_proto void ossl_quic_rstream_set_cleanse(QUIC_RSTREAM * qrs, int cleanse);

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

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_is_server_init(const QUIC_STREAM * s) {
  return (s->type & 1) == 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_is_bidi(const QUIC_STREAM * s) {
  return (s->type & 2) == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_is_local_init(const QUIC_STREAM * s) {
  return ossl_quic_stream_is_server_init(s) == s->as_server;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_has_send(const QUIC_STREAM * s) {
  return s->send_state != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_has_recv(const QUIC_STREAM * s) {
  return s->recv_state != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_has_send_buffer(const QUIC_STREAM * s) {
  switch (s->send_state) {
  case 1:
  case 2:
  case 3:
    return 1;
  default:
    return 0;
  }
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_send_is_reset(const QUIC_STREAM * s) {
  return s->send_state == 5 || s->send_state == 6;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_has_recv_buffer(const QUIC_STREAM * s) {
  switch (s->recv_state) {
  case 1:
  case 2:
  case 3:
    return 1;
  default:
    return 0;
  }
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_recv_is_reset(const QUIC_STREAM * s) {
  return s->recv_state == 5 || s->recv_state == 6;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_quic_stream_recv_pending(const QUIC_STREAM * s, int include_fin) {
  size_t avail;
  int fin = 0;
  switch (s->recv_state) {
  default:
    ((void)(0));
  case 0:
    return 0;
  case 1:
  case 2:
  case 3:
    if (!ossl_quic_rstream_available(s->rstream, &avail, &fin))
      avail = 0;
  if (avail == 0 && include_fin && fin)
    avail = 1;
  return avail;
  case 5:
    return include_fin;
  case 4:
  case 6:
    return 0;
  }
}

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

c_proto void ossl_quic_stream_map_release(QUIC_STREAM_MAP * qsm, QUIC_STREAM * stream);

c_proto QUIC_STREAM * ossl_quic_stream_map_get_by_id(QUIC_STREAM_MAP * qsm, uint64_t stream_id);

c_proto void ossl_quic_stream_map_update_state(QUIC_STREAM_MAP * qsm, QUIC_STREAM * s);

c_proto int ossl_quic_stream_map_ensure_send_part_id(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs);

c_proto int ossl_quic_stream_map_reset_stream_send_part(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs, uint64_t aec);

c_proto int ossl_quic_stream_map_notify_totally_read(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs);

c_proto int ossl_quic_stream_map_notify_app_read_reset_recv_part(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs);

c_proto int ossl_quic_stream_map_stop_sending_recv_part(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs, uint64_t aec);

c_proto QUIC_STREAM * ossl_quic_stream_map_peek_accept_queue(QUIC_STREAM_MAP * qsm);

c_proto QUIC_STREAM * ossl_quic_stream_map_find_in_accept_queue(QUIC_STREAM_MAP * qsm, int is_uni);

c_proto void ossl_quic_stream_map_remove_from_accept_queue(QUIC_STREAM_MAP * qsm, QUIC_STREAM * s, OSSL_TIME rtt);

c_proto size_t ossl_quic_stream_map_get_accept_queue_len(QUIC_STREAM_MAP * qsm, int is_uni);

c_proto size_t ossl_quic_stream_map_get_total_accept_queue_len(QUIC_STREAM_MAP * qsm);

c_proto void ossl_quic_stream_map_begin_shutdown_flush(QUIC_STREAM_MAP * qsm);

c_proto int ossl_quic_stream_map_is_shutdown_flush_finished(QUIC_STREAM_MAP * qsm);

c_fwd struct quic_tls_st;

c_typedef struct quic_tls_st QUIC_TLS;

c_struct rio_notifier_st {
  int rfd;
  int wfd;
};

c_typedef struct rio_notifier_st RIO_NOTIFIER;

c_pp "__attribute__((unused))"
c_fn static inline int ossl_rio_notifier_as_fd(RIO_NOTIFIER * nfy) {
  return nfy->rfd;
}

c_struct quic_tick_result_st {
  OSSL_TIME tick_deadline;
  char net_read_desired;
  char net_write_desired;
  char notify_other_threads;
};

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

c_proto int ossl_quic_reactor_net_read_desired(QUIC_REACTOR * rtor);

c_proto int ossl_quic_reactor_net_write_desired(QUIC_REACTOR * rtor);

c_proto OSSL_TIME ossl_quic_reactor_get_tick_deadline(QUIC_REACTOR * rtor);

c_proto int ossl_quic_reactor_tick(QUIC_REACTOR * rtor, uint32_t flags);

c_proto RIO_NOTIFIER * ossl_quic_reactor_get0_notifier(QUIC_REACTOR * rtor);

c_proto int ossl_quic_reactor_block_until_pred(QUIC_REACTOR * rtor, int (*pred)(void *), void * pred_arg, uint32_t flags);

c_struct quic_thread_assist_st {
  QUIC_CHANNEL * ch;
  CRYPTO_CONDVAR * cv;
  CRYPTO_THREAD * t;
  int teardown;
  int joined;
};

c_typedef struct quic_thread_assist_st QUIC_THREAD_ASSIST;

c_proto int ossl_quic_thread_assist_init_start(QUIC_THREAD_ASSIST * qta, QUIC_CHANNEL * ch);

c_proto int ossl_quic_thread_assist_wait_stopped(QUIC_THREAD_ASSIST * qta);

c_proto int ossl_quic_thread_assist_cleanup(QUIC_THREAD_ASSIST * qta);

c_proto int ossl_quic_thread_assist_notify_deadline_changed(QUIC_THREAD_ASSIST * qta);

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

c_proto const SSL_CIPHER * ssl3_get_cipher_by_char(const unsigned char * p);

c_proto long ssl3_ctx_ctrl(SSL_CTX * s, int cmd, long larg, void * parg);

c_proto long ssl3_callback_ctrl(SSL * s, int cmd, void (*fp)(void));

c_proto long ssl3_ctx_callback_ctrl(SSL_CTX * s, int cmd, void (*fp)(void));

c_proto int ossl_adjust_domain_flags(uint64_t domain_flags, uint64_t * p_domain_flags);

c_proto long ossl_ctrl_internal(SSL * s, int cmd, long larg, void * parg, int no_quic);

c_struct quic_port_args_st {
  QUIC_ENGINE * engine;
  SSL * (*get_conn_user_ssl)(QUIC_CHANNEL *, QUIC_LISTENER *);
  QUIC_LISTENER * ql;
  SSL_CTX * channel_ctx;
  int is_multi_conn;
  int do_addr_validation;
};

c_typedef struct quic_port_args_st QUIC_PORT_ARGS;

c_proto void ossl_quic_port_free(QUIC_PORT * port);

c_proto QUIC_CHANNEL * ossl_quic_port_create_outgoing(QUIC_PORT * port, SSL * tls);

c_proto QUIC_CHANNEL * ossl_quic_port_pop_incoming(QUIC_PORT * port);

c_proto QUIC_CHANNEL * ossl_quic_port_peek_incoming(QUIC_PORT * port);

c_proto int ossl_quic_port_have_incoming(QUIC_PORT * port);

c_proto void ossl_quic_port_drop_incoming(QUIC_PORT * port);

c_proto BIO * ossl_quic_port_get_net_rbio(QUIC_PORT * port);

c_proto BIO * ossl_quic_port_get_net_wbio(QUIC_PORT * port);

c_proto int ossl_quic_port_set_net_rbio(QUIC_PORT * port, BIO * net_rbio);

c_proto int ossl_quic_port_set_net_wbio(QUIC_PORT * port, BIO * net_wbio);

c_proto SSL_CTX * ossl_quic_port_get_channel_ctx(QUIC_PORT * port);

c_proto QUIC_DEMUX * ossl_quic_port_get0_demux(QUIC_PORT * port);

c_proto void ossl_quic_port_set_max_idle_timeout(QUIC_PORT * port, uint64_t ms);

c_proto uint64_t ossl_quic_port_get_max_idle_timeout(const QUIC_PORT * port);

c_proto void ossl_quic_port_set_max_udp_payload_size(QUIC_PORT * port, uint64_t size);

c_proto uint64_t ossl_quic_port_get_max_udp_payload_size(const QUIC_PORT * port);

c_proto void ossl_quic_port_set_init_max_data(QUIC_PORT * port, uint64_t max_data);

c_proto uint64_t ossl_quic_port_get_init_max_data(const QUIC_PORT * port);

c_proto void ossl_quic_port_set_init_max_stream_data(QUIC_PORT * port, uint64_t max_data, int is_uni, int is_remote);

c_proto uint64_t ossl_quic_port_get_init_max_stream_data(const QUIC_PORT * port, int is_uni, int is_remote);

c_proto void ossl_quic_port_set_ack_delay_exponent(QUIC_PORT * port, uint64_t exp);

c_proto uint64_t ossl_quic_port_get_ack_delay_exponent(const QUIC_PORT * port);

c_proto void ossl_quic_port_set_max_ack_delay(QUIC_PORT * port, uint64_t ms);

c_proto uint64_t ossl_quic_port_get_max_ack_delay(const QUIC_PORT * port);

c_proto int ossl_quic_port_is_running(const QUIC_PORT * port);

c_proto size_t ossl_quic_port_get_num_incoming_channels(const QUIC_PORT * port);

c_proto void ossl_quic_port_set_allow_incoming(QUIC_PORT * port, int allow_incoming);

c_proto int ossl_quic_port_test_and_set_peeloff(QUIC_PORT * port, int using_peeloff);

c_proto int ossl_quic_port_is_addressed_w(const QUIC_PORT * port);

c_proto uint64_t ossl_quic_port_get_max_pending_channels(const QUIC_PORT * port);

c_proto void ossl_quic_port_set_max_pending_channels(QUIC_PORT * port, uint64_t max_pending_channels);

c_struct quic_engine_args_st {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  CRYPTO_MUTEX * mutex;
  uint64_t reactor_flags;
};

c_typedef struct quic_engine_args_st QUIC_ENGINE_ARGS;

c_proto QUIC_ENGINE * ossl_quic_engine_new(const QUIC_ENGINE_ARGS * args);

c_proto void ossl_quic_engine_free(QUIC_ENGINE * qeng);

c_proto QUIC_PORT * ossl_quic_engine_create_port(QUIC_ENGINE * qeng, const QUIC_PORT_ARGS * args);

c_proto CRYPTO_MUTEX * ossl_quic_engine_get0_mutex(QUIC_ENGINE * qeng);

c_proto OSSL_TIME ossl_quic_engine_get_time(QUIC_ENGINE * qeng);

c_proto void ossl_quic_engine_set_time_cb(QUIC_ENGINE * qeng, OSSL_TIME (*now_cb)(void *), void * now_cb_arg);

c_proto void ossl_quic_engine_set_inhibit_tick(QUIC_ENGINE * qeng, int inhibit);

c_proto QUIC_REACTOR * ossl_quic_engine_get0_reactor(QUIC_ENGINE * qeng);

c_proto void ossl_quic_engine_update_poll_descriptors(QUIC_ENGINE * qeng, int force);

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

c_enum { QUIC_BLOCKING_MODE_INHERIT, QUIC_BLOCKING_MODE_NONBLOCKING, QUIC_BLOCKING_MODE_BLOCKING };

c_proto int ossl_quic_obj_init(QUIC_OBJ * obj, SSL_CTX * ctx, int type, SSL * parent_obj, QUIC_ENGINE * engine, QUIC_PORT * port);

c_proto void ossl_quic_obj_reparent(QUIC_OBJ * obj, QUIC_OBJ * parent);

c_proto SSL_CONNECTION * ossl_quic_obj_get0_handshake_layer(QUIC_OBJ * obj);

c_pp "__attribute__((unused))"
c_fn static inline QUIC_ENGINE * ossl_quic_obj_get0_engine(const QUIC_OBJ * obj) {
  ((void)(0));
  ((void)(0));
  return obj->engine;
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_PORT * ossl_quic_obj_get0_port(const QUIC_OBJ * obj) {
  ((void)(0));
  return obj->port;
}

c_proto int ossl_quic_obj_can_support_blocking(const QUIC_OBJ * obj);

c_proto int ossl_quic_obj_desires_blocking(const QUIC_OBJ * obj);

c_proto int ossl_quic_obj_blocking(const QUIC_OBJ * obj);

c_proto void ossl_quic_obj_set_blocking_mode(QUIC_OBJ * obj, unsigned int mode);

c_pp "__attribute__((unused))"
c_fn static inline CRYPTO_MUTEX * ossl_quic_obj_get0_mutex(const QUIC_OBJ * obj) {
  return ossl_quic_engine_get0_mutex(ossl_quic_obj_get0_engine(obj));
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_REACTOR * ossl_quic_obj_get0_reactor(const QUIC_OBJ * obj) {
  return ossl_quic_engine_get0_reactor(ossl_quic_obj_get0_engine(obj));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_quic_obj_set_domain_flags(QUIC_OBJ * obj, uint64_t domain_flags) {
  obj->domain_flags = domain_flags;
}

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

c_proto uint64_t ossl_fnv1a_hash(uint8_t * key, size_t len);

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

c_proto int ossl_quic_reactor_wait_ctx_enter(QUIC_REACTOR_WAIT_CTX * ctx, QUIC_REACTOR * rtor);

c_proto void ossl_quic_reactor_wait_ctx_deregister(QUIC_REACTOR_WAIT_CTX * ctx, QUIC_REACTOR * rtor);

c_fwd struct qctx_st;

c_typedef struct qctx_st QCTX;

c_proto static void qc_cleanup(QUIC_CONNECTION * qc, int have_lock);

c_proto static void aon_write_finish(QUIC_XSO * xso);

c_proto static int create_channel(QUIC_CONNECTION * qc, SSL_CTX * ctx);

c_proto static QUIC_XSO * create_xso_from_stream(QUIC_CONNECTION * qc, QUIC_STREAM * qs);

c_proto static QUIC_CONNECTION * create_qc_from_incoming_conn(QUIC_LISTENER * ql, QUIC_CHANNEL * ch);

c_proto static int qc_try_create_default_xso_for_write(QCTX * ctx);

c_proto static int qc_wait_for_default_xso_for_read(QCTX * ctx, int peek);

c_proto static void qctx_lock(QCTX * qctx);

c_proto static void qctx_unlock(QCTX * qctx);

c_proto static void qctx_lock_for_io(QCTX * ctx);

c_proto static int quic_do_handshake(QCTX * ctx);

c_proto static void qc_update_reject_policy(QUIC_CONNECTION * qc);

c_proto static void qc_touch_default_xso(QUIC_CONNECTION * qc);

c_proto static void qc_set_default_xso(QUIC_CONNECTION * qc, QUIC_XSO * xso, int touch);

c_proto static void qc_set_default_xso_keep_ref(QUIC_CONNECTION * qc, QUIC_XSO * xso, int touch, QUIC_XSO * * old_xso);

c_proto static SSL * quic_conn_stream_new(QCTX * ctx, uint64_t flags, int need_lock);

c_proto static int quic_validate_for_write(QUIC_XSO * xso, int * err);

c_proto static int quic_mutation_allowed(QUIC_CONNECTION * qc, int req_active);

c_proto static void qctx_maybe_autotick(QCTX * ctx);

c_proto static int qctx_should_autotick(QCTX * ctx);

c_struct qctx_st {
  QUIC_OBJ * obj;
  QUIC_DOMAIN * qd;
  QUIC_LISTENER * ql;
  QUIC_CONNECTION * qc;
  QUIC_XSO * xso;
  int is_stream;
  int is_listener;
  int is_domain;
  int in_io;
};

c_fn static void quic_set_last_error(QCTX * ctx, int last_error) {
  if (!ctx->in_io)
    return;
  if (ctx->is_stream && ctx->xso != ((void *)0))
    ctx->xso->last_error = last_error;
  else
    if (!ctx->is_stream && ctx->qc != ((void *)0))
      ctx->qc->last_error = last_error;
}

c_fn static int quic_raise_normal_error(QCTX * ctx, int err) {
  ((void)(0));
  quic_set_last_error(ctx, err);
  return 0;
}

c_fn static int quic_raise_non_normal_error(QCTX * ctx, const char * file, int line, const char * func, int reason, const char * fmt, ...) {
  va_list args;
  if (ctx != ((void *)0)) {
    quic_set_last_error(ctx, 1);
    if (reason == 207 && ctx->qc != ((void *)0))
      ossl_quic_channel_restore_err_state(ctx->qc->ch);
  }
  ERR_new();
  ERR_set_debug(file, line, func);
  __builtin_va_start(args, fmt);
  ERR_vset_error(20, reason, fmt, args);
  __builtin_va_end(args);
  return 0;
}

c_fn static int wrong_type(const SSL * s, uint32_t flags) {
  const uint32_t mask = (1U << 0) | (1U << 1) | (1U << 2) | (1U << 7);
  int code = (268 | (2 << 18L));
  if ((flags & (1U << 8)) != 0)
    return 1;
  else
    if ((flags & mask) == (1U << 7))
      code = 422;
    else
      if ((flags & mask) == (1U << 2))
        code = 421;
      else
        if ((flags & mask) == (1U << 0))
          code = 356;
        else
          if ((flags & mask) == (1U << 1) || (flags & mask) == ((1U << 0) | (1U << 1)))
            code = 355;
  return quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 225, __func__, (code), (((void *)0)));
}

c_fn static int expect_quic_as(const SSL * s, QCTX * ctx, uint32_t flags) {
  int ok = 0;
  int locked = 0;
  int lock_requested = ((flags & (1U << 5)) != 0);
  QUIC_DOMAIN * qd;
  QUIC_LISTENER * ql;
  QUIC_CONNECTION * qc;
  QUIC_XSO * xso;
  if ((flags & (1U << 3)) != 0)
    flags |= (1U << 1);
  ctx->obj = ((void *)0);
  ctx->qd = ((void *)0);
  ctx->ql = ((void *)0);
  ctx->qc = ((void *)0);
  ctx->xso = ((void *)0);
  ctx->is_stream = 0;
  ctx->is_listener = 0;
  ctx->is_domain = 0;
  ctx->in_io = ((flags & (1U << 6)) != 0);
  if (s == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 277, __func__, ((258 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    goto err;
  }
  switch (s->type) {
  case 131:
    if ((flags & (1U << 7)) == 0) {
      wrong_type(s, flags);
      goto err;
    }
  qd = (QUIC_DOMAIN *)s;
  ctx->obj = &qd->obj;
  ctx->qd = qd;
  ctx->is_domain = 1;
  break;
  case 130:
    if ((flags & (1U << 2)) == 0) {
      wrong_type(s, flags);
      goto err;
    }
  ql = (QUIC_LISTENER *)s;
  ctx->obj = &ql->obj;
  ctx->qd = ql->domain;
  ctx->ql = ql;
  ctx->is_listener = 1;
  break;
  case 128:
    qc = (QUIC_CONNECTION *)s;
  ctx->obj = &qc->obj;
  ctx->qd = qc->domain != ((void *)0) ? qc->domain : (qc->listener != ((void *)0) ? qc->listener->domain : ((void *)0));
  ctx->ql = qc->listener;
  ctx->qc = qc;
  if ((flags & (1U << 3)) != 0) {
    if ((flags & (1U << 6)) != 0)
      qctx_lock_for_io(ctx);
    else
      qctx_lock(ctx);
    locked = 1;
  }
  if ((flags & (1U << 3)) != 0 && qc->default_xso == ((void *)0)) {
    if (!quic_mutation_allowed(qc, 0)) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 327, __func__, (207), (((void *)0)));
      goto err;
    }
    if (quic_do_handshake(ctx) < 1)
      goto err;
    if ((flags & (1U << 4)) != 0) {
      if (!qc_wait_for_default_xso_for_read(ctx, 0))
        goto err;
    } else {
      if (!qc_try_create_default_xso_for_write(ctx))
        goto err;
    }
  }
  if ((flags & (1U << 0)) == 0 && (qc->default_xso == ((void *)0) || (flags & (1U << 1)) == 0)) {
    wrong_type(s, flags);
    goto err;
  }
  ctx->xso = qc->default_xso;
  break;
  case 129:
    if ((flags & (1U << 1)) == 0) {
      wrong_type(s, flags);
      goto err;
    }
  xso = (QUIC_XSO *)s;
  ctx->obj = &xso->obj;
  ctx->qd = xso->conn->domain != ((void *)0) ? xso->conn->domain : (xso->conn->listener != ((void *)0) ? xso->conn->listener->domain : ((void *)0));
  ctx->ql = xso->conn->listener;
  ctx->qc = xso->conn;
  ctx->xso = xso;
  ctx->is_stream = 1;
  break;
  default:
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 374, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
  goto err;
  }
  if (lock_requested && !locked) {
    if ((flags & (1U << 6)) != 0)
      qctx_lock_for_io(ctx);
    else
      qctx_lock(ctx);
    locked = 1;
  }
  ok = 1;
  err:
  if (locked && (!ok || !lock_requested))
    qctx_unlock(ctx);
  return ok;
}

c_fn static int is_quic_c(const SSL * s, QCTX * ctx, int raiseerrs) {
  uint32_t flags = (1U << 0);
  if (!raiseerrs)
    flags |= (1U << 8);
  return expect_quic_as(s, ctx, flags);
}

c_fn static int is_quic_cs(const SSL * s, QCTX * ctx, int raiseerrs) {
  uint32_t flags = (1U << 0) | (1U << 1);
  if (!raiseerrs)
    flags |= (1U << 8);
  return expect_quic_as(s, ctx, flags);
}

c_fn static int expect_quic_cs(const SSL * s, QCTX * ctx) {
  return expect_quic_as(s, ctx, (1U << 0) | (1U << 1));
}

c_fn static int expect_quic_c(const SSL * s, QCTX * ctx) {
  return expect_quic_as(s, ctx, (1U << 0));
}

c_fn static int expect_quic_cl(const SSL * s, QCTX * ctx) {
  return expect_quic_as(s, ctx, (1U << 0) | (1U << 2));
}

c_fn static int expect_quic_csl(const SSL * s, QCTX * ctx) {
  return expect_quic_as(s, ctx, (1U << 0) | (1U << 1) | (1U << 2));
}

c_fn static int expect_quic_csld(const SSL * s, QCTX * ctx) {
  return expect_quic_as(s, ctx, (1U << 0) | (1U << 1) | (1U << 2) | (1U << 7));
}

c_fn static int expect_quic_listener(const SSL * s, QCTX * ctx) {
  return expect_quic_as(s, ctx, (1U << 2));
}

c_fn static int expect_quic_domain(const SSL * s, QCTX * ctx) {
  return expect_quic_as(s, ctx, (1U << 7));
}

c_pp "__attribute__((unused))"
c_fn static int expect_quic_with_stream_lock(const SSL * s, int remote_init, int in_io, QCTX * ctx) {
  uint32_t flags = (1U << 1) | (1U << 5);
  if (remote_init >= 0)
    flags |= (1U << 3);
  if (remote_init > 0)
    flags |= (1U << 4);
  if (in_io)
    flags |= (1U << 6);
  return expect_quic_as(s, ctx, flags);
}

c_pp "__attribute__((unused))"
c_fn static int expect_quic_conn_only(const SSL * s, QCTX * ctx) {
  return expect_quic_as(s, ctx, (1U << 0));
}

c_fn static void qctx_lock(QCTX * ctx) {
  ((void)(0));
  ossl_crypto_mutex_lock(ossl_quic_obj_get0_mutex(ctx->obj));
}

c_fn static void qctx_unlock(QCTX * ctx) {
  ((void)(0));
  ossl_crypto_mutex_unlock(ossl_quic_obj_get0_mutex(ctx->obj));
}

c_fn static void qctx_lock_for_io(QCTX * ctx) {
  qctx_lock(ctx);
  ctx->in_io = 1;
  quic_set_last_error(ctx, 0);
}

c_fn static int quic_mutation_allowed(QUIC_CONNECTION * qc, int req_active) {
  if (qc->shutting_down || ossl_quic_channel_is_term_any(qc->ch))
    return 0;
  if (req_active && !ossl_quic_channel_is_active(qc->ch))
    return 0;
  return 1;
}

c_fn static int qctx_is_top_level(QCTX * ctx) {
  return ctx->obj->parent_obj == ((void *)0);
}

c_fn static int qctx_blocking(QCTX * ctx) {
  return ossl_quic_obj_blocking(ctx->obj);
}

c_fn static int block_until_pred(QCTX * ctx, int (*pred)(void *), void * pred_arg, uint32_t flags) {
  QUIC_ENGINE * qeng;
  QUIC_REACTOR * rtor;
  qeng = ossl_quic_obj_get0_engine(ctx->obj);
  ((void)(0));
  ossl_quic_engine_set_inhibit_tick(qeng, 0);
  rtor = ossl_quic_engine_get0_reactor(qeng);
  return ossl_quic_reactor_block_until_pred(rtor, pred, pred_arg, flags);
}

c_fn SSL * ossl_quic_new(SSL_CTX * ctx) {
  QUIC_CONNECTION * qc = ((void *)0);
  SSL_CONNECTION * sc = ((void *)0);
  if (ctx->method == OSSL_QUIC_server_method()) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 612, __func__, ((257 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    return ((void *)0);
  }
  qc = CRYPTO_zalloc((sizeof((*qc))), "ssl/quic/quic_impl.c", 616);
  if (qc == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 618, __func__, ((15 | (2 << 18L))), (((void *)0)));
    return ((void *)0);
  }
  if ((qc->mutex = ossl_crypto_mutex_new()) == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 625, __func__, ((15 | (2 << 18L))), (((void *)0)));
    goto err;
  }
  qc->tls = ossl_ssl_connection_new_int(ctx, &qc->obj.ssl, TLS_method());
  if (qc->tls == ((void *)0) || (sc = ((qc->tls) == ((void *)0) ? ((void *)0) : ((qc->tls)->type == 0 ? (SSL_CONNECTION *)(qc->tls) : (((((qc->tls)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(qc->tls)) : ((void *)0))))) == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 633, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    goto err;
  }
  sc->s3.flags |= 8192 | 16384;
  sc->options &= ((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)22) | ((uint64_t)1 << (uint64_t)9) | ((uint64_t)1 << (uint64_t)32) | ((uint64_t)1 << (uint64_t)33) | ((uint64_t)1 << (uint64_t)21) | ((uint64_t)1 << (uint64_t)12) | ((uint64_t)1 << (uint64_t)14) | ((uint64_t)1 << (uint64_t)24));
  sc->pha_enabled = 0;
  qc->is_thread_assisted = ((ctx->domain_flags & (1U << 2)) != 0);
  qc->as_server = 0;
  qc->as_server_state = qc->as_server;
  if (!create_channel(qc, ctx))
    goto err;
  ossl_quic_channel_set_msg_callback(qc->ch, ctx->msg_callback, &qc->obj.ssl);
  ossl_quic_channel_set_msg_callback_arg(qc->ch, ctx->msg_callback_arg);
  if (!ossl_quic_obj_init(&qc->obj, ctx, 128, ((void *)0), qc->engine, qc->port)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 662, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    goto err;
  }
  qc->default_stream_mode = 1;
  qc->default_ssl_mode = qc->obj.ssl.ctx->mode;
  qc->default_ssl_options = qc->obj.ssl.ctx->options & (((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)22) | ((uint64_t)1 << (uint64_t)9) | ((uint64_t)1 << (uint64_t)32) | ((uint64_t)1 << (uint64_t)33) | ((uint64_t)1 << (uint64_t)21) | ((uint64_t)1 << (uint64_t)12) | ((uint64_t)1 << (uint64_t)14) | ((uint64_t)1 << (uint64_t)24)) | ((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)1)));
  qc->incoming_stream_policy = 0;
  qc->last_error = 0;
  qc_update_reject_policy(qc);
  return &qc->obj.ssl;
  err:
  if (qc != ((void *)0)) {
    qc_cleanup(qc, 0);
    CRYPTO_free(qc, "ssl/quic/quic_impl.c", 690);
  }
  return ((void *)0);
}

c_fn static void quic_unref_port_bios(QUIC_PORT * port) {
  BIO * b;
  if (port == ((void *)0))
    return;
  b = ossl_quic_port_get_net_rbio(port);
  BIO_free_all(b);
  b = ossl_quic_port_get_net_wbio(port);
  BIO_free_all(b);
}

c_fn static void qc_cleanup(QUIC_CONNECTION * qc, int have_lock) {
  SSL_free(qc->tls);
  qc->tls = ((void *)0);
  ossl_quic_channel_free(qc->ch);
  qc->ch = ((void *)0);
  if (qc->port != ((void *)0) && qc->listener == ((void *)0) && qc->pending == 0) {
    quic_unref_port_bios(qc->port);
    ossl_quic_port_free(qc->port);
    qc->port = ((void *)0);
    ossl_quic_engine_free(qc->engine);
    qc->engine = ((void *)0);
  }
  if (have_lock)
    ossl_crypto_mutex_unlock(qc->mutex);
  if (qc->listener == ((void *)0) && qc->pending == 0)
    ossl_crypto_mutex_free(&qc->mutex);
}

c_fn static void quic_free_listener(QCTX * ctx) {
  quic_unref_port_bios(ctx->ql->port);
  ossl_quic_port_drop_incoming(ctx->ql->port);
  ossl_quic_port_free(ctx->ql->port);
  if (ctx->ql->domain == ((void *)0)) {
    ossl_quic_engine_free(ctx->ql->engine);
    ossl_crypto_mutex_free(&ctx->ql->mutex);
  } else {
    SSL_free(&ctx->ql->domain->obj.ssl);
  }
}

c_fn static void quic_free_domain(QCTX * ctx) {
  ossl_quic_engine_free(ctx->qd->engine);
  ossl_crypto_mutex_free(&ctx->qd->mutex);
}

c_fn void ossl_quic_free(SSL * s) {
  QCTX ctx;
  int is_default;
  if (!expect_quic_csld(s, &ctx))
    return;
  if (ctx.is_domain) {
    quic_free_domain(&ctx);
    return;
  }
  if (ctx.is_listener) {
    quic_free_listener(&ctx);
    return;
  }
  if (!ctx.is_stream && ctx.qc->pending && ctx.qc->ch == ((void *)0)) {
    qc_cleanup(ctx.qc, 0);
    return;
  }
  qctx_lock(&ctx);
  if (ctx.is_stream) {
    ((void)(0));
    .-ctx.qc->num_xso;
    if ((ctx.xso->stream->send_state == 1 || ctx.xso->stream->send_state == 2) && !ossl_quic_sstream_get_final_size(ctx.xso->stream->sstream, ((void *)0)))
      ossl_quic_stream_map_reset_stream_send_part(ossl_quic_channel_get_qsm(ctx.qc->ch), ctx.xso->stream, 0);
    if (ctx.xso->stream->recv_state == 1 || ctx.xso->stream->recv_state == 2)
      ossl_quic_stream_map_stop_sending_recv_part(ossl_quic_channel_get_qsm(ctx.qc->ch), ctx.xso->stream, 0);
    ctx.xso->stream->deleted = 1;
    ossl_quic_stream_map_update_state(ossl_quic_channel_get_qsm(ctx.qc->ch), ctx.xso->stream);
    is_default = (ctx.xso == ctx.qc->default_xso);
    qctx_unlock(&ctx);
    if (!is_default)
      SSL_free(&ctx.qc->obj.ssl);
    return;
  }
  if (ctx.qc->default_xso != ((void *)0)) {
    QUIC_XSO * xso = ctx.qc->default_xso;
    qctx_unlock(&ctx);
    SSL_free(&xso->obj.ssl);
    qctx_lock(&ctx);
    ctx.qc->default_xso = ((void *)0);
  }
  ((void)(0));
  if (ctx.qc->is_thread_assisted && ctx.qc->started) {
    ossl_quic_thread_assist_wait_stopped(&ctx.qc->thread_assist);
    ossl_quic_thread_assist_cleanup(&ctx.qc->thread_assist);
  }
  qc_cleanup(ctx.qc, 1);
  if (ctx.qc->listener != ((void *)0))
    SSL_free(&ctx.qc->listener->obj.ssl);
  if (ctx.qc->domain != ((void *)0))
    SSL_free(&ctx.qc->domain->obj.ssl);
}

c_fn int ossl_quic_init(SSL * s) {
  return ossl_quic_clear(s);
}

c_fn void ossl_quic_deinit(SSL * s) {
}

c_fn int ossl_quic_reset(SSL * s) {
  QCTX ctx;
  if (!expect_quic_csld(s, &ctx))
    return 0;
  (ERR_new(), ERR_set_debug("ssl/quic/quic_impl.c", 901, __func__), ERR_set_error)((20), ((268 | (2 << 18L))), ((void *)0));
  return 0;
}

c_fn int ossl_quic_clear(SSL * s) {
  QCTX ctx;
  if (!expect_quic_csld(s, &ctx))
    return 0;
  (ERR_new(), ERR_set_debug("ssl/quic/quic_impl.c", 913, __func__), ERR_set_error)((20), ((268 | (2 << 18L))), ((void *)0));
  return 0;
}

c_fn int ossl_quic_set_override_now_cb(SSL * s, OSSL_TIME (*now_cb)(void *), void * now_cb_arg) {
  QCTX ctx;
  if (!expect_quic_csld(s, &ctx))
    return 0;
  qctx_lock(&ctx);
  ossl_quic_engine_set_time_cb(ctx.obj->engine, now_cb, now_cb_arg);
  qctx_unlock(&ctx);
  return 1;
}

c_fn void ossl_quic_conn_force_assist_thread_wake(SSL * s) {
  QCTX ctx;
  if (!expect_quic_conn_only(s, &ctx))
    return;
  if (ctx.qc->is_thread_assisted && ctx.qc->started)
    ossl_quic_thread_assist_notify_deadline_changed(&ctx.qc->thread_assist);
}

c_fn static void qc_touch_default_xso(QUIC_CONNECTION * qc) {
  qc->default_xso_created = 1;
  qc_update_reject_policy(qc);
}

c_fn static void qc_set_default_xso_keep_ref(QUIC_CONNECTION * qc, QUIC_XSO * xso, int touch, QUIC_XSO * * old_xso) {
  int refs;
  *old_xso = ((void *)0);
  if (qc->default_xso != xso) {
    *old_xso = qc->default_xso;
    qc->default_xso = xso;
    if (xso == ((void *)0)) {
      if (!__builtin_expect(!!((SSL_up_ref(&qc->obj.ssl)) != 0), 1))
        return;
    } else {
      ((void)(0));
      CRYPTO_DOWN_REF(&qc->obj.ssl.references, &refs);
      ((void)(0));
    }
  }
  if (touch)
    qc_touch_default_xso(qc);
}

c_fn static void qc_set_default_xso(QUIC_CONNECTION * qc, QUIC_XSO * xso, int touch) {
  QUIC_XSO * old_xso = ((void *)0);
  qc_set_default_xso_keep_ref(qc, xso, touch, &old_xso);
  if (old_xso != ((void *)0))
    SSL_free(&old_xso->obj.ssl);
}

c_fn static void xso_update_options(QUIC_XSO * xso) {
  int cleanse = ((xso->ssl_options & ((uint64_t)1 << (uint64_t)1)) != 0);
  if (xso->stream->rstream != ((void *)0))
    ossl_quic_rstream_set_cleanse(xso->stream->rstream, cleanse);
  if (xso->stream->sstream != ((void *)0))
    ossl_quic_sstream_set_cleanse(xso->stream->sstream, cleanse);
}

c_fn static uint64_t quic_mask_or_options(SSL * ssl, uint64_t mask_value, uint64_t or_value) {
  QCTX ctx;
  uint64_t hs_mask_value;
  uint64_t hs_or_value;
  uint64_t ret;
  if (!expect_quic_cs(ssl, &ctx))
    return 0;
  qctx_lock(&ctx);
  if (!ctx.is_stream) {
    hs_mask_value = (mask_value & ((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)22) | ((uint64_t)1 << (uint64_t)9) | ((uint64_t)1 << (uint64_t)32) | ((uint64_t)1 << (uint64_t)33) | ((uint64_t)1 << (uint64_t)21) | ((uint64_t)1 << (uint64_t)12) | ((uint64_t)1 << (uint64_t)14) | ((uint64_t)1 << (uint64_t)24)));
    hs_or_value = (or_value & ((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)22) | ((uint64_t)1 << (uint64_t)9) | ((uint64_t)1 << (uint64_t)32) | ((uint64_t)1 << (uint64_t)33) | ((uint64_t)1 << (uint64_t)21) | ((uint64_t)1 << (uint64_t)12) | ((uint64_t)1 << (uint64_t)14) | ((uint64_t)1 << (uint64_t)24)));
    SSL_clear_options(ctx.qc->tls, hs_mask_value);
    SSL_set_options(ctx.qc->tls, hs_or_value);
    ctx.qc->default_ssl_options = ((ctx.qc->default_ssl_options & ~mask_value) | or_value) & (((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)22) | ((uint64_t)1 << (uint64_t)9) | ((uint64_t)1 << (uint64_t)32) | ((uint64_t)1 << (uint64_t)33) | ((uint64_t)1 << (uint64_t)21) | ((uint64_t)1 << (uint64_t)12) | ((uint64_t)1 << (uint64_t)14) | ((uint64_t)1 << (uint64_t)24)) | ((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)1)));
  }
  ret = ctx.qc->default_ssl_options;
  if (ctx.xso != ((void *)0)) {
    ctx.xso->ssl_options = ((ctx.xso->ssl_options & ~mask_value) | or_value) & ((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)1));
    xso_update_options(ctx.xso);
    if (ctx.is_stream)
      ret = ctx.xso->ssl_options;
  }
  qctx_unlock(&ctx);
  return ret;
}

c_fn uint64_t ossl_quic_set_options(SSL * ssl, uint64_t options) {
  return quic_mask_or_options(ssl, 0, options);
}

c_fn uint64_t ossl_quic_clear_options(SSL * ssl, uint64_t options) {
  return quic_mask_or_options(ssl, options, 0);
}

c_fn uint64_t ossl_quic_get_options(const SSL * ssl) {
  return quic_mask_or_options((SSL *)ssl, 0, 0);
}

c_fn static int csm_analyse_init_peer_addr(BIO * net_wbio, BIO_ADDR * peer) {
  if ((int)BIO_ctrl(net_wbio, 93, 0, (char *)(peer)) <= 0)
    return 0;
  return 1;
}

c_fn static int quic_set0_net_rbio(QUIC_OBJ * obj, BIO * net_rbio) {
  QUIC_PORT * port;
  BIO * old_rbio = ((void *)0);
  port = ossl_quic_obj_get0_port(obj);
  old_rbio = ossl_quic_port_get_net_rbio(port);
  if (old_rbio == net_rbio)
    return 0;
  if (!ossl_quic_port_set_net_rbio(port, net_rbio))
    return 0;
  BIO_free_all(old_rbio);
  if (net_rbio != ((void *)0))
    BIO_ctrl(net_rbio, 102, (1), ((void *)0));
  return 1;
}

c_fn static int quic_set0_net_wbio(QUIC_OBJ * obj, BIO * net_wbio) {
  QUIC_PORT * port;
  BIO * old_wbio = ((void *)0);
  port = ossl_quic_obj_get0_port(obj);
  old_wbio = ossl_quic_port_get_net_wbio(port);
  if (old_wbio == net_wbio)
    return 0;
  if (!ossl_quic_port_set_net_wbio(port, net_wbio))
    return 0;
  BIO_free_all(old_wbio);
  if (net_wbio != ((void *)0))
    BIO_ctrl(net_wbio, 102, (1), ((void *)0));
  return 1;
}

c_fn void ossl_quic_conn_set0_net_rbio(SSL * s, BIO * net_rbio) {
  QCTX ctx;
  if (!expect_quic_csl(s, &ctx))
    goto free;
  if (!quic_set0_net_rbio(ctx.obj, net_rbio))
    goto free;
  net_rbio = ((void *)0);
  free:
  BIO_free_all(net_rbio);
}

c_fn void ossl_quic_conn_set0_net_wbio(SSL * s, BIO * net_wbio) {
  QCTX ctx;
  if (!expect_quic_csl(s, &ctx))
    goto free;
  if (!quic_set0_net_wbio(ctx.obj, net_wbio))
    goto free;
  net_wbio = ((void *)0);
  free:
  BIO_free_all(net_wbio);
}

c_fn BIO * ossl_quic_conn_get_net_rbio(const SSL * s) {
  QCTX ctx;
  QUIC_PORT * port;
  if (!expect_quic_csl(s, &ctx))
    return ((void *)0);
  port = ossl_quic_obj_get0_port(ctx.obj);
  ((void)(0));
  return ossl_quic_port_get_net_rbio(port);
}

c_fn BIO * ossl_quic_conn_get_net_wbio(const SSL * s) {
  QCTX ctx;
  QUIC_PORT * port;
  if (!expect_quic_csl(s, &ctx))
    return ((void *)0);
  port = ossl_quic_obj_get0_port(ctx.obj);
  ((void)(0));
  return ossl_quic_port_get_net_wbio(port);
}

c_fn int ossl_quic_conn_get_blocking_mode(const SSL * s) {
  QCTX ctx;
  if (!expect_quic_csl(s, &ctx))
    return 0;
  return qctx_blocking(&ctx);
}

c_fn int ossl_quic_conn_set_blocking_mode(SSL * s, int blocking) {
  int ret = 0;
  unsigned int mode;
  QCTX ctx;
  if (!expect_quic_csl(s, &ctx))
    return 0;
  qctx_lock(&ctx);
  if (blocking) {
    if (qctx_is_top_level(&ctx))
      ossl_quic_engine_update_poll_descriptors(ctx.obj->engine, 1);
    if (!ossl_quic_obj_can_support_blocking(ctx.obj)) {
      ret = quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 1306, __func__, ((268 | (2 << 18L))), (((void *)0)));
      goto out;
    }
  }
  mode = (blocking != 0) ? QUIC_BLOCKING_MODE_BLOCKING : QUIC_BLOCKING_MODE_NONBLOCKING;
  ossl_quic_obj_set_blocking_mode(ctx.obj, mode);
  ret = 1;
  out:
  qctx_unlock(&ctx);
  return ret;
}

c_fn int ossl_quic_conn_set_initial_peer_addr(SSL * s, const BIO_ADDR * peer_addr) {
  QCTX ctx;
  if (!expect_quic_cs(s, &ctx))
    return 0;
  if (ctx.qc->started)
    return quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 1333, __func__, ((257 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
  if (peer_addr == ((void *)0)) {
    BIO_ADDR_clear(&ctx.qc->init_peer_addr);
    return 1;
  }
  return BIO_ADDR_copy(&ctx.qc->init_peer_addr, peer_addr);
}

c_fn int ossl_quic_handle_events(SSL * s) {
  QCTX ctx;
  if (!expect_quic_csld(s, &ctx))
    return 0;
  qctx_lock(&ctx);
  ossl_quic_reactor_tick(ossl_quic_obj_get0_reactor(ctx.obj), 0);
  qctx_unlock(&ctx);
  return 1;
}

c_fn int ossl_quic_get_event_timeout(SSL * s, struct timeval * tv, int * is_infinite) {
  QCTX ctx;
  QUIC_REACTOR * reactor;
  OSSL_TIME deadline;
  OSSL_TIME basetime;
  if (!expect_quic_csld(s, &ctx))
    return 0;
  qctx_lock(&ctx);
  reactor = ossl_quic_obj_get0_reactor(ctx.obj);
  deadline = ossl_quic_reactor_get_tick_deadline(reactor);
  if (ossl_time_is_infinite(deadline)) {
    qctx_unlock(&ctx);
    *is_infinite = 1;
    tv->tv_sec = 1000000;
    tv->tv_usec = 0;
    return 1;
  }
  basetime = ossl_quic_engine_get_time(ctx.obj->engine);
  qctx_unlock(&ctx);
  *tv = ossl_time_to_timeval(ossl_time_subtract(deadline, basetime));
  *is_infinite = 0;
  return 1;
}

c_fn int ossl_quic_get_rpoll_descriptor(SSL * s, BIO_POLL_DESCRIPTOR * desc) {
  QCTX ctx;
  QUIC_PORT * port = ((void *)0);
  BIO * net_rbio;
  if (!expect_quic_csl(s, &ctx))
    return 0;
  port = ossl_quic_obj_get0_port(ctx.obj);
  net_rbio = ossl_quic_port_get_net_rbio(port);
  if (desc == ((void *)0) || net_rbio == ((void *)0))
    return quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 1428, __func__, ((262 | (2 << 18L))), (((void *)0)));
  return BIO_get_rpoll_descriptor(net_rbio, desc);
}

c_fn int ossl_quic_get_wpoll_descriptor(SSL * s, BIO_POLL_DESCRIPTOR * desc) {
  QCTX ctx;
  QUIC_PORT * port = ((void *)0);
  BIO * net_wbio;
  if (!expect_quic_csl(s, &ctx))
    return 0;
  port = ossl_quic_obj_get0_port(ctx.obj);
  net_wbio = ossl_quic_port_get_net_wbio(port);
  if (desc == ((void *)0) || net_wbio == ((void *)0))
    return quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 1447, __func__, ((262 | (2 << 18L))), (((void *)0)));
  return BIO_get_wpoll_descriptor(net_wbio, desc);
}

c_fn int ossl_quic_get_net_read_desired(SSL * s) {
  QCTX ctx;
  int ret;
  if (!expect_quic_csl(s, &ctx))
    return 0;
  qctx_lock(&ctx);
  ret = ossl_quic_reactor_net_read_desired(ossl_quic_obj_get0_reactor(ctx.obj));
  qctx_unlock(&ctx);
  return ret;
}

c_fn int ossl_quic_get_net_write_desired(SSL * s) {
  int ret;
  QCTX ctx;
  if (!expect_quic_csl(s, &ctx))
    return 0;
  qctx_lock(&ctx);
  ret = ossl_quic_reactor_net_write_desired(ossl_quic_obj_get0_reactor(ctx.obj));
  qctx_unlock(&ctx);
  return ret;
}

c_fn static void qc_shutdown_flush_init(QUIC_CONNECTION * qc) {
  QUIC_STREAM_MAP * qsm;
  if (qc->shutting_down)
    return;
  qsm = ossl_quic_channel_get_qsm(qc->ch);
  ossl_quic_stream_map_begin_shutdown_flush(qsm);
  qc->shutting_down = 1;
}

c_fn static int qc_shutdown_flush_finished(QUIC_CONNECTION * qc) {
  QUIC_STREAM_MAP * qsm = ossl_quic_channel_get_qsm(qc->ch);
  return qc->shutting_down && ossl_quic_stream_map_is_shutdown_flush_finished(qsm);
}

c_fn static int quic_shutdown_wait(void * arg) {
  QUIC_CONNECTION * qc = arg;
  return ossl_quic_channel_is_terminated(qc->ch);
}

c_fn static int quic_shutdown_flush_wait(void * arg) {
  QUIC_CONNECTION * qc = arg;
  return ossl_quic_channel_is_term_any(qc->ch) || qc_shutdown_flush_finished(qc);
}

c_fn static int quic_shutdown_peer_wait(void * arg) {
  QUIC_CONNECTION * qc = arg;
  return ossl_quic_channel_is_term_any(qc->ch);
}

c_fn int ossl_quic_conn_shutdown(SSL * s, uint64_t flags, const SSL_SHUTDOWN_EX_ARGS * args, size_t args_len) {
  int ret;
  QCTX ctx;
  int stream_flush = ((flags & (1U << 1)) == 0);
  int no_block = ((flags & (1U << 2)) != 0);
  int wait_peer = ((flags & (1U << 3)) != 0);
  if (!expect_quic_cs(s, &ctx))
    return -1;
  if (ctx.is_stream) {
    quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 1590, __func__, (356), (((void *)0)));
    return -1;
  }
  qctx_lock(&ctx);
  if (ossl_quic_channel_is_terminated(ctx.qc->ch)) {
    qctx_unlock(&ctx);
    return 1;
  }
  if (!wait_peer) {
    if (args != ((void *)0)) {
      ossl_quic_channel_set_tcause(ctx.qc->ch, args->quic_error_code, args->quic_reason);
    }
  }
  if (!wait_peer && stream_flush) {
    qc_shutdown_flush_init(ctx.qc);
    if (!qc_shutdown_flush_finished(ctx.qc)) {
      if (!no_block && qctx_blocking(&ctx)) {
        ret = block_until_pred(&ctx, quic_shutdown_flush_wait, ctx.qc, 0);
        if (ret < 1) {
          ret = 0;
          goto err;
        }
      } else {
        qctx_maybe_autotick(&ctx);
      }
    }
    if (!qc_shutdown_flush_finished(ctx.qc)) {
      qctx_unlock(&ctx);
      return 0;
    }
  }
  if (wait_peer && !ossl_quic_channel_is_term_any(ctx.qc->ch)) {
    if (!no_block && qctx_blocking(&ctx)) {
      ret = block_until_pred(&ctx, quic_shutdown_peer_wait, ctx.qc, 0);
      if (ret < 1) {
        ret = 0;
        goto err;
      }
    } else {
      qctx_maybe_autotick(&ctx);
    }
    if (!ossl_quic_channel_is_term_any(ctx.qc->ch)) {
      ret = 0;
      goto err;
    }
  }
  ctx.qc->shutting_down = 1;
  ossl_quic_channel_local_close(ctx.qc->ch, args != ((void *)0) ? args->quic_error_code : 0, args != ((void *)0) ? args->quic_reason : ((void *)0));
  SSL_set_shutdown(ctx.qc->tls, 1);
  if (ossl_quic_channel_is_terminated(ctx.qc->ch)) {
    qctx_unlock(&ctx);
    return 1;
  }
  if (!no_block && qctx_blocking(&ctx) && (flags & (1U << 0)) == 0) {
    ret = block_until_pred(&ctx, quic_shutdown_wait, ctx.qc, 0);
    if (ret < 1) {
      ret = 0;
      goto err;
    }
  } else {
    qctx_maybe_autotick(&ctx);
  }
  ret = ossl_quic_channel_is_terminated(ctx.qc->ch);
  err:
  qctx_unlock(&ctx);
  return ret;
}

c_fn long ossl_quic_ctrl(SSL * s, int cmd, long larg, void * parg) {
  QCTX ctx;
  if (!expect_quic_csl(s, &ctx))
    return 0;
  switch (cmd) {
  case 33:
    if (ctx.is_listener)
      return quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 1706, __func__, ((268 | (2 << 18L))), (((void *)0)));
  if (!ctx.is_stream)
    ctx.qc->default_ssl_mode |= (uint32_t)larg;
  if (ctx.xso != ((void *)0)) {
    if (ctx.xso->aon_write_in_progress)
      larg &= ~1U;
    ctx.xso->ssl_mode |= (uint32_t)larg;
    return ctx.xso->ssl_mode;
  }
  return ctx.qc->default_ssl_mode;
  case 78:
    if (ctx.is_listener)
      return quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 1728, __func__, ((268 | (2 << 18L))), (((void *)0)));
  if (!ctx.is_stream)
    ctx.qc->default_ssl_mode &= ~(uint32_t)larg;
  if (ctx.xso != ((void *)0)) {
    ctx.xso->ssl_mode &= ~(uint32_t)larg;
    return ctx.xso->ssl_mode;
  }
  return ctx.qc->default_ssl_mode;
  case 16:
    if (ctx.is_listener)
      return quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 1742, __func__, ((268 | (2 << 18L))), (((void *)0)));
  ossl_quic_channel_set_msg_callback_arg(ctx.qc->ch, parg);
  return SSL_ctrl(ctx.qc->tls, cmd, larg, parg);
  case 73:
    {
      int is_infinite;
      if (!ossl_quic_get_event_timeout(s, parg, &is_infinite))
        return 0;
      return !is_infinite;
    }
  case 74:
    return ossl_quic_handle_events(s) == 1 ? 1 : -1;
  case 40:
  case 41:
  case 52:
  case 125:
  case 126:
    return 0;
  default:
    if (ctx.is_listener)
      return quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 1779, __func__, ((268 | (2 << 18L))), (((void *)0)));
  return ossl_ctrl_internal(&ctx.qc->obj.ssl, cmd, larg, parg, 1);
  }
}

c_fn int ossl_quic_set_connect_state(SSL * s, int raiseerrs) {
  QCTX ctx;
  if (!is_quic_c(s, &ctx, raiseerrs))
    return 0;
  if (ctx.qc->as_server_state == 0)
    return 1;
  if (ctx.qc->started) {
    if (raiseerrs)
      quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 1799, __func__, (280), (((void *)0)));
    return 0;
  }
  ctx.qc->as_server_state = 0;
  return 1;
}

c_fn int ossl_quic_set_accept_state(SSL * s, int raiseerrs) {
  QCTX ctx;
  if (!is_quic_c(s, &ctx, raiseerrs))
    return 0;
  if (ctx.qc->as_server_state == 1)
    return 1;
  if (ctx.qc->started) {
    if (raiseerrs)
      quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 1821, __func__, (280), (((void *)0)));
    return 0;
  }
  ctx.qc->as_server_state = 1;
  return 1;
}

c_struct quic_handshake_wait_args {
  QUIC_CONNECTION * qc;
};

c_fn static int tls_wants_non_io_retry(QUIC_CONNECTION * qc) {
  int want = SSL_want(qc->tls);
  if (want == 4 || want == 7 || want == 8)
    return 1;
  return 0;
}

c_fn static int quic_handshake_wait(void * arg) {
  struct quic_handshake_wait_args * args = arg;
  if (!quic_mutation_allowed(args->qc, 1))
    return -1;
  if (ossl_quic_channel_is_handshake_complete(args->qc->ch))
    return 1;
  if (tls_wants_non_io_retry(args->qc))
    return 1;
  return 0;
}

c_fn static int configure_channel(QUIC_CONNECTION * qc) {
  ((void)(0));
  if (!ossl_quic_channel_set_peer_addr(qc->ch, &qc->init_peer_addr))
    return 0;
  return 1;
}

c_fn static int need_notifier_for_domain_flags(uint64_t domain_flags) {
  return (domain_flags & (1U << 2)) != 0 || ((domain_flags & (1U << 1)) != 0 && (domain_flags & (1U << 3)) != 0);
}

c_fn static int create_channel(QUIC_CONNECTION * qc, SSL_CTX * ctx) {
  QUIC_ENGINE_ARGS engine_args = { 0 };
  QUIC_PORT_ARGS port_args = { 0 };
  engine_args.libctx = ctx->libctx;
  engine_args.propq = ctx->propq;
  engine_args.mutex = qc->mutex;
  if (need_notifier_for_domain_flags(ctx->domain_flags))
    engine_args.reactor_flags |= (1U << 0);
  qc->engine = ossl_quic_engine_new(&engine_args);
  if (qc->engine == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 1896, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    return 0;
  }
  port_args.channel_ctx = ctx;
  qc->port = ossl_quic_engine_create_port(qc->engine, &port_args);
  if (qc->port == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 1903, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    ossl_quic_engine_free(qc->engine);
    qc->engine = ((void *)0);
    return 0;
  }
  qc->ch = ossl_quic_port_create_outgoing(qc->port, qc->tls);
  if (qc->ch == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 1911, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    ossl_quic_port_free(qc->port);
    qc->port = ((void *)0);
    ossl_quic_engine_free(qc->engine);
    qc->engine = ((void *)0);
    return 0;
  }
  return 1;
}

c_fn static int ensure_channel_started(QCTX * ctx) {
  QUIC_CONNECTION * qc = ctx->qc;
  if (!qc->started) {
    if (!configure_channel(qc)) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 1934, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), ("failed to configure channel"));
      return 0;
    }
    if (!ossl_quic_channel_start(qc->ch)) {
      ossl_quic_channel_restore_err_state(qc->ch);
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 1941, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), ("failed to start channel"));
      return 0;
    }
    if (qc->is_thread_assisted)
      if (!ossl_quic_thread_assist_init_start(&qc->thread_assist, qc->ch)) {
        quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 1949, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), ("failed to start assist thread"));
        return 0;
      }
  }
  qc->started = 1;
  return 1;
}

c_fn static int quic_do_handshake(QCTX * ctx) {
  int ret;
  QUIC_CONNECTION * qc = ctx->qc;
  QUIC_PORT * port;
  BIO * net_rbio;
  BIO * net_wbio;
  if (ossl_quic_channel_is_handshake_complete(qc->ch))
    return 1;
  if (!quic_mutation_allowed(qc, 0))
    return quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 1972, __func__, (207), (((void *)0)));
  if (qc->as_server != qc->as_server_state) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 1975, __func__, ((262 | (2 << 18L))), (((void *)0)));
    return -1;
  }
  port = ossl_quic_obj_get0_port(ctx->obj);
  net_rbio = ossl_quic_port_get_net_rbio(port);
  net_wbio = ossl_quic_port_get_net_wbio(port);
  if (net_rbio == ((void *)0) || net_wbio == ((void *)0)) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 1984, __func__, (128), (((void *)0)));
    return -1;
  }
  if (!qc->started && ossl_quic_port_is_addressed_w(port) && BIO_ADDR_family(&qc->init_peer_addr) == 0) {
    if (!csm_analyse_init_peer_addr(net_wbio, &qc->init_peer_addr))
      BIO_ADDR_clear(&qc->init_peer_addr);
    else
      ossl_quic_channel_set_peer_addr(qc->ch, &qc->init_peer_addr);
  }
  if (!qc->started && ossl_quic_port_is_addressed_w(port) && BIO_ADDR_family(&qc->init_peer_addr) == 0) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2016, __func__, (346), (((void *)0)));
    return -1;
  }
  if (!ensure_channel_started(ctx))
    return -1;
  if (ossl_quic_channel_is_handshake_complete(qc->ch))
    return 1;
  if (!qctx_blocking(ctx)) {
    qctx_maybe_autotick(ctx);
    if (ossl_quic_channel_is_handshake_complete(qc->ch))
      return 1;
    if (ossl_quic_channel_is_term_any(qc->ch)) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2040, __func__, (207), (((void *)0)));
      return 0;
    } else
      if (ossl_quic_obj_desires_blocking(&qc->obj)) {
        ossl_quic_engine_update_poll_descriptors(qc->obj.engine, 1);
      }
  }
  if (qctx_blocking(ctx)) {
    struct quic_handshake_wait_args args;
    args.qc = qc;
    ret = block_until_pred(ctx, quic_handshake_wait, &args, 0);
    if (!quic_mutation_allowed(qc, 1)) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2065, __func__, (207), (((void *)0)));
      return 0;
    } else
      if (ret <= 0) {
        quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2068, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
        return -1;
      }
    if (tls_wants_non_io_retry(qc)) {
      quic_raise_normal_error((ctx), (SSL_get_error(qc->tls, 0)));
      return -1;
    }
    ((void)(0));
    return 1;
  }
  if (tls_wants_non_io_retry(qc)) {
    quic_raise_normal_error((ctx), (SSL_get_error(qc->tls, 0)));
    return -1;
  }
  quic_raise_normal_error((ctx), (2));
  return -1;
}

c_fn int ossl_quic_do_handshake(SSL * s) {
  int ret;
  QCTX ctx;
  if (!expect_quic_cs(s, &ctx))
    return 0;
  qctx_lock_for_io(&ctx);
  ret = quic_do_handshake(&ctx);
  qctx_unlock(&ctx);
  return ret;
}

c_fn int ossl_quic_connect(SSL * s) {
  if (!ossl_quic_set_connect_state(s, 1))
    return -1;
  return ossl_quic_do_handshake(s);
}

c_fn int ossl_quic_accept(SSL * s) {
  if (!ossl_quic_set_accept_state(s, 1))
    return -1;
  return ossl_quic_do_handshake(s);
}

c_fn static int qc_try_create_default_xso_for_write(QCTX * ctx) {
  uint64_t flags = 0;
  QUIC_CONNECTION * qc = ctx->qc;
  if (qc->default_xso_created || qc->default_stream_mode == 0)
    return quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2157, __func__, (355), (((void *)0)));
  if (qc->default_stream_mode == 2)
    flags |= (1U << 0);
  qc_set_default_xso(qc, (QUIC_XSO *)quic_conn_stream_new(ctx, flags, 0), 0);
  if (qc->default_xso == ((void *)0))
    return quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2167, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
  qc_touch_default_xso(qc);
  return 1;
}

c_struct quic_wait_for_stream_args {
  QUIC_CONNECTION * qc;
  QUIC_STREAM * qs;
  QCTX * ctx;
  uint64_t expect_id;
};

c_fn static QUIC_STREAM * quic_get_incoming_default_stream(QUIC_CONNECTION * qc, uint64_t expect_id) {
  QUIC_STREAM_MAP * qsm = ossl_quic_channel_get_qsm(qc->ch);
  QUIC_STREAM * qs;
  qs = ossl_quic_stream_map_get_by_id(qsm, expect_id | 0);
  if (qs == ((void *)0))
    qs = ossl_quic_stream_map_get_by_id(qsm, expect_id | 2);
  return qs != ((void *)0) && qs->accept_node.next != ((void *)0) ? qs : ((void *)0);
}

c_fn static int quic_wait_for_stream(void * arg) {
  struct quic_wait_for_stream_args * args = arg;
  if (!quic_mutation_allowed(args->qc, 1)) {
    quic_raise_non_normal_error((args->ctx), "ssl/quic/quic_impl.c", 2204, __func__, (207), (((void *)0)));
    return -1;
  }
  args->qs = quic_get_incoming_default_stream(args->qc, args->expect_id);
  if (args->qs != ((void *)0))
    return 1;
  return 0;
}

c_fn static int qc_wait_for_default_xso_for_read(QCTX * ctx, int peek) {
  uint64_t expect_id;
  QUIC_CONNECTION * qc = ctx->qc;
  QUIC_STREAM * qs;
  int res;
  struct quic_wait_for_stream_args wargs;
  OSSL_RTT_INFO rtt_info;
  if (qc->default_xso_created || qc->default_stream_mode == 0)
    return quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2233, __func__, (355), (((void *)0)));
  expect_id = qc->as_server ? 0 : 1;
  qs = quic_get_incoming_default_stream(qc, expect_id);
  if (qs == ((void *)0)) {
    qctx_maybe_autotick(ctx);
    qs = quic_get_incoming_default_stream(qc, expect_id);
  }
  if (qs == ((void *)0)) {
    if (peek)
      return 0;
    if (ossl_quic_channel_is_term_any(qc->ch)) {
      return quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2258, __func__, (207), (((void *)0)));
    } else
      if (!qctx_blocking(ctx)) {
        return quic_raise_normal_error((ctx), (2));
      }
    wargs.qc = qc;
    wargs.qs = ((void *)0);
    wargs.ctx = ctx;
    wargs.expect_id = expect_id;
    res = block_until_pred(ctx, quic_wait_for_stream, &wargs, 0);
    if (res == 0)
      return quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2272, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    else
      if (res < 0 || wargs.qs == ((void *)0))
        return 0;
    qs = wargs.qs;
  }
  ossl_statm_get_rtt_info(ossl_quic_channel_get_statm(qc->ch), &rtt_info);
  ossl_quic_stream_map_remove_from_accept_queue(ossl_quic_channel_get_qsm(qc->ch), qs, rtt_info.smoothed_rtt);
  qc_set_default_xso(qc, create_xso_from_stream(qc, qs), 0);
  if (qc->default_xso == ((void *)0))
    return quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2293, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
  qc_touch_default_xso(qc);
  return 1;
}

c_fn static QUIC_XSO * create_xso_from_stream(QUIC_CONNECTION * qc, QUIC_STREAM * qs) {
  QUIC_XSO * xso = ((void *)0);
  if ((xso = CRYPTO_zalloc((sizeof((*xso))), "ssl/quic/quic_impl.c", 2304)) == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 2305, __func__, ((15 | (2 << 18L))), (((void *)0)));
    goto err;
  }
  if (!ossl_quic_obj_init(&xso->obj, qc->obj.ssl.ctx, 129, &qc->obj.ssl, ((void *)0), ((void *)0))) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 2311, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    goto err;
  }
  if (!SSL_up_ref(&qc->obj.ssl)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 2317, __func__, ((20 | (2 << 18L))), (((void *)0)));
    goto err;
  }
  xso->conn = qc;
  xso->ssl_mode = qc->default_ssl_mode;
  xso->ssl_options = qc->default_ssl_options & ((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)1));
  xso->last_error = 0;
  xso->stream = qs;
  ++qc->num_xso;
  xso_update_options(xso);
  return xso;
  err:
  CRYPTO_free(xso, "ssl/quic/quic_impl.c", 2334);
  return ((void *)0);
}

c_struct quic_new_stream_wait_args {
  QUIC_CONNECTION * qc;
  int is_uni;
};

c_fn static int quic_new_stream_wait(void * arg) {
  struct quic_new_stream_wait_args * args = arg;
  QUIC_CONNECTION * qc = args->qc;
  if (!quic_mutation_allowed(qc, 1))
    return -1;
  if (ossl_quic_channel_is_new_local_stream_admissible(qc->ch, args->is_uni))
    return 1;
  return 0;
}

c_fn static SSL * quic_conn_stream_new(QCTX * ctx, uint64_t flags, int need_lock) {
  int ret;
  QUIC_CONNECTION * qc = ctx->qc;
  QUIC_XSO * xso = ((void *)0);
  QUIC_STREAM * qs = ((void *)0);
  int is_uni = ((flags & (1U << 0)) != 0);
  int no_blocking = ((flags & (1U << 1)) != 0);
  int advance = ((flags & (1U << 2)) != 0);
  if (need_lock)
    qctx_lock(ctx);
  if (!quic_mutation_allowed(qc, 0)) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2372, __func__, (207), (((void *)0)));
    goto err;
  }
  if (!advance && !ossl_quic_channel_is_new_local_stream_admissible(qc->ch, is_uni)) {
    struct quic_new_stream_wait_args args;
    if (no_blocking || !qctx_blocking(ctx)) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2385, __func__, (411), (((void *)0)));
      goto err;
    }
    args.qc = qc;
    args.is_uni = is_uni;
    ret = block_until_pred(ctx, quic_new_stream_wait, &args, 0);
    if (!quic_mutation_allowed(qc, 1)) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2395, __func__, (207), (((void *)0)));
      goto err;
    } else
      if (ret <= 0) {
        quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2398, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
        goto err;
      }
  }
  qs = ossl_quic_channel_new_stream_local(qc->ch, is_uni);
  if (qs == ((void *)0)) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2405, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    goto err;
  }
  xso = create_xso_from_stream(qc, qs);
  if (xso == ((void *)0))
    goto err;
  qc_touch_default_xso(qc);
  if (need_lock)
    qctx_unlock(ctx);
  return &xso->obj.ssl;
  err:
  CRYPTO_free(xso, "ssl/quic/quic_impl.c", 2420);
  ossl_quic_stream_map_release(ossl_quic_channel_get_qsm(qc->ch), qs);
  if (need_lock)
    qctx_unlock(ctx);
  return ((void *)0);
}

c_fn SSL * ossl_quic_conn_stream_new(SSL * s, uint64_t flags) {
  QCTX ctx;
  if (!expect_quic_conn_only(s, &ctx))
    return ((void *)0);
  return quic_conn_stream_new(&ctx, flags, 1);
}

c_fn int ossl_quic_get_error(const SSL * s, int i) {
  QCTX ctx;
  int net_error;
  int last_error;
  if (!is_quic_cs(s, &ctx, 0))
    return 1;
  qctx_lock(&ctx);
  net_error = ossl_quic_channel_net_error(ctx.qc->ch);
  last_error = ctx.is_stream ? ctx.xso->last_error : ctx.qc->last_error;
  qctx_unlock(&ctx);
  if (net_error)
    return 5;
  return last_error;
}

c_fn static int error_to_want(int error) {
  switch (error) {
  case 7:
  case 8:
  case 6:
  default:
    return 1;
  case 2:
    return 3;
  case 3:
    return 2;
  case 12:
    return 8;
  case 11:
    return 7;
  case 4:
    return 4;
  }
}

c_fn int ossl_quic_want(const SSL * s) {
  QCTX ctx;
  int w;
  if (!expect_quic_cs(s, &ctx))
    return 1;
  qctx_lock(&ctx);
  w = error_to_want(ctx.is_stream ? ctx.xso->last_error : ctx.qc->last_error);
  qctx_unlock(&ctx);
  return w;
}

c_fn static void quic_post_write(QUIC_XSO * xso, int did_append, int did_append_all, uint64_t flags, int do_tick) {
  if (did_append)
    ossl_quic_stream_map_update_state(ossl_quic_channel_get_qsm(xso->conn->ch), xso->stream);
  if (did_append_all && (flags & (1U << 0)) != 0)
    ossl_quic_sstream_fin(xso->stream->sstream);
  if (do_tick)
    ossl_quic_reactor_tick(ossl_quic_channel_get_reactor(xso->conn->ch), 0);
}

c_struct quic_write_again_args {
  QUIC_XSO * xso;
  const unsigned char * buf;
  size_t len;
  size_t total_written;
  int err;
  uint64_t flags;
};

c_fn static int sstream_ensure_spare(QUIC_SSTREAM * sstream, uint64_t spare) {
  size_t cur_sz = ossl_quic_sstream_get_buffer_size(sstream);
  size_t avail = ossl_quic_sstream_get_buffer_avail(sstream);
  size_t spare_ = (spare > (18446744073709551615UL)) ? (18446744073709551615UL) : (size_t)spare;
  size_t new_sz;
  size_t growth;
  if (spare_ <= avail || cur_sz == (6 * 1024 * 1024))
    return 1;
  growth = spare_ - avail;
  if (cur_sz + growth > (6 * 1024 * 1024))
    new_sz = (6 * 1024 * 1024);
  else
    new_sz = cur_sz + growth;
  return ossl_quic_sstream_set_buffer_size(sstream, new_sz);
}

c_fn static int xso_sstream_append(QUIC_XSO * xso, const unsigned char * buf, size_t len, size_t * actual_written) {
  QUIC_SSTREAM * sstream = xso->stream->sstream;
  uint64_t cur = ossl_quic_sstream_get_cur_size(sstream);
  uint64_t cwm = ossl_quic_txfc_get_cwm(&xso->stream->txfc);
  uint64_t permitted = (cwm >= cur ? cwm - cur : 0);
  if (len > permitted)
    len = (size_t)permitted;
  if (!sstream_ensure_spare(sstream, len))
    return 0;
  return ossl_quic_sstream_append(sstream, buf, len, actual_written);
}

c_fn static int quic_write_again(void * arg) {
  struct quic_write_again_args * args = arg;
  size_t actual_written = 0;
  if (!quic_mutation_allowed(args->xso->conn, 1))
    return -2;
  if (!quic_validate_for_write(args->xso, &args->err))
    return -2;
  args->err = (259 | ((1 << 18L) | (2 << 18L)));
  if (!xso_sstream_append(args->xso, args->buf, args->len, &actual_written))
    return -2;
  quic_post_write(args->xso, actual_written > 0, args->len == actual_written, args->flags, 0);
  args->buf += actual_written;
  args->len -= actual_written;
  args->total_written += actual_written;
  if (args->len == 0)
    return 1;
  return 0;
}

c_fn static int quic_write_blocking(QCTX * ctx, const void * buf, size_t len, uint64_t flags, size_t * written) {
  int res;
  QUIC_XSO * xso = ctx->xso;
  struct quic_write_again_args args;
  size_t actual_written = 0;
  if (!xso_sstream_append(xso, buf, len, &actual_written)) {
    *written = 0;
    return quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2675, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
  }
  quic_post_write(xso, actual_written > 0, actual_written == len, flags, 1);
  *written = actual_written;
  if (actual_written == len) {
    return 1;
  }
  args.xso = xso;
  args.buf = (const unsigned char *)buf + actual_written;
  args.len = len - actual_written;
  args.total_written = 0;
  args.err = (259 | ((1 << 18L) | (2 << 18L)));
  args.flags = flags;
  res = block_until_pred(ctx, quic_write_again, &args, 0);
  if (res <= 0) {
    if (!quic_mutation_allowed(xso->conn, 1))
      return quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2705, __func__, (207), (((void *)0)));
    else
      return quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2707, __func__, (args.err), (((void *)0)));
  }
  *written += args.total_written;
  return 1;
}

c_fn static void aon_write_begin(QUIC_XSO * xso, const unsigned char * buf, size_t buf_len, size_t already_sent) {
  ((void)(0));
  xso->aon_write_in_progress = 1;
  xso->aon_buf_base = buf;
  xso->aon_buf_pos = already_sent;
  xso->aon_buf_len = buf_len;
}

c_fn static void aon_write_finish(QUIC_XSO * xso) {
  xso->aon_write_in_progress = 0;
  xso->aon_buf_base = ((void *)0);
  xso->aon_buf_pos = 0;
  xso->aon_buf_len = 0;
}

c_fn static int quic_write_nonblocking_aon(QCTX * ctx, const void * buf, size_t len, uint64_t flags, size_t * written) {
  QUIC_XSO * xso = ctx->xso;
  const void * actual_buf;
  size_t actual_len;
  size_t actual_written = 0;
  int accept_moving_buffer = ((xso->ssl_mode & 2U) != 0);
  if (xso->aon_write_in_progress) {
    if ((!accept_moving_buffer && xso->aon_buf_base != buf) || len != xso->aon_buf_len)
      return quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2767, __func__, (127), (((void *)0)));
    actual_buf = (unsigned char *)buf + xso->aon_buf_pos;
    actual_len = len - xso->aon_buf_pos;
    ((void)(0));
  } else {
    actual_buf = buf;
    actual_len = len;
  }
  if (!xso_sstream_append(xso, actual_buf, actual_len, &actual_written)) {
    *written = 0;
    return quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2781, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
  }
  quic_post_write(xso, actual_written > 0, actual_written == actual_len, flags, qctx_should_autotick(ctx));
  if (actual_written == actual_len) {
    if (xso->aon_write_in_progress) {
      *written = xso->aon_buf_len;
      aon_write_finish(xso);
    } else {
      *written = actual_written;
    }
    return 1;
  }
  if (xso->aon_write_in_progress) {
    xso->aon_buf_pos += actual_written;
    ((void)(0));
    return quic_raise_normal_error((ctx), (3));
  }
  if (actual_written > 0)
    aon_write_begin(xso, buf, len, actual_written);
  *written = 0;
  return quic_raise_normal_error((ctx), (3));
}

c_fn static int quic_write_nonblocking_epw(QCTX * ctx, const void * buf, size_t len, uint64_t flags, size_t * written) {
  QUIC_XSO * xso = ctx->xso;
  if (!xso_sstream_append(xso, buf, len, written)) {
    *written = 0;
    return quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 2843, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
  }
  quic_post_write(xso, *written > 0, *written == len, flags, qctx_should_autotick(ctx));
  if (*written == 0)
    return quic_raise_normal_error((ctx), (3));
  return 1;
}

c_fn static int quic_validate_for_write(QUIC_XSO * xso, int * err) {
  QUIC_STREAM_MAP * qsm;
  if (xso == ((void *)0) || xso->stream == ((void *)0)) {
    *err = (259 | ((1 << 18L) | (2 << 18L)));
    return 0;
  }
  switch (xso->stream->send_state) {
  default:
  case 0:
    *err = 366;
  return 0;
  case 1:
    qsm = ossl_quic_channel_get_qsm(xso->conn->ch);
  if (!ossl_quic_stream_map_ensure_send_part_id(qsm, xso->stream)) {
    *err = (259 | ((1 << 18L) | (2 << 18L)));
    return 0;
  }
  case 2:
  case 3:
    if (ossl_quic_sstream_get_final_size(xso->stream->sstream, ((void *)0))) {
      *err = 365;
      return 0;
    }
  return 1;
  case 4:
    *err = 365;
  return 0;
  case 5:
  case 6:
    *err = 375;
  return 0;
  }
}

c_fn int ossl_quic_write_flags(SSL * s, const void * buf, size_t len, uint64_t flags, size_t * written) {
  int ret;
  QCTX ctx;
  int partial_write;
  int err;
  *written = 0;
  if (len == 0) {
    if (!expect_quic_cs(s, &ctx))
      return 0;
    qctx_lock_for_io(&ctx);
  } else {
    if (!expect_quic_with_stream_lock(s, 0, 1, &ctx))
      return 0;
  }
  partial_write = ((ctx.xso != ((void *)0)) ? ((ctx.xso->ssl_mode & 1U) != 0) : 0);
  if ((flags & ~(1U << 0)) != 0) {
    ret = quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 2926, __func__, (412), (((void *)0)));
    goto out;
  }
  if (!quic_mutation_allowed(ctx.qc, 0)) {
    ret = quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 2931, __func__, (207), (((void *)0)));
    goto out;
  }
  if (quic_do_handshake(&ctx) < 1) {
    ret = 0;
    goto out;
  }
  if (len > 0 && !quic_validate_for_write(ctx.xso, &err)) {
    ret = quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 2946, __func__, (err), (((void *)0)));
    goto out;
  }
  if (len == 0) {
    if ((flags & (1U << 0)) != 0)
      quic_post_write(ctx.xso, 0, 1, flags, qctx_should_autotick(&ctx));
    ret = 1;
    goto out;
  }
  if (qctx_blocking(&ctx))
    ret = quic_write_blocking(&ctx, buf, len, flags, written);
  else
    if (partial_write)
      ret = quic_write_nonblocking_epw(&ctx, buf, len, flags, written);
    else
      ret = quic_write_nonblocking_aon(&ctx, buf, len, flags, written);
  out:
  qctx_unlock(&ctx);
  return ret;
}

c_fn int ossl_quic_write(SSL * s, const void * buf, size_t len, size_t * written) {
  return ossl_quic_write_flags(s, buf, len, 0, written);
}

c_struct quic_read_again_args {
  QCTX * ctx;
  QUIC_STREAM * stream;
  void * buf;
  size_t len;
  size_t * bytes_read;
  int peek;
};

c_fn static int quic_validate_for_read(QUIC_XSO * xso, int * err, int * eos) {
  QUIC_STREAM_MAP * qsm;
  *eos = 0;
  if (xso == ((void *)0) || xso->stream == ((void *)0)) {
    *err = (259 | ((1 << 18L) | (2 << 18L)));
    return 0;
  }
  switch (xso->stream->recv_state) {
  default:
  case 0:
    *err = 379;
  return 0;
  case 1:
  case 2:
  case 3:
    return 1;
  case 4:
    *eos = 1;
  return 0;
  case 5:
    qsm = ossl_quic_channel_get_qsm(xso->conn->ch);
  ossl_quic_stream_map_notify_app_read_reset_recv_part(qsm, xso->stream);
  case 6:
    *err = 375;
  return 0;
  }
}

c_fn static int quic_read_actual(QCTX * ctx, QUIC_STREAM * stream, void * buf, size_t buf_len, size_t * bytes_read, int peek) {
  int is_fin = 0;
  int err;
  int eos;
  QUIC_CONNECTION * qc = ctx->qc;
  if (!quic_validate_for_read(ctx->xso, &err, &eos)) {
    if (eos) {
      ctx->xso->retired_fin = 1;
      return quic_raise_normal_error((ctx), (6));
    } else {
      return quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3043, __func__, (err), (((void *)0)));
    }
  }
  if (peek) {
    if (!ossl_quic_rstream_peek(stream->rstream, buf, buf_len, bytes_read, &is_fin))
      return quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3050, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
  } else {
    if (!ossl_quic_rstream_read(stream->rstream, buf, buf_len, bytes_read, &is_fin))
      return quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3055, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
  }
  if (!peek) {
    if (*bytes_read > 0) {
      OSSL_RTT_INFO rtt_info;
      ossl_statm_get_rtt_info(ossl_quic_channel_get_statm(qc->ch), &rtt_info);
      if (!ossl_quic_rxfc_on_retire(&stream->rxfc, *bytes_read, rtt_info.smoothed_rtt))
        return quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3072, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    }
    if (is_fin && !peek) {
      QUIC_STREAM_MAP * qsm = ossl_quic_channel_get_qsm(ctx->qc->ch);
      ossl_quic_stream_map_notify_totally_read(qsm, ctx->xso->stream);
    }
    if (*bytes_read > 0)
      ossl_quic_stream_map_update_state(ossl_quic_channel_get_qsm(qc->ch), stream);
  }
  if (*bytes_read == 0 && is_fin) {
    ctx->xso->retired_fin = 1;
    return quic_raise_normal_error((ctx), (6));
  }
  return 1;
}

c_fn static int quic_read_again(void * arg) {
  struct quic_read_again_args * args = arg;
  if (!quic_mutation_allowed(args->ctx->qc, 1)) {
    quic_raise_non_normal_error((args->ctx), "ssl/quic/quic_impl.c", 3101, __func__, (207), (((void *)0)));
    return -1;
  }
  if (!quic_read_actual(args->ctx, args->stream, args->buf, args->len, args->bytes_read, args->peek))
    return -1;
  if (*args->bytes_read > 0)
    return 1;
  return 0;
}

c_fn static int quic_read(SSL * s, void * buf, size_t len, size_t * bytes_read, int peek) {
  int ret;
  int res;
  QCTX ctx;
  struct quic_read_again_args args;
  *bytes_read = 0;
  if (!expect_quic_cs(s, &ctx))
    return 0;
  qctx_lock_for_io(&ctx);
  if (quic_do_handshake(&ctx) < 1) {
    ret = 0;
    goto out;
  }
  if (ctx.xso == ((void *)0)) {
    if (!qc_wait_for_default_xso_for_read(&ctx, 0)) {
      ret = 0;
      goto out;
    }
    ctx.xso = ctx.qc->default_xso;
  }
  if (!quic_read_actual(&ctx, ctx.xso->stream, buf, len, bytes_read, peek)) {
    ret = 0;
    goto out;
  }
  if (*bytes_read > 0) {
    if (quic_mutation_allowed(ctx.qc, 0))
      qctx_maybe_autotick(&ctx);
    ret = 1;
  } else
    if (!quic_mutation_allowed(ctx.qc, 0)) {
      ret = quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 3167, __func__, (207), (((void *)0)));
      goto out;
    } else
      if (qctx_blocking(&ctx)) {
        args.ctx = &ctx;
        args.stream = ctx.xso->stream;
        args.buf = buf;
        args.len = len;
        args.bytes_read = bytes_read;
        args.peek = peek;
        res = block_until_pred(&ctx, quic_read_again, &args, 0);
        if (res == 0) {
          ret = quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 3184, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
          goto out;
        } else
          if (res < 0) {
            ret = 0;
            goto out;
          }
        ret = 1;
      } else {
        qctx_maybe_autotick(&ctx);
        if (!quic_read_actual(&ctx, ctx.xso->stream, buf, len, bytes_read, peek)) {
          ret = 0;
          goto out;
        }
        if (*bytes_read > 0)
          ret = 1;
        else
          ret = quic_raise_normal_error((&ctx), (2));
      }
  out:
  qctx_unlock(&ctx);
  return ret;
}

c_fn int ossl_quic_read(SSL * s, void * buf, size_t len, size_t * bytes_read) {
  return quic_read(s, buf, len, bytes_read, 0);
}

c_fn int ossl_quic_peek(SSL * s, void * buf, size_t len, size_t * bytes_read) {
  return quic_read(s, buf, len, bytes_read, 1);
}

c_fn static size_t ossl_quic_pending_int(const SSL * s, int check_channel) {
  QCTX ctx;
  size_t avail = 0;
  if (!expect_quic_cs(s, &ctx))
    return 0;
  qctx_lock(&ctx);
  if (!ctx.qc->started)
    goto out;
  if (ctx.xso == ((void *)0)) {
    if (qc_wait_for_default_xso_for_read(&ctx, 1)) {
      ctx.xso = ctx.qc->default_xso;
    } else {
      quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 3250, __func__, (355), (((void *)0)));
      goto out;
    }
  }
  if (ctx.xso->stream == ((void *)0)) {
    quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 3256, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    goto out;
  }
  if (check_channel)
    avail = ossl_quic_stream_recv_pending(ctx.xso->stream, 1) > 0 || ossl_quic_channel_has_pending(ctx.qc->ch) || ossl_quic_channel_is_term_any(ctx.qc->ch);
  else
    avail = ossl_quic_stream_recv_pending(ctx.xso->stream, 0);
  out:
  qctx_unlock(&ctx);
  return avail;
}

c_fn size_t ossl_quic_pending(const SSL * s) {
  return ossl_quic_pending_int(s, 0);
}

c_fn int ossl_quic_has_pending(const SSL * s) {
  return ossl_quic_pending_int(s, 1) > 0;
}

c_fn int ossl_quic_conn_stream_conclude(SSL * s) {
  QCTX ctx;
  QUIC_STREAM * qs;
  int err;
  int ret;
  if (!expect_quic_with_stream_lock(s, 0, 0, &ctx))
    return 0;
  qs = ctx.xso->stream;
  if (!quic_mutation_allowed(ctx.qc, 1)) {
    ret = quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 3305, __func__, (207), (((void *)0)));
    qctx_unlock(&ctx);
    return ret;
  }
  if (!quic_validate_for_write(ctx.xso, &err)) {
    ret = quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 3311, __func__, (err), (((void *)0)));
    qctx_unlock(&ctx);
    return ret;
  }
  if (ossl_quic_sstream_get_final_size(qs->sstream, ((void *)0))) {
    qctx_unlock(&ctx);
    return 1;
  }
  ossl_quic_sstream_fin(qs->sstream);
  quic_post_write(ctx.xso, 1, 0, 0, qctx_should_autotick(&ctx));
  qctx_unlock(&ctx);
  return 1;
}

c_fn int SSL_inject_net_dgram(SSL * s, const unsigned char * buf, size_t buf_len, const BIO_ADDR * peer, const BIO_ADDR * local) {
  int ret = 0;
  QCTX ctx;
  QUIC_DEMUX * demux;
  QUIC_PORT * port;
  if (!expect_quic_csl(s, &ctx))
    return 0;
  qctx_lock(&ctx);
  port = ossl_quic_obj_get0_port(ctx.obj);
  if (port == ((void *)0)) {
    quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 3349, __func__, ((268 | (2 << 18L))), (((void *)0)));
    goto err;
  }
  demux = ossl_quic_port_get0_demux(port);
  ret = ossl_quic_demux_inject(demux, buf, buf_len, peer, local);
  err:
  qctx_unlock(&ctx);
  return ret;
}

c_fn SSL * ossl_quic_get0_connection(SSL * s) {
  QCTX ctx;
  if (!expect_quic_cs(s, &ctx))
    return ((void *)0);
  return &ctx.qc->obj.ssl;
}

c_fn SSL * ossl_quic_get0_listener(SSL * s) {
  QCTX ctx;
  if (!expect_quic_csl(s, &ctx))
    return ((void *)0);
  return ctx.ql != ((void *)0) ? &ctx.ql->obj.ssl : ((void *)0);
}

c_fn SSL * ossl_quic_get0_domain(SSL * s) {
  QCTX ctx;
  if (!expect_quic_csld(s, &ctx))
    return ((void *)0);
  return ctx.qd != ((void *)0) ? &ctx.qd->obj.ssl : ((void *)0);
}

c_fn int ossl_quic_get_domain_flags(const SSL * ssl, uint64_t * domain_flags) {
  QCTX ctx;
  if (!expect_quic_csld(ssl, &ctx))
    return 0;
  if (domain_flags != ((void *)0))
    *domain_flags = ctx.obj->domain_flags;
  return 1;
}

c_fn int ossl_quic_get_stream_type(SSL * s) {
  QCTX ctx;
  if (!expect_quic_cs(s, &ctx))
    return ((1U << 0) | (1U << 1));
  if (ctx.xso == ((void *)0)) {
    if (ctx.qc->default_xso_created || ctx.qc->default_stream_mode == 0)
      return 0;
    else
      return ((1U << 0) | (1U << 1));
  }
  if (ossl_quic_stream_is_bidi(ctx.xso->stream))
    return ((1U << 0) | (1U << 1));
  if (ossl_quic_stream_is_server_init(ctx.xso->stream) != ctx.qc->as_server)
    return (1U << 0);
  else
    return (1U << 1);
}

c_fn uint64_t ossl_quic_get_stream_id(SSL * s) {
  QCTX ctx;
  uint64_t id;
  if (!expect_quic_with_stream_lock(s, -1, 0, &ctx))
    return (18446744073709551615UL);
  id = ctx.xso->stream->id;
  qctx_unlock(&ctx);
  return id;
}

c_fn int ossl_quic_is_stream_local(SSL * s) {
  QCTX ctx;
  int is_local;
  if (!expect_quic_with_stream_lock(s, -1, 0, &ctx))
    return -1;
  is_local = ossl_quic_stream_is_local_init(ctx.xso->stream);
  qctx_unlock(&ctx);
  return is_local;
}

c_fn int ossl_quic_set_default_stream_mode(SSL * s, uint32_t mode) {
  QCTX ctx;
  if (!expect_quic_conn_only(s, &ctx))
    return 0;
  qctx_lock(&ctx);
  if (ctx.qc->default_xso_created) {
    qctx_unlock(&ctx);
    return quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 3510, __func__, ((257 | ((1 << 18L) | (2 << 18L)))), ("too late to change default stream mode"));
  }
  switch (mode) {
  case 0:
  case 1:
  case 2:
    ctx.qc->default_stream_mode = mode;
  break;
  default:
    qctx_unlock(&ctx);
  return quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 3522, __func__, ((262 | (2 << 18L))), ("bad default stream type"));
  }
  qctx_unlock(&ctx);
  return 1;
}

c_fn static int qc_get_effective_incoming_stream_policy(QUIC_CONNECTION * qc) {
  switch (qc->incoming_stream_policy) {
  case 0:
    if ((qc->default_xso == ((void *)0) && !qc->default_xso_created) || qc->default_stream_mode == 0)
      return 1;
    else
      return 2;
  default:
    return qc->incoming_stream_policy;
  }
}

c_fn static void qc_update_reject_policy(QUIC_CONNECTION * qc) {
  int policy = qc_get_effective_incoming_stream_policy(qc);
  int enable_reject = (policy == 2);
  ossl_quic_channel_set_incoming_stream_auto_reject(qc->ch, enable_reject, qc->incoming_stream_aec);
}

c_fn int ossl_quic_set_incoming_stream_policy(SSL * s, int policy, uint64_t aec) {
  int ret = 1;
  QCTX ctx;
  if (!expect_quic_conn_only(s, &ctx))
    return 0;
  qctx_lock(&ctx);
  switch (policy) {
  case 0:
  case 1:
  case 2:
    ctx.qc->incoming_stream_policy = policy;
  ctx.qc->incoming_stream_aec = aec;
  break;
  default:
    quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 3581, __func__, ((262 | (2 << 18L))), (((void *)0)));
  ret = 0;
  break;
  }
  qc_update_reject_policy(ctx.qc);
  qctx_unlock(&ctx);
  return ret;
}

c_fn static int qc_getset_idle_timeout(QCTX * ctx, uint32_t class_, uint64_t * p_value_out, uint64_t * p_value_in) {
  int ret = 0;
  uint64_t value_out = 0;
  uint64_t value_in;
  qctx_lock(ctx);
  switch (class_) {
  case 1:
    value_out = ctx->is_listener ? ossl_quic_port_get_max_idle_timeout(ctx->ql->port) : ossl_quic_channel_get_max_idle_timeout_request(ctx->qc->ch);
  if (p_value_in != ((void *)0)) {
    value_in = *p_value_in;
    if (value_in > (((uint64_t)1 << 62) - 1)) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3614, __func__, ((262 | (2 << 18L))), (((void *)0)));
      goto err;
    }
    if (ctx->is_listener) {
      ossl_quic_port_set_max_idle_timeout(ctx->ql->port, value_in);
    } else {
      if (!ossl_quic_channel_set_max_idle_timeout_request(ctx->qc->ch, value_in)) {
        quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3623, __func__, (413), (((void *)0)));
        goto err;
      }
    }
  }
  break;
  case 2:
  case 3:
    if (p_value_in != ((void *)0)) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3634, __func__, (416), (((void *)0)));
      goto err;
    }
  if (ctx->is_listener) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3640, __func__, (416), (((void *)0)));
    goto err;
  }
  if (!ossl_quic_channel_is_handshake_complete(ctx->qc->ch)) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3646, __func__, (417), (((void *)0)));
    goto err;
  }
  value_out = (class_ == 3) ? ossl_quic_channel_get_max_idle_timeout_actual(ctx->qc->ch) : ossl_quic_channel_get_max_idle_timeout_peer_request(ctx->qc->ch);
  break;
  default:
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3657, __func__, (415), (((void *)0)));
  goto err;
  }
  ret = 1;
  err:
  qctx_unlock(ctx);
  if (ret && p_value_out != ((void *)0))
    *p_value_out = value_out;
  return ret;
}

c_fn static int qc_getset_max_udp_payload_size(QCTX * ctx, uint32_t class_, uint64_t * p_value_out, uint64_t * p_value_in) {
  int ret = 0;
  uint64_t value_out = 0;
  uint64_t value_in;
  qctx_lock(ctx);
  switch (class_) {
  case 1:
    value_out = ctx->is_listener ? ossl_quic_port_get_max_udp_payload_size(ctx->ql->port) : ossl_quic_channel_get_max_udp_payload_size_request(ctx->qc->ch);
  if (p_value_in != ((void *)0)) {
    value_in = *p_value_in;
    if (value_in > 65527 || value_in < 1200) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3689, __func__, ((262 | (2 << 18L))), (((void *)0)));
      goto err;
    }
    if (ctx->is_listener) {
      ossl_quic_port_set_max_udp_payload_size(ctx->ql->port, value_in);
    } else {
      if (!ossl_quic_channel_set_max_udp_payload_size_request(ctx->qc->ch, value_in)) {
        quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3698, __func__, (413), (((void *)0)));
        goto err;
      }
    }
  }
  break;
  case 2:
    if (p_value_in != ((void *)0)) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3708, __func__, (416), (((void *)0)));
      goto err;
    }
  if (ctx->is_listener) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3714, __func__, (416), (((void *)0)));
    goto err;
  }
  if (!ossl_quic_channel_is_handshake_complete(ctx->qc->ch)) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3720, __func__, (417), (((void *)0)));
    goto err;
  }
  value_out = ossl_quic_channel_get_max_udp_payload_size_peer_request(ctx->qc->ch);
  break;
  default:
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3729, __func__, (415), (((void *)0)));
  goto err;
  }
  ret = 1;
  err:
  qctx_unlock(ctx);
  if (ret && p_value_out != ((void *)0))
    *p_value_out = value_out;
  return ret;
}

c_fn static int qc_getset_max_data(QCTX * ctx, uint32_t class_, uint64_t * p_value_out, uint64_t * p_value_in) {
  int ret = 0;
  uint64_t value_out = 0;
  uint64_t value_in;
  qctx_lock(ctx);
  switch (class_) {
  case 1:
    value_out = ctx->is_listener ? ossl_quic_port_get_init_max_data(ctx->ql->port) : ossl_quic_channel_get_max_data_request(ctx->qc->ch);
  if (p_value_in != ((void *)0)) {
    value_in = *p_value_in;
    if (value_in > (((uint64_t)1 << 62) - 1)) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3761, __func__, ((262 | (2 << 18L))), (((void *)0)));
      goto err;
    }
    if (ctx->is_listener) {
      ossl_quic_port_set_init_max_data(ctx->ql->port, value_in);
    } else {
      if (!ossl_quic_channel_set_max_data_request(ctx->qc->ch, value_in)) {
        quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3770, __func__, (413), (((void *)0)));
        goto err;
      }
    }
  }
  break;
  case 2:
    if (p_value_in != ((void *)0)) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3780, __func__, (416), (((void *)0)));
      goto err;
    }
  if (ctx->is_listener) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3786, __func__, (416), (((void *)0)));
    goto err;
  }
  if (!ossl_quic_channel_is_handshake_complete(ctx->qc->ch)) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3792, __func__, (417), (((void *)0)));
    goto err;
  }
  value_out = ossl_quic_channel_get_max_data_peer_request(ctx->qc->ch);
  break;
  default:
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3801, __func__, (415), (((void *)0)));
  goto err;
  }
  ret = 1;
  err:
  qctx_unlock(ctx);
  if (ret && p_value_out != ((void *)0))
    *p_value_out = value_out;
  return ret;
}

c_fn static int qc_getset_max_stream_data(QCTX * ctx, uint32_t class_, uint64_t * p_value_out, int is_uni, int is_remote, uint64_t * p_value_in) {
  int ret = 0;
  uint64_t value_out = 0;
  uint64_t value_in;
  qctx_lock(ctx);
  switch (class_) {
  case 1:
    value_out = ctx->is_listener ? ossl_quic_port_get_init_max_stream_data(ctx->ql->port, is_uni, is_remote) : ossl_quic_channel_get_max_stream_data_request(ctx->qc->ch, is_uni, is_remote);
  if (p_value_in != ((void *)0)) {
    value_in = *p_value_in;
    if (value_in > (((uint64_t)1 << 62) - 1)) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3833, __func__, ((262 | (2 << 18L))), (((void *)0)));
      goto err;
    }
    if (ctx->is_listener) {
      ossl_quic_port_set_init_max_stream_data(ctx->ql->port, value_in, is_uni, is_remote);
    } else {
      if (!ossl_quic_channel_set_max_stream_data_request(ctx->qc->ch, value_in, is_uni, is_remote)) {
        quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3842, __func__, (413), (((void *)0)));
        goto err;
      }
    }
  }
  break;
  case 2:
    if (p_value_in != ((void *)0)) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3852, __func__, (416), (((void *)0)));
      goto err;
    }
  if (ctx->is_listener) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3858, __func__, (416), (((void *)0)));
    goto err;
  }
  if (!ossl_quic_channel_is_handshake_complete(ctx->qc->ch)) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3864, __func__, (417), (((void *)0)));
    goto err;
  }
  value_out = ossl_quic_channel_get_max_stream_data_peer_request(ctx->qc->ch, is_uni, is_remote);
  break;
  default:
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3873, __func__, (415), (((void *)0)));
  goto err;
  }
  ret = 1;
  err:
  qctx_unlock(ctx);
  if (ret && p_value_out != ((void *)0))
    *p_value_out = value_out;
  return ret;
}

c_fn static int qc_getset_ack_delay_exponent(QCTX * ctx, uint32_t class_, uint64_t * p_value_out, uint64_t * p_value_in) {
  int ret = 0;
  uint64_t value_out = 0;
  uint64_t value_in;
  qctx_lock(ctx);
  switch (class_) {
  case 1:
    value_out = ctx->is_listener ? ossl_quic_port_get_ack_delay_exponent(ctx->ql->port) : ossl_quic_channel_get_ack_delay_exponent_request(ctx->qc->ch);
  if (p_value_in != ((void *)0)) {
    value_in = *p_value_in;
    if (value_in > 20) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3905, __func__, ((262 | (2 << 18L))), (((void *)0)));
      goto err;
    }
    if (ctx->is_listener) {
      ossl_quic_port_set_ack_delay_exponent(ctx->ql->port, value_in);
    } else {
      if (!ossl_quic_channel_set_ack_delay_exponent_request(ctx->qc->ch, value_in)) {
        quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3914, __func__, (413), (((void *)0)));
        goto err;
      }
    }
  }
  break;
  case 2:
    if (p_value_in != ((void *)0)) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3924, __func__, (416), (((void *)0)));
      goto err;
    }
  if (ctx->is_listener) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3930, __func__, (416), (((void *)0)));
    goto err;
  }
  if (!ossl_quic_channel_is_handshake_complete(ctx->qc->ch)) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3936, __func__, (417), (((void *)0)));
    goto err;
  }
  value_out = ossl_quic_channel_get_ack_delay_exponent_peer_request(ctx->qc->ch);
  break;
  default:
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3945, __func__, (415), (((void *)0)));
  goto err;
  }
  ret = 1;
  err:
  qctx_unlock(ctx);
  if (ret && p_value_out != ((void *)0))
    *p_value_out = value_out;
  return ret;
}

c_fn static int qc_getset_max_ack_delay(QCTX * ctx, uint32_t class_, uint64_t * p_value_out, uint64_t * p_value_in) {
  int ret = 0;
  uint64_t value_out = 0;
  uint64_t value_in;
  qctx_lock(ctx);
  switch (class_) {
  case 1:
    value_out = ctx->is_listener ? ossl_quic_port_get_max_ack_delay(ctx->ql->port) : ossl_quic_channel_get_max_ack_delay_request(ctx->qc->ch);
  if (p_value_in != ((void *)0)) {
    value_in = *p_value_in;
    if (value_in > 16383) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3977, __func__, ((262 | (2 << 18L))), (((void *)0)));
      goto err;
    }
    if (ctx->is_listener) {
      ossl_quic_port_set_max_ack_delay(ctx->ql->port, value_in);
    } else {
      if (!ossl_quic_channel_set_max_ack_delay_request(ctx->qc->ch, value_in)) {
        quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3986, __func__, (413), (((void *)0)));
        goto err;
      }
    }
  }
  break;
  case 2:
    if (p_value_in != ((void *)0)) {
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 3996, __func__, (416), (((void *)0)));
      goto err;
    }
  if (ctx->is_listener) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 4002, __func__, (416), (((void *)0)));
    goto err;
  }
  if (!ossl_quic_channel_is_handshake_complete(ctx->qc->ch)) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 4008, __func__, (417), (((void *)0)));
    goto err;
  }
  value_out = ossl_quic_channel_get_max_ack_delay_peer_request(ctx->qc->ch);
  break;
  default:
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 4017, __func__, (415), (((void *)0)));
  goto err;
  }
  ret = 1;
  err:
  qctx_unlock(ctx);
  if (ret && p_value_out != ((void *)0))
    *p_value_out = value_out;
  return ret;
}

c_fn static int qc_getset_max_pending_channels(QCTX * ctx, uint32_t class_, uint64_t * p_value_out, uint64_t * p_value_in) {
  int ret = 0;
  uint64_t value_out = 0;
  qctx_lock(ctx);
  if (class_ == 0 && ctx->is_listener) {
    value_out = ossl_quic_port_get_max_pending_channels(ctx->ql->port);
    if (p_value_in != ((void *)0))
      ossl_quic_port_set_max_pending_channels(ctx->ql->port, *p_value_in);
    ret = 1;
  } else {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 4045, __func__, (415), (((void *)0)));
    ret = 0;
  }
  qctx_unlock(ctx);
  if (ret && p_value_out != ((void *)0))
    *p_value_out = value_out;
  return ret;
}

c_fn static int qc_get_stream_avail(QCTX * ctx, uint32_t class_, int is_uni, int is_remote, uint64_t * value) {
  int ret = 0;
  if (class_ != 0) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 4066, __func__, (415), (((void *)0)));
    return 0;
  }
  qctx_lock(ctx);
  *value = is_remote ? ossl_quic_channel_get_remote_stream_count_avail(ctx->qc->ch, is_uni) : ossl_quic_channel_get_local_stream_count_avail(ctx->qc->ch, is_uni);
  ret = 1;
  qctx_unlock(ctx);
  return ret;
}

c_fn static int qctx_should_autotick(QCTX * ctx) {
  int event_handling_mode;
  QUIC_OBJ * obj = ctx->obj;
  for (; (event_handling_mode = obj->event_handling_mode) == 0 && obj->parent_obj != ((void *)0); obj = obj->parent_obj)
    ;
  return event_handling_mode != 2;
}

c_fn static void qctx_maybe_autotick(QCTX * ctx) {
  if (!qctx_should_autotick(ctx))
    return;
  ossl_quic_reactor_tick(ossl_quic_obj_get0_reactor(ctx->obj), 0);
}

c_fn static int qc_getset_event_handling(QCTX * ctx, uint32_t class_, uint64_t * p_value_out, uint64_t * p_value_in) {
  int ret = 0;
  uint64_t value_out = 0;
  qctx_lock(ctx);
  if (class_ != 0) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 4116, __func__, (415), (((void *)0)));
    goto err;
  }
  if (p_value_in != ((void *)0)) {
    switch (*p_value_in) {
    case 0:
    case 1:
    case 2:
      break;
    default:
      quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 4128, __func__, ((262 | (2 << 18L))), (((void *)0)));
    goto err;
    }
    value_out = *p_value_in;
    ctx->obj->event_handling_mode = (int)value_out;
  } else {
    value_out = ctx->obj->event_handling_mode;
  }
  ret = 1;
  err:
  qctx_unlock(ctx);
  if (ret && p_value_out != ((void *)0))
    *p_value_out = value_out;
  return ret;
}

c_fn static int qc_get_stream_write_buf_stat(QCTX * ctx, uint32_t class_, uint64_t * p_value_out, size_t (*getter)(QUIC_SSTREAM *)) {
  int ret = 0;
  size_t value = 0;
  qctx_lock(ctx);
  if (class_ != 0) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 4159, __func__, (415), (((void *)0)));
    goto err;
  }
  if (ctx->xso == ((void *)0)) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 4164, __func__, (355), (((void *)0)));
    goto err;
  }
  if (!ossl_quic_stream_has_send(ctx->xso->stream)) {
    quic_raise_non_normal_error((ctx), "ssl/quic/quic_impl.c", 4169, __func__, (366), (((void *)0)));
    goto err;
  }
  if (ossl_quic_stream_has_send_buffer(ctx->xso->stream))
    value = getter(ctx->xso->stream->sstream);
  ret = 1;
  err:
  qctx_unlock(ctx);
  *p_value_out = (uint64_t)value;
  return ret;
}

c_fn static int expect_quic_for_value(SSL * s, QCTX * ctx, uint32_t id) {
  switch (id) {
  case 6:
  case 7:
  case 8:
  case 9:
    return expect_quic_cs(s, ctx);
  case 5:
  case 10:
  case 11:
  case 12:
  case 13:
  case 14:
  case 15:
  case 16:
    return expect_quic_cl(s, ctx);
  default:
    return expect_quic_conn_only(s, ctx);
  }
}

c_fn int ossl_quic_get_value_uint(SSL * s, uint32_t class_, uint32_t id, uint64_t * value) {
  QCTX ctx;
  if (!expect_quic_for_value(s, &ctx, id))
    return 0;
  if (value == ((void *)0))
    return quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 4217, __func__, ((262 | (2 << 18L))), (((void *)0)));
  switch (id) {
  case 5:
    return qc_getset_idle_timeout(&ctx, class_, value, ((void *)0));
  case 10:
    return qc_getset_max_udp_payload_size(&ctx, class_, value, ((void *)0));
  case 11:
    return qc_getset_max_data(&ctx, class_, value, ((void *)0));
  case 12:
    return qc_getset_max_stream_data(&ctx, class_, value, 0, 0, ((void *)0));
  case 13:
    return qc_getset_max_stream_data(&ctx, class_, value, 1, 1, ((void *)0));
  case 14:
    return qc_getset_ack_delay_exponent(&ctx, class_, value, ((void *)0));
  case 15:
    return qc_getset_max_ack_delay(&ctx, class_, value, ((void *)0));
  case 16:
    return qc_getset_max_pending_channels(&ctx, class_, value, ((void *)0));
  case 1:
    return qc_get_stream_avail(&ctx, class_, 0, 0, value);
  case 2:
    return qc_get_stream_avail(&ctx, class_, 0, 1, value);
  case 3:
    return qc_get_stream_avail(&ctx, class_, 1, 0, value);
  case 4:
    return qc_get_stream_avail(&ctx, class_, 1, 1, value);
  case 6:
    return qc_getset_event_handling(&ctx, class_, value, ((void *)0));
  case 7:
    return qc_get_stream_write_buf_stat(&ctx, class_, value, ossl_quic_sstream_get_buffer_size);
  case 8:
    return qc_get_stream_write_buf_stat(&ctx, class_, value, ossl_quic_sstream_get_buffer_used);
  case 9:
    return qc_get_stream_write_buf_stat(&ctx, class_, value, ossl_quic_sstream_get_buffer_avail);
  default:
    return quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 4261, __func__, (414), (((void *)0)));
  }
  return 1;
}

c_fn int ossl_quic_set_value_uint(SSL * s, uint32_t class_, uint32_t id, uint64_t value) {
  QCTX ctx;
  if (!expect_quic_for_value(s, &ctx, id))
    return 0;
  switch (id) {
  case 6:
    return qc_getset_event_handling(&ctx, class_, ((void *)0), &value);
  case 5:
    return qc_getset_idle_timeout(&ctx, class_, ((void *)0), &value);
  case 10:
    return qc_getset_max_udp_payload_size(&ctx, class_, ((void *)0), &value);
  case 11:
    return qc_getset_max_data(&ctx, class_, ((void *)0), &value);
  case 12:
    return qc_getset_max_stream_data(&ctx, class_, ((void *)0), 0, 0, &value);
  case 13:
    return qc_getset_max_stream_data(&ctx, class_, ((void *)0), 1, 1, &value);
  case 14:
    return qc_getset_ack_delay_exponent(&ctx, class_, ((void *)0), &value);
  case 15:
    return qc_getset_max_ack_delay(&ctx, class_, ((void *)0), &value);
  case 16:
    return qc_getset_max_pending_channels(&ctx, class_, ((void *)0), &value);
  default:
    return quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 4299, __func__, (414), (((void *)0)));
  }
  return 1;
}

c_struct wait_for_incoming_stream_args {
  QCTX * ctx;
  QUIC_STREAM * qs;
};

c_fn static int wait_for_incoming_stream(void * arg) {
  struct wait_for_incoming_stream_args * args = arg;
  QUIC_CONNECTION * qc = args->ctx->qc;
  QUIC_STREAM_MAP * qsm = ossl_quic_channel_get_qsm(qc->ch);
  if (!quic_mutation_allowed(qc, 1)) {
    quic_raise_non_normal_error((args->ctx), "ssl/quic/quic_impl.c", 4323, __func__, (207), (((void *)0)));
    return -1;
  }
  args->qs = ossl_quic_stream_map_peek_accept_queue(qsm);
  if (args->qs != ((void *)0))
    return 1;
  return 0;
}

c_fn SSL * ossl_quic_accept_stream(SSL * s, uint64_t flags) {
  QCTX ctx;
  int ret;
  SSL * new_s = ((void *)0);
  QUIC_STREAM_MAP * qsm;
  QUIC_STREAM * qs;
  QUIC_XSO * xso;
  OSSL_RTT_INFO rtt_info;
  if (!expect_quic_conn_only(s, &ctx))
    return ((void *)0);
  qctx_lock(&ctx);
  if (qc_get_effective_incoming_stream_policy(ctx.qc) == 2) {
    quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 4352, __func__, ((257 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    goto out;
  }
  qsm = ossl_quic_channel_get_qsm(ctx.qc->ch);
  if ((flags & (1U << 1)) && !(flags & (1U << 2))) {
    qs = ossl_quic_stream_map_find_in_accept_queue(qsm, 1);
  } else
    if ((flags & (1U << 2)) && !(flags & (1U << 1))) {
      qs = ossl_quic_stream_map_find_in_accept_queue(qsm, 0);
    } else {
      qs = ossl_quic_stream_map_peek_accept_queue(qsm);
    }
  if (qs == ((void *)0)) {
    if (qctx_blocking(&ctx) && (flags & (1U << 0)) == 0) {
      struct wait_for_incoming_stream_args args;
      args.ctx = &ctx;
      args.qs = ((void *)0);
      ret = block_until_pred(&ctx, wait_for_incoming_stream, &args, 0);
      if (ret == 0) {
        quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 4377, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
        goto out;
      } else
        if (ret < 0 || args.qs == ((void *)0)) {
          goto out;
        }
      qs = args.qs;
    } else {
      goto out;
    }
  }
  xso = create_xso_from_stream(ctx.qc, qs);
  if (xso == ((void *)0))
    goto out;
  ossl_statm_get_rtt_info(ossl_quic_channel_get_statm(ctx.qc->ch), &rtt_info);
  ossl_quic_stream_map_remove_from_accept_queue(qsm, qs, rtt_info.smoothed_rtt);
  new_s = &xso->obj.ssl;
  qc_touch_default_xso(ctx.qc);
  out:
  qctx_unlock(&ctx);
  return new_s;
}

c_fn size_t ossl_quic_get_accept_stream_queue_len(SSL * s) {
  QCTX ctx;
  size_t v;
  if (!expect_quic_conn_only(s, &ctx))
    return 0;
  qctx_lock(&ctx);
  v = ossl_quic_stream_map_get_total_accept_queue_len(ossl_quic_channel_get_qsm(ctx.qc->ch));
  qctx_unlock(&ctx);
  return v;
}

c_fn int ossl_quic_stream_reset(SSL * ssl, const SSL_STREAM_RESET_ARGS * args, size_t args_len) {
  QCTX ctx;
  QUIC_STREAM_MAP * qsm;
  QUIC_STREAM * qs;
  uint64_t error_code;
  int ok;
  int err;
  if (!expect_quic_with_stream_lock(ssl, 0, 0, &ctx))
    return 0;
  qsm = ossl_quic_channel_get_qsm(ctx.qc->ch);
  qs = ctx.xso->stream;
  error_code = (args != ((void *)0) ? args->quic_error_code : 0);
  if (!quic_validate_for_write(ctx.xso, &err)) {
    ok = quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 4449, __func__, (err), (((void *)0)));
    goto err;
  }
  ok = ossl_quic_stream_map_reset_stream_send_part(qsm, qs, error_code);
  if (ok)
    ctx.xso->requested_reset = 1;
  err:
  qctx_unlock(&ctx);
  return ok;
}

c_fn static void quic_classify_stream(QUIC_CONNECTION * qc, QUIC_STREAM * qs, int is_write, int * state, uint64_t * app_error_code) {
  int local_init;
  uint64_t scratch_pad;
  local_init = (ossl_quic_stream_is_server_init(qs) == qc->as_server);
  if (app_error_code != ((void *)0))
    *app_error_code = (18446744073709551615UL);
  else
    app_error_code = &scratch_pad;
  if (!ossl_quic_stream_is_bidi(qs) && local_init != is_write) {
    *state = 2;
  } else
    if (ossl_quic_channel_is_term_any(qc->ch)) {
      *state = 6;
    } else
      if (!is_write && qs->recv_state == 4) {
        *state = 3;
      } else
        if ((!is_write && qs->stop_sending) || (is_write && ossl_quic_stream_send_is_reset(qs))) {
          *state = 4;
          *app_error_code = !is_write ? qs->stop_sending_aec : qs->reset_stream_aec;
        } else
          if ((!is_write && ossl_quic_stream_recv_is_reset(qs)) || (is_write && qs->peer_stop_sending)) {
            *state = 5;
            *app_error_code = !is_write ? qs->peer_reset_stream_aec : qs->peer_stop_sending_aec;
          } else
            if (is_write && qs->have_final_size) {
              *state = 3;
            } else {
              *state = 1;
            }
}

c_fn static int quic_get_stream_state(SSL * ssl, int is_write) {
  QCTX ctx;
  int state;
  if (!expect_quic_with_stream_lock(ssl, -1, 0, &ctx))
    return 0;
  quic_classify_stream(ctx.qc, ctx.xso->stream, is_write, &state, ((void *)0));
  qctx_unlock(&ctx);
  return state;
}

c_fn int ossl_quic_get_stream_read_state(SSL * ssl) {
  return quic_get_stream_state(ssl, 0);
}

c_fn int ossl_quic_get_stream_write_state(SSL * ssl) {
  return quic_get_stream_state(ssl, 1);
}

c_fn static int quic_get_stream_error_code(SSL * ssl, int is_write, uint64_t * app_error_code) {
  QCTX ctx;
  int state;
  if (!expect_quic_with_stream_lock(ssl, -1, 0, &ctx))
    return -1;
  quic_classify_stream(ctx.qc, ctx.xso->stream, is_write, &state, app_error_code);
  qctx_unlock(&ctx);
  switch (state) {
  case 3:
    return 0;
  case 4:
  case 5:
    return 1;
  default:
    return -1;
  }
}

c_fn int ossl_quic_get_stream_read_error_code(SSL * ssl, uint64_t * app_error_code) {
  return quic_get_stream_error_code(ssl, 0, app_error_code);
}

c_fn int ossl_quic_get_stream_write_error_code(SSL * ssl, uint64_t * app_error_code) {
  return quic_get_stream_error_code(ssl, 1, app_error_code);
}

c_fn int ossl_quic_set_write_buffer_size(SSL * ssl, size_t size) {
  int ret = 0;
  QCTX ctx;
  if (!expect_quic_with_stream_lock(ssl, -1, 0, &ctx))
    return 0;
  if (!ossl_quic_stream_has_send(ctx.xso->stream)) {
    quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 4608, __func__, ((257 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    goto out;
  }
  if (!ossl_quic_stream_has_send_buffer(ctx.xso->stream)) {
    ret = 1;
    goto out;
  }
  if (!ossl_quic_sstream_set_buffer_size(ctx.xso->stream->sstream, size)) {
    quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 4622, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    goto out;
  }
  ret = 1;
  out:
  qctx_unlock(&ctx);
  return ret;
}

c_fn int ossl_quic_get_conn_close_info(SSL * ssl, SSL_CONN_CLOSE_INFO * info, size_t info_len) {
  QCTX ctx;
  const QUIC_TERMINATE_CAUSE * tc;
  int ret = 0;
  if (!expect_quic_conn_only(ssl, &ctx))
    return -1;
  qctx_lock(&ctx);
  tc = ossl_quic_channel_get_terminate_cause(ctx.qc->ch);
  if (tc == ((void *)0))
    goto out;
  info->error_code = tc->error_code;
  info->frame_type = tc->frame_type;
  info->reason = tc->reason;
  info->reason_len = tc->reason_len;
  info->flags = 0;
  if (!tc->remote)
    info->flags |= (1U << 0);
  if (!tc->app)
    info->flags |= (1U << 1);
  ret = 1;
  out:
  qctx_unlock(&ctx);
  return ret;
}

c_fn int ossl_quic_key_update(SSL * ssl, int update_type) {
  QCTX ctx;
  if (!expect_quic_conn_only(ssl, &ctx))
    return 0;
  switch (update_type) {
  case 0:
  case 1:
    break;
  default:
    quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 4691, __func__, ((262 | (2 << 18L))), (((void *)0)));
  return 0;
  }
  qctx_lock(&ctx);
  if (!ossl_quic_channel_trigger_txku(ctx.qc->ch)) {
    quic_raise_non_normal_error((&ctx), "ssl/quic/quic_impl.c", 4699, __func__, (132), (((void *)0)));
    qctx_unlock(&ctx);
    return 0;
  }
  qctx_unlock(&ctx);
  return 1;
}

c_fn int ossl_quic_get_key_update_type(const SSL * s) {
  return -1;
}

c_fn static SSL * alloc_port_user_ssl(QUIC_CHANNEL * ch, QUIC_LISTENER * ql) {
  QUIC_CONNECTION * qc = create_qc_from_incoming_conn(ql, ch);
  return (qc == ((void *)0)) ? ((void *)0) : &qc->obj.ssl;
}

c_fn SSL * ossl_quic_new_listener(SSL_CTX * ctx, uint64_t flags) {
  QUIC_LISTENER * ql = ((void *)0);
  QUIC_ENGINE_ARGS engine_args = { 0 };
  QUIC_PORT_ARGS port_args = { 0 };
  if ((ql = CRYPTO_zalloc((sizeof((*ql))), "ssl/quic/quic_impl.c", 4761)) == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 4762, __func__, ((15 | (2 << 18L))), (((void *)0)));
    return ((void *)0);
  }
  if ((ql->mutex = ossl_crypto_mutex_new()) == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 4768, __func__, ((15 | (2 << 18L))), (((void *)0)));
    goto err;
  }
  engine_args.libctx = ctx->libctx;
  engine_args.propq = ctx->propq;
  engine_args.mutex = ql->mutex;
  if (need_notifier_for_domain_flags(ctx->domain_flags))
    engine_args.reactor_flags |= (1U << 0);
  if ((ql->engine = ossl_quic_engine_new(&engine_args)) == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 4783, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    goto err;
  }
  port_args.channel_ctx = ctx;
  port_args.is_multi_conn = 1;
  port_args.get_conn_user_ssl = alloc_port_user_ssl;
  port_args.ql = ql;
  if ((flags & (1UL << 1)) == 0)
    port_args.do_addr_validation = 1;
  ql->port = ossl_quic_engine_create_port(ql->engine, &port_args);
  if (ql->port == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 4795, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    goto err;
  }
  ossl_quic_port_set_allow_incoming(ql->port, 1);
  if (!ossl_quic_obj_init(&ql->obj, ctx, 130, ((void *)0), ql->engine, ql->port))
    goto err;
  return &ql->obj.ssl;
  err:
  ossl_quic_port_free(ql->port);
  ossl_quic_engine_free(ql->engine);
  ossl_crypto_mutex_free(&ql->mutex);
  CRYPTO_free(ql, "ssl/quic/quic_impl.c", 4817);
  return ((void *)0);
}

c_fn SSL * ossl_quic_new_listener_from(SSL * ssl, uint64_t flags) {
  QCTX ctx;
  QUIC_LISTENER * ql = ((void *)0);
  QUIC_PORT_ARGS port_args = { 0 };
  if (!expect_quic_domain(ssl, &ctx))
    return ((void *)0);
  if (!SSL_up_ref(&ctx.qd->obj.ssl))
    return ((void *)0);
  qctx_lock(&ctx);
  if ((ql = CRYPTO_zalloc((sizeof((*ql))), "ssl/quic/quic_impl.c", 4839)) == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 4840, __func__, ((15 | (2 << 18L))), (((void *)0)));
    goto err;
  }
  port_args.channel_ctx = ssl->ctx;
  port_args.is_multi_conn = 1;
  port_args.get_conn_user_ssl = alloc_port_user_ssl;
  port_args.ql = ql;
  if ((flags & (1UL << 1)) == 0)
    port_args.do_addr_validation = 1;
  ql->port = ossl_quic_engine_create_port(ctx.qd->engine, &port_args);
  if (ql->port == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 4852, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    goto err;
  }
  ql->domain = ctx.qd;
  ql->engine = ctx.qd->engine;
  ql->mutex = ctx.qd->mutex;
  ossl_quic_port_set_allow_incoming(ql->port, 1);
  if (!ossl_quic_obj_init(&ql->obj, ssl->ctx, 130, &ctx.qd->obj.ssl, ((void *)0), ql->port))
    goto err;
  qctx_unlock(&ctx);
  return &ql->obj.ssl;
  err:
  if (ql != ((void *)0))
    ossl_quic_port_free(ql->port);
  CRYPTO_free(ql, "ssl/quic/quic_impl.c", 4885);
  qctx_unlock(&ctx);
  SSL_free(&ctx.qd->obj.ssl);
  return ((void *)0);
}

c_fn SSL * ossl_quic_new_from_listener(SSL * ssl, uint64_t flags) {
  QCTX ctx;
  QUIC_CONNECTION * qc = ((void *)0);
  QUIC_LISTENER * ql;
  SSL_CONNECTION * sc = ((void *)0);
  if (flags != 0)
    return ((void *)0);
  if (!expect_quic_listener(ssl, &ctx))
    return ((void *)0);
  if (!SSL_up_ref(&ctx.ql->obj.ssl))
    return ((void *)0);
  qctx_lock(&ctx);
  ql = ctx.ql;
  if (ssl->ctx->tokencache == ((void *)0))
    if ((ssl->ctx->tokencache = ossl_quic_new_token_store()) == ((void *)0))
      goto err;
  if ((qc = CRYPTO_zalloc((sizeof((*qc))), "ssl/quic/quic_impl.c", 4935)) == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 4936, __func__, ((15 | (2 << 18L))), (((void *)0)));
    goto err;
  }
  qc->listener = ql;
  qc->engine = ql->engine;
  qc->port = ql->port;
  qc->mutex = ql->mutex;
  qc->is_thread_assisted = ((ql->obj.domain_flags & (1U << 2)) != 0);
  qc->tls = ossl_ssl_connection_new_int(ql->obj.ssl.ctx, &qc->obj.ssl, TLS_method());
  if (qc->tls == ((void *)0) || (sc = ((qc->tls) == ((void *)0) ? ((void *)0) : ((qc->tls)->type == 0 ? (SSL_CONNECTION *)(qc->tls) : (((((qc->tls)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(qc->tls)) : ((void *)0))))) == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 4961, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    goto err;
  }
  sc->s3.flags |= 8192 | 16384;
  qc->default_ssl_options = (((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)22) | ((uint64_t)1 << (uint64_t)9) | ((uint64_t)1 << (uint64_t)32) | ((uint64_t)1 << (uint64_t)33) | ((uint64_t)1 << (uint64_t)21) | ((uint64_t)1 << (uint64_t)12) | ((uint64_t)1 << (uint64_t)14) | ((uint64_t)1 << (uint64_t)24)) | ((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)1)));
  qc->last_error = 0;
  qc->ch = ossl_quic_port_create_outgoing(qc->port, qc->tls);
  if (qc->ch == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 4976, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    goto err;
  }
  ossl_quic_channel_set_msg_callback(qc->ch, ql->obj.ssl.ctx->msg_callback, &qc->obj.ssl);
  ossl_quic_channel_set_msg_callback_arg(qc->ch, ql->obj.ssl.ctx->msg_callback_arg);
  if (!ossl_quic_obj_init(&qc->obj, ql->obj.ssl.ctx, 128, &ql->obj.ssl, ((void *)0), ((void *)0))) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 4992, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    goto err;
  }
  qc->default_stream_mode = 1;
  qc->default_ssl_mode = qc->obj.ssl.ctx->mode;
  qc->default_ssl_options = qc->obj.ssl.ctx->options & (((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)22) | ((uint64_t)1 << (uint64_t)9) | ((uint64_t)1 << (uint64_t)32) | ((uint64_t)1 << (uint64_t)33) | ((uint64_t)1 << (uint64_t)21) | ((uint64_t)1 << (uint64_t)12) | ((uint64_t)1 << (uint64_t)14) | ((uint64_t)1 << (uint64_t)24)) | ((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)1)));
  qc->incoming_stream_policy = 0;
  qc->last_error = 0;
  qc_update_reject_policy(qc);
  qctx_unlock(&ctx);
  return &qc->obj.ssl;
  err:
  if (qc != ((void *)0)) {
    qc_cleanup(qc, 0);
    CRYPTO_free(qc, "ssl/quic/quic_impl.c", 5012);
  }
  qctx_unlock(&ctx);
  SSL_free(&ctx.ql->obj.ssl);
  return ((void *)0);
}

c_fn static int ql_listen(QUIC_LISTENER * ql) {
  if (ql->listening)
    return 1;
  ossl_quic_port_set_allow_incoming(ql->port, 1);
  ql->listening = 1;
  return 1;
}

c_fn int ossl_quic_listen(SSL * ssl) {
  QCTX ctx;
  int ret;
  if (!expect_quic_listener(ssl, &ctx))
    return 0;
  qctx_lock_for_io(&ctx);
  ret = ql_listen(ctx.ql);
  qctx_unlock(&ctx);
  return ret;
}

c_fn int ossl_quic_peeloff_conn(SSL * listener, SSL * new_conn) {
  QCTX lctx;
  QCTX cctx;
  QUIC_CHANNEL * new_ch;
  QUIC_CHANNEL * old_ch;
  QUIC_CHANNEL * popped_ch;
  QUIC_PORT * old_port;
  QUIC_ENGINE * old_engine;
  CRYPTO_MUTEX * old_mutex = ((void *)0);
  QUIC_CONNECTION * qc = ((void *)0);
  QUIC_LISTENER * ql = ((void *)0);
  SSL * tls = ((void *)0);
  SSL_CONNECTION * tls_conn = ((void *)0);
  int ret = 0;
  if (!expect_quic_listener(listener, &lctx))
    return -1;
  if (!expect_quic_c(new_conn, &cctx))
    return -1;
  if (cctx.qc->is_thread_assisted) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 5078, __func__, ((262 | (2 << 18L))), ("SSL_listen_ex requires new_conn without thread assistance"));
    return -1;
  }
  if (cctx.qc->started || cctx.qc->shutting_down || cctx.qc->num_xso != 0 || cctx.qc->default_xso_created || cctx.qc->listener != ((void *)0) || ossl_quic_port_get_net_rbio(cctx.qc->port) != ((void *)0) || ossl_quic_port_get_net_wbio(cctx.qc->port) != ((void *)0) || ossl_quic_channel_is_active(cctx.qc->ch) || ossl_quic_channel_is_term_any(cctx.qc->ch) || !cctx.obj->is_event_leader || !cctx.obj->is_port_leader || cctx.obj->parent_obj != ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 5095, __func__, ((262 | (2 << 18L))), ("SSL_listen_ex requires a fresh connection created by SSL_new()"));
    return -1;
  }
  qctx_lock_for_io(&lctx);
  if (!ossl_quic_port_test_and_set_peeloff(lctx.ql->port, -1)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 5103, __func__, ((257 | ((1 << 18L) | (2 << 18L)))), ("This listener is using SSL_accept_connection"));
    ret = -1;
    goto out;
  }
  new_ch = ossl_quic_port_peek_incoming(lctx.ql->port);
  if (new_ch == ((void *)0))
    goto out;
  qc = cctx.qc;
  ql = lctx.ql;
  tls = ossl_ssl_connection_new_int(ossl_quic_port_get_channel_ctx(ql->port), new_conn, TLS_method());
  if (tls == ((void *)0)) {
    ret = -1;
    goto out;
  }
  tls_conn = ((tls) == ((void *)0) ? ((void *)0) : ((tls)->type == 0 ? (SSL_CONNECTION *)(tls) : (((((tls)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(tls)) : ((void *)0))));
  if (tls_conn == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 5126, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    SSL_free(tls);
    ret = -1;
    goto out;
  }
  tls_conn->s3.flags |= 8192 | 16384;
  tls_conn->options &= ((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)22) | ((uint64_t)1 << (uint64_t)9) | ((uint64_t)1 << (uint64_t)32) | ((uint64_t)1 << (uint64_t)33) | ((uint64_t)1 << (uint64_t)21) | ((uint64_t)1 << (uint64_t)12) | ((uint64_t)1 << (uint64_t)14) | ((uint64_t)1 << (uint64_t)24));
  tls_conn->pha_enabled = 0;
  if (!SSL_up_ref(&ql->obj.ssl)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 5138, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    SSL_free(tls);
    ret = -1;
    goto out;
  }
  if (!ossl_quic_channel_set0_tls(new_ch, tls)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 5146, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    SSL_free(tls);
    SSL_free(&ql->obj.ssl);
    ret = -1;
    goto out;
  }
  ossl_quic_channel_set_msg_callback(new_ch, ql->obj.ssl.ctx->msg_callback, new_conn);
  ossl_quic_channel_set_msg_callback_arg(new_ch, ql->obj.ssl.ctx->msg_callback_arg);
  popped_ch = ossl_quic_port_pop_incoming(ql->port);
  ((void)(0));
  (void)popped_ch;
  old_ch = qc->ch;
  old_port = qc->port;
  old_engine = qc->engine;
  old_mutex = qc->mutex;
  qc->listener = ql;
  qc->engine = ql->engine;
  qc->port = ql->port;
  qc->pending = 0;
  ossl_quic_obj_reparent(&qc->obj, &ql->obj);
  ossl_quic_channel_free(old_ch);
  quic_unref_port_bios(old_port);
  ossl_quic_port_free(old_port);
  ossl_quic_engine_free(old_engine);
  qc->mutex = ql->mutex;
  ossl_crypto_mutex_free(&old_mutex);
  qc->ch = new_ch;
  SSL_free(qc->tls);
  qc->tls = tls;
  ossl_quic_channel_get_peer_addr(new_ch, &qc->init_peer_addr);
  qc->started = 1;
  qc->as_server = 1;
  qc->as_server_state = 1;
  qc->default_stream_mode = 1;
  qc->default_ssl_mode = ql->obj.ssl.ctx->mode;
  qc->default_ssl_options = ql->obj.ssl.ctx->options & (((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)22) | ((uint64_t)1 << (uint64_t)9) | ((uint64_t)1 << (uint64_t)32) | ((uint64_t)1 << (uint64_t)33) | ((uint64_t)1 << (uint64_t)21) | ((uint64_t)1 << (uint64_t)12) | ((uint64_t)1 << (uint64_t)14) | ((uint64_t)1 << (uint64_t)24)) | ((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)1)));
  qc->incoming_stream_policy = 0;
  qc->incoming_stream_aec = 0;
  qc->last_error = 0;
  ossl_quic_obj_set_blocking_mode(&qc->obj, QUIC_BLOCKING_MODE_INHERIT);
  qc->obj.event_handling_mode = 0;
  qc_update_reject_policy(qc);
  ret = 1;
  out:
  qctx_unlock(&lctx);
  return ret;
}

c_fn static int quic_accept_connection_wait(void * arg) {
  QUIC_PORT * port = arg;
  if (!ossl_quic_port_is_running(port))
    return -1;
  if (ossl_quic_port_have_incoming(port))
    return 1;
  return 0;
}

c_fn SSL * ossl_quic_accept_connection(SSL * ssl, uint64_t flags) {
  int ret;
  QCTX ctx;
  SSL * conn_ssl = ((void *)0);
  SSL * conn_ssl_tmp = ((void *)0);
  SSL_CONNECTION * conn = ((void *)0);
  QUIC_CHANNEL * new_ch = ((void *)0);
  QUIC_CONNECTION * qc = ((void *)0);
  int no_block = ((flags & (1UL << 0)) != 0);
  if (!expect_quic_listener(ssl, &ctx))
    return ((void *)0);
  qctx_lock_for_io(&ctx);
  if (!ql_listen(ctx.ql))
    goto out;
  if (!ossl_quic_port_test_and_set_peeloff(ctx.ql->port, 1)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 5255, __func__, ((257 | ((1 << 18L) | (2 << 18L)))), ("This listener is using SSL_listen_ex"));
    goto out;
  }
  new_ch = ossl_quic_port_pop_incoming(ctx.ql->port);
  if (new_ch == ((void *)0) && ossl_quic_port_is_running(ctx.ql->port)) {
    if (!no_block && qctx_blocking(&ctx)) {
      ret = block_until_pred(&ctx, quic_accept_connection_wait, ctx.ql->port, 0);
      if (ret < 1)
        goto out;
    } else {
      qctx_maybe_autotick(&ctx);
    }
    if (!ossl_quic_port_is_running(ctx.ql->port))
      goto out;
    new_ch = ossl_quic_port_pop_incoming(ctx.ql->port);
  }
  if (new_ch == ((void *)0) && ossl_quic_port_is_running(ctx.ql->port)) {
    ossl_quic_reactor_tick(ossl_quic_engine_get0_reactor(ctx.ql->engine), 0);
    new_ch = ossl_quic_port_pop_incoming(ctx.ql->port);
  }
  if (new_ch == ((void *)0))
    goto out;
  if (!__builtin_expect(!!(((conn_ssl_tmp = ossl_quic_channel_get0_tls(new_ch)) != ((void *)0)) != 0), 1) || !__builtin_expect(!!(((conn = ((conn_ssl_tmp) == ((void *)0) ? ((void *)0) : ((conn_ssl_tmp)->type == 0 ? (SSL_CONNECTION *)(conn_ssl_tmp) : (((((conn_ssl_tmp)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(conn_ssl_tmp)) : ((void *)0))))) != ((void *)0)) != 0), 1) || !__builtin_expect(!!(((conn_ssl_tmp = ((conn)->user_ssl)) != ((void *)0)) != 0), 1))
    goto out;
  qc = (QUIC_CONNECTION *)conn_ssl_tmp;
  if (SSL_up_ref(&ctx.ql->obj.ssl)) {
    qc->listener = ctx.ql;
    conn_ssl = conn_ssl_tmp;
    conn_ssl_tmp = ((void *)0);
    qc->pending = 0;
  }
  out:
  qctx_unlock(&ctx);
  SSL_free(conn_ssl_tmp);
  return conn_ssl;
}

c_fn static QUIC_CONNECTION * create_qc_from_incoming_conn(QUIC_LISTENER * ql, QUIC_CHANNEL * ch) {
  QUIC_CONNECTION * qc = ((void *)0);
  if ((qc = CRYPTO_zalloc((sizeof((*qc))), "ssl/quic/quic_impl.c", 5336)) == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 5337, __func__, ((15 | (2 << 18L))), (((void *)0)));
    goto err;
  }
  if (!ossl_quic_obj_init(&qc->obj, ql->obj.ssl.ctx, 128, &ql->obj.ssl, ((void *)0), ((void *)0))) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 5344, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    goto err;
  }
  qc->pending = 1;
  qc->engine = ql->engine;
  qc->port = ql->port;
  qc->ch = ch;
  qc->mutex = ql->mutex;
  qc->started = 1;
  qc->as_server = 1;
  qc->as_server_state = 1;
  qc->default_stream_mode = 1;
  qc->default_ssl_options = ql->obj.ssl.ctx->options & (((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)22) | ((uint64_t)1 << (uint64_t)9) | ((uint64_t)1 << (uint64_t)32) | ((uint64_t)1 << (uint64_t)33) | ((uint64_t)1 << (uint64_t)21) | ((uint64_t)1 << (uint64_t)12) | ((uint64_t)1 << (uint64_t)14) | ((uint64_t)1 << (uint64_t)24)) | ((0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0) | (((uint64_t)1 << (uint64_t)31) | ((uint64_t)1 << (uint64_t)11) | ((uint64_t)1 << (uint64_t)8) | ((uint64_t)1 << (uint64_t)18) | ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)28) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)26) | ((uint64_t)1 << (uint64_t)27) | ((uint64_t)1 << (uint64_t)16) | ((uint64_t)1 << (uint64_t)15) | ((uint64_t)1 << (uint64_t)30) | ((uint64_t)1 << (uint64_t)0) | ((uint64_t)1 << (uint64_t)19) | ((uint64_t)1 << (uint64_t)13) | ((uint64_t)1 << (uint64_t)2) | ((uint64_t)1 << (uint64_t)7)) | ((uint64_t)1 << (uint64_t)1)));
  qc->incoming_stream_policy = 0;
  qc->last_error = 0;
  qc_update_reject_policy(qc);
  qc->ch = ((void *)0);
  return qc;
  err:
  CRYPTO_free(qc, "ssl/quic/quic_impl.c", 5387);
  return ((void *)0);
}

c_fwd union lh_QUIC_TOKEN_dummy;

c_union lh_QUIC_TOKEN_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_QUIC_TOKEN {
  union lh_QUIC_TOKEN_dummy dummy;
};

c_fn static unsigned long lh_QUIC_TOKEN_hfn_thunk(const void * data, OPENSSL_LH_HASHFUNC hfn) {
  unsigned long (*hfn_conv)(const QUIC_TOKEN *) = (unsigned long (*)(const QUIC_TOKEN *))hfn;
  return hfn_conv((const QUIC_TOKEN *)data);
}

c_fn static int lh_QUIC_TOKEN_cfn_thunk(const void * da, const void * db, OPENSSL_LH_COMPFUNC cfn) {
  int (*cfn_conv)(const QUIC_TOKEN *, const QUIC_TOKEN *) = (int (*)(const QUIC_TOKEN *, const QUIC_TOKEN *))cfn;
  return cfn_conv((const QUIC_TOKEN *)da, (const QUIC_TOKEN *)db);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_TOKEN_free(struct lhash_st_QUIC_TOKEN * lh) {
  OPENSSL_LH_free((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_TOKEN_flush(struct lhash_st_QUIC_TOKEN * lh) {
  OPENSSL_LH_flush((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_TOKEN * lh_QUIC_TOKEN_insert(struct lhash_st_QUIC_TOKEN * lh, QUIC_TOKEN * d) {
  return (QUIC_TOKEN *)OPENSSL_LH_insert((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_TOKEN * lh_QUIC_TOKEN_delete(struct lhash_st_QUIC_TOKEN * lh, const QUIC_TOKEN * d) {
  return (QUIC_TOKEN *)OPENSSL_LH_delete((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_TOKEN * lh_QUIC_TOKEN_retrieve(struct lhash_st_QUIC_TOKEN * lh, const QUIC_TOKEN * d) {
  return (QUIC_TOKEN *)OPENSSL_LH_retrieve((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline int lh_QUIC_TOKEN_error(struct lhash_st_QUIC_TOKEN * lh) {
  return OPENSSL_LH_error((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_QUIC_TOKEN_num_items(struct lhash_st_QUIC_TOKEN * lh) {
  return OPENSSL_LH_num_items((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_QUIC_TOKEN_get_down_load(struct lhash_st_QUIC_TOKEN * lh) {
  return OPENSSL_LH_get_down_load((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_TOKEN_set_down_load(struct lhash_st_QUIC_TOKEN * lh, unsigned long dl) {
  OPENSSL_LH_set_down_load((OPENSSL_LHASH *)lh, dl);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_TOKEN_doall_thunk(void * node, OPENSSL_LH_DOALL_FUNC doall) {
  void (*doall_conv)(QUIC_TOKEN *) = (void (*)(QUIC_TOKEN *))doall;
  doall_conv((QUIC_TOKEN *)node);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_TOKEN_doall_arg_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG doall) {
  void (*doall_conv)(QUIC_TOKEN *, void *) = (void (*)(QUIC_TOKEN *, void *))doall;
  doall_conv((QUIC_TOKEN *)node, arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_TOKEN_doall(struct lhash_st_QUIC_TOKEN * lh, void (*doall)(QUIC_TOKEN *)) {
  OPENSSL_LH_doall((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNC)doall);
}

c_pp "__attribute__((unused))"
c_fn static inline struct lhash_st_QUIC_TOKEN * lh_QUIC_TOKEN_new(unsigned long (*hfn)(const QUIC_TOKEN *), int (*cfn)(const QUIC_TOKEN *, const QUIC_TOKEN *)) {
  return (struct lhash_st_QUIC_TOKEN *)OPENSSL_LH_set_thunks(OPENSSL_LH_new((OPENSSL_LH_HASHFUNC)hfn, (OPENSSL_LH_COMPFUNC)cfn), lh_QUIC_TOKEN_hfn_thunk, lh_QUIC_TOKEN_cfn_thunk, lh_QUIC_TOKEN_doall_thunk, lh_QUIC_TOKEN_doall_arg_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_TOKEN_doall_arg(struct lhash_st_QUIC_TOKEN * lh, void (*doallarg)(QUIC_TOKEN *, void *), void * arg) {
  OPENSSL_LH_doall_arg((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNCARG)doallarg, arg);
}

c_fwd struct lhash_st_QUIC_TOKEN;

c_struct ssl_token_store_st {
  struct lhash_st_QUIC_TOKEN * cache;
  CRYPTO_REF_COUNT references;
  CRYPTO_MUTEX * mutex;
};

c_fn static unsigned long quic_token_hash(const QUIC_TOKEN * item) {
  return (unsigned long)ossl_fnv1a_hash(item->hashkey, item->hashkey_len);
}

c_fn static int quic_token_cmp(const QUIC_TOKEN * a, const QUIC_TOKEN * b) {
  if (a->hashkey_len != b->hashkey_len)
    return 1;
  return memcmp(a->hashkey, b->hashkey, a->hashkey_len);
}

c_fn SSL_TOKEN_STORE * ossl_quic_new_token_store(void) {
  int ok = 0;
  SSL_TOKEN_STORE * newcache = CRYPTO_zalloc((sizeof(SSL_TOKEN_STORE)), "ssl/quic/quic_impl.c", 5414);
  if (newcache == ((void *)0))
    goto out;
  newcache->cache = lh_QUIC_TOKEN_new(quic_token_hash, quic_token_cmp);
  if (newcache->cache == ((void *)0))
    goto out;
  if ((newcache->mutex = ossl_crypto_mutex_new()) == ((void *)0))
    goto out;
  if (!CRYPTO_NEW_REF(&newcache->references, 1))
    goto out;
  ok = 1;
  out:
  if (!ok) {
    ossl_quic_free_token_store(newcache);
    newcache = ((void *)0);
  }
  return newcache;
}

c_fn static void free_this_token(QUIC_TOKEN * tok) {
  ossl_quic_free_peer_token(tok);
}

c_fn void ossl_quic_free_token_store(SSL_TOKEN_STORE * hdl) {
  int refs;
  if (hdl == ((void *)0))
    return;
  if (!CRYPTO_DOWN_REF(&hdl->references, &refs))
    return;
  if (refs > 0)
    return;
  ossl_crypto_mutex_free(&hdl->mutex);
  lh_QUIC_TOKEN_doall(hdl->cache, free_this_token);
  lh_QUIC_TOKEN_free(hdl->cache);
  CRYPTO_FREE_REF(&hdl->references);
  CRYPTO_free(hdl, "ssl/quic/quic_impl.c", 5463);
  return;
}

c_fn static QUIC_TOKEN * ossl_quic_build_new_token(BIO_ADDR * peer, uint8_t * token, size_t token_len) {
  QUIC_TOKEN * new_token;
  size_t hashkey_len = 0;
  size_t addr_len = 0;
  int family;
  unsigned short port;
  int * famptr;
  unsigned short * portptr;
  uint8_t * addrptr;
  if ((token != ((void *)0) && token_len == 0) || (token == ((void *)0) && token_len != 0))
    return ((void *)0);
  if (!BIO_ADDR_rawaddress(peer, ((void *)0), &addr_len))
    return ((void *)0);
  family = BIO_ADDR_family(peer);
  port = BIO_ADDR_rawport(peer);
  hashkey_len += (sizeof(int));
  hashkey_len += (sizeof(unsigned short));
  hashkey_len += addr_len;
  new_token = CRYPTO_zalloc((sizeof(QUIC_TOKEN)) + hashkey_len + token_len, "ssl/quic/quic_impl.c", 5518);
  if (new_token == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_NEW_REF(&new_token->references, 1)) {
    CRYPTO_free(new_token, "ssl/quic/quic_impl.c", 5523);
    return ((void *)0);
  }
  new_token->hashkey_len = hashkey_len;
  new_token->hashkey = (uint8_t *)(new_token + 1);
  new_token->token = new_token->hashkey + hashkey_len;
  new_token->token_len = token_len;
  famptr = (int *)new_token->hashkey;
  portptr = (unsigned short *)(famptr + 1);
  addrptr = (uint8_t *)(portptr + 1);
  *famptr = family;
  *portptr = port;
  if (!BIO_ADDR_rawaddress(peer, addrptr, ((void *)0))) {
    ossl_quic_free_peer_token(new_token);
    return ((void *)0);
  }
  if (token != ((void *)0))
    memcpy(new_token->token, token, token_len);
  return new_token;
}

c_fn int ossl_quic_set_peer_token(SSL_CTX * ctx, BIO_ADDR * peer, const uint8_t * token, size_t token_len) {
  SSL_TOKEN_STORE * c = ctx->tokencache;
  QUIC_TOKEN * tok;
  QUIC_TOKEN * old = ((void *)0);
  if (ctx->tokencache == ((void *)0))
    return 0;
  tok = ossl_quic_build_new_token(peer, (uint8_t *)token, token_len);
  if (tok == ((void *)0))
    return 0;
  ossl_crypto_mutex_lock(c->mutex);
  old = lh_QUIC_TOKEN_retrieve(c->cache, tok);
  if (old != ((void *)0)) {
    lh_QUIC_TOKEN_delete(c->cache, old);
    ossl_quic_free_peer_token(old);
  }
  lh_QUIC_TOKEN_insert(c->cache, tok);
  if (lh_QUIC_TOKEN_error(c->cache)) {
    ossl_quic_free_peer_token(tok);
    ossl_crypto_mutex_unlock(c->mutex);
    return 0;
  }
  ossl_crypto_mutex_unlock(c->mutex);
  return 1;
}

c_fn int ossl_quic_get_peer_token(SSL_CTX * ctx, BIO_ADDR * peer, QUIC_TOKEN * * token) {
  SSL_TOKEN_STORE * c = ctx->tokencache;
  QUIC_TOKEN * key = ((void *)0);
  QUIC_TOKEN * tok = ((void *)0);
  int ret;
  int rc = 0;
  if (c == ((void *)0))
    return 0;
  key = ossl_quic_build_new_token(peer, ((void *)0), 0);
  if (key == ((void *)0))
    return 0;
  ossl_crypto_mutex_lock(c->mutex);
  tok = lh_QUIC_TOKEN_retrieve(c->cache, key);
  if (tok != ((void *)0) && CRYPTO_UP_REF(&tok->references, &ret)) {
    *token = tok;
    rc = 1;
  }
  ossl_crypto_mutex_unlock(c->mutex);
  ossl_quic_free_peer_token(key);
  return rc;
}

c_fn void ossl_quic_free_peer_token(QUIC_TOKEN * token) {
  int refs = 0;
  if (!CRYPTO_DOWN_REF(&token->references, &refs))
    return;
  if (refs > 0)
    return;
  CRYPTO_FREE_REF(&token->references);
  CRYPTO_free(token, "ssl/quic/quic_impl.c", 5618);
}

c_fn size_t ossl_quic_get_accept_connection_queue_len(SSL * ssl) {
  QCTX ctx;
  int ret;
  if (!expect_quic_listener(ssl, &ctx))
    return 0;
  qctx_lock(&ctx);
  ret = (int)ossl_quic_port_get_num_incoming_channels(ctx.ql->port);
  qctx_unlock(&ctx);
  return ret;
}

c_fn int ossl_quic_get_peer_addr(SSL * ssl, BIO_ADDR * peer_addr) {
  QCTX ctx;
  int ret;
  if (!expect_quic_cs(ssl, &ctx))
    return 0;
  qctx_lock(&ctx);
  ret = ossl_quic_channel_get_peer_addr(ctx.qc->ch, peer_addr);
  qctx_unlock(&ctx);
  return ret;
}

c_fn SSL * ossl_quic_new_domain(SSL_CTX * ctx, uint64_t flags) {
  QUIC_DOMAIN * qd = ((void *)0);
  QUIC_ENGINE_ARGS engine_args = { 0 };
  uint64_t domain_flags;
  domain_flags = ctx->domain_flags;
  if ((flags & ((1U << 0) | (1U << 1) | (1U << 2))) != 0)
    domain_flags = flags;
  else
    domain_flags = ctx->domain_flags | flags;
  if (!ossl_adjust_domain_flags(domain_flags, &domain_flags))
    return ((void *)0);
  if ((qd = CRYPTO_zalloc((sizeof((*qd))), "ssl/quic/quic_impl.c", 5682)) == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 5683, __func__, ((15 | (2 << 18L))), (((void *)0)));
    return ((void *)0);
  }
  if ((qd->mutex = ossl_crypto_mutex_new()) == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 5689, __func__, ((15 | (2 << 18L))), (((void *)0)));
    goto err;
  }
  engine_args.libctx = ctx->libctx;
  engine_args.propq = ctx->propq;
  engine_args.mutex = qd->mutex;
  if (need_notifier_for_domain_flags(domain_flags))
    engine_args.reactor_flags |= (1U << 0);
  if ((qd->engine = ossl_quic_engine_new(&engine_args)) == ((void *)0)) {
    quic_raise_non_normal_error((((void *)0)), "ssl/quic/quic_impl.c", 5704, __func__, ((259 | ((1 << 18L) | (2 << 18L)))), (((void *)0)));
    goto err;
  }
  if (!ossl_quic_obj_init(&qd->obj, ctx, 131, ((void *)0), qd->engine, ((void *)0)))
    goto err;
  ossl_quic_obj_set_domain_flags(&qd->obj, domain_flags);
  return &qd->obj.ssl;
  err:
  ossl_quic_engine_free(qd->engine);
  ossl_crypto_mutex_free(&qd->mutex);
  CRYPTO_free(qd, "ssl/quic/quic_impl.c", 5721);
  return ((void *)0);
}

c_fn long ossl_quic_ctx_ctrl(SSL_CTX * ctx, int cmd, long larg, void * parg) {
  switch (cmd) {
  default:
    return ssl3_ctx_ctrl(ctx, cmd, larg, parg);
  }
}

c_fn long ossl_quic_callback_ctrl(SSL * s, int cmd, void (*fp)(void)) {
  QCTX ctx;
  if (!expect_quic_conn_only(s, &ctx))
    return 0;
  switch (cmd) {
  case 15:
    ossl_quic_channel_set_msg_callback(ctx.qc->ch, (ossl_msg_cb)fp, &ctx.qc->obj.ssl);
  return ssl3_callback_ctrl(ctx.qc->tls, cmd, fp);
  default:
    return ssl3_callback_ctrl(ctx.qc->tls, cmd, fp);
  }
}

c_fn long ossl_quic_ctx_callback_ctrl(SSL_CTX * ctx, int cmd, void (*fp)(void)) {
  return ssl3_ctx_callback_ctrl(ctx, cmd, fp);
}

c_fn int ossl_quic_renegotiate_check(SSL * ssl, int initok) {
  return 0;
}

c_fn const SSL_CIPHER * ossl_quic_get_cipher_by_char(const unsigned char * p) {
  const SSL_CIPHER * ciph = ssl3_get_cipher_by_char(p);
  if (ciph == ((void *)0))
    return ((void *)0);
  if ((ciph->algorithm2 & 262144U) == 0)
    return ((void *)0);
  return ciph;
}

c_fn int ossl_quic_num_ciphers(void) {
  return 0;
}

c_fn const SSL_CIPHER * ossl_quic_get_cipher(unsigned int u) {
  return ((void *)0);
}

c_fn int ossl_quic_get_shutdown(const SSL * s) {
  QCTX ctx;
  int shut = 0;
  if (!expect_quic_conn_only(s, &ctx))
    return 0;
  if (ossl_quic_channel_is_term_any(ctx.qc->ch)) {
    shut |= 1;
    if (!ossl_quic_channel_is_closing(ctx.qc->ch))
      shut |= 2;
  }
  return shut;
}

c_fn static int test_poll_event_r(QUIC_XSO * xso) {
  int fin = 0;
  size_t avail = 0;
  if (xso->stream->recv_state == 4)
    return 1;
  return ossl_quic_stream_has_recv_buffer(xso->stream) && ossl_quic_rstream_available(xso->stream->rstream, &avail, &fin) && (avail > 0 || (fin && !xso->retired_fin));
}

c_fn static int test_poll_event_er(QUIC_XSO * xso) {
  return ossl_quic_stream_has_recv(xso->stream) && ossl_quic_stream_recv_is_reset(xso->stream) && !xso->retired_fin;
}

c_fn static int test_poll_event_w(QUIC_XSO * xso) {
  return !xso->conn->shutting_down && ossl_quic_stream_has_send_buffer(xso->stream) && ossl_quic_sstream_get_buffer_avail(xso->stream->sstream) && !ossl_quic_sstream_get_final_size(xso->stream->sstream, ((void *)0)) && ossl_quic_txfc_get_cwm(&xso->stream->txfc) > ossl_quic_sstream_get_cur_size(xso->stream->sstream) && quic_mutation_allowed(xso->conn, 1);
}

c_fn static int test_poll_event_ew(QUIC_XSO * xso) {
  return ossl_quic_stream_has_send(xso->stream) && xso->stream->peer_stop_sending && !xso->requested_reset && !xso->conn->shutting_down;
}

c_fn static int test_poll_event_ec(QUIC_CONNECTION * qc) {
  return ossl_quic_channel_is_term_any(qc->ch);
}

c_fn static int test_poll_event_ecd(QUIC_CONNECTION * qc) {
  return ossl_quic_channel_is_terminated(qc->ch);
}

c_fn static int test_poll_event_is(QUIC_CONNECTION * qc, int is_uni) {
  return ossl_quic_stream_map_get_accept_queue_len(ossl_quic_channel_get_qsm(qc->ch), is_uni) > 0;
}

c_fn static int test_poll_event_os(QUIC_CONNECTION * qc, int is_uni) {
  return quic_mutation_allowed(qc, 1) && ossl_quic_channel_get_local_stream_count_avail(qc->ch, is_uni) > 0;
}

c_fn static int test_poll_event_el(QUIC_LISTENER * ql) {
  return !ossl_quic_port_is_running(ql->port);
}

c_fn static int test_poll_event_ic(QUIC_LISTENER * ql) {
  return ossl_quic_port_get_num_incoming_channels(ql->port) > 0;
}

c_fn int ossl_quic_conn_poll_events(SSL * ssl, uint64_t events, int do_tick, uint64_t * p_revents) {
  QCTX ctx;
  uint64_t revents = 0;
  if (!expect_quic_csl(ssl, &ctx))
    return 0;
  qctx_lock(&ctx);
  if (ctx.qc != ((void *)0) && !ctx.qc->started) {
    if ((events & (1U << 7)) != 0)
      revents |= (1U << 7);
    goto end;
  }
  if (do_tick)
    ossl_quic_reactor_tick(ossl_quic_obj_get0_reactor(ctx.obj), 0);
  if (ctx.xso != ((void *)0)) {
    if ((events & (1U << 6)) != 0 && test_poll_event_r(ctx.xso))
      revents |= (1U << 6);
    if ((events & (1U << 4)) != 0 && test_poll_event_er(ctx.xso))
      revents |= (1U << 4);
    if ((events & (1U << 7)) != 0 && test_poll_event_w(ctx.xso))
      revents |= (1U << 7);
    if ((events & (1U << 5)) != 0 && test_poll_event_ew(ctx.xso))
      revents |= (1U << 5);
  }
  if (ctx.qc != ((void *)0) && !ctx.is_stream) {
    if ((events & (1U << 2)) != 0 && test_poll_event_ec(ctx.qc))
      revents |= (1U << 2);
    if ((events & (1U << 3)) != 0 && test_poll_event_ecd(ctx.qc))
      revents |= (1U << 3);
    if ((events & (1U << 9)) != 0 && test_poll_event_is(ctx.qc, 0))
      revents |= (1U << 9);
    if ((events & (1U << 10)) != 0 && test_poll_event_is(ctx.qc, 1))
      revents |= (1U << 10);
    if ((events & (1U << 11)) != 0 && test_poll_event_os(ctx.qc, 0))
      revents |= (1U << 11);
    if ((events & (1U << 12)) != 0 && test_poll_event_os(ctx.qc, 1))
      revents |= (1U << 12);
  }
  if (ctx.is_listener) {
    if ((events & (1U << 1)) != 0 && test_poll_event_el(ctx.ql))
      revents |= (1U << 1);
    if ((events & (1U << 8)) != 0 && test_poll_event_ic(ctx.ql))
      revents |= (1U << 8);
  }
  end:
  qctx_unlock(&ctx);
  *p_revents = revents;
  return 1;
}

c_fn int ossl_quic_get_notifier_fd(SSL * ssl) {
  QCTX ctx;
  QUIC_REACTOR * rtor;
  RIO_NOTIFIER * nfy;
  int nfd = -1;
  if (!expect_quic_csld(ssl, &ctx))
    return -1;
  qctx_lock(&ctx);
  rtor = ossl_quic_obj_get0_reactor(ctx.obj);
  nfy = ossl_quic_reactor_get0_notifier(rtor);
  if (nfy == ((void *)0))
    goto end;
  nfd = ossl_rio_notifier_as_fd(nfy);
  end:
  qctx_unlock(&ctx);
  return nfd;
}

c_fn void ossl_quic_enter_blocking_section(SSL * ssl, QUIC_REACTOR_WAIT_CTX * wctx) {
  QCTX ctx;
  QUIC_REACTOR * rtor;
  if (!expect_quic_csld(ssl, &ctx))
    return;
  qctx_lock(&ctx);
  rtor = ossl_quic_obj_get0_reactor(ctx.obj);
  ossl_quic_reactor_wait_ctx_enter(wctx, rtor);
  qctx_unlock(&ctx);
}

c_fn void ossl_quic_deregister_blocking_section(SSL * ssl, QUIC_REACTOR_WAIT_CTX * wctx) {
  QCTX ctx;
  QUIC_REACTOR * rtor;
  if (!expect_quic_csld(ssl, &ctx))
    return;
  qctx_lock(&ctx);
  rtor = ossl_quic_obj_get0_reactor(ctx.obj);
  ossl_quic_reactor_wait_ctx_deregister(wctx, rtor);
  qctx_unlock(&ctx);
}

c_fn QUIC_CHANNEL * ossl_quic_conn_get_channel(SSL * s) {
  QCTX ctx;
  if (!expect_quic_conn_only(s, &ctx))
    return ((void *)0);
  return ctx.qc->ch;
}

c_fn QUIC_PORT * ossl_quic_listener_get_port(SSL * s) {
  QCTX ctx;
  if (!expect_quic_listener(s, &ctx))
    return ((void *)0);
  return ctx.ql->port;
}

c_fn int ossl_quic_set_diag_title(SSL_CTX * ctx, const char * title) {
  CRYPTO_free(ctx->qlog_title, "ssl/quic/quic_impl.c", 6097);
  ctx->qlog_title = ((void *)0);
  if (title == ((void *)0))
    return 1;
  if ((ctx->qlog_title = CRYPTO_strdup(title, "ssl/quic/quic_impl.c", 6103)) == ((void *)0))
    return 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicImpl
