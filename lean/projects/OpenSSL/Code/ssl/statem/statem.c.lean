import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslStatem.Statem

open C99

c_tu_begin sourceTU "ssl/statem/statem.c"

c_include "stdarg.h"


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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto BUF_MEM * BUF_MEM_new(void);

c_proto void BUF_MEM_free(BUF_MEM * a);

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_vset_error(int lib, int reason, const char * fmt, va_list args);

c_proto void ERR_clear_error(void);

c_fwd struct stack_st_SSL_COMP;

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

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

c_proto int SSL_in_before(const SSL * s);

c_proto int SSL_clear(SSL * s);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_typedef int (*ssl_ct_validation_cb)(const CT_POLICY_EVAL_CTX *, const struct stack_st_SCT *, void *);

c_typedef int SSL_TICKET_STATUS;

c_typedef int SSL_TICKET_RETURN;

c_typedef int (*SSL_CTX_generate_session_ticket_fn)(SSL *, void *);

c_typedef SSL_TICKET_RETURN (*SSL_CTX_decrypt_session_ticket_fn)(SSL *, SSL_SESSION *, const unsigned char *, size_t, SSL_TICKET_STATUS, void *);

c_typedef unsigned int (*DTLS_timer_cb)(SSL *, unsigned int);

c_typedef int (*SSL_allow_early_data_cb_fn)(SSL *, void *);

c_fwd struct ssl_token_store_st;

c_typedef struct ssl_token_store_st SSL_TOKEN_STORE;

c_fwd struct quic_obj_st;

c_typedef struct quic_obj_st QUIC_OBJ;

c_fwd struct ssl_connection_st;

c_proto struct ssl_connection_st * ossl_quic_obj_get0_handshake_layer(QUIC_OBJ * obj);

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

c_typedef enum { WRITE_TRAN_ERROR, WRITE_TRAN_CONTINUE, WRITE_TRAN_FINISHED } WRITE_TRAN;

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

c_typedef struct ssl_connection_st SSL_CONNECTION;

c_proto void ossl_statem_send_fatal(SSL_CONNECTION * s, int al);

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

c_fn static inline int PACKET_forward(PACKET * pkt, size_t len) {
  if (PACKET_remaining(pkt) < len)
    return 0;
  packet_forward(pkt, len);
  return 1;
}

c_fn static inline int WPACKET_init(WPACKET * pkt, BUF_MEM * buf) {
  return WPACKET_init_int(pkt, buf);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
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

c_typedef void (*ossl_msg_cb)(int, int, int, const void *, size_t, SSL *, void *);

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

c_proto int ssl_security(const SSL_CONNECTION * s, int op, int bits, int nid, void * other);

c_proto int ssl3_do_write(SSL_CONNECTION * s, uint8_t type);

c_proto int ssl3_send_alert(SSL_CONNECTION * s, int level, int desc);

c_proto int tls_setup_handshake(SSL_CONNECTION * s);

c_proto int dtls1_do_write(SSL_CONNECTION * s, uint8_t recordtype);

c_proto void dtls1_start_timer(SSL_CONNECTION * s);

c_proto int dtls1_stop_timer_for_read_flight(SSL_CONNECTION * s);

c_proto int ssl_init_wbio_buffer(SSL_CONNECTION * s);

c_proto int ssl_free_wbio_buffer(SSL_CONNECTION * s);

c_typedef enum { MSG_PROCESS_ERROR, MSG_PROCESS_FINISHED_READING, MSG_PROCESS_CONTINUE_PROCESSING, MSG_PROCESS_CONTINUE_READING } MSG_PROCESS_RETURN;

c_typedef CON_FUNC_RETURN (*confunc_f)(SSL_CONNECTION *, WPACKET *);

c_proto int ossl_statem_client_read_transition(SSL_CONNECTION * s, int mt);

c_proto WRITE_TRAN ossl_statem_client_write_transition(SSL_CONNECTION * s);

c_proto WORK_STATE ossl_statem_client_pre_work(SSL_CONNECTION * s, WORK_STATE wst);

c_proto WORK_STATE ossl_statem_client_post_work(SSL_CONNECTION * s, WORK_STATE wst);

c_proto int ossl_statem_client_construct_message(SSL_CONNECTION * s, confunc_f * confunc, int * mt);

c_proto size_t ossl_statem_client_max_message_size(SSL_CONNECTION * s);

c_proto MSG_PROCESS_RETURN ossl_statem_client_process_message(SSL_CONNECTION * s, PACKET * pkt);

c_proto WORK_STATE ossl_statem_client_post_process_message(SSL_CONNECTION * s, WORK_STATE wst);

c_proto int ossl_statem_dtls_client_use_timer(SSL_CONNECTION * s);

c_proto int ossl_statem_server_read_transition(SSL_CONNECTION * s, int mt);

c_proto WRITE_TRAN ossl_statem_server_write_transition(SSL_CONNECTION * s);

c_proto WORK_STATE ossl_statem_server_pre_work(SSL_CONNECTION * s, WORK_STATE wst);

c_proto WORK_STATE ossl_statem_server_post_work(SSL_CONNECTION * s, WORK_STATE wst);

c_proto int ossl_statem_server_construct_message(SSL_CONNECTION * s, confunc_f * confunc, int * mt);

c_proto size_t ossl_statem_server_max_message_size(SSL_CONNECTION * s);

c_proto MSG_PROCESS_RETURN ossl_statem_server_process_message(SSL_CONNECTION * s, PACKET * pkt);

c_proto WORK_STATE ossl_statem_server_post_process_message(SSL_CONNECTION * s, WORK_STATE wst);

c_proto int ossl_statem_dtls_server_use_timer(SSL_CONNECTION * s);

c_proto int tls_get_message_header(SSL_CONNECTION * s, int * mt);

c_proto int tls_get_message_body(SSL_CONNECTION * s, size_t * len);

c_proto int dtls_get_message(SSL_CONNECTION * s, int * mt);

c_proto int dtls_get_message_body(SSL_CONNECTION * s, size_t * len);

c_typedef enum { SUB_STATE_ERROR, SUB_STATE_FINISHED, SUB_STATE_END_HANDSHAKE } SUB_STATE_RETURN;

c_proto static int state_machine(SSL_CONNECTION * s, int server);

c_proto static void init_read_state_machine(SSL_CONNECTION * s);

c_proto static SUB_STATE_RETURN read_state_machine(SSL_CONNECTION * s);

c_proto static void init_write_state_machine(SSL_CONNECTION * s);

c_proto static SUB_STATE_RETURN write_state_machine(SSL_CONNECTION * s);

c_fn OSSL_HANDSHAKE_STATE SSL_get_state(const SSL * ssl) {
  const SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (const SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return TLS_ST_BEFORE;
  return sc->statem.hand_state;
}

c_fn int SSL_in_init(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return sc->statem.in_init;
}

c_fn int SSL_is_init_finished(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return !(sc->statem.in_init) && (sc->statem.hand_state == TLS_ST_OK);
}

c_fn int SSL_in_before(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return (sc->statem.hand_state == TLS_ST_BEFORE) && (sc->statem.state == MSG_FLOW_UNINITED);
}

c_fn OSSL_HANDSHAKE_STATE ossl_statem_get_state(SSL_CONNECTION * s) {
  return s != ((void *)0) ? s->statem.hand_state : TLS_ST_BEFORE;
}

c_fn void ossl_statem_clear(SSL_CONNECTION * s) {
  s->statem.state = MSG_FLOW_UNINITED;
  s->statem.hand_state = TLS_ST_BEFORE;
  s->statem.error_state = ERROR_STATE_NOERROR;
  ossl_statem_set_in_init(s, 1);
  s->statem.no_cert_verify = 0;
  s->statem.ack_for_retransmit = 0;
  s->statem.deferred_key_update_state = TLS_ST_BEFORE;
}

c_fn void ossl_statem_set_renegotiate(SSL_CONNECTION * s) {
  ossl_statem_set_in_init(s, 1);
  s->statem.request_state = TLS_ST_SW_HELLO_REQ;
}

c_fn void ossl_statem_send_fatal(SSL_CONNECTION * s, int al) {
  if (s->statem.in_init && s->statem.state == MSG_FLOW_ERROR)
    return;
  ossl_statem_set_in_init(s, 1);
  s->statem.state = MSG_FLOW_ERROR;
  if (al != -1 && s->rlayer.wrlmethod != ((void *)0))
    ssl3_send_alert(s, 2, al);
}

c_fn void ossl_statem_fatal(SSL_CONNECTION * s, int al, int reason, const char * fmt, ...) {
  va_list args;
  __builtin_va_start(args, fmt);
  ERR_vset_error(20, reason, fmt, args);
  __builtin_va_end(args);
  ossl_statem_send_fatal(s, al);
}

c_fn int ossl_statem_in_error(const SSL_CONNECTION * s) {
  if (s->statem.state == MSG_FLOW_ERROR)
    return 1;
  return 0;
}

c_fn void ossl_statem_set_in_init(SSL_CONNECTION * s, int init) {
  s->statem.in_init = init;
  if (s->rlayer.rrlmethod != ((void *)0) && s->rlayer.rrlmethod->set_in_init != ((void *)0))
    s->rlayer.rrlmethod->set_in_init(s->rlayer.rrl, init);
}

c_fn int ossl_statem_get_in_handshake(SSL_CONNECTION * s) {
  return s->statem.in_handshake;
}

c_fn void ossl_statem_set_in_handshake(SSL_CONNECTION * s, int inhand) {
  if (inhand)
    s->statem.in_handshake++;
  else
    s->statem.in_handshake.-;
}

c_fn int ossl_statem_skip_early_data(SSL_CONNECTION * s) {
  if (s->ext.early_data != 1)
    return 0;
  if (!s->server || s->statem.hand_state != TLS_ST_EARLY_DATA || s->hello_retry_request == SSL_HRR_COMPLETE)
    return 0;
  return 1;
}

c_fn int ossl_statem_check_finish_init(SSL_CONNECTION * s, int sending) {
  if (!s->server && s->ext.early_data_suppressed && s->early_data_state == SSL_EARLY_DATA_NONE)
    s->ext.early_data_suppressed = 0;
  if (sending == -1) {
    if (s->statem.hand_state == TLS_ST_PENDING_EARLY_DATA_END || s->statem.hand_state == TLS_ST_EARLY_DATA) {
      ossl_statem_set_in_init(s, 1);
      if (s->early_data_state == SSL_EARLY_DATA_WRITE_RETRY) {
        s->early_data_state = SSL_EARLY_DATA_FINISHED_WRITING;
      }
    }
  } else
    if (!s->server) {
      if ((sending && (s->statem.hand_state == TLS_ST_PENDING_EARLY_DATA_END || s->statem.hand_state == TLS_ST_EARLY_DATA) && s->early_data_state != SSL_EARLY_DATA_WRITING) || (!sending && s->statem.hand_state == TLS_ST_EARLY_DATA)) {
        ossl_statem_set_in_init(s, 1);
        if (sending && s->early_data_state == SSL_EARLY_DATA_WRITE_RETRY)
          s->early_data_state = SSL_EARLY_DATA_FINISHED_WRITING;
      }
    } else {
      if (s->early_data_state == SSL_EARLY_DATA_FINISHED_READING && s->statem.hand_state == TLS_ST_EARLY_DATA)
        ossl_statem_set_in_init(s, 1);
    }
  return 1;
}

c_fn void ossl_statem_set_hello_verify_done(SSL_CONNECTION * s) {
  s->statem.state = MSG_FLOW_UNINITED;
  ossl_statem_set_in_init(s, 1);
  s->statem.hand_state = TLS_ST_SR_CLNT_HELLO;
  s->statem.error_state = ERROR_STATE_NOERROR;
}

c_fn int ossl_statem_connect(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return -1;
  return state_machine(sc, 0);
}

c_fn int ossl_statem_accept(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return -1;
  return state_machine(sc, 1);
}

c_typedef void (*info_cb)(const SSL *, int, int);

c_fn static info_cb get_callback(SSL_CONNECTION * s) {
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (s->info_callback != ((void *)0))
    return s->info_callback;
  else
    if (sctx->info_callback != ((void *)0))
      return sctx->info_callback;
  return ((void *)0);
}

c_fn static int state_machine(SSL_CONNECTION * s, int server) {
  BUF_MEM * buf = ((void *)0);
  void (*cb)(const SSL *, int, int) = ((void *)0);
  OSSL_STATEM * st = &s->statem;
  int ret = -1;
  int ssret;
  SSL * ssl = (&(s)->ssl);
  SSL * ussl = ((s)->user_ssl);
  if (st->state == MSG_FLOW_ERROR) {
    return -1;
  }
  ERR_clear_error();
  (*__errno_location()) = 0;
  cb = get_callback(s);
  st->in_handshake++;
  ;
  if (!SSL_in_init(ssl) || SSL_in_before(ssl)) {
    if ((s->s3.flags & 2048) == 0 && !SSL_clear(ssl))
      return -1;
  }
  if (st->state == MSG_FLOW_UNINITED || st->state == MSG_FLOW_FINISHED) {
    if (st->state == MSG_FLOW_UNINITED) {
      st->hand_state = TLS_ST_BEFORE;
      st->request_state = TLS_ST_BEFORE;
    }
    s->server = server;
    if (cb != ((void *)0)) {
      if (((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0) || !((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)))
        cb(ussl, 16, 1);
    }
    if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
      if ((s->version & 65280) != (65279 & 65280) && (server || (s->version & 65280) != (256 & 65280))) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 440, __func__), ossl_statem_fatal)((s), (-1), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto end;
      }
    } else {
      if ((s->version >> 8) != 3) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 445, __func__), ossl_statem_fatal)((s), (-1), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto end;
      }
    }
    if (!ssl_security(s, (9 | 0), 0, s->version, ((void *)0))) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 451, __func__), ossl_statem_fatal)((s), (-1), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto end;
    }
    if (s->init_buf == ((void *)0)) {
      if ((buf = BUF_MEM_new()) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 457, __func__), ossl_statem_fatal)((s), (-1), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto end;
      }
      if (!BUF_MEM_grow(buf, 16384)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 461, __func__), ossl_statem_fatal)((s), (-1), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto end;
      }
      s->init_buf = buf;
      buf = ((void *)0);
    }
    s->init_num = 0;
    s->s3.change_cipher_spec = 0;
    if (!ssl_init_wbio_buffer(s)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 483, __func__), ossl_statem_fatal)((s), (-1), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto end;
    }
    if ((SSL_in_before(ssl)) || s->renegotiate) {
      if (!tls_setup_handshake(s)) {
        goto end;
      }
      if (((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0))
        st->read_state_first_init = 1;
    }
    st->state = MSG_FLOW_WRITING;
    init_write_state_machine(s);
  }
  while (st->state != MSG_FLOW_FINISHED) {
    if (st->state == MSG_FLOW_READING) {
      ssret = read_state_machine(s);
      if (ssret == SUB_STATE_FINISHED) {
        st->state = MSG_FLOW_WRITING;
        init_write_state_machine(s);
      } else
        if (ssret == SUB_STATE_END_HANDSHAKE) {
          st->state = MSG_FLOW_FINISHED;
        } else {
          goto end;
        }
    } else
      if (st->state == MSG_FLOW_WRITING) {
        ssret = write_state_machine(s);
        if (ssret == SUB_STATE_FINISHED) {
          st->state = MSG_FLOW_READING;
          init_read_state_machine(s);
        } else
          if (ssret == SUB_STATE_END_HANDSHAKE) {
            st->state = MSG_FLOW_FINISHED;
          } else {
            goto end;
          }
      } else {
        do {
          if (!__builtin_expect(!!(((s)->statem.in_init && (s)->statem.state == MSG_FLOW_ERROR) != 0), 1))
            (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 527, __func__), ossl_statem_fatal)((s), (80), (256), ((void *)0));
        } while (0);
        (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 528, __func__), ERR_set_error)((20), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto end;
      }
  }
  ret = 1;
  end:
  st->in_handshake.-;
  BUF_MEM_free(buf);
  if (cb != ((void *)0)) {
    if (server)
      cb(ussl, (8192 | 2), ret);
    else
      cb(ussl, (4096 | 2), ret);
  }
  return ret;
}

c_fn static void init_read_state_machine(SSL_CONNECTION * s) {
  OSSL_STATEM * st = &s->statem;
  st->read_state = READ_STATE_HEADER;
}

c_fn static SUB_STATE_RETURN read_state_machine(SSL_CONNECTION * s) {
  OSSL_STATEM * st = &s->statem;
  int ret;
  int mt;
  size_t len = 0;
  size_t headerlen;
  int (*transition)(SSL_CONNECTION *, int);
  PACKET pkt;
  MSG_PROCESS_RETURN (*process_message)(SSL_CONNECTION *, PACKET *);
  WORK_STATE (*post_process_message)(SSL_CONNECTION *, WORK_STATE);
  size_t (*max_message_size)(SSL_CONNECTION *);
  void (*cb)(const SSL *, int, int) = ((void *)0);
  SSL * ssl = ((s)->user_ssl);
  cb = get_callback(s);
  if (s->server) {
    transition = ossl_statem_server_read_transition;
    process_message = ossl_statem_server_process_message;
    max_message_size = ossl_statem_server_max_message_size;
    post_process_message = ossl_statem_server_post_process_message;
  } else {
    transition = ossl_statem_client_read_transition;
    process_message = ossl_statem_client_process_message;
    max_message_size = ossl_statem_client_max_message_size;
    post_process_message = ossl_statem_client_post_process_message;
  }
  if (st->read_state_first_init) {
    s->first_packet = 1;
    st->read_state_first_init = 0;
  }
  while (1) {
    switch (st->read_state) {
    case READ_STATE_HEADER:
      if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && (st->hand_state == TLS_ST_CR_ACK || st->hand_state == TLS_ST_SR_ACK) && !transition(s, -1))
        return SUB_STATE_ERROR;
    if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
      ret = dtls_get_message(s, &mt);
    } else {
      ret = tls_get_message_header(s, &mt);
    }
    if (ret == 0) {
      if (st->ack_for_retransmit)
        return SUB_STATE_FINISHED;
      if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && st->hand_state == TLS_ST_OK && s->statem.state != MSG_FLOW_ERROR) {
        if (!ssl_free_wbio_buffer(s)) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 667, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          return SUB_STATE_ERROR;
        }
        ossl_statem_set_in_init(s, 0);
        return SUB_STATE_END_HANDSHAKE;
      }
      return SUB_STATE_ERROR;
    }
    if (cb != ((void *)0)) {
      if (s->server)
        cb(ssl, (8192 | 1), 1);
      else
        cb(ssl, (4096 | 1), 1);
    }
    if (!transition(s, mt))
      return SUB_STATE_ERROR;
    if (s->s3.tmp.message_size > max_message_size(s)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 693, __func__), ossl_statem_fatal)((s), (47), (152), ((void *)0));
      return SUB_STATE_ERROR;
    }
    st->read_state = READ_STATE_BODY;
    case READ_STATE_BODY:
      if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
        ret = dtls_get_message_body(s, &len);
      } else {
        ret = tls_get_message_body(s, &len);
      }
    if (ret == 0) {
      return SUB_STATE_ERROR;
    }
    s->first_packet = 0;
    headerlen = (char *)s->init_msg - s->init_buf->data;
    if (!PACKET_buf_init(&pkt, (unsigned char *)s->init_buf->data, len + headerlen)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 725, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return SUB_STATE_ERROR;
    }
    if (!PACKET_forward(&pkt, headerlen)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 729, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return SUB_STATE_ERROR;
    }
    ret = process_message(s, &pkt);
    s->init_num = 0;
    switch (ret) {
    case MSG_PROCESS_ERROR:
      do {
        if (!__builtin_expect(!!(((s)->statem.in_init && (s)->statem.state == MSG_FLOW_ERROR) != 0), 1))
          (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 740, __func__), ossl_statem_fatal)((s), (80), (256), ((void *)0));
      } while (0);
    return SUB_STATE_ERROR;
    case MSG_PROCESS_FINISHED_READING:
      if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && !dtls1_stop_timer_for_read_flight(s)) {
        do {
          if (!__builtin_expect(!!(((s)->statem.in_init && (s)->statem.state == MSG_FLOW_ERROR) != 0), 1))
            (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 746, __func__), ossl_statem_fatal)((s), (80), (256), ((void *)0));
        } while (0);
        return SUB_STATE_ERROR;
      }
    return SUB_STATE_FINISHED;
    case MSG_PROCESS_CONTINUE_PROCESSING:
      st->read_state = READ_STATE_POST_PROCESS;
    st->read_state_work = WORK_MORE_A;
    break;
    default:
      st->read_state = READ_STATE_HEADER;
    break;
    }
    break;
    case READ_STATE_POST_PROCESS:
      st->read_state_work = post_process_message(s, st->read_state_work);
    switch (st->read_state_work) {
    case WORK_ERROR:
      do {
        if (!__builtin_expect(!!(((s)->statem.in_init && (s)->statem.state == MSG_FLOW_ERROR) != 0), 1))
          (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 766, __func__), ossl_statem_fatal)((s), (80), (256), ((void *)0));
      } while (0);
    case WORK_MORE_A:
    case WORK_MORE_B:
    case WORK_MORE_C:
      return SUB_STATE_ERROR;
    case WORK_FINISHED_CONTINUE:
      st->read_state = READ_STATE_HEADER;
    break;
    case WORK_FINISHED_SWAP:
    case WORK_FINISHED_STOP:
      if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && !dtls1_stop_timer_for_read_flight(s)) {
        do {
          if (!__builtin_expect(!!(((s)->statem.in_init && (s)->statem.state == MSG_FLOW_ERROR) != 0), 1))
            (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 781, __func__), ossl_statem_fatal)((s), (80), (256), ((void *)0));
        } while (0);
        return SUB_STATE_ERROR;
      }
    return SUB_STATE_FINISHED;
    }
    break;
    default:
      (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 790, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return SUB_STATE_ERROR;
    }
  }
}

c_fn static int statem_do_write(SSL_CONNECTION * s) {
  int record_type;
  OSSL_STATEM * st = &s->statem;
  switch (st->hand_state) {
  case TLS_ST_CW_CHANGE:
  case TLS_ST_SW_CHANGE:
    record_type = 20;
  break;
  case TLS_ST_CW_ACK:
  case TLS_ST_SW_ACK:
    record_type = 26;
  break;
  default:
    return (&(s)->ssl)->method->ssl3_enc->do_write(s);
  }
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8))
    return dtls1_do_write(s, record_type);
  else
    return ssl3_do_write(s, record_type);
}

c_fn static void init_write_state_machine(SSL_CONNECTION * s) {
  OSSL_STATEM * st = &s->statem;
  st->write_state = WRITE_STATE_TRANSITION;
}

c_typedef CON_FUNC_RETURN (*c2lean_fp_2)(SSL_CONNECTION *, WPACKET *);

c_fn static SUB_STATE_RETURN write_state_machine(SSL_CONNECTION * s) {
  OSSL_STATEM * st = &s->statem;
  int ret;
  WRITE_TRAN (*transition)(SSL_CONNECTION *);
  WORK_STATE (*pre_work)(SSL_CONNECTION *, WORK_STATE);
  WORK_STATE (*post_work)(SSL_CONNECTION *, WORK_STATE);
  int (*get_construct_message_f)(SSL_CONNECTION *, c2lean_fp_2 *, int *);
  int (*dtls_use_timer)(SSL_CONNECTION *);
  void (*cb)(const SSL *, int, int) = ((void *)0);
  CON_FUNC_RETURN (*confunc)(SSL_CONNECTION *, WPACKET *);
  int mt;
  WPACKET pkt;
  SSL * ssl = ((s)->user_ssl);
  cb = get_callback(s);
  if (s->server) {
    transition = ossl_statem_server_write_transition;
    pre_work = ossl_statem_server_pre_work;
    post_work = ossl_statem_server_post_work;
    get_construct_message_f = ossl_statem_server_construct_message;
    dtls_use_timer = ossl_statem_dtls_server_use_timer;
  } else {
    transition = ossl_statem_client_write_transition;
    pre_work = ossl_statem_client_pre_work;
    post_work = ossl_statem_client_post_work;
    get_construct_message_f = ossl_statem_client_construct_message;
    dtls_use_timer = ossl_statem_dtls_client_use_timer;
  }
  while (1) {
    switch (st->write_state) {
    case WRITE_STATE_TRANSITION:
      if (cb != ((void *)0)) {
        if (s->server)
          cb(ssl, (8192 | 1), 1);
        else
          cb(ssl, (4096 | 1), 1);
      }
    switch (transition(s)) {
    case WRITE_TRAN_CONTINUE:
      st->write_state = WRITE_STATE_PRE_WORK;
    st->write_state_work = WORK_MORE_A;
    break;
    case WRITE_TRAN_FINISHED:
      return SUB_STATE_FINISHED;
    case WRITE_TRAN_ERROR:
      do {
        if (!__builtin_expect(!!(((s)->statem.in_init && (s)->statem.state == MSG_FLOW_ERROR) != 0), 1))
          (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 920, __func__), ossl_statem_fatal)((s), (80), (256), ((void *)0));
      } while (0);
    return SUB_STATE_ERROR;
    }
    break;
    case WRITE_STATE_PRE_WORK:
      switch (st->write_state_work = pre_work(s, st->write_state_work)) {
      case WORK_ERROR:
        do {
          if (!__builtin_expect(!!(((s)->statem.in_init && (s)->statem.state == MSG_FLOW_ERROR) != 0), 1))
            (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 928, __func__), ossl_statem_fatal)((s), (80), (256), ((void *)0));
        } while (0);
      case WORK_MORE_A:
      case WORK_MORE_B:
      case WORK_MORE_C:
        return SUB_STATE_ERROR;
      case WORK_FINISHED_CONTINUE:
        st->write_state = WRITE_STATE_SEND;
      break;
      case WORK_FINISHED_SWAP:
        return SUB_STATE_FINISHED;
      case WORK_FINISHED_STOP:
        return SUB_STATE_END_HANDSHAKE;
      }
    if (!get_construct_message_f(s, &confunc, &mt)) {
      return SUB_STATE_ERROR;
    }
    if (mt == -1) {
      st->write_state = WRITE_STATE_POST_WORK;
      st->write_state_work = WORK_MORE_A;
      break;
    }
    if (!WPACKET_init(&pkt, s->init_buf) || !(&(s)->ssl)->method->ssl3_enc->set_handshake_header((s), (&pkt), (mt))) {
      WPACKET_cleanup(&pkt);
      (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 958, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return SUB_STATE_ERROR;
    }
    if (confunc != ((void *)0)) {
      CON_FUNC_RETURN tmpret;
      tmpret = confunc(s, &pkt);
      if (tmpret == CON_FUNC_ERROR) {
        WPACKET_cleanup(&pkt);
        do {
          if (!__builtin_expect(!!(((s)->statem.in_init && (s)->statem.state == MSG_FLOW_ERROR) != 0), 1))
            (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 967, __func__), ossl_statem_fatal)((s), (80), (256), ((void *)0));
        } while (0);
        return SUB_STATE_ERROR;
      } else
        if (tmpret == CON_FUNC_DONT_SEND) {
          WPACKET_cleanup(&pkt);
          st->write_state = WRITE_STATE_POST_WORK;
          st->write_state_work = WORK_MORE_A;
          break;
        }
    }
    if (!(&(s)->ssl)->method->ssl3_enc->close_construct_packet((s), (&pkt), (mt)) || !WPACKET_finish(&pkt)) {
      WPACKET_cleanup(&pkt);
      (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 983, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return SUB_STATE_ERROR;
    }
    case WRITE_STATE_SEND:
      if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && dtls_use_timer(s))
        dtls1_start_timer(s);
    ret = statem_do_write(s);
    if (ret <= 0) {
      return SUB_STATE_ERROR;
    }
    st->write_state = WRITE_STATE_POST_WORK;
    st->write_state_work = WORK_MORE_A;
    case WRITE_STATE_POST_WORK:
      switch (st->write_state_work = post_work(s, st->write_state_work)) {
      case WORK_ERROR:
        do {
          if (!__builtin_expect(!!(((s)->statem.in_init && (s)->statem.state == MSG_FLOW_ERROR) != 0), 1))
            (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 1004, __func__), ossl_statem_fatal)((s), (80), (256), ((void *)0));
        } while (0);
      case WORK_MORE_A:
      case WORK_MORE_B:
      case WORK_MORE_C:
        return SUB_STATE_ERROR;
      case WORK_FINISHED_CONTINUE:
        st->write_state = WRITE_STATE_TRANSITION;
      break;
      case WORK_FINISHED_SWAP:
        return SUB_STATE_FINISHED;
      case WORK_FINISHED_STOP:
        return SUB_STATE_END_HANDSHAKE;
      }
    break;
    default:
      (ERR_new(), ERR_set_debug("ssl/statem/statem.c", 1024, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return SUB_STATE_ERROR;
    }
  }
}

c_fn int statem_flush(SSL_CONNECTION * s) {
  s->rwstate = 2;
  if ((int)BIO_ctrl(s->wbio, 11, 0, ((void *)0)) <= 0) {
    return 0;
  }
  s->rwstate = 1;
  return 1;
}

c_fn int ossl_statem_app_data_allowed(SSL_CONNECTION * s) {
  OSSL_STATEM * st = &s->statem;
  if (st->state == MSG_FLOW_UNINITED)
    return 0;
  if (!s->s3.in_read_app_data || (s->s3.total_renegotiations == 0))
    return 0;
  if (s->server) {
    if (st->hand_state == TLS_ST_BEFORE || st->hand_state == TLS_ST_SR_CLNT_HELLO)
      return 1;
  } else {
    if (st->hand_state == TLS_ST_CW_CLNT_HELLO)
      return 1;
  }
  return 0;
}

c_fn int ossl_statem_export_allowed(SSL_CONNECTION * s) {
  return s->s3.previous_server_finished_len != 0 && s->statem.hand_state != TLS_ST_SW_FINISHED;
}

c_fn int ossl_statem_export_early_allowed(SSL_CONNECTION * s) {
  return s->ext.early_exporter_ready;
}

c_tu_end sourceTU

end OpenSSL.SslStatem.Statem
