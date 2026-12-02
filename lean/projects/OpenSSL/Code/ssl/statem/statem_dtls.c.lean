import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslStatem.StatemDtls

open C99

c_tu_begin sourceTU "ssl/statem/statem_dtls.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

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

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_proto size_t BUF_MEM_grow_clean(BUF_MEM * str, size_t len);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto void BIO_set_flags(BIO * b, int flags);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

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

c_proto BIO * SSL_get_wbio(const SSL * s);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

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

c_proto void ossl_statem_fatal(SSL_CONNECTION * s, int al, int reason, const char * fmt, ...);

c_proto int ossl_statem_in_error(const SSL_CONNECTION * s);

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
c_fn static inline int WPACKET_get_length_int(WPACKET * pkt, size_t * len) {
  if (!__builtin_expect(!!((pkt->subs != ((void *)0) && len != ((void *)0)) != 0), 1))
    return 0;
  *len = pkt->written - pkt->subs->pwritten;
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

c_fn static inline int WPACKET_put_bytes__(WPACKET * pkt, uint64_t val, size_t bytes) {
  return WPACKET_put_bytes___int(pkt, val, bytes);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
}

c_fn static inline int WPACKET_get_length(WPACKET * pkt, size_t * len) {
  return WPACKET_get_length_int(pkt, len);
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

c_proto int dtls1_write_bytes(SSL_CONNECTION * s, uint8_t type, const void * buf, size_t len, size_t * written);

c_proto uint64_t dtls1_get_epoch(SSL_CONNECTION * s, int rw);

c_proto int ssl_release_record(SSL_CONNECTION * s, TLS_RECORD * rr, size_t length);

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

c_proto pitem * pitem_new(unsigned char * prio64be, void * data);

c_proto pitem * pitem_new_u64(uint64_t prio, void * data);

c_proto void pitem_free(pitem * item);

c_proto pitem * pqueue_insert(pqueue * pq, pitem * item);

c_proto pitem * pqueue_pop(pqueue * pq);

c_proto pitem * pqueue_find_u64(pqueue * pq, uint64_t prio);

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
c_fn static inline size_t ossl_list_record_number_num(const OSSL_LIST_record_number * list) {
  return list->num_elems;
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

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_record_number_insert_tail(OSSL_LIST_record_number * list, DTLS1_RECORD_NUMBER * elem) {
  ((void)(0));
  if (list->omega != ((void *)0))
    list->omega->ossl_list_record_number.next = elem;
  elem->ossl_list_record_number.prev = list->omega;
  elem->ossl_list_record_number.next = ((void *)0);
  list->omega = elem;
  if (list->alpha == ((void *)0))
    list->alpha = elem;
  list->num_elems++;
}

c_proto DTLS1_RECORD_NUMBER * dtls1_record_number_new(uint64_t epoch, uint64_t seqnum, size_t frag_off, size_t frag_len);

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

c_fn static inline int dtls_msg_needs_ack(int sentbyserver, unsigned char msgtype) {
  switch (msgtype) {
  case 4:
  case 24:
    return 1;
  case 11:
  case 25:
  case 15:
  case 20:
    if (!sentbyserver)
      return 1;
  default:
    return 0;
  }
}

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

c_proto unsigned int ssl_get_max_send_fragment(const SSL_CONNECTION * sc);

c_proto int ssl3_finish_mac(SSL_CONNECTION * s, const unsigned char * buf, size_t len);

c_proto int ssl_version_cmp(const SSL_CONNECTION * s, int versiona, int versionb);

c_proto int dtls1_do_write(SSL_CONNECTION * s, uint8_t recordtype);

c_proto int dtls1_buffer_sent_message(SSL_CONNECTION * s, int record_type);

c_proto int dtls1_retransmit_message(SSL_CONNECTION * s, dtls_sent_msg * sent_msg);

c_proto void dtls1_get_queue_priority(unsigned char * prio64be, unsigned short seq, int record_type);

c_proto int dtls1_handle_timeout(SSL_CONNECTION * s);

c_proto void dtls1_stop_timer(SSL_CONNECTION * s);

c_proto int dtls1_is_timer_expired(SSL_CONNECTION * s);

c_proto size_t dtls1_min_mtu(SSL_CONNECTION * s);

c_proto void dtls1_hm_fragment_free(hm_fragment * frag);

c_proto void dtls1_sent_msg_free(dtls_sent_msg * msg);

c_proto int dtls1_query_mtu(SSL_CONNECTION * s);

c_proto int tls13_update_key(SSL_CONNECTION * s, int send);

c_typedef enum { MSG_PROCESS_ERROR, MSG_PROCESS_FINISHED_READING, MSG_PROCESS_CONTINUE_PROCESSING, MSG_PROCESS_CONTINUE_READING } MSG_PROCESS_RETURN;

c_proto int ssl3_take_mac(SSL_CONNECTION * s);

c_proto int dtls_record_from_retained_epoch(SSL_CONNECTION * s);

c_proto int dtls13_server_waiting_for_client_flight(OSSL_HANDSHAKE_STATE state);

c_proto int dtls1_process_out_of_seq_message(SSL_CONNECTION * s, const struct hm_header_st * msg_hdr);

c_proto int tls_common_finish_mac(SSL_CONNECTION * s);

c_global static const unsigned char bitmask_start_values[8] = { 255, 254, 252, 248, 240, 224, 192, 128 };

c_global static const unsigned char bitmask_end_values[8] = { 255, 1, 3, 7, 15, 31, 63, 127 };

c_proto static int dtls_get_reassembled_message(SSL_CONNECTION * s, int * errtype, size_t * len);

c_fn static int dtls_ccs_expected(SSL_CONNECTION * s) {
  OSSL_HANDSHAKE_STATE st = s->statem.hand_state;
  if (s->server) {
    switch (st) {
    case TLS_ST_SR_KEY_EXCH:
      if (s->session->peer == ((void *)0) && s->session->peer_rpk == ((void *)0))
        return 1;
    return s->statem.no_cert_verify;
    case TLS_ST_SR_CERT_VRFY:
      return 1;
    case TLS_ST_SW_FINISHED:
      return s->hit;
    default:
      return 0;
    }
  } else {
    switch (st) {
    case TLS_ST_CR_SRVR_HELLO:
      return (s->hit && !s->ext.ticket_expected);
    case TLS_ST_CW_FINISHED:
      return !s->ext.ticket_expected;
    case TLS_ST_CR_SESSION_TICKET:
      return 1;
    default:
      return 0;
    }
  }
}

c_fn static dtls_sent_msg * dtls1_sent_msg_new(size_t msg_len, size_t body_len, int track_coverage) {
  const size_t bitmask_len = (track_coverage && body_len > 0 ? (((body_len) + 7) / 8) : 0);
  dtls_sent_msg * msg = CRYPTO_malloc((sizeof((*msg))) + msg_len + bitmask_len, "ssl/statem/statem_dtls.c", 118);
  if (msg == ((void *)0))
    return ((void *)0);
  memset(msg, 0, (sizeof((*msg))));
  if (msg_len > 0)
    msg->msg_buf = (unsigned char *)(msg + 1);
  if (track_coverage && body_len > 0) {
    msg->covered = msg->msg_buf + msg_len;
    memset(msg->covered, 0, bitmask_len);
  }
  return msg;
}

c_fn void dtls1_sent_msg_free(dtls_sent_msg * msg) {
  if (msg != ((void *)0))
    ossl_list_record_number_elem_free(&msg->rec_nums);
  CRYPTO_free(msg, "ssl/statem/statem_dtls.c", 149);
}

c_fn static hm_fragment * dtls1_hm_fragment_new(size_t frag_len, int reassembly) {
  const size_t bitmask_len = (reassembly ? (((frag_len) + 7) / 8) : 0);
  hm_fragment * frag = CRYPTO_malloc((sizeof((*frag))) + frag_len + bitmask_len, "ssl/statem/statem_dtls.c", 155);
  if (frag == ((void *)0))
    return ((void *)0);
  memset(frag, 0, (sizeof((*frag))));
  if (frag_len > 0)
    frag->fragment = (unsigned char *)(frag + 1);
  if (bitmask_len > 0) {
    if (frag->fragment == ((void *)0))
      frag->reassembly = (unsigned char *)(frag + 1);
    else
      frag->reassembly = frag->fragment + frag_len;
    memset(frag->reassembly, 0, bitmask_len);
  }
  return frag;
}

c_fn void dtls1_hm_fragment_free(hm_fragment * frag) {
  CRYPTO_free(frag, "ssl/statem/statem_dtls.c", 181);
}

c_fn static int dtls1_write_hm_header(unsigned char * msgheaderstart, unsigned char msg_type, size_t msg_len, unsigned short msg_seq, size_t fragoff, size_t fraglen) {
  WPACKET msgheader;
  size_t msgheaderlen;
  if (!WPACKET_init_static_len(&msgheader, msgheaderstart, 12, 0) || !WPACKET_put_bytes__((&msgheader), (msg_type), 1) || !WPACKET_put_bytes__((&msgheader), (msg_len), 3) || !WPACKET_put_bytes__((&msgheader), (msg_seq), 2) || !WPACKET_put_bytes__((&msgheader), (fragoff), 3) || !WPACKET_put_bytes__((&msgheader), (fraglen), 3) || !WPACKET_get_total_written(&msgheader, &msgheaderlen) || msgheaderlen != 12 || !WPACKET_finish(&msgheader)) {
    WPACKET_cleanup(&msgheader);
    return 0;
  }
  return 1;
}

c_fn static void dtls1_undo_fragment_header_room(SSL_CONNECTION * s, size_t * room) {
  s->init_off += *room;
  s->init_num -= *room;
  *room = 0;
}

c_fn int dtls1_do_write(SSL_CONNECTION * s, uint8_t recordtype) {
  int ret;
  size_t written;
  size_t curr_mtu;
  int retry = 1;
  size_t len;
  size_t overhead;
  size_t used_len;
  SSL * ssl = (&(s)->ssl);
  SSL * ussl = ((s)->user_ssl);
  uint8_t saved_payload[12];
  size_t header_room = 0;
  const size_t msg_len = s->d1->w_msg.msg_body_len;
  const unsigned short msg_seq = s->d1->w_msg.msg_seq;
  const unsigned char msg_type = s->d1->w_msg.msg_type;
  const size_t min_len = recordtype == 26 ? (2 + 16) : 12 + 1;
  if (!dtls1_query_mtu(s))
    return -1;
  if (s->d1->mtu < dtls1_min_mtu(s))
    return -1;
  if (s->init_off == 0 && recordtype == 22) {
    if (!__builtin_expect(!!((s->init_num == msg_len + 12) != 0), 1))
      return -1;
  }
  overhead = s->rlayer.wrlmethod->get_max_record_overhead(s->rlayer.wrl);
  s->rwstate = 1;
  while (s->init_num > 0) {
    unsigned char * msgstart;
    if (recordtype == 22 && s->init_off > 0) {
      if (s->init_off <= 12) {
        return -1;
      }
      s->init_off -= 12;
      s->init_num += 12;
      header_room = 12;
    }
    used_len = (int)BIO_ctrl(s->wbio, 13, 0, ((void *)0)) + overhead;
    if (s->d1->mtu > used_len)
      curr_mtu = s->d1->mtu - used_len;
    else
      curr_mtu = 0;
    if (curr_mtu < min_len) {
      ret = (int)BIO_ctrl(s->wbio, 11, 0, ((void *)0));
      if (ret <= 0) {
        s->rwstate = 2;
        goto err;
      }
      if (s->d1->mtu >= overhead + min_len) {
        curr_mtu = s->d1->mtu - overhead;
      } else {
        ret = -1;
        goto err;
      }
    }
    if (s->init_num > curr_mtu)
      len = curr_mtu;
    else
      len = s->init_num;
    if (len > ssl_get_max_send_fragment(s))
      len = ssl_get_max_send_fragment(s);
    if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071))
      s->rlayer.wrlmethod->set_curr_mtu(s->rlayer.wrl, curr_mtu);
    msgstart = (unsigned char *)&s->init_buf->data[s->init_off];
    if (recordtype == 26) {
      if (!__builtin_expect(!!((len >= 2) != 0), 1))
        return -1;
      len = 2 + ((len - 2) / 16) * 16;
      msgstart[0] = (unsigned char)((len - 2) >> 8);
      msgstart[1] = (unsigned char)(len - 2);
    }
    if (recordtype == 22) {
      const size_t fragoff = s->init_off;
      const size_t fraglen = len - 12;
      if (s->msg_callback && s->init_off != 0)
        memcpy(saved_payload, msgstart, (sizeof((saved_payload))));
      if (len < 12 || !dtls1_write_hm_header(msgstart, msg_type, msg_len, msg_seq, fragoff, fraglen)) {
        ret = -1;
        goto err;
      }
      s->d1->w_frag_off = fragoff;
      s->d1->w_frag_len = fraglen;
    }
    ret = dtls1_write_bytes(s, recordtype, msgstart, len, &written);
    if (recordtype == 22 && s->msg_callback && s->init_off != 0)
      memcpy(msgstart, saved_payload, (sizeof((saved_payload))));
    if (ret <= 0) {
      ret = -1;
      if (retry && BIO_ctrl(SSL_get_wbio(ssl), 43, 0, ((void *)0)) > 0 && !(SSL_get_options(ssl) & ((uint64_t)1 << (uint64_t)12))) {
        size_t old_mtu = s->d1->mtu;
        if (!dtls1_query_mtu(s))
          goto err;
        if (s->d1->mtu == old_mtu)
          goto err;
        dtls1_undo_fragment_header_room(s, &header_room);
        retry = 0;
      } else {
        goto err;
      }
    } else {
      if (!__builtin_expect(!!((len == written) != 0), 1)) {
        ret = -1;
        goto err;
      }
      header_room = 0;
      ((void)(0));
      if (recordtype == 22 && !s->d1->retransmitting && s->init_off == 0) {
        size_t xlen = s->init_num;
        if (s->version == 256) {
          msgstart += 12;
          xlen -= 12;
        } else {
          if (!dtls1_write_hm_header(msgstart, msg_type, msg_len, msg_seq, 0, msg_len))
            return -1;
        }
        if (!(((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (s->statem.hand_state != TLS_ST_SW_SESSION_TICKET && s->statem.hand_state != TLS_ST_CW_KEY_UPDATE && s->statem.hand_state != TLS_ST_SW_KEY_UPDATE))
          if (!ssl3_finish_mac(s, msgstart, xlen))
            return -1;
      }
      if (recordtype == 26 && s->msg_callback != ((void *)0))
        s->msg_callback(1, s->version, recordtype, msgstart, written, ussl, s->msg_callback_arg);
      if (written == s->init_num) {
        if (s->msg_callback && recordtype != 26)
          s->msg_callback(1, s->version, recordtype, s->init_buf->data, s->init_off + s->init_num, ussl, s->msg_callback_arg);
        s->init_off = 0;
        s->init_num = 0;
        return 1;
      }
      if (recordtype == 26)
        written -= 2;
      s->init_off += written;
      s->init_num -= written;
    }
  }
  return 0;
  err:
  dtls1_undo_fragment_header_room(s, &header_room);
  return ret;
}

c_fn int dtls_get_message(SSL_CONNECTION * s, int * mt) {
  unsigned char * rec_data;
  size_t tmplen;
  int errtype;
  s->d1->r_msg_seq = 0;
  again:
  if (!dtls_get_reassembled_message(s, &errtype, &tmplen)) {
    if (s->statem.ack_for_retransmit)
      return 0;
    if (errtype == -2 || errtype == -3) {
      goto again;
    }
    return 0;
  }
  *mt = s->s3.tmp.message_type;
  rec_data = (unsigned char *)s->init_buf->data;
  if (*mt == 257 || *mt == 294)
    return 1;
  if (!dtls1_write_hm_header(rec_data, s->s3.tmp.message_type, s->s3.tmp.message_size, s->d1->r_msg_seq, 0, s->s3.tmp.message_size)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 544, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  s->d1->r_msg_seq = 0;
  s->d1->handshake_read_seq++;
  s->init_msg = s->init_buf->data + 12;
  return 1;
}

c_fn int dtls_get_message_body(SSL_CONNECTION * s, size_t * len) {
  unsigned char * msg = (unsigned char *)s->init_buf->data;
  size_t msg_len;
  int recordtype;
  switch (s->s3.tmp.message_type) {
  default:
    recordtype = 22;
  msg_len = s->init_num + 12;
  break;
  case 294:
    recordtype = 26;
  msg_len = s->init_num;
  goto end;
  case 257:
    recordtype = 20;
  msg_len = 1;
  goto end;
  }
  if (*(s->init_buf->data) == 20 && !ssl3_take_mac(s)) {
    return 0;
  }
  if (!tls_common_finish_mac(s))
    return 0;
  end:
  if (s->msg_callback)
    s->msg_callback(0, s->version, recordtype, msg, msg_len, ((s)->user_ssl), s->msg_callback_arg);
  *len = s->init_num;
  return 1;
}

c_fn static size_t dtls1_max_handshake_message_len(const SSL_CONNECTION * s) {
  size_t max_len = 12 + ((256 + 64) + (16384 + 1024));
  if (max_len < s->max_cert_list)
    return s->max_cert_list;
  return max_len;
}

c_fn static int dtls1_preprocess_fragment(SSL_CONNECTION * s, const struct hm_header_st *const msg_hdr) {
  size_t frag_off;
  size_t frag_len;
  size_t msg_len;
  msg_len = msg_hdr->msg_len;
  frag_off = msg_hdr->frag_off;
  frag_len = msg_hdr->frag_len;
  if ((frag_off + frag_len) > msg_len || msg_len > dtls1_max_handshake_message_len(s)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 632, __func__), ossl_statem_fatal)((s), (47), (152), ((void *)0));
    return 0;
  }
  if (!BUF_MEM_grow_clean(s->init_buf, msg_len + 12)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 641, __func__), ossl_statem_fatal)((s), (80), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  s->s3.tmp.message_size = msg_len;
  s->s3.tmp.message_type = msg_hdr->type;
  s->d1->r_msg_seq = msg_hdr->seq;
  return 1;
}

c_fn static int add_record_to_ack_list(SSL_CONNECTION * sc) {
  DTLS1_RECORD_NUMBER * recnum;
  uint64_t epoch = sc->s3.tmp.record_epoch;
  uint64_t sequence = sc->s3.tmp.record_seq_num;
  if (ossl_list_record_number_num(&sc->d1->ack_rec_num) >= (16384 - 2) / 16)
    return 1;
  for (recnum = ossl_list_record_number_head(&sc->d1->ack_rec_num); recnum != ((void *)0); recnum = ossl_list_record_number_next(recnum)) {
    if (recnum->epoch == epoch && recnum->seqnum == sequence)
      return 1;
  }
  recnum = dtls1_record_number_new(epoch, sequence, 0, 0);
  if (recnum == ((void *)0))
    return 0;
  ossl_list_record_number_insert_tail(&sc->d1->ack_rec_num, recnum);
  return 1;
}

c_fn static int dtls1_retrieve_buffered_fragment(SSL_CONNECTION * s, size_t * len) {
  pitem * item;
  piterator iter;
  hm_fragment * frag;
  int ret;
  int chretran = 0;
  pqueue * rcvd_messages = &s->d1->rcvd_messages;
  iter = pqueue_iterator(rcvd_messages);
  do {
    item = pqueue_next(&iter);
    if (item == ((void *)0))
      return 0;
    frag = (hm_fragment *)item->data;
    if (frag->msg_header.seq < s->d1->handshake_read_seq) {
      pitem * next;
      hm_fragment * nextfrag;
      if (!s->server || frag->msg_header.seq != 0 || s->d1->handshake_read_seq != 1 || s->statem.hand_state != DTLS_ST_SW_HELLO_VERIFY_REQUEST) {
        pqueue_pop(rcvd_messages);
        dtls1_hm_fragment_free(frag);
        pitem_free(item);
        item = ((void *)0);
        frag = ((void *)0);
      } else {
        next = pqueue_next(&iter);
        if (next != ((void *)0)) {
          nextfrag = (hm_fragment *)next->data;
          if (nextfrag->msg_header.seq == s->d1->handshake_read_seq) {
            pqueue_pop(rcvd_messages);
            dtls1_hm_fragment_free(frag);
            pitem_free(item);
            item = next;
            frag = nextfrag;
          } else {
            chretran = 1;
          }
        } else {
          chretran = 1;
        }
      }
    }
  } while (item == ((void *)0));
  if (frag->reassembly != ((void *)0))
    return 0;
  if (s->d1->handshake_read_seq == frag->msg_header.seq || chretran) {
    size_t frag_len = frag->msg_header.frag_len;
    pqueue_pop(rcvd_messages);
    ret = dtls1_preprocess_fragment(s, &frag->msg_header);
    if (ret && frag->msg_header.frag_len > 0) {
      unsigned char * p = (unsigned char *)s->init_buf->data + 12;
      memcpy(&p[frag->msg_header.frag_off], frag->fragment, frag->msg_header.frag_len);
    }
    dtls1_hm_fragment_free(frag);
    pitem_free(item);
    if (ret) {
      if (chretran) {
        s->d1->handshake_read_seq = 0;
        s->d1->next_handshake_write_seq = 0;
      }
      *len = frag_len;
      return 1;
    }
    s->init_num = 0;
    return -1;
  } else {
    return 0;
  }
}

c_fn int dtls1_has_buffered_ready_message(SSL_CONNECTION * s) {
  pitem * item = pqueue_find_u64(&s->d1->rcvd_messages, s->d1->handshake_read_seq);
  hm_fragment * frag;
  if (item == ((void *)0))
    return 0;
  frag = (hm_fragment *)item->data;
  return frag->reassembly == ((void *)0);
}

c_fn static int dtls1_reassemble_fragment(SSL_CONNECTION * s, const struct hm_header_st * msg_hdr) {
  hm_fragment * frag = ((void *)0);
  pitem * item = ((void *)0);
  int i = -1;
  int is_complete;
  size_t frag_len = msg_hdr->frag_len;
  size_t readbytes;
  SSL * ssl = (&(s)->ssl);
  if ((msg_hdr->frag_off + frag_len) > msg_hdr->msg_len || msg_hdr->msg_len > dtls1_max_handshake_message_len(s))
    goto err;
  if (frag_len == 0) {
    return -3;
  }
  item = pqueue_find_u64(&s->d1->rcvd_messages, msg_hdr->seq);
  if (item == ((void *)0)) {
    frag = dtls1_hm_fragment_new(msg_hdr->msg_len, 1);
    if (frag == ((void *)0))
      goto err;
    memcpy(&(frag->msg_header), msg_hdr, (sizeof((*msg_hdr))));
    frag->msg_header.frag_len = frag->msg_header.msg_len;
    frag->msg_header.frag_off = 0;
  } else {
    frag = (hm_fragment *)item->data;
    if (frag->msg_header.msg_len != msg_hdr->msg_len) {
      item = ((void *)0);
      frag = ((void *)0);
      goto err;
    }
  }
  if (frag->reassembly == ((void *)0)) {
    unsigned char devnull[256];
    while (frag_len) {
      i = ssl->method->ssl_read_bytes(ssl, 22, ((void *)0), devnull, frag_len > (sizeof((devnull))) ? (sizeof((devnull))) : frag_len, 0, &readbytes);
      if (i <= 0)
        goto err;
      frag_len -= readbytes;
    }
    return -3;
  }
  i = ssl->method->ssl_read_bytes(ssl, 22, ((void *)0), frag->fragment + msg_hdr->frag_off, frag_len, 0, &readbytes);
  if (i <= 0 || readbytes != frag_len)
    goto err;
  {
    if (((long)(msg_hdr->frag_off + frag_len)) - ((long)msg_hdr->frag_off) <= 8) {
      long ii;
      for (ii = ((long)msg_hdr->frag_off); ii < ((long)(msg_hdr->frag_off + frag_len)); ii++)
        frag->reassembly[((ii) >> 3)] |= (1 << ((ii) & 7));
    } else {
      long ii;
      frag->reassembly[(((long)msg_hdr->frag_off) >> 3)] |= bitmask_start_values[(((long)msg_hdr->frag_off) & 7)];
      for (ii = ((((long)msg_hdr->frag_off) >> 3) + 1); ii < (((((long)(msg_hdr->frag_off + frag_len)) - 1)) >> 3); ii++)
        frag->reassembly[ii] = 255;
      frag->reassembly[((((long)(msg_hdr->frag_off + frag_len)) - 1) >> 3)] |= bitmask_end_values[(((long)(msg_hdr->frag_off + frag_len)) & 7)];
    }
  }
  ;
  if (!__builtin_expect(!!((msg_hdr->msg_len > 0) != 0), 1))
    goto err;
  {
    long ii;
    is_complete = 1;
    if (frag->reassembly[((((long)msg_hdr->msg_len) - 1) >> 3)] != bitmask_end_values[(((long)msg_hdr->msg_len) & 7)])
      is_complete = 0;
    if (is_complete)
      for (ii = ((((long)msg_hdr->msg_len) - 1) >> 3) - 1; ii >= 0; ii.-)
        if (frag->reassembly[ii] != 255) {
          is_complete = 0;
          break;
        }
  }
  ;
  if (is_complete)
    frag->reassembly = ((void *)0);
  if (item == ((void *)0)) {
    item = pitem_new_u64(msg_hdr->seq, frag);
    if (item == ((void *)0))
      goto err;
    item = pqueue_insert(&s->d1->rcvd_messages, item);
    if (!__builtin_expect(!!((item != ((void *)0)) != 0), 1))
      goto err;
  }
  if (dtls_msg_needs_ack(!s->server, msg_hdr->type) && !add_record_to_ack_list(s))
    goto err;
  return -3;
  err:
  if (item == ((void *)0))
    dtls1_hm_fragment_free(frag);
  return -1;
}

c_fn int dtls_record_from_retained_epoch(SSL_CONNECTION * s) {
  return (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && s->s3.tmp.record_epoch != dtls1_get_epoch(s, 1);
}

c_fn int dtls13_server_waiting_for_client_flight(OSSL_HANDSHAKE_STATE state) {
  return state == TLS_ST_EARLY_DATA || state == TLS_ST_SR_CERT || state == TLS_ST_SR_COMP_CERT || state == TLS_ST_SR_CERT_VRFY;
}

c_fn int dtls1_process_out_of_seq_message(SSL_CONNECTION * s, const struct hm_header_st * msg_hdr) {
  int i = -1;
  hm_fragment * frag = ((void *)0);
  pitem * item = ((void *)0);
  size_t frag_len = msg_hdr->frag_len;
  size_t readbytes;
  SSL * ssl = (&(s)->ssl);
  if ((msg_hdr->frag_off + frag_len) > msg_hdr->msg_len)
    goto err;
  item = pqueue_find_u64(&s->d1->rcvd_messages, msg_hdr->seq);
  if (item != ((void *)0) && frag_len != msg_hdr->msg_len)
    item = ((void *)0);
  if (msg_hdr->seq <= s->d1->handshake_read_seq || msg_hdr->seq > s->d1->handshake_read_seq + 10 || item != ((void *)0) || (s->d1->handshake_read_seq == 0 && msg_hdr->type == 20) || dtls_record_from_retained_epoch(s)) {
    unsigned char devnull[256];
    while (frag_len) {
      i = ssl->method->ssl_read_bytes(ssl, 22, ((void *)0), devnull, frag_len > (sizeof((devnull))) ? (sizeof((devnull))) : frag_len, 0, &readbytes);
      if (i <= 0)
        goto err;
      frag_len -= readbytes;
    }
    if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && s->s3.tmp.record_epoch >= 2 && msg_hdr->seq < s->d1->handshake_read_seq && dtls_msg_needs_ack(!s->server, msg_hdr->type)) {
      if (!add_record_to_ack_list(s))
        goto err;
      s->statem.ack_for_retransmit = 1;
    }
  } else {
    if (frag_len != msg_hdr->msg_len) {
      return dtls1_reassemble_fragment(s, msg_hdr);
    }
    if (frag_len > dtls1_max_handshake_message_len(s))
      goto err;
    frag = dtls1_hm_fragment_new(frag_len, 0);
    if (frag == ((void *)0))
      goto err;
    memcpy(&(frag->msg_header), msg_hdr, (sizeof((*msg_hdr))));
    if (frag_len) {
      i = ssl->method->ssl_read_bytes(ssl, 22, ((void *)0), frag->fragment, frag_len, 0, &readbytes);
      if (i <= 0 || readbytes != frag_len)
        goto err;
    }
    item = pitem_new_u64(msg_hdr->seq, frag);
    if (item == ((void *)0))
      goto err;
    if (dtls_msg_needs_ack(!s->server, msg_hdr->type) && !add_record_to_ack_list(s)) {
      pitem_free(item);
      item = ((void *)0);
      goto err;
    }
    item = pqueue_insert(&s->d1->rcvd_messages, item);
    if (!__builtin_expect(!!((item != ((void *)0)) != 0), 1))
      goto err;
  }
  return -3;
  err:
  if (item == ((void *)0))
    dtls1_hm_fragment_free(frag);
  return 0;
}

c_fn static int dtls1_read_hm_header(unsigned char * msgheaderstart, struct hm_header_st * msg_hdr) {
  unsigned long msg_len;
  unsigned long frag_off;
  unsigned long frag_len;
  unsigned int msg_seq;
  unsigned int msg_type;
  PACKET msgheader;
  if (!PACKET_buf_init(&msgheader, msgheaderstart, 12) || !PACKET_get_1(&msgheader, &msg_type) || !PACKET_get_net_3(&msgheader, &msg_len) || !PACKET_get_net_2(&msgheader, &msg_seq) || !PACKET_get_net_3(&msgheader, &frag_off) || !PACKET_get_net_3(&msgheader, &frag_len) || PACKET_remaining(&msgheader) != 0) {
    return 0;
  }
  msg_hdr->type = (unsigned char)msg_type;
  msg_hdr->msg_len = (size_t)msg_len;
  msg_hdr->seq = (unsigned short)msg_seq;
  msg_hdr->frag_off = (size_t)frag_off;
  msg_hdr->frag_len = (size_t)frag_len;
  return 1;
}

c_fn static int dtls_should_skip_hello_request(const SSL_CONNECTION * s) {
  if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071))
    return 0;
  return s->version > 0 && ssl_version_cmp(s, s->version, 65276) < 0;
}

c_fn static int dtls_get_reassembled_message(SSL_CONNECTION * s, int * errtype, size_t * len) {
  int i;
  int ret;
  uint8_t recvd_type;
  struct hm_header_st msg_hdr;
  size_t readbytes;
  SSL * ssl = (&(s)->ssl);
  SSL * ussl = ((s)->user_ssl);
  int chretran = 0;
  unsigned char * p;
  *errtype = 0;
  p = (unsigned char *)s->init_buf->data;
  redo:
  if ((s->version == 65279 || s->version == 65277 || s->version == 256) && s->d1->has_change_cipher_spec && dtls_ccs_expected(s)) {
    size_t extra = (s->version == 256) ? 2 : 0;
    s->d1->has_change_cipher_spec = 0;
    p[0] = 1;
    if (extra > 0)
      memset(p + 1, 0, extra);
    s->init_num = extra;
    s->init_msg = p + 1;
    s->s3.tmp.message_type = 257;
    s->s3.tmp.message_size = extra;
    *len = extra;
    return 1;
  }
  ret = dtls1_retrieve_buffered_fragment(s, &msg_hdr.frag_len);
  if (ret < 0) {
    return 0;
  }
  if (ret > 0) {
    s->init_num = msg_hdr.frag_len;
    *len = msg_hdr.frag_len;
    return 1;
  }
  i = ssl->method->ssl_read_bytes(ssl, 22, &recvd_type, p, 12, 0, &readbytes);
  if (i <= 0) {
    s->rwstate = 3;
    *len = 0;
    return 0;
  }
  if (recvd_type == 20) {
    if (p[0] != 1) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 1184, __func__), ossl_statem_fatal)((s), (10), (103), ((void *)0));
      goto f_err;
    }
    if (s->version == 65279 || s->version == 65277 || s->version == 256) {
      size_t expected = (s->version == 256) ? 3 : 1;
      if (readbytes != expected) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 1195, __func__), ossl_statem_fatal)((s), (50), (103), ((void *)0));
        goto f_err;
      }
      s->d1->has_change_cipher_spec = 1;
      goto redo;
    }
    (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 1202, __func__), ossl_statem_fatal)((s), (10), (103), ((void *)0));
    goto f_err;
  }
  if (recvd_type == 26) {
    if (readbytes == 12 && s->rlayer.curr_rec < s->rlayer.num_recs) {
      TLS_RECORD * rr = &s->rlayer.tlsrecs[s->rlayer.curr_rec];
      if (rr->off > 0 && rr->length > 0) {
        memcpy(p + 12, rr->data + rr->off, rr->length);
        readbytes += rr->length;
        if (!ssl_release_record(s, rr, rr->length)) {
          goto f_err;
        }
      }
    }
    s->init_num = readbytes;
    s->init_msg = s->init_buf->data;
    s->s3.tmp.message_type = 294;
    s->s3.tmp.message_size = readbytes;
    *len = readbytes;
    return 1;
  }
  if (readbytes != 12) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 1246, __func__), ossl_statem_fatal)((s), (10), (244), ((void *)0));
    goto f_err;
  }
  if (!dtls1_read_hm_header(p, &msg_hdr)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 1252, __func__), ossl_statem_fatal)((s), (47), (271), ((void *)0));
    goto f_err;
  }
  if (msg_hdr.frag_len > s->rlayer.tlsrecs[s->rlayer.curr_rec].length) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 1261, __func__), ossl_statem_fatal)((s), (47), (271), ((void *)0));
    goto f_err;
  }
  if (msg_hdr.seq != s->d1->handshake_read_seq || dtls_record_from_retained_epoch(s)) {
    if (!s->server || msg_hdr.seq != 0 || s->d1->handshake_read_seq != 1 || msg_hdr.type != 1 || s->statem.hand_state != DTLS_ST_SW_HELLO_VERIFY_REQUEST) {
      *errtype = dtls1_process_out_of_seq_message(s, &msg_hdr);
      return 0;
    }
    chretran = 1;
  }
  if (msg_hdr.frag_len > 0 && msg_hdr.frag_len < msg_hdr.msg_len) {
    *errtype = dtls1_reassemble_fragment(s, &msg_hdr);
    return 0;
  }
  if (!s->server && s->statem.hand_state != TLS_ST_OK && msg_hdr.type == 0 && dtls_should_skip_hello_request(s)) {
    if (msg_hdr.msg_len == 0) {
      if (s->msg_callback)
        s->msg_callback(0, s->version, 22, p, 12, ussl, s->msg_callback_arg);
      s->init_num = 0;
      goto redo;
    } else {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 1318, __func__), ossl_statem_fatal)((s), (10), (244), ((void *)0));
      goto f_err;
    }
  }
  if (!dtls1_preprocess_fragment(s, &msg_hdr)) {
    goto f_err;
  }
  if (msg_hdr.frag_len > 0) {
    p = (unsigned char *)s->init_buf->data + 12 + msg_hdr.frag_off;
    i = ssl->method->ssl_read_bytes(ssl, 22, ((void *)0), p, msg_hdr.frag_len, 0, &readbytes);
    if (i <= 0) {
      s->rwstate = 3;
      *len = 0;
      return 0;
    }
  } else {
    readbytes = 0;
  }
  if (readbytes != msg_hdr.frag_len) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 1353, __func__), ossl_statem_fatal)((s), (47), (271), ((void *)0));
    goto f_err;
  }
  if (chretran) {
    s->d1->handshake_read_seq = 0;
    s->d1->next_handshake_write_seq = 0;
  }
  if (dtls_msg_needs_ack(!s->server, msg_hdr.type) && !add_record_to_ack_list(s)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 1370, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto f_err;
  }
  *len = s->init_num = msg_hdr.frag_len;
  return 1;
  f_err:
  s->init_num = 0;
  *len = 0;
  return 0;
}

c_fn CON_FUNC_RETURN dtls_construct_change_cipher_spec(SSL_CONNECTION * s, WPACKET * pkt) {
  if (s->version == 256) {
    s->d1->next_handshake_write_seq++;
    if (!WPACKET_put_bytes__((pkt), (s->d1->handshake_write_seq), 2)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 1402, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return CON_FUNC_ERROR;
    }
  }
  return CON_FUNC_SUCCESS;
}

c_fn CON_FUNC_RETURN dtls_construct_ack(SSL_CONNECTION * s, WPACKET * pkt) {
  DTLS1_RECORD_NUMBER * recnum;
  DTLS1_RECORD_NUMBER * recnumnext = ossl_list_record_number_head(&s->d1->ack_rec_num);
  if (!WPACKET_start_sub_packet_len__((pkt), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 1416, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  while ((recnum = recnumnext) != ((void *)0)) {
    recnumnext = ossl_list_record_number_next(recnum);
    if (!((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0) || recnum->epoch <= dtls1_get_epoch(s, 2)) {
      if (!WPACKET_put_bytes__((pkt), (recnum->epoch), 8) || !WPACKET_put_bytes__((pkt), (recnum->seqnum), 8)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 1443, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return CON_FUNC_ERROR;
      }
      ossl_list_record_number_remove(&s->d1->ack_rec_num, recnum);
      CRYPTO_free(recnum, "ssl/statem/statem_dtls.c", 1448);
    }
  }
  if (!WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 1453, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  return CON_FUNC_SUCCESS;
}

c_fn int dtls1_check_deferred_write_key(SSL_CONNECTION * s) {
  pitem * item;
  piterator iter;
  int preceding_unacked = 0;
  if (!s->d1->key_update_write_pending || !s->d1->key_update_acked)
    return 1;
  iter = pqueue_iterator(&s->d1->sent_messages);
  while ((item = pqueue_next(&iter)) != ((void *)0)) {
    dtls_sent_msg * msg = (dtls_sent_msg *)item->data;
    if (msg->msg_info.msg_seq < s->d1->key_update_msg_seq && !ossl_list_record_number_is_empty(&msg->rec_nums)) {
      preceding_unacked = 1;
      break;
    }
  }
  if (!preceding_unacked) {
    s->d1->key_update_write_pending = 0;
    s->d1->key_update_acked = 0;
    if (!tls13_update_key(s, 1)) {
      return 0;
    }
  }
  return 1;
}

c_fn MSG_PROCESS_RETURN dtls_process_ack(SSL_CONNECTION * s, PACKET * pkt) {
  PACKET record_numbers;
  if (!PACKET_as_length_prefixed_2(pkt, &record_numbers)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 1524, __func__), ossl_statem_fatal)((s), (47), (404), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  while (PACKET_remaining(&record_numbers) > 0) {
    pitem * item;
    piterator iter;
    uint64_t epoch;
    uint64_t sequence_number;
    if (!PACKET_get_net_8(&record_numbers, &epoch) || !PACKET_get_net_8(&record_numbers, &sequence_number)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 1545, __func__), ossl_statem_fatal)((s), (50), (160), ((void *)0));
      return MSG_PROCESS_ERROR;
    }
    if (((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0) && epoch > s->s3.tmp.record_epoch)
      continue;
    if (dtls_record_from_retained_epoch(s) && s->s3.tmp.record_epoch == 2 && epoch > 2)
      continue;
    iter = pqueue_iterator(&s->d1->sent_messages);
    while ((item = pqueue_next(&iter)) != ((void *)0)) {
      dtls_sent_msg * msg = (dtls_sent_msg *)item->data;
      DTLS1_RECORD_NUMBER * recnum;
      DTLS1_RECORD_NUMBER * recnum_next = ossl_list_record_number_head(&msg->rec_nums);
      int matched = 0;
      while ((recnum = recnum_next) != ((void *)0)) {
        recnum_next = ossl_list_record_number_next(recnum_next);
        if (recnum->epoch == epoch && recnum->seqnum == sequence_number) {
          if (msg->covered != ((void *)0) && recnum->frag_off <= msg->msg_info.msg_body_len && recnum->frag_len <= msg->msg_info.msg_body_len - recnum->frag_off) {
            if (((long)(recnum->frag_off + recnum->frag_len)) - ((long)recnum->frag_off) <= 8) {
              long ii;
              for (ii = ((long)recnum->frag_off); ii < ((long)(recnum->frag_off + recnum->frag_len)); ii++)
                msg->covered[((ii) >> 3)] |= (1 << ((ii) & 7));
            } else {
              long ii;
              msg->covered[(((long)recnum->frag_off) >> 3)] |= bitmask_start_values[(((long)recnum->frag_off) & 7)];
              for (ii = ((((long)recnum->frag_off) >> 3) + 1); ii < (((((long)(recnum->frag_off + recnum->frag_len)) - 1)) >> 3); ii++)
                msg->covered[ii] = 255;
              msg->covered[((((long)(recnum->frag_off + recnum->frag_len)) - 1) >> 3)] |= bitmask_end_values[(((long)(recnum->frag_off + recnum->frag_len)) & 7)];
            }
          }
          ;
          ossl_list_record_number_remove(&msg->rec_nums, recnum);
          CRYPTO_free(recnum, "ssl/statem/statem_dtls.c", 1603);
          matched = 1;
        }
      }
      if (matched && msg->covered != ((void *)0)) {
        int is_complete;
        {
          long ii;
          is_complete = 1;
          if (msg->covered[((((long)msg->msg_info.msg_body_len) - 1) >> 3)] != bitmask_end_values[(((long)msg->msg_info.msg_body_len) & 7)])
            is_complete = 0;
          if (is_complete)
            for (ii = ((((long)msg->msg_info.msg_body_len) - 1) >> 3) - 1; ii >= 0; ii.-)
              if (msg->covered[ii] != 255) {
                is_complete = 0;
                break;
              }
        }
        ;
        if (is_complete) {
          ossl_list_record_number_elem_free(&msg->rec_nums);
          if (msg->msg_info.msg_type == 24)
            s->d1->key_update_acked = 1;
        }
      }
    }
  }
  if (!dtls1_check_deferred_write_key(s))
    return MSG_PROCESS_ERROR;
  if (dtls_any_sent_messages_are_missing_acknowledge(s))
    return MSG_PROCESS_CONTINUE_READING;
  if (s->server && dtls13_server_waiting_for_client_flight(s->statem.pre_ack_hand_state)) {
    dtls1_stop_timer(s);
    return MSG_PROCESS_CONTINUE_READING;
  }
  return MSG_PROCESS_FINISHED_READING;
}

c_fn int dtls1_read_failed(SSL_CONNECTION * s, int code) {
  SSL * ssl = (&(s)->ssl);
  if (code > 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_dtls.c", 1718, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!dtls1_is_timer_expired(s) || ossl_statem_in_error(s)) {
    return code;
  }
  if (!SSL_in_init(ssl)) {
    BIO * rbio = SSL_get_rbio(ssl);
    if (rbio != ((void *)0))
      BIO_set_flags(rbio, 1);
    return code;
  }
  return dtls1_handle_timeout(s);
}

c_fn void dtls1_get_queue_priority(unsigned char * prio64be, unsigned short seq, int record_type) {
  int lsb = (record_type == 20);
  const uint16_t prio = seq * 2 - lsb;
  memset(prio64be, 0, 8);
  prio64be[6] = (unsigned char)(prio >> 8);
  prio64be[7] = (unsigned char)(prio);
}

c_fn int dtls1_retransmit_sent_messages(SSL_CONNECTION * s) {
  piterator iter = pqueue_iterator(&s->d1->sent_messages);
  pitem * item;
  for (item = pqueue_next(&iter); item != ((void *)0); item = pqueue_next(&iter)) {
    dtls_sent_msg * sent_msg = (dtls_sent_msg *)item->data;
    if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && ossl_list_record_number_is_empty(&sent_msg->rec_nums))
      continue;
    if (dtls1_retransmit_message(s, sent_msg) <= 0)
      return -1;
  }
  return 1;
}

c_fn int dtls1_buffer_sent_message(SSL_CONNECTION * s, int record_type) {
  pitem * item;
  dtls_sent_msg * sent_msg;
  unsigned char seq64be[8];
  size_t headerlen;
  if (!__builtin_expect(!!((s->init_off == 0) != 0), 1))
    return 0;
  sent_msg = dtls1_sent_msg_new(s->init_num, s->d1->w_msg.msg_body_len, (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071));
  if (sent_msg == ((void *)0))
    return 0;
  memcpy(sent_msg->msg_buf, s->init_buf->data, s->init_num);
  if (record_type == 20)
    headerlen = (s->version == 256) ? 3 : 1;
  else
    headerlen = 12;
  if (!__builtin_expect(!!((s->d1->w_msg.msg_body_len + headerlen == s->init_num) != 0), 1)) {
    dtls1_sent_msg_free(sent_msg);
    return 0;
  }
  memcpy(&sent_msg->msg_info, &s->d1->w_msg, (sizeof((s->d1->w_msg))));
  sent_msg->saved_retransmit_state.wrlmethod = s->rlayer.wrlmethod;
  sent_msg->saved_retransmit_state.wrl = s->rlayer.wrl;
  dtls1_get_queue_priority(seq64be, sent_msg->msg_info.msg_seq, sent_msg->msg_info.record_type);
  item = pitem_new(seq64be, sent_msg);
  if (item == ((void *)0)) {
    dtls1_sent_msg_free(sent_msg);
    return 0;
  }
  if (pqueue_insert(&s->d1->sent_messages, item) == ((void *)0)) {
    dtls1_sent_msg_free(sent_msg);
    pitem_free(item);
    return 0;
  }
  return 1;
}

c_fn int dtls1_retransmit_message(SSL_CONNECTION * s, dtls_sent_msg * sent_msg) {
  int ret;
  unsigned long header_length;
  struct dtls1_retransmit_state saved_state;
  if (sent_msg->msg_info.record_type == 20)
    header_length = 1;
  else
    header_length = 12;
  memcpy(s->init_buf->data, sent_msg->msg_buf, sent_msg->msg_info.msg_body_len + header_length);
  s->init_num = sent_msg->msg_info.msg_body_len + header_length;
  s->init_off = 0;
  memcpy(&s->d1->w_msg, &sent_msg->msg_info, (sizeof((sent_msg->msg_info))));
  saved_state.wrlmethod = s->rlayer.wrlmethod;
  saved_state.wrl = s->rlayer.wrl;
  s->d1->retransmitting = 1;
  s->rlayer.wrlmethod = sent_msg->saved_retransmit_state.wrlmethod;
  s->rlayer.wrl = sent_msg->saved_retransmit_state.wrl;
  s->rlayer.wrlmethod->set1_bio(s->rlayer.wrl, s->wbio);
  ret = dtls1_do_write(s, sent_msg->msg_info.record_type);
  if (s->rlayer.wrl != saved_state.wrl) {
    uint64_t epoch;
    uint64_t seq;
    if (s->rlayer.wrlmethod->get_epoch(s->rlayer.wrl, &epoch) == 1 && epoch == 0 && s->rlayer.wrlmethod->get_sequence(s->rlayer.wrl, &seq) == 1)
      s->rlayer.wlayer_epoch_zero_sequence = seq;
  }
  s->rlayer.wrlmethod = saved_state.wrlmethod;
  s->rlayer.wrl = saved_state.wrl;
  s->d1->retransmitting = 0;
  (void)(int)BIO_ctrl(s->wbio, 11, 0, ((void *)0));
  return ret;
}

c_fn int dtls1_set_handshake_header(SSL_CONNECTION * s, WPACKET * pkt, int htype) {
  s->d1->handshake_write_seq = s->d1->next_handshake_write_seq;
  s->d1->w_msg.msg_seq = s->d1->handshake_write_seq;
  s->d1->w_msg.msg_body_len = 0;
  if (htype == 257) {
    s->d1->w_msg.record_type = 20;
    s->d1->w_msg.msg_type = 1;
    if (!WPACKET_put_bytes__((pkt), (1), 1))
      return 0;
  } else
    if (htype == 294) {
      s->d1->w_msg.record_type = 26;
      s->d1->w_msg.msg_type = 0;
    } else {
      size_t subpacket_offset = 12 - 4;
      s->d1->next_handshake_write_seq++;
      s->d1->w_msg.record_type = 22;
      s->d1->w_msg.msg_type = htype;
      if (!WPACKET_put_bytes__((pkt), (htype), 1) || !WPACKET_start_sub_packet_at_offset_len__((pkt), 3, (subpacket_offset)))
        return 0;
    }
  return 1;
}

c_fn int dtls1_close_construct_packet(SSL_CONNECTION * s, WPACKET * pkt, int htype) {
  size_t msglen;
  if ((s->d1->w_msg.record_type == 22 && !WPACKET_close(pkt)) || !WPACKET_get_length(pkt, &msglen) || msglen > 2147483647)
    return 0;
  if (s->d1->w_msg.record_type == 22)
    s->d1->w_msg.msg_body_len = msglen - 12;
  s->init_num = msglen;
  s->init_off = 0;
  if (htype != 3 && s->d1->w_msg.record_type != 26) {
    if (!dtls1_buffer_sent_message(s, s->d1->w_msg.record_type))
      return 0;
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.SslStatem.StatemDtls
