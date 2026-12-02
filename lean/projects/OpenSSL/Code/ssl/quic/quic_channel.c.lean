import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicChannel

open C99

c_tu_begin sourceTU "ssl/quic/quic_channel.c"


c_typedef unsigned long size_t;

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

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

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

c_proto int BIO_ADDR_copy(BIO_ADDR * dst, const BIO_ADDR * src);

c_proto void BIO_ADDR_clear(BIO_ADDR * ap);

c_proto int BIO_ADDR_family(const BIO_ADDR * ap);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto ERR_STATE * OSSL_ERR_STATE_new(void);

c_proto void OSSL_ERR_STATE_save(ERR_STATE * es);

c_proto void OSSL_ERR_STATE_restore(const ERR_STATE * es);

c_proto void OSSL_ERR_STATE_free(ERR_STATE * es);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto BUF_MEM * BUF_MEM_new(void);

c_proto void BUF_MEM_free(BUF_MEM * a);

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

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

c_typedef int (*ssl_ct_validation_cb)(const CT_POLICY_EVAL_CTX *, const struct stack_st_SCT *, void *);

c_typedef int SSL_TICKET_STATUS;

c_typedef int SSL_TICKET_RETURN;

c_typedef int (*SSL_CTX_generate_session_ticket_fn)(SSL *, void *);

c_typedef SSL_TICKET_RETURN (*SSL_CTX_decrypt_session_ticket_fn)(SSL *, SSL_SESSION *, const unsigned char *, size_t, SSL_TICKET_STATUS, void *);

c_typedef unsigned int (*DTLS_timer_cb)(SSL *, unsigned int);

c_typedef int (*SSL_allow_early_data_cb_fn)(SSL *, void *);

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

c_fwd struct quic_listener_st;

c_typedef struct quic_listener_st QUIC_LISTENER;

c_fwd struct quic_rstream_qparm_st;

c_typedef struct quic_rstream_qparm_st QUIC_RSTREAM_QPARM;

c_fwd struct ssl_connection_st;

c_proto struct ssl_connection_st * ossl_quic_obj_get0_handshake_layer(QUIC_OBJ * obj);

c_typedef void (*ossl_msg_cb)(int, int, int, const void *, size_t, SSL *, void *);

c_enum {
  QUIC_ENC_LEVEL_INITIAL = 0,
  QUIC_ENC_LEVEL_0RTT,
  QUIC_ENC_LEVEL_HANDSHAKE,
  QUIC_ENC_LEVEL_1RTT,
  QUIC_ENC_LEVEL_NUM
};

c_enum { QUIC_PN_SPACE_INITIAL = 0, QUIC_PN_SPACE_HANDSHAKE, QUIC_PN_SPACE_APP, QUIC_PN_SPACE_NUM };

c_pp "__attribute__((unused))"
c_fn static inline uint32_t ossl_quic_enc_level_to_pn_space(uint32_t enc_level) {
  switch (enc_level) {
  case QUIC_ENC_LEVEL_INITIAL:
    return QUIC_PN_SPACE_INITIAL;
  case QUIC_ENC_LEVEL_HANDSHAKE:
    return QUIC_PN_SPACE_HANDSHAKE;
  case QUIC_ENC_LEVEL_0RTT:
  case QUIC_ENC_LEVEL_1RTT:
    return QUIC_PN_SPACE_APP;
  default:
    ((void)(0));
  return QUIC_PN_SPACE_APP;
  }
}

c_typedef uint64_t QUIC_PN;

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_pn_valid(QUIC_PN pn) {
  return pn < (((QUIC_PN)1) << 62);
}

c_struct quic_conn_id_st {
  unsigned char id_len;
  unsigned char id[20];
};

c_typedef struct quic_conn_id_st QUIC_CONN_ID;

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_conn_id_eq(const QUIC_CONN_ID * a, const QUIC_CONN_ID * b) {
  if (a->id_len != b->id_len || a->id_len > 20)
    return 0;
  return memcmp(a->id, b->id, a->id_len) == 0;
}

c_proto int ossl_quic_gen_rand_conn_id(OSSL_LIB_CTX * libctx, size_t len, QUIC_CONN_ID * cid);

c_typedef struct {
  unsigned char token[16];
} QUIC_STATELESS_RESET_TOKEN;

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

c_fn static inline int PACKET_peek_net_4(const PACKET * pkt, unsigned long * data) {
  if (PACKET_remaining(pkt) < 4)
    return 0;
  *data = ((unsigned long)(*pkt->curr)) << 24;
  *data |= ((unsigned long)(*(pkt->curr + 1))) << 16;
  *data |= ((unsigned long)(*(pkt->curr + 2))) << 8;
  *data |= *(pkt->curr + 3);
  return 1;
}

c_fn static inline int PACKET_get_net_4(PACKET * pkt, unsigned long * data) {
  if (!PACKET_peek_net_4(pkt, data))
    return 0;
  packet_forward(pkt, 4);
  return 1;
}

c_fn static inline int WPACKET_init(WPACKET * pkt, BUF_MEM * buf) {
  return WPACKET_init_int(pkt, buf);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
}

c_fn static inline void WPACKET_cleanup(WPACKET * pkt) {
  WPACKET_cleanup_int(pkt);
}

c_pp "__attribute__((unused))"
c_fn static inline uint32_t ossl_quic_pkt_type_to_enc_level(uint32_t pkt_type) {
  switch (pkt_type) {
  case 1:
    return QUIC_ENC_LEVEL_INITIAL;
  case 3:
    return QUIC_ENC_LEVEL_HANDSHAKE;
  case 2:
    return QUIC_ENC_LEVEL_0RTT;
  case 5:
    return QUIC_ENC_LEVEL_1RTT;
  default:
    return QUIC_ENC_LEVEL_NUM;
  }
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_pkt_type_is_encrypted(uint32_t pkt_type) {
  switch (pkt_type) {
  case 4:
  case 6:
    return 0;
  default:
    return 1;
  }
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_pkt_type_has_version(uint32_t pkt_type) {
  return pkt_type != 5 && pkt_type != 6;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_pkt_type_has_scid(uint32_t pkt_type) {
  return pkt_type != 5;
}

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

c_proto int ossl_quic_validate_retry_integrity_tag(OSSL_LIB_CTX * libctx, const char * propq, const QUIC_PKT_HDR * hdr, const QUIC_CONN_ID * client_initial_dcid);

c_fwd struct ossl_qtx_st;

c_proto int ossl_quic_provide_initial_secret(OSSL_LIB_CTX * libctx, const char * propq, const QUIC_CONN_ID * dst_conn_id, int is_server, struct ossl_qrx_st * qrx, struct ossl_qtx_st * qtx);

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
c_fn static inline uint64_t safe_mul_time(uint64_t a, uint64_t b, int * err) {
  uint64_t r;
  if (!__builtin_mul_overflow(a, b, &r))
    return r;
  *err |= 1;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_div_time(uint64_t a, uint64_t b, int * err) {
  if (b != 0)
    return a / b;
  *err |= 1;
  return ((uint64_t)~(uint64_t)0);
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
c_fn static inline OSSL_TIME ossl_time_multiply(OSSL_TIME a, uint64_t b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_mul_time(a.t, b, &err);
  return err ? ossl_time_infinite() : r;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_divide(OSSL_TIME a, uint64_t b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_div_time(a.t, b, &err);
  return err ? ossl_time_zero() : r;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_max(OSSL_TIME a, OSSL_TIME b) {
  return a.t > b.t ? a : b;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_min(OSSL_TIME a, OSSL_TIME b) {
  return a.t < b.t ? a : b;
}

c_fwd struct qlog_st;

c_typedef struct qlog_st QLOG;

c_enum {
  QLOG_EVENT_TYPE_NONE,
  QLOG_EVENT_TYPE_connectivity_connection_started,
  QLOG_EVENT_TYPE_connectivity_connection_state_updated,
  QLOG_EVENT_TYPE_connectivity_connection_closed,
  QLOG_EVENT_TYPE_transport_parameters_set,
  QLOG_EVENT_TYPE_transport_packet_sent,
  QLOG_EVENT_TYPE_transport_packet_received,
  QLOG_EVENT_TYPE_recovery_packet_lost,
  QLOG_EVENT_TYPE_NUM
};

c_struct qlog_trace_info_st {
  QUIC_CONN_ID odcid;
  const char * title;
  const char * description;
  const char * group_id;
  int is_server;
  OSSL_TIME (*now_cb)(void *);
  void * now_cb_arg;
  uint64_t override_process_id;
  const char * override_impl_name;
};

c_typedef struct qlog_trace_info_st QLOG_TRACE_INFO;

c_proto QLOG * ossl_qlog_new_from_env(const QLOG_TRACE_INFO * info);

c_proto void ossl_qlog_free(QLOG * qlog);

c_proto int ossl_qlog_flush(QLOG * qlog);

c_proto int ossl_qlog_event_try_begin(QLOG * qlog, uint32_t event_type, const char * event_cat, const char * event_name, const char * event_combined_name);

c_proto void ossl_qlog_event_end(QLOG * qlog);

c_proto void ossl_qlog_group_begin(QLOG * qlog, const char * name);

c_proto void ossl_qlog_group_end(QLOG * qlog);

c_proto void ossl_qlog_str(QLOG * qlog, const char * name, const char * value);

c_proto void ossl_qlog_u64(QLOG * qlog, const char * name, uint64_t value);

c_proto void ossl_qlog_bool(QLOG * qlog, const char * name, _Bool value);

c_proto void ossl_qlog_bin(QLOG * qlog, const char * name, const void * value, size_t value_len);

c_struct ossl_qtx_iovec_st {
  const unsigned char * buf;
  size_t buf_len;
};

c_typedef struct ossl_qtx_iovec_st OSSL_QTX_IOVEC;

c_typedef struct ossl_qtx_st OSSL_QTX;

c_typedef int (*ossl_mutate_packet_cb)(const QUIC_PKT_HDR *, const OSSL_QTX_IOVEC *, size_t, QUIC_PKT_HDR * *, const OSSL_QTX_IOVEC * *, size_t *, void *);

c_typedef void (*ossl_finish_mutate_cb)(void *);

c_struct ossl_qtx_args_st {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  BIO * bio;
  size_t mdpl;
  QLOG * (*get_qlog_cb)(void *);
  void * get_qlog_cb_arg;
};

c_typedef struct ossl_qtx_args_st OSSL_QTX_ARGS;

c_proto OSSL_QTX * ossl_qtx_new(const OSSL_QTX_ARGS * args);

c_proto void ossl_qtx_free(OSSL_QTX * qtx);

c_proto void ossl_qtx_set_mutator(OSSL_QTX * qtx, ossl_mutate_packet_cb mutatecb, ossl_finish_mutate_cb finishmutatecb, void * mutatearg);

c_proto void ossl_qtx_set_msg_callback(OSSL_QTX * qtx, ossl_msg_cb msg_callback, SSL * msg_callback_ssl);

c_proto void ossl_qtx_set_msg_callback_arg(OSSL_QTX * qtx, void * msg_callback_arg);

c_proto void ossl_qtx_set_qlog_cb(OSSL_QTX * qtx, QLOG * (*get_qlog_cb)(void *), void * get_qlog_cb_arg);

c_proto int ossl_qtx_provide_secret(OSSL_QTX * qtx, uint32_t enc_level, uint32_t suite_id, EVP_MD * md, const unsigned char * secret, size_t secret_len);

c_proto int ossl_qtx_discard_enc_level(OSSL_QTX * qtx, uint32_t enc_level);

c_proto int ossl_qtx_is_enc_level_provisioned(OSSL_QTX * qtx, uint32_t enc_level);

c_proto int ossl_qtx_flush_net(OSSL_QTX * qtx);

c_proto size_t ossl_qtx_get_queue_len_datagrams(OSSL_QTX * qtx);

c_proto int ossl_qtx_trigger_key_update(OSSL_QTX * qtx);

c_proto uint64_t ossl_qtx_get_cur_epoch_pkt_count(OSSL_QTX * qtx, uint32_t enc_level);

c_proto uint64_t ossl_qtx_get_max_epoch_pkt_count(OSSL_QTX * qtx, uint32_t enc_level);

c_proto uint64_t ossl_qtx_get_key_epoch(OSSL_QTX * qtx);

c_proto const char * ossl_quic_frame_type_to_string(uint64_t frame_type);

c_struct ossl_quic_ack_range_st {
  QUIC_PN start;
  QUIC_PN end;
};

c_typedef struct ossl_quic_ack_range_st OSSL_QUIC_ACK_RANGE;

c_struct ossl_quic_frame_ack_st {
  OSSL_QUIC_ACK_RANGE * ack_ranges;
  size_t num_ack_ranges;
  OSSL_TIME delay_time;
  uint64_t ect0;
  uint64_t ect1;
  uint64_t ecnce;
  unsigned int ecn_present : 1;
};

c_typedef struct ossl_quic_frame_ack_st OSSL_QUIC_FRAME_ACK;

c_proto int ossl_quic_frame_ack_contains_pn(const OSSL_QUIC_FRAME_ACK * ack, QUIC_PN pn);

c_struct ossl_quic_frame_new_conn_id_st {
  uint64_t seq_num;
  uint64_t retire_prior_to;
  QUIC_CONN_ID conn_id;
  QUIC_STATELESS_RESET_TOKEN stateless_reset;
};

c_typedef struct ossl_quic_frame_new_conn_id_st OSSL_QUIC_FRAME_NEW_CONN_ID;

c_struct ossl_quic_frame_conn_close_st {
  unsigned int is_app : 1;
  uint64_t error_code;
  uint64_t frame_type;
  char * reason;
  size_t reason_len;
};

c_typedef struct ossl_quic_frame_conn_close_st OSSL_QUIC_FRAME_CONN_CLOSE;

c_proto int ossl_quic_wire_encode_frame_new_token(WPACKET * pkt, const unsigned char * token, size_t token_len);

c_proto int ossl_quic_wire_encode_frame_retire_conn_id(WPACKET * pkt, uint64_t seq_num);

c_proto unsigned char * ossl_quic_wire_encode_transport_param_bytes(WPACKET * pkt, uint64_t id, const unsigned char * value, size_t value_len);

c_proto int ossl_quic_wire_encode_transport_param_int(WPACKET * pkt, uint64_t id, uint64_t value);

c_proto int ossl_quic_wire_encode_transport_param_cid(WPACKET * wpkt, uint64_t id, const QUIC_CONN_ID * cid);

c_proto int ossl_quic_wire_peek_transport_param(PACKET * pkt, uint64_t * id);

c_proto const unsigned char * ossl_quic_wire_decode_transport_param_bytes(PACKET * pkt, uint64_t * id, size_t * len);

c_proto int ossl_quic_wire_decode_transport_param_int(PACKET * pkt, uint64_t * id, uint64_t * value);

c_proto int ossl_quic_wire_decode_transport_param_cid(PACKET * pkt, uint64_t * id, QUIC_CONN_ID * cid);

c_struct quic_preferred_addr_st {
  uint16_t ipv4_port;
  uint16_t ipv6_port;
  unsigned char ipv4[4];
  unsigned char ipv6[16];
  QUIC_STATELESS_RESET_TOKEN stateless_reset;
  QUIC_CONN_ID cid;
};

c_typedef struct quic_preferred_addr_st QUIC_PREFERRED_ADDR;

c_proto int ossl_quic_wire_decode_transport_param_preferred_addr(PACKET * pkt, QUIC_PREFERRED_ADDR * p);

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

c_typedef DGRAM_URXE QUIC_URXE;

c_proto int ossl_quic_demux_has_pending(const QUIC_DEMUX * demux);

c_fwd struct crypto_mutex_st;

c_typedef struct crypto_mutex_st CRYPTO_MUTEX;

c_fwd struct crypto_condvar_st;

c_typedef struct crypto_condvar_st CRYPTO_CONDVAR;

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

c_proto int ossl_quic_channel_schedule_new_token(QUIC_CHANNEL * ch, const unsigned char * token, size_t token_len);

c_proto int ossl_quic_channel_on_handshake_confirmed(QUIC_CHANNEL * ch);

c_proto void ossl_quic_channel_raise_protocol_error_loc(QUIC_CHANNEL * ch, uint64_t error_code, uint64_t frame_type, const char * reason, ERR_STATE * err_state, const char * src_file, int src_line, const char * src_func);

c_proto OSSL_STATM * ossl_quic_channel_get_statm(QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_set_peer_addr(QUIC_CHANNEL * ch, const BIO_ADDR * peer_addr);

c_proto int ossl_quic_channel_is_term_any(const QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_is_closing(const QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_is_terminated(const QUIC_CHANNEL * ch);

c_proto int ossl_quic_channel_is_active(const QUIC_CHANNEL * ch);

c_proto void ossl_quic_channel_notify_flush_done(QUIC_CHANNEL * ch);

c_proto void ossl_quic_channel_reject_stream(QUIC_CHANNEL * ch, QUIC_STREAM * qs);

c_proto int ossl_quic_channel_have_generated_transport_params(const QUIC_CHANNEL * ch);

c_proto const char * ossl_quic_err_to_string(uint64_t error_code);

c_proto int ossl_quic_handle_frames(QUIC_CHANNEL * qc, OSSL_QRX_PKT * qpacket);

c_proto int ossl_quic_lcidm_enrol_odcid(QUIC_LCIDM * lcidm, void * opaque, const QUIC_CONN_ID * initial_odcid);

c_proto int ossl_quic_lcidm_generate_initial(QUIC_LCIDM * lcidm, void * opaque, QUIC_CONN_ID * initial_lcid);

c_proto int ossl_quic_lcidm_cull(QUIC_LCIDM * lcidm, void * opaque);

c_proto int ossl_quic_lcidm_debug_remove(QUIC_LCIDM * lcidm, const QUIC_CONN_ID * lcid);

c_proto int ossl_quic_lcidm_debug_add(QUIC_LCIDM * lcidm, void * opaque, const QUIC_CONN_ID * lcid, uint64_t seq_num);

c_proto int ossl_quic_lcidm_bind_channel(QUIC_LCIDM * lcidm, void * opaque, const QUIC_CONN_ID * lcid);

c_proto int ossl_quic_srtm_add(QUIC_SRTM * srtm, void * opaque, uint64_t seq_num, const QUIC_STATELESS_RESET_TOKEN * token);

c_proto int ossl_quic_srtm_remove(QUIC_SRTM * srtm, void * opaque, uint64_t seq_num, uint8_t * match);

c_proto int ossl_quic_srtm_cull(QUIC_SRTM * strm, void * opaque);

c_fwd struct quic_cfq_item_st;

c_typedef struct quic_cfq_item_st QUIC_CFQ_ITEM;

c_struct quic_cfq_item_st {
  QUIC_CFQ_ITEM * pkt_prev;
  QUIC_CFQ_ITEM * pkt_next;
};

c_proto QUIC_CFQ * ossl_quic_cfq_new(void);

c_proto void ossl_quic_cfq_free(QUIC_CFQ * cfq);

c_typedef_fn void cfq_free_cb(unsigned char *, size_t, void *);

c_proto QUIC_CFQ_ITEM * ossl_quic_cfq_add_frame(QUIC_CFQ * cfq, uint32_t priority, uint32_t pn_space, uint64_t frame_type, uint32_t flags, const unsigned char * encoded, size_t encoded_len, cfq_free_cb * free_cb, void * free_cb_arg);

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

c_proto int ossl_statm_init(OSSL_STATM * statm);

c_proto void ossl_statm_destroy(OSSL_STATM * statm);

c_proto void ossl_statm_get_rtt_info(OSSL_STATM * statm, OSSL_RTT_INFO * rtt_info);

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

c_global extern const OSSL_CC_METHOD ossl_cc_newreno_method;

c_proto OSSL_ACKM * ossl_ackm_new(OSSL_TIME (*now)(void *), void * now_arg, OSSL_STATM * statm, const OSSL_CC_METHOD * cc_method, OSSL_CC_DATA * cc_data, int is_server);

c_proto void ossl_ackm_free(OSSL_ACKM * ackm);

c_proto void ossl_ackm_set_rx_max_ack_delay(OSSL_ACKM * ackm, OSSL_TIME rx_max_ack_delay);

c_proto void ossl_ackm_set_tx_max_ack_delay(OSSL_ACKM * ackm, OSSL_TIME tx_max_ack_delay);

c_proto int ossl_ackm_on_pkt_space_discarded(OSSL_ACKM * ackm, int pkt_space);

c_proto int ossl_ackm_on_handshake_confirmed(OSSL_ACKM * ackm);

c_proto int ossl_ackm_on_timeout(OSSL_ACKM * ackm);

c_proto OSSL_TIME ossl_ackm_get_loss_detection_deadline(OSSL_ACKM * ackm);

c_proto OSSL_TIME ossl_ackm_get_ack_deadline(OSSL_ACKM * ackm, int pkt_space);

c_proto int ossl_ackm_is_rx_pn_processable(OSSL_ACKM * ackm, QUIC_PN pn, int pkt_space);

c_proto int ossl_ackm_get_largest_unacked(OSSL_ACKM * ackm, int pkt_space, QUIC_PN * pn);

c_proto int ossl_ackm_mark_packet_pseudo_lost(OSSL_ACKM * ackm, int pkt_space, QUIC_PN pn);

c_proto OSSL_TIME ossl_ackm_get_pto_duration(OSSL_ACKM * ackm);

c_proto QUIC_PN ossl_ackm_get_largest_acked(OSSL_ACKM * ackm, int pkt_space);

c_proto QUIC_TXPIM * ossl_quic_txpim_new(void);

c_proto void ossl_quic_txpim_free(QUIC_TXPIM * txpim);

c_proto void ossl_qlog_event_connectivity_connection_started(QLOG * qlog, const QUIC_CONN_ID * init_dcid);

c_proto void ossl_qlog_event_connectivity_connection_state_updated(QLOG * qlog, uint32_t old_state, uint32_t new_state, int handshake_complete, int handshake_confirmed);

c_proto void ossl_qlog_event_connectivity_connection_closed(QLOG * qlog, const QUIC_TERMINATE_CAUSE * tcause);

c_proto void ossl_qlog_event_transport_packet_received(QLOG * qlog, const QUIC_PKT_HDR * hdr, QUIC_PN pn, const OSSL_QTX_IOVEC * iovec, size_t numn_iovec, uint64_t datagram_id);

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

c_proto void ossl_qrx_set_msg_callback(OSSL_QRX * qrx, ossl_msg_cb msg_callback, SSL * msg_callback_ssl);

c_proto void ossl_qrx_set_msg_callback_arg(OSSL_QRX * qrx, void * msg_callback_arg);

c_proto int ossl_qrx_provide_secret(OSSL_QRX * qrx, uint32_t enc_level, uint32_t suite_id, EVP_MD * md, const unsigned char * secret, size_t secret_len);

c_proto int ossl_qrx_discard_enc_level(OSSL_QRX * qrx, uint32_t enc_level);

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

c_proto void ossl_qrx_pkt_release(OSSL_QRX_PKT * pkt);

c_proto int ossl_qrx_processed_read_pending(OSSL_QRX * qrx);

c_typedef_fn int ossl_qrx_late_validation_cb(QUIC_PN, int, void *);

c_proto int ossl_qrx_set_late_validation_cb(OSSL_QRX * qrx, ossl_qrx_late_validation_cb * cb, void * cb_arg);

c_proto void ossl_qrx_inject_urxe(OSSL_QRX * qrx, QUIC_URXE * e);

c_proto void ossl_qrx_inject_pkt(OSSL_QRX * qrx, OSSL_QRX_PKT * pkt);

c_proto void ossl_qrx_allow_1rtt_processing(OSSL_QRX * qrx);

c_proto uint64_t ossl_qrx_get_key_epoch(OSSL_QRX * qrx);

c_typedef_fn void ossl_qrx_key_update_cb(QUIC_PN, void *);

c_proto int ossl_qrx_set_key_update_cb(OSSL_QRX * qrx, ossl_qrx_key_update_cb * cb, void * cb_arg);

c_proto int ossl_qrx_key_update_timeout(OSSL_QRX * qrx, int normal);

c_proto uint64_t ossl_qrx_get_cur_forged_pkt_count(OSSL_QRX * qrx);

c_proto uint64_t ossl_qrx_get_max_forged_pkt_count(OSSL_QRX * qrx, uint32_t enc_level);

c_fwd struct quic_txfc_st;

c_typedef struct quic_txfc_st QUIC_TXFC;

c_struct quic_txfc_st {
  QUIC_TXFC * parent;
  uint64_t swm;
  uint64_t cwm;
  char has_become_blocked;
};

c_proto int ossl_quic_txfc_init(QUIC_TXFC * txfc, QUIC_TXFC * conn_txfc);

c_proto int ossl_quic_txfc_bump_cwm(QUIC_TXFC * txfc, uint64_t cwm);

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

c_proto int ossl_quic_rxfc_init(QUIC_RXFC * rxfc, QUIC_RXFC * conn_rxfc, uint64_t initial_window_size, uint64_t max_window_size, OSSL_TIME (*now)(void *), void * now_arg);

c_proto int ossl_quic_rxfc_init_standalone(QUIC_RXFC * rxfc, uint64_t initial_window_size, OSSL_TIME (*now)(void *), void * now_arg);

c_proto int ossl_quic_rxfc_on_retire(QUIC_RXFC * rxfc, uint64_t num_bytes, OSSL_TIME rtt);

c_proto uint64_t ossl_quic_rxfc_get_cwm(const QUIC_RXFC * rxfc);

c_proto uint64_t ossl_quic_rxfc_get_credit(const QUIC_RXFC * rxfc);

c_proto QUIC_SSTREAM * ossl_quic_sstream_new(size_t init_buf_size);

c_proto void ossl_quic_sstream_free(QUIC_SSTREAM * qss);

c_proto int ossl_quic_sstream_append(QUIC_SSTREAM * qss, const unsigned char * buf, size_t buf_len, size_t * consumed);

c_proto QUIC_RSTREAM * ossl_quic_rstream_new(QUIC_RXFC * rxfc, OSSL_STATM * statm, QUIC_RSTREAM_QPARM * rsqp);

c_proto void ossl_quic_rstream_free(QUIC_RSTREAM * qrs);

c_proto int ossl_quic_rstream_available(QUIC_RSTREAM * qrs, size_t * avail, int * fin);

c_proto int ossl_quic_rstream_get_record(QUIC_RSTREAM * qrs, const unsigned char * * record, size_t * rec_len, int * fin);

c_proto int ossl_quic_rstream_release_record(QUIC_RSTREAM * qrs, size_t read_len);

c_proto QUIC_RSTREAM_QPARM * ossl_quic_rstream_qparm_new(QUIC_CHANNEL * ch);

c_proto void ossl_quic_rstream_qparm_destroy(QUIC_RSTREAM_QPARM * rsqp);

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

c_proto int ossl_quic_stream_map_init(QUIC_STREAM_MAP * qsm, uint64_t (*get_stream_limit_cb)(int, void *), void * get_stream_limit_cb_arg, QUIC_RXFC * max_streams_bidi_rxfc, QUIC_RXFC * max_streams_uni_rxfc, QUIC_CHANNEL * ch);

c_proto void ossl_quic_stream_map_cleanup(QUIC_STREAM_MAP * qsm);

c_proto QUIC_STREAM * ossl_quic_stream_map_alloc(QUIC_STREAM_MAP * qsm, uint64_t stream_id, int type);

c_proto void ossl_quic_stream_map_release(QUIC_STREAM_MAP * qsm, QUIC_STREAM * stream);

c_proto void ossl_quic_stream_map_visit(QUIC_STREAM_MAP * qsm, void (*visit_cb)(QUIC_STREAM *, void *), void * visit_cb_arg);

c_proto QUIC_STREAM * ossl_quic_stream_map_get_by_id(QUIC_STREAM_MAP * qsm, uint64_t stream_id);

c_proto void ossl_quic_stream_map_update_state(QUIC_STREAM_MAP * qsm, QUIC_STREAM * s);

c_proto int ossl_quic_stream_map_is_local_allowed_by_stream_limit(QUIC_STREAM_MAP * qsm, uint64_t stream_ordinal, int is_uni);

c_proto int ossl_quic_stream_map_reset_stream_send_part(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs, uint64_t aec);

c_proto int ossl_quic_stream_map_stop_sending_recv_part(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs, uint64_t aec);

c_proto void ossl_quic_stream_map_push_accept_queue(QUIC_STREAM_MAP * qsm, QUIC_STREAM * s);

c_proto void ossl_quic_stream_map_retire_stream_credit(QUIC_STREAM_MAP * qsm, QUIC_STREAM * s, OSSL_TIME rtt);

c_proto void ossl_quic_stream_map_gc(QUIC_STREAM_MAP * qsm);

c_struct ossl_quic_tx_packetiser_args_st {
  QUIC_CONN_ID cur_scid;
  QUIC_CONN_ID cur_dcid;
  BIO_ADDR peer;
  uint32_t ack_delay_exponent;
  OSSL_QTX * qtx;
  QUIC_TXPIM * txpim;
  QUIC_CFQ * cfq;
  OSSL_ACKM * ackm;
  QUIC_STREAM_MAP * qsm;
  QUIC_TXFC * conn_txfc;
  QUIC_RXFC * conn_rxfc;
  QUIC_RXFC * max_streams_bidi_rxfc;
  QUIC_RXFC * max_streams_uni_rxfc;
  const OSSL_CC_METHOD * cc_method;
  OSSL_CC_DATA * cc_data;
  OSSL_TIME (*now)(void *);
  void * now_arg;
  QLOG * (*get_qlog_cb)(void *);
  void * get_qlog_cb_arg;
  uint32_t protocol_version;
  QUIC_SSTREAM * crypto[3];
};

c_typedef struct ossl_quic_tx_packetiser_args_st OSSL_QUIC_TX_PACKETISER_ARGS;

c_proto OSSL_QUIC_TX_PACKETISER * ossl_quic_tx_packetiser_new(const OSSL_QUIC_TX_PACKETISER_ARGS * args);

c_proto void ossl_quic_tx_packetiser_set_validated(OSSL_QUIC_TX_PACKETISER * txp);

c_typedef_fn void ossl_quic_initial_token_free_fn(const unsigned char *, size_t, void *);

c_proto void ossl_quic_tx_packetiser_free(OSSL_QUIC_TX_PACKETISER * txp);

c_proto void ossl_quic_tx_packetiser_record_received_closing_bytes(OSSL_QUIC_TX_PACKETISER * txp, size_t n);

c_struct quic_txp_status_st {
  int sent_ack_eliciting;
  int sent_handshake;
  size_t sent_pkt;
};

c_typedef struct quic_txp_status_st QUIC_TXP_STATUS;

c_proto int ossl_quic_tx_packetiser_generate(OSSL_QUIC_TX_PACKETISER * txp, QUIC_TXP_STATUS * status);

c_proto OSSL_TIME ossl_quic_tx_packetiser_get_deadline(OSSL_QUIC_TX_PACKETISER * txp);

c_proto int ossl_quic_tx_packetiser_set_initial_token(OSSL_QUIC_TX_PACKETISER * txp, const unsigned char * token, size_t token_len, ossl_quic_initial_token_free_fn * free_cb, void * free_cb_arg);

c_proto int ossl_quic_tx_packetiser_set_protocol_version(OSSL_QUIC_TX_PACKETISER * txp, uint32_t protocol_version);

c_proto int ossl_quic_tx_packetiser_set_cur_dcid(OSSL_QUIC_TX_PACKETISER * txp, const QUIC_CONN_ID * dcid);

c_proto int ossl_quic_tx_packetiser_set_cur_scid(OSSL_QUIC_TX_PACKETISER * txp, const QUIC_CONN_ID * scid);

c_proto int ossl_quic_tx_packetiser_set_peer(OSSL_QUIC_TX_PACKETISER * txp, const BIO_ADDR * peer);

c_proto int ossl_quic_tx_packetiser_set_ack_delay_exponent(OSSL_QUIC_TX_PACKETISER * txp, uint32_t exp);

c_proto void ossl_quic_tx_packetiser_set_qlog_cb(OSSL_QUIC_TX_PACKETISER * txp, QLOG * (*get_qlog_cb)(void *), void * get_qlog_cb_arg);

c_proto int ossl_quic_tx_packetiser_discard_enc_level(OSSL_QUIC_TX_PACKETISER * txp, uint32_t enc_level);

c_proto void ossl_quic_tx_packetiser_notify_handshake_complete(OSSL_QUIC_TX_PACKETISER * txp);

c_proto void ossl_quic_tx_packetiser_schedule_handshake_done(OSSL_QUIC_TX_PACKETISER * txp);

c_proto void ossl_quic_tx_packetiser_schedule_ack_eliciting(OSSL_QUIC_TX_PACKETISER * txp, uint32_t pn_space);

c_proto void ossl_quic_tx_packetiser_schedule_ack(OSSL_QUIC_TX_PACKETISER * txp, uint32_t pn_space);

c_proto int ossl_quic_tx_packetiser_schedule_conn_close(OSSL_QUIC_TX_PACKETISER * txp, const OSSL_QUIC_FRAME_CONN_CLOSE * f);

c_proto void ossl_quic_tx_packetiser_set_msg_callback(OSSL_QUIC_TX_PACKETISER * txp, ossl_msg_cb msg_callback, SSL * msg_callback_ssl);

c_proto void ossl_quic_tx_packetiser_set_msg_callback_arg(OSSL_QUIC_TX_PACKETISER * txp, void * msg_callback_arg);

c_proto QUIC_PN ossl_quic_tx_packetiser_get_next_pn(OSSL_QUIC_TX_PACKETISER * txp, uint32_t pn_space);

c_proto void ossl_quic_tx_packetiser_set_ack_tx_cb(OSSL_QUIC_TX_PACKETISER * txp, void (*cb)(const OSSL_QUIC_FRAME_ACK *, uint32_t, void *), void * cb_arg);

c_fwd struct quic_tls_st;

c_typedef struct quic_tls_st QUIC_TLS;

c_struct quic_tls_args_st {
  SSL * s;
  int (*crypto_send_cb)(const unsigned char *, size_t, size_t *, void *);
  void * crypto_send_cb_arg;
  int (*crypto_recv_rcd_cb)(const unsigned char * *, size_t *, void *);
  void * crypto_recv_rcd_cb_arg;
  int (*crypto_release_rcd_cb)(size_t, void *);
  void * crypto_release_rcd_cb_arg;
  int (*yield_secret_cb)(uint32_t, int, uint32_t, EVP_MD *, const unsigned char *, size_t, void *);
  void * yield_secret_cb_arg;
  int (*got_transport_params_cb)(const unsigned char *, size_t, void *);
  void * got_transport_params_cb_arg;
  int (*handshake_complete_cb)(void *);
  void * handshake_complete_cb_arg;
  int (*alert_cb)(void *, unsigned char);
  void * alert_cb_arg;
  int is_server;
  int ossl_quic;
};

c_typedef struct quic_tls_args_st QUIC_TLS_ARGS;

c_proto QUIC_TLS * ossl_quic_tls_new(const QUIC_TLS_ARGS * args);

c_proto int ossl_quic_tls_set0_ssl(QUIC_TLS * qtls, SSL * ssl);

c_proto void ossl_quic_tls_free(QUIC_TLS * qtls);

c_proto int ossl_quic_tls_tick(QUIC_TLS * qtls);

c_proto int ossl_quic_tls_set_transport_params(QUIC_TLS * qtls, const unsigned char * transport_params, size_t transport_params_len);

c_proto int ossl_quic_tls_get_error(QUIC_TLS * qtls, uint64_t * error_code, const char * * error_msg, ERR_STATE * * error_state);

c_proto int ossl_quic_tls_is_cert_request(QUIC_TLS * qtls);

c_proto int ossl_quic_tls_has_bad_max_early_data(QUIC_TLS * qtls);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct quic_token_st {
  CRYPTO_REF_COUNT references;
  uint8_t * hashkey;
  size_t hashkey_len;
  uint8_t * token;
  size_t token_len;
};

c_typedef struct quic_token_st QUIC_TOKEN;

c_proto int ossl_quic_get_peer_token(SSL_CTX * ctx, BIO_ADDR * peer, QUIC_TOKEN * * token);

c_proto void ossl_quic_free_peer_token(QUIC_TOKEN * token);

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

c_proto int ossl_quic_reactor_tick(QUIC_REACTOR * rtor, uint32_t flags);

c_proto QUIC_ENGINE * ossl_quic_port_get0_engine(QUIC_PORT * port);

c_proto QUIC_REACTOR * ossl_quic_port_get0_reactor(QUIC_PORT * port);

c_proto CRYPTO_MUTEX * ossl_quic_port_get0_mutex(QUIC_PORT * port);

c_proto OSSL_TIME ossl_quic_port_get_time(QUIC_PORT * port);

c_proto int ossl_quic_port_get_rx_short_dcid_len(const QUIC_PORT * port);

c_proto int ossl_quic_port_get_tx_init_dcid_len(const QUIC_PORT * port);

c_proto int ossl_quic_port_is_running(const QUIC_PORT * port);

c_proto void ossl_quic_port_restore_err_state(const QUIC_PORT * port);

c_proto void ossl_quic_port_raise_net_error(QUIC_PORT * port, QUIC_CHANNEL * triggering_ch);

c_typedef void (*ossl_quic_port_new_channel_cb_fn)(SSL *, QUIC_CHANNEL *, void *);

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

c_proto static void ch_save_err_state(QUIC_CHANNEL * ch);

c_proto static int ch_rx(QUIC_CHANNEL * ch, int channel_only, int * notify_other_threads);

c_proto static int ch_tx(QUIC_CHANNEL * ch, int * notify_other_threads);

c_proto static int ch_tick_tls(QUIC_CHANNEL * ch, int channel_only, int * notify_other_threads);

c_proto static void ch_rx_handle_packet(QUIC_CHANNEL * ch, int channel_only);

c_proto static OSSL_TIME ch_determine_next_tick_deadline(QUIC_CHANNEL * ch);

c_proto static int ch_retry(QUIC_CHANNEL * ch, const unsigned char * retry_token, size_t retry_token_len, const QUIC_CONN_ID * retry_scid);

c_proto static int ch_restart(QUIC_CHANNEL * ch);

c_proto static void ch_cleanup(QUIC_CHANNEL * ch);

c_proto static int ch_generate_transport_params(QUIC_CHANNEL * ch);

c_proto static int ch_on_transport_params(const unsigned char * params, size_t params_len, void * arg);

c_proto static int ch_on_handshake_alert(void * arg, unsigned char alert_code);

c_proto static int ch_on_handshake_complete(void * arg);

c_proto static int ch_on_handshake_yield_secret(uint32_t prot_level, int direction, uint32_t suite_id, EVP_MD * md, const unsigned char * secret, size_t secret_len, void * arg);

c_proto static int ch_on_crypto_recv_record(const unsigned char * * buf, size_t * bytes_read, void * arg);

c_proto static int ch_on_crypto_release_record(size_t bytes_read, void * arg);

c_proto static int crypto_ensure_empty(QUIC_RSTREAM * rstream);

c_proto static int ch_on_crypto_send(const unsigned char * buf, size_t buf_len, size_t * consumed, void * arg);

c_proto static OSSL_TIME get_time(void * arg);

c_proto static uint64_t get_stream_limit(int uni, void * arg);

c_proto static int rx_late_validate(QUIC_PN pn, int pn_space, void * arg);

c_proto static void rxku_detected(QUIC_PN pn, void * arg);

c_proto static void ch_update_idle(QUIC_CHANNEL * ch);

c_proto static int ch_discard_el(QUIC_CHANNEL * ch, uint32_t enc_level);

c_proto static void ch_on_idle_timeout(QUIC_CHANNEL * ch);

c_proto static void ch_update_ping_deadline(QUIC_CHANNEL * ch);

c_proto static void ch_on_terminating_timeout(QUIC_CHANNEL * ch);

c_proto static void ch_start_terminating(QUIC_CHANNEL * ch, const QUIC_TERMINATE_CAUSE * tcause, int force_immediate);

c_proto static void ch_on_txp_ack_tx(const OSSL_QUIC_FRAME_ACK * ack, uint32_t pn_space, void * arg);

c_proto static void ch_record_state_transition(QUIC_CHANNEL * ch, uint32_t new_state);

c_struct cfq_data_retire_cid {
  uint64_t rtcid_seq;
  QUIC_CHANNEL * rtcid_ch;
};

c_typedef struct cfq_data_retire_cid CFQ_DATA_RETIRE_CID_T;

c_fn static QLOG * ch_get_qlog(QUIC_CHANNEL * ch) {
  QLOG_TRACE_INFO qti = { { 0 } };
  if (ch->qlog != ((void *)0))
    return ch->qlog;
  if (!ch->use_qlog)
    return ((void *)0);
  if (ch->is_server && ch->init_dcid.id_len == 0)
    return ((void *)0);
  qti.odcid = ch->init_dcid;
  qti.title = ch->qlog_title;
  qti.description = ((void *)0);
  qti.group_id = ((void *)0);
  qti.is_server = ch->is_server;
  qti.now_cb = get_time;
  qti.now_cb_arg = ch;
  if ((ch->qlog = ossl_qlog_new_from_env(&qti)) == ((void *)0)) {
    ch->use_qlog = 0;
    return ((void *)0);
  }
  return ch->qlog;
}

c_fn static QLOG * ch_get_qlog_cb(void * arg) {
  QUIC_CHANNEL * ch = arg;
  return ch_get_qlog(ch);
}

c_fn static int ch_init(QUIC_CHANNEL * ch) {
  OSSL_QUIC_TX_PACKETISER_ARGS txp_args = { { 0 } };
  OSSL_QTX_ARGS qtx_args = { 0 };
  OSSL_QRX_ARGS qrx_args = { 0 };
  QUIC_TLS_ARGS tls_args = { 0 };
  uint32_t pn_space;
  size_t rx_short_dcid_len;
  size_t tx_init_dcid_len;
  if (ch->port == ((void *)0) || ch->lcidm == ((void *)0) || ch->srtm == ((void *)0))
    goto err;
  rx_short_dcid_len = ossl_quic_port_get_rx_short_dcid_len(ch->port);
  tx_init_dcid_len = ossl_quic_port_get_tx_init_dcid_len(ch->port);
  if (!ch->is_server && !ossl_quic_gen_rand_conn_id(ch->port->engine->libctx, tx_init_dcid_len, &ch->init_dcid))
    goto err;
  qtx_args.libctx = ch->port->engine->libctx;
  qtx_args.get_qlog_cb = ch_get_qlog_cb;
  qtx_args.get_qlog_cb_arg = ch;
  qtx_args.mdpl = 1200;
  ch->rx_max_udp_payload_size = 65527;
  ch->ping_deadline = ossl_time_infinite();
  ch->qtx = ossl_qtx_new(&qtx_args);
  if (ch->qtx == ((void *)0))
    goto err;
  ch->txpim = ossl_quic_txpim_new();
  if (ch->txpim == ((void *)0))
    goto err;
  ch->cfq = ossl_quic_cfq_new();
  if (ch->cfq == ((void *)0))
    goto err;
  if (!ossl_quic_txfc_init(&ch->conn_txfc, ((void *)0)))
    goto err;
  for (pn_space = QUIC_PN_SPACE_INITIAL; pn_space < QUIC_PN_SPACE_NUM; ++pn_space)
    if (!ossl_quic_rxfc_init_standalone(&ch->crypto_rxfc[pn_space], 16384, get_time, ch))
      goto err;
  if (!ossl_quic_rxfc_init_standalone(&ch->max_streams_bidi_rxfc, ch->tx_init_max_streams_bidi, get_time, ch))
    goto err;
  if (!ossl_quic_rxfc_init_standalone(&ch->max_streams_uni_rxfc, ch->tx_init_max_streams_uni, get_time, ch))
    goto err;
  if (!ossl_statm_init(&ch->statm))
    goto err;
  ch->have_statm = 1;
  ch->cc_method = &ossl_cc_newreno_method;
  if ((ch->cc_data = ch->cc_method->new(get_time, ch)) == ((void *)0))
    goto err;
  if ((ch->ackm = ossl_ackm_new(get_time, ch, &ch->statm, ch->cc_method, ch->cc_data, ch->is_server)) == ((void *)0))
    goto err;
  if (!ossl_quic_stream_map_init(&ch->qsm, get_stream_limit, ch, &ch->max_streams_bidi_rxfc, &ch->max_streams_uni_rxfc, ch))
    goto err;
  ch->have_qsm = 1;
  if (!ch->is_server && !ossl_quic_lcidm_generate_initial(ch->lcidm, ch, &ch->init_scid))
    goto err;
  ch->rx_ack_delay_exp = 3;
  txp_args.cur_scid = ch->init_scid;
  txp_args.cur_dcid = ch->init_dcid;
  txp_args.ack_delay_exponent = ch->tx_ack_delay_exp;
  txp_args.qtx = ch->qtx;
  txp_args.txpim = ch->txpim;
  txp_args.cfq = ch->cfq;
  txp_args.ackm = ch->ackm;
  txp_args.qsm = &ch->qsm;
  txp_args.conn_txfc = &ch->conn_txfc;
  txp_args.conn_rxfc = &ch->conn_rxfc;
  txp_args.max_streams_bidi_rxfc = &ch->max_streams_bidi_rxfc;
  txp_args.max_streams_uni_rxfc = &ch->max_streams_uni_rxfc;
  txp_args.cc_method = ch->cc_method;
  txp_args.cc_data = ch->cc_data;
  txp_args.now = get_time;
  txp_args.now_arg = ch;
  txp_args.get_qlog_cb = ch_get_qlog_cb;
  txp_args.get_qlog_cb_arg = ch;
  txp_args.protocol_version = ((uint32_t)1);
  for (pn_space = QUIC_PN_SPACE_INITIAL; pn_space < QUIC_PN_SPACE_NUM; ++pn_space) {
    ch->crypto_send[pn_space] = ossl_quic_sstream_new(16384);
    if (ch->crypto_send[pn_space] == ((void *)0))
      goto err;
    txp_args.crypto[pn_space] = ch->crypto_send[pn_space];
  }
  ch->txp = ossl_quic_tx_packetiser_new(&txp_args);
  if (ch->txp == ((void *)0))
    goto err;
  if (!ch->is_server)
    ossl_quic_tx_packetiser_set_validated(ch->txp);
  ossl_quic_tx_packetiser_set_ack_tx_cb(ch->txp, ch_on_txp_ack_tx, ch);
  if (ch->qrx == ((void *)0) && ch->is_tserver_ch == 0) {
    qrx_args.libctx = ch->port->engine->libctx;
    qrx_args.demux = ch->port->demux;
    qrx_args.short_conn_id_len = rx_short_dcid_len;
    qrx_args.max_deferred = 32;
    if ((ch->qrx = ossl_qrx_new(&qrx_args)) == ((void *)0))
      goto err;
  }
  if (ch->qrx != ((void *)0)) {
    if (!ossl_qrx_set_late_validation_cb(ch->qrx, rx_late_validate, ch))
      goto err;
    if (!ossl_qrx_set_key_update_cb(ch->qrx, rxku_detected, ch))
      goto err;
  }
  ch->rsqp = ossl_quic_rstream_qparm_new(ch);
  if (ch->rsqp == ((void *)0))
    goto err;
  for (pn_space = QUIC_PN_SPACE_INITIAL; pn_space < QUIC_PN_SPACE_NUM; ++pn_space) {
    ch->crypto_recv[pn_space] = ossl_quic_rstream_new(((void *)0), ((void *)0), ch->rsqp);
    if (ch->crypto_recv[pn_space] == ((void *)0))
      goto err;
  }
  tls_args.s = ch->tls;
  tls_args.crypto_send_cb = ch_on_crypto_send;
  tls_args.crypto_send_cb_arg = ch;
  tls_args.crypto_recv_rcd_cb = ch_on_crypto_recv_record;
  tls_args.crypto_recv_rcd_cb_arg = ch;
  tls_args.crypto_release_rcd_cb = ch_on_crypto_release_record;
  tls_args.crypto_release_rcd_cb_arg = ch;
  tls_args.yield_secret_cb = ch_on_handshake_yield_secret;
  tls_args.yield_secret_cb_arg = ch;
  tls_args.got_transport_params_cb = ch_on_transport_params;
  tls_args.got_transport_params_cb_arg = ch;
  tls_args.handshake_complete_cb = ch_on_handshake_complete;
  tls_args.handshake_complete_cb_arg = ch;
  tls_args.alert_cb = ch_on_handshake_alert;
  tls_args.alert_cb_arg = ch;
  tls_args.is_server = ch->is_server;
  tls_args.ossl_quic = 1;
  if ((ch->qtls = ossl_quic_tls_new(&tls_args)) == ((void *)0))
    goto err;
  ch->rx_max_ack_delay = 25;
  ch->rx_active_conn_id_limit = 2;
  ch->tx_enc_level = QUIC_ENC_LEVEL_INITIAL;
  ch->rx_enc_level = QUIC_ENC_LEVEL_INITIAL;
  ch->txku_threshold_override = (18446744073709551615UL);
  ch->max_idle_timeout = ch->max_idle_timeout_local_req;
  ossl_ackm_set_tx_max_ack_delay(ch->ackm, ossl_ticks2time((ch->tx_max_ack_delay) * (((uint64_t)1000000000) / 1000)));
  ossl_ackm_set_rx_max_ack_delay(ch->ackm, ossl_ticks2time((ch->rx_max_ack_delay) * (((uint64_t)1000000000) / 1000)));
  ch_update_idle(ch);
  ossl_list_ch_insert_tail(&ch->port->channel_list, ch);
  ch->on_port_list = 1;
  return 1;
  err:
  ch_cleanup(ch);
  return 0;
}

c_fn static void ch_cleanup(QUIC_CHANNEL * ch) {
  uint32_t pn_space;
  if (ch->ackm != ((void *)0))
    for (pn_space = QUIC_PN_SPACE_INITIAL; pn_space < QUIC_PN_SPACE_NUM; ++pn_space)
      ossl_ackm_on_pkt_space_discarded(ch->ackm, pn_space);
  if (ch->lcidm != ((void *)0))
    ossl_quic_lcidm_cull(ch->lcidm, ch);
  if (ch->srtm != ((void *)0))
    ossl_quic_srtm_cull(ch->srtm, ch);
  ossl_quic_tx_packetiser_free(ch->txp);
  ch->txp = ((void *)0);
  ossl_quic_txpim_free(ch->txpim);
  ch->txpim = ((void *)0);
  ossl_quic_cfq_free(ch->cfq);
  ch->cfq = ((void *)0);
  ossl_qtx_free(ch->qtx);
  ch->qtx = ((void *)0);
  if (ch->cc_data != ((void *)0)) {
    ch->cc_method->free(ch->cc_data);
    ch->cc_data = ((void *)0);
  }
  if (ch->have_statm) {
    ossl_statm_destroy(&ch->statm);
    ch->have_statm = 0;
  }
  ossl_ackm_free(ch->ackm);
  ch->ackm = ((void *)0);
  if (ch->have_qsm) {
    ossl_quic_stream_map_cleanup(&ch->qsm);
    ch->have_qsm = 0;
  }
  for (pn_space = QUIC_PN_SPACE_INITIAL; pn_space < QUIC_PN_SPACE_NUM; ++pn_space) {
    ossl_quic_sstream_free(ch->crypto_send[pn_space]);
    ch->crypto_send[pn_space] = ((void *)0);
    ossl_quic_rstream_free(ch->crypto_recv[pn_space]);
    ch->crypto_recv[pn_space] = ((void *)0);
  }
  ossl_quic_rstream_qparm_destroy(ch->rsqp);
  ch->rsqp = ((void *)0);
  ossl_qrx_pkt_release(ch->qrx_pkt);
  ch->qrx_pkt = ((void *)0);
  ossl_quic_tls_free(ch->qtls);
  ch->qtls = ((void *)0);
  ossl_qrx_free(ch->qrx);
  ch->qrx = ((void *)0);
  CRYPTO_free(ch->local_transport_params, "ssl/quic/quic_channel.c", 427);
  ch->local_transport_params = ((void *)0);
  CRYPTO_free((char *)ch->terminate_cause.reason, "ssl/quic/quic_channel.c", 429);
  ch->terminate_cause.reason = ((void *)0);
  OSSL_ERR_STATE_free(ch->err_state);
  ch->err_state = ((void *)0);
  CRYPTO_free(ch->ack_range_scratch, "ssl/quic/quic_channel.c", 433);
  ch->ack_range_scratch = ((void *)0);
  CRYPTO_free(ch->pending_new_token, "ssl/quic/quic_channel.c", 435);
  ch->pending_new_token = ((void *)0);
  if (ch->on_port_list) {
    ossl_list_ch_remove(&ch->port->channel_list, ch);
    ch->on_port_list = 0;
  }
  if (ch->qlog != ((void *)0))
    ossl_qlog_flush(ch->qlog);
  CRYPTO_free(ch->qlog_title, "ssl/quic/quic_channel.c", 447);
  ch->qlog_title = ((void *)0);
  ossl_qlog_free(ch->qlog);
  ch->qlog = ((void *)0);
}

c_fn int ossl_quic_channel_init(QUIC_CHANNEL * ch) {
  return ch_init(ch);
}

c_fn void ossl_quic_channel_bind_qrx(QUIC_CHANNEL * tserver_ch, OSSL_QRX * qrx) {
  if (tserver_ch->qrx == ((void *)0) && tserver_ch->is_tserver_ch == 1) {
    tserver_ch->qrx = qrx;
    ossl_qrx_set_late_validation_cb(tserver_ch->qrx, rx_late_validate, tserver_ch);
    ossl_qrx_set_key_update_cb(tserver_ch->qrx, rxku_detected, tserver_ch);
  }
}

c_fn QUIC_CHANNEL * ossl_quic_channel_alloc(const QUIC_CHANNEL_ARGS * args) {
  QUIC_CHANNEL * ch;
  if ((ch = CRYPTO_zalloc((sizeof((*ch))), "ssl/quic/quic_channel.c", 474)) == ((void *)0))
    return ((void *)0);
  ch->port = args->port;
  ch->is_server = args->is_server;
  ch->tls = args->tls;
  ch->lcidm = args->lcidm;
  ch->srtm = args->srtm;
  ch->qrx = args->qrx;
  ch->is_tserver_ch = args->is_tserver_ch;
  ch->use_qlog = args->use_qlog;
  if (ch->use_qlog && args->qlog_title != ((void *)0)) {
    if ((ch->qlog_title = CRYPTO_strdup(args->qlog_title, "ssl/quic/quic_channel.c", 488)) == ((void *)0))
      goto err;
  }
  ch->max_idle_timeout_local_req = args->max_idle_timeout;
  ch->tx_max_udp_payload_size = args->max_udp_payload_size;
  ch->tx_init_max_data = args->init_max_data;
  ch->tx_init_max_stream_data_bidi_local = args->init_max_stream_data_bidi_local;
  ch->tx_init_max_stream_data_bidi_remote = args->init_max_stream_data_bidi_remote;
  ch->tx_init_max_stream_data_uni = args->init_max_stream_data_uni;
  ch->tx_init_max_streams_bidi = args->init_max_streams_bidi;
  ch->tx_init_max_streams_uni = args->init_max_streams_uni;
  ch->tx_ack_delay_exp = args->ack_delay_exponent;
  ch->tx_max_ack_delay = args->max_ack_delay;
  ch->tx_disable_active_migration = args->disable_active_migration;
  ch->tx_active_conn_id_limit = args->active_conn_id_limit;
  if (!ossl_quic_rxfc_init(&ch->conn_rxfc, ((void *)0), ch->tx_init_max_data, 20 * ch->tx_init_max_data, get_time, ch)) {
    goto err;
  }
  return ch;
  err:
  CRYPTO_free(ch->qlog_title, "ssl/quic/quic_channel.c", 517);
  CRYPTO_free(ch, "ssl/quic/quic_channel.c", 519);
  return ((void *)0);
}

c_fn void ossl_quic_channel_free(QUIC_CHANNEL * ch) {
  if (ch == ((void *)0))
    return;
  ch_cleanup(ch);
  CRYPTO_free(ch, "ssl/quic/quic_channel.c", 529);
}

c_fn int ossl_quic_channel_set_mutator(QUIC_CHANNEL * ch, ossl_mutate_packet_cb mutatecb, ossl_finish_mutate_cb finishmutatecb, void * mutatearg) {
  if (ch->qtx == ((void *)0))
    return 0;
  ossl_qtx_set_mutator(ch->qtx, mutatecb, finishmutatecb, mutatearg);
  return 1;
}

c_fn int ossl_quic_channel_get_peer_addr(QUIC_CHANNEL * ch, BIO_ADDR * peer_addr) {
  if (!ch->addressed_mode)
    return 0;
  return BIO_ADDR_copy(peer_addr, &ch->cur_peer_addr);
}

c_fn int ossl_quic_channel_set_peer_addr(QUIC_CHANNEL * ch, const BIO_ADDR * peer_addr) {
  if (ch->state != 0)
    return 0;
  if (peer_addr == ((void *)0) || BIO_ADDR_family(peer_addr) == 0) {
    BIO_ADDR_clear(&ch->cur_peer_addr);
    ch->addressed_mode = 0;
    return 1;
  }
  if (!BIO_ADDR_copy(&ch->cur_peer_addr, peer_addr)) {
    ch->addressed_mode = 0;
    return 0;
  }
  ch->addressed_mode = 1;
  return 1;
}

c_fn QUIC_REACTOR * ossl_quic_channel_get_reactor(QUIC_CHANNEL * ch) {
  return ossl_quic_port_get0_reactor(ch->port);
}

c_fn QUIC_STREAM_MAP * ossl_quic_channel_get_qsm(QUIC_CHANNEL * ch) {
  return &ch->qsm;
}

c_fn OSSL_STATM * ossl_quic_channel_get_statm(QUIC_CHANNEL * ch) {
  return &ch->statm;
}

c_fn SSL * ossl_quic_channel_get0_tls(QUIC_CHANNEL * ch) {
  return ch->tls;
}

c_fn int ossl_quic_channel_set0_tls(QUIC_CHANNEL * ch, SSL * ssl) {
  if (!__builtin_expect(!!((ch != ((void *)0) && ssl != ((void *)0) && ch->tls == ((void *)0)) != 0), 1) || !ossl_quic_tls_set0_ssl(ch->qtls, ssl))
    return 0;
  ch->tls = ssl;
  return 1;
}

c_fn static void free_buf_mem(unsigned char * buf, size_t buf_len, void * arg) {
  BUF_MEM_free((BUF_MEM *)arg);
}

c_fn int ossl_quic_channel_schedule_new_token(QUIC_CHANNEL * ch, const unsigned char * token, size_t token_len) {
  int rc = 0;
  QUIC_CFQ_ITEM * cfq_item;
  WPACKET wpkt;
  BUF_MEM * buf_mem = ((void *)0);
  size_t l = 0;
  buf_mem = BUF_MEM_new();
  if (buf_mem == ((void *)0))
    goto err;
  if (!WPACKET_init(&wpkt, buf_mem))
    goto err;
  if (!ossl_quic_wire_encode_frame_new_token(&wpkt, token, token_len)) {
    WPACKET_cleanup(&wpkt);
    goto err;
  }
  WPACKET_finish(&wpkt);
  if (!WPACKET_get_total_written(&wpkt, &l))
    goto err;
  cfq_item = ossl_quic_cfq_add_frame(ch->cfq, 1, QUIC_PN_SPACE_APP, 7, 0, (unsigned char *)buf_mem->data, l, free_buf_mem, buf_mem);
  if (cfq_item == ((void *)0))
    goto err;
  rc = 1;
  err:
  if (!rc)
    BUF_MEM_free(buf_mem);
  return rc;
}

c_fn size_t ossl_quic_channel_get_short_header_conn_id_len(QUIC_CHANNEL * ch) {
  return ossl_quic_port_get_rx_short_dcid_len(ch->port);
}

c_fn QUIC_STREAM * ossl_quic_channel_get_stream_by_id(QUIC_CHANNEL * ch, uint64_t stream_id) {
  return ossl_quic_stream_map_get_by_id(&ch->qsm, stream_id);
}

c_fn int ossl_quic_channel_is_active(const QUIC_CHANNEL * ch) {
  return ch != ((void *)0) && ch->state == 1;
}

c_fn int ossl_quic_channel_is_closing(const QUIC_CHANNEL * ch) {
  return ch->state == 2;
}

c_fn static int ossl_quic_channel_is_draining(const QUIC_CHANNEL * ch) {
  return ch->state == 3;
}

c_fn static int ossl_quic_channel_is_terminating(const QUIC_CHANNEL * ch) {
  return ossl_quic_channel_is_closing(ch) || ossl_quic_channel_is_draining(ch);
}

c_fn int ossl_quic_channel_is_terminated(const QUIC_CHANNEL * ch) {
  return ch->state == 4;
}

c_fn int ossl_quic_channel_is_term_any(const QUIC_CHANNEL * ch) {
  return ossl_quic_channel_is_terminating(ch) || ossl_quic_channel_is_terminated(ch);
}

c_fn int ossl_quic_channel_is_server(const QUIC_CHANNEL * ch) {
  return ch->is_server;
}

c_fn void ossl_quic_channel_notify_flush_done(QUIC_CHANNEL * ch) {
  ch_record_state_transition(ch, ch->terminate_cause.remote ? 3 : 2);
  ch->terminate_deadline = ossl_time_add(get_time(ch), ossl_time_multiply(ossl_ackm_get_pto_duration(ch->ackm), 3));
  if (!ch->terminate_cause.remote) {
    OSSL_QUIC_FRAME_CONN_CLOSE f = { 0 };
    f.error_code = ch->terminate_cause.error_code;
    f.frame_type = ch->terminate_cause.frame_type;
    f.is_app = ch->terminate_cause.app;
    f.reason = (char *)ch->terminate_cause.reason;
    f.reason_len = ch->terminate_cause.reason_len;
    ossl_quic_tx_packetiser_schedule_conn_close(ch->txp, &f);
    ch->conn_close_queued = 1;
  }
}

c_fn const QUIC_TERMINATE_CAUSE * ossl_quic_channel_get_terminate_cause(const QUIC_CHANNEL * ch) {
  return ossl_quic_channel_is_term_any(ch) ? &ch->terminate_cause : ((void *)0);
}

c_fn int ossl_quic_channel_is_handshake_complete(const QUIC_CHANNEL * ch) {
  return ch->handshake_complete;
}

c_fn int ossl_quic_channel_is_handshake_confirmed(const QUIC_CHANNEL * ch) {
  return ch->handshake_confirmed;
}

c_fn QUIC_DEMUX * ossl_quic_channel_get0_demux(QUIC_CHANNEL * ch) {
  return ch->port->demux;
}

c_fn QUIC_PORT * ossl_quic_channel_get0_port(QUIC_CHANNEL * ch) {
  return ch->port;
}

c_fn QUIC_ENGINE * ossl_quic_channel_get0_engine(QUIC_CHANNEL * ch) {
  return ossl_quic_port_get0_engine(ch->port);
}

c_fn CRYPTO_MUTEX * ossl_quic_channel_get_mutex(QUIC_CHANNEL * ch) {
  return ossl_quic_port_get0_mutex(ch->port);
}

c_fn int ossl_quic_channel_has_pending(const QUIC_CHANNEL * ch) {
  return ossl_quic_demux_has_pending(ch->port->demux) || ossl_qrx_processed_read_pending(ch->qrx);
}

c_fn static OSSL_TIME get_time(void * arg) {
  QUIC_CHANNEL * ch = arg;
  return ossl_quic_port_get_time(ch->port);
}

c_fn static uint64_t get_stream_limit(int uni, void * arg) {
  QUIC_CHANNEL * ch = arg;
  return uni ? ch->max_local_streams_uni : ch->max_local_streams_bidi;
}

c_fn static int rx_late_validate(QUIC_PN pn, int pn_space, void * arg) {
  QUIC_CHANNEL * ch = arg;
  if (!ossl_ackm_is_rx_pn_processable(ch->ackm, pn, pn_space))
    return 0;
  return 1;
}

c_fn static void ch_trigger_txku(QUIC_CHANNEL * ch) {
  uint64_t next_pn = ossl_quic_tx_packetiser_get_next_pn(ch->txp, QUIC_PN_SPACE_APP);
  if (!ossl_quic_pn_valid(next_pn) || !ossl_qtx_trigger_key_update(ch->qtx)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (1), (0), ("key update"), ((void *)0), "ssl/quic/quic_channel.c", 827, __func__);
    return;
  }
  ch->txku_in_progress = 1;
  ch->txku_pn = next_pn;
  ch->rxku_expected = ch->ku_locally_initiated;
}

c_fn static int txku_in_progress(QUIC_CHANNEL * ch) {
  if (ch->txku_in_progress && ossl_ackm_get_largest_acked(ch->ackm, QUIC_PN_SPACE_APP) >= ch->txku_pn) {
    OSSL_TIME pto = ossl_ackm_get_pto_duration(ch->ackm);
    ch->txku_in_progress = 0;
    ch->txku_cooldown_deadline = ossl_time_add(get_time(ch), ossl_time_multiply(pto, 3));
  }
  return ch->txku_in_progress;
}

c_fn static int txku_allowed(QUIC_CHANNEL * ch) {
  return ch->tx_enc_level == QUIC_ENC_LEVEL_1RTT && ch->handshake_confirmed && !txku_in_progress(ch);
}

c_fn static int txku_recommendable(QUIC_CHANNEL * ch) {
  if (!txku_allowed(ch))
    return 0;
  return ossl_time_compare(get_time(ch), ch->txku_cooldown_deadline) >= 0 && !ch->rxku_in_progress && !ch->rxku_pending_confirm;
}

c_fn static int txku_desirable(QUIC_CHANNEL * ch) {
  uint64_t cur_pkt_count;
  uint64_t max_pkt_count;
  uint64_t thresh_pkt_count;
  const uint32_t enc_level = QUIC_ENC_LEVEL_1RTT;
  cur_pkt_count = ossl_qtx_get_cur_epoch_pkt_count(ch->qtx, enc_level);
  max_pkt_count = ossl_qtx_get_max_epoch_pkt_count(ch->qtx, enc_level);
  thresh_pkt_count = max_pkt_count / 2;
  if (ch->txku_threshold_override != (18446744073709551615UL))
    thresh_pkt_count = ch->txku_threshold_override;
  return cur_pkt_count >= thresh_pkt_count;
}

c_fn static void ch_maybe_trigger_spontaneous_txku(QUIC_CHANNEL * ch) {
  if (!txku_recommendable(ch) || !txku_desirable(ch))
    return;
  ch->ku_locally_initiated = 1;
  ch_trigger_txku(ch);
}

c_fn static int rxku_allowed(QUIC_CHANNEL * ch) {
  return ch->handshake_confirmed && !ch->rxku_pending_confirm;
}

c_enum rxku_decision { DECISION_RXKU_ONLY, DECISION_PROTOCOL_VIOLATION, DECISION_SOLICITED_TXKU };

c_fn static void rxku_detected(QUIC_PN pn, void * arg) {
  QUIC_CHANNEL * ch = arg;
  enum rxku_decision decision;
  OSSL_TIME pto;
  ((void)(0));
  if (!rxku_allowed(ch))
    decision = DECISION_PROTOCOL_VIOLATION;
  else
    if (ch->ku_locally_initiated)
      decision = DECISION_RXKU_ONLY;
    else
      decision = DECISION_SOLICITED_TXKU;
  if (decision == DECISION_PROTOCOL_VIOLATION) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (14), (0), ("RX key update again too soon"), ((void *)0), "ssl/quic/quic_channel.c", 975, __func__);
    return;
  }
  pto = ossl_ackm_get_pto_duration(ch->ackm);
  ch->ku_locally_initiated = 0;
  ch->rxku_in_progress = 1;
  ch->rxku_pending_confirm = 1;
  ch->rxku_trigger_pn = pn;
  ch->rxku_update_end_deadline = ossl_time_add(get_time(ch), pto);
  ch->rxku_expected = 0;
  if (decision == DECISION_SOLICITED_TXKU)
    ch_trigger_txku(ch);
  ossl_quic_tx_packetiser_schedule_ack(ch->txp, QUIC_PN_SPACE_APP);
}

c_fn static void ch_rxku_tick(QUIC_CHANNEL * ch) {
  if (!ch->rxku_in_progress || ossl_time_compare(get_time(ch), ch->rxku_update_end_deadline) < 0)
    return;
  ch->rxku_update_end_deadline = ossl_time_infinite();
  ch->rxku_in_progress = 0;
  if (!ossl_qrx_key_update_timeout(ch->qrx, 1))
    ossl_quic_channel_raise_protocol_error_loc((ch), (1), (0), ("RXKU cooldown internal error"), ((void *)0), "ssl/quic/quic_channel.c", 1023, __func__);
}

c_fn static void ch_on_txp_ack_tx(const OSSL_QUIC_FRAME_ACK * ack, uint32_t pn_space, void * arg) {
  QUIC_CHANNEL * ch = arg;
  if (pn_space != QUIC_PN_SPACE_APP || !ch->rxku_pending_confirm || !ossl_quic_frame_ack_contains_pn(ack, ch->rxku_trigger_pn))
    return;
  ch->rxku_pending_confirm_done = 1;
}

c_fn static int ch_on_crypto_send(const unsigned char * buf, size_t buf_len, size_t * consumed, void * arg) {
  int ret;
  QUIC_CHANNEL * ch = arg;
  uint32_t enc_level = ch->tx_enc_level;
  uint32_t pn_space = ossl_quic_enc_level_to_pn_space(enc_level);
  QUIC_SSTREAM * sstream = ch->crypto_send[pn_space];
  if (!__builtin_expect(!!((sstream != ((void *)0)) != 0), 1))
    return 0;
  ret = ossl_quic_sstream_append(sstream, buf, buf_len, consumed);
  return ret;
}

c_fn static int crypto_ensure_empty(QUIC_RSTREAM * rstream) {
  size_t avail = 0;
  int is_fin = 0;
  if (rstream == ((void *)0))
    return 1;
  if (!ossl_quic_rstream_available(rstream, &avail, &is_fin))
    return 0;
  return avail == 0;
}

c_fn static int ch_on_crypto_recv_record(const unsigned char * * buf, size_t * bytes_read, void * arg) {
  QUIC_CHANNEL * ch = arg;
  QUIC_RSTREAM * rstream;
  int is_fin = 0;
  uint32_t i;
  for (i = QUIC_ENC_LEVEL_INITIAL; i < ch->rx_enc_level; ++i)
    if (i != QUIC_ENC_LEVEL_0RTT && !crypto_ensure_empty(ch->crypto_recv[ossl_quic_enc_level_to_pn_space(i)])) {
      ossl_quic_channel_raise_protocol_error_loc((ch), (10), (6), ("crypto stream data in wrong EL"), ((void *)0), "ssl/quic/quic_channel.c", 1103, __func__);
      return 0;
    }
  rstream = ch->crypto_recv[ossl_quic_enc_level_to_pn_space(ch->rx_enc_level)];
  if (rstream == ((void *)0))
    return 0;
  return ossl_quic_rstream_get_record(rstream, buf, bytes_read, &is_fin);
}

c_fn static int ch_on_crypto_release_record(size_t bytes_read, void * arg) {
  QUIC_CHANNEL * ch = arg;
  QUIC_RSTREAM * rstream;
  OSSL_RTT_INFO rtt_info;
  uint32_t rx_pn_space = ossl_quic_enc_level_to_pn_space(ch->rx_enc_level);
  rstream = ch->crypto_recv[rx_pn_space];
  if (rstream == ((void *)0))
    return 0;
  ossl_statm_get_rtt_info(ossl_quic_channel_get_statm(ch), &rtt_info);
  if (!ossl_quic_rxfc_on_retire(&ch->crypto_rxfc[rx_pn_space], bytes_read, rtt_info.smoothed_rtt))
    return 0;
  return ossl_quic_rstream_release_record(rstream, bytes_read);
}

c_fn static int ch_on_handshake_yield_secret(uint32_t prot_level, int direction, uint32_t suite_id, EVP_MD * md, const unsigned char * secret, size_t secret_len, void * arg) {
  QUIC_CHANNEL * ch = arg;
  uint32_t i;
  uint32_t enc_level;
  switch (prot_level) {
  case 1:
    enc_level = QUIC_ENC_LEVEL_0RTT;
  break;
  case 2:
    enc_level = QUIC_ENC_LEVEL_HANDSHAKE;
  break;
  case 3:
    enc_level = QUIC_ENC_LEVEL_1RTT;
  break;
  default:
    return 0;
  }
  if (enc_level < QUIC_ENC_LEVEL_HANDSHAKE || enc_level >= QUIC_ENC_LEVEL_NUM)
    return 0;
  if (direction) {
    if (enc_level <= ch->tx_enc_level)
      return 0;
    if (!ossl_qtx_provide_secret(ch->qtx, enc_level, suite_id, md, secret, secret_len))
      return 0;
    ch->tx_enc_level = enc_level;
  } else {
    if (enc_level <= ch->rx_enc_level)
      return 0;
    for (i = QUIC_ENC_LEVEL_INITIAL; i < enc_level; ++i)
      if (!crypto_ensure_empty(ch->crypto_recv[ossl_quic_enc_level_to_pn_space(i)])) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (6), ("crypto stream data in wrong EL"), ((void *)0), "ssl/quic/quic_channel.c", 1199, __func__);
        return 0;
      }
    if (!ossl_qrx_provide_secret(ch->qrx, enc_level, suite_id, md, secret, secret_len))
      return 0;
    ch->have_new_rx_secret = 1;
    ch->rx_enc_level = enc_level;
  }
  return 1;
}

c_fn static int ch_on_handshake_complete(void * arg) {
  QUIC_CHANNEL * ch = arg;
  if (!__builtin_expect(!!((!ch->handshake_complete) != 0), 1))
    return 0;
  if (!__builtin_expect(!!((ch->tx_enc_level == QUIC_ENC_LEVEL_1RTT) != 0), 1))
    return 0;
  ossl_quic_tx_packetiser_set_validated(ch->txp);
  if (!ch->got_remote_transport_params) {
    ossl_quic_channel_raise_protocol_error_loc((ch), ((256 + (109))), (6), ("no transport parameters received"), ((void *)0), "ssl/quic/quic_channel.c", 1239, __func__);
    return 0;
  }
  CRYPTO_free(ch->local_transport_params, "ssl/quic/quic_channel.c", 1244);
  ch->local_transport_params = ((void *)0);
  ossl_qrx_allow_1rtt_processing(ch->qrx);
  ossl_quic_tx_packetiser_notify_handshake_complete(ch->txp);
  ch->handshake_complete = 1;
  if (ch->pending_new_token != ((void *)0)) {
    ossl_quic_channel_schedule_new_token(ch, ch->pending_new_token, ch->pending_new_token_len);
    CRYPTO_free(ch->pending_new_token, "ssl/quic/quic_channel.c", 1267);
    ch->pending_new_token = ((void *)0);
    ch->pending_new_token_len = 0;
  }
  if (ch->is_server) {
    ossl_quic_channel_on_handshake_confirmed(ch);
    ossl_quic_tx_packetiser_schedule_handshake_done(ch->txp);
  }
  ch_record_state_transition(ch, ch->state);
  return 1;
}

c_fn static int ch_on_handshake_alert(void * arg, unsigned char alert_code) {
  QUIC_CHANNEL * ch = arg;
  if (alert_code == 10 && ch->handshake_complete && ossl_quic_tls_is_cert_request(ch->qtls))
    ossl_quic_channel_raise_protocol_error_loc((ch), (10), (0), ("Post-handshake TLS CertificateRequest received"), ((void *)0), "ssl/quic/quic_channel.c", 1301, __func__);
  else
    if (alert_code == 47 && ch->handshake_complete && ossl_quic_tls_has_bad_max_early_data(ch->qtls))
      ossl_quic_channel_raise_protocol_error_loc((ch), (10), (0), ("Bad max_early_data received"), ((void *)0), "ssl/quic/quic_channel.c", 1315, __func__);
    else
      ossl_quic_channel_raise_protocol_error_loc((ch), (256 + alert_code), (0), ("handshake alert"), ((void *)0), "ssl/quic/quic_channel.c", 1320, __func__);
  return 1;
}

c_fn static void txfc_bump_cwm_bidi(QUIC_STREAM * s, void * arg) {
  if (!ossl_quic_stream_is_bidi(s) || ossl_quic_stream_is_server_init(s))
    return;
  ossl_quic_txfc_bump_cwm(&s->txfc, *(uint64_t *)arg);
}

c_fn static void txfc_bump_cwm_uni(QUIC_STREAM * s, void * arg) {
  if (ossl_quic_stream_is_bidi(s) || ossl_quic_stream_is_server_init(s))
    return;
  ossl_quic_txfc_bump_cwm(&s->txfc, *(uint64_t *)arg);
}

c_fn static void do_update(QUIC_STREAM * s, void * arg) {
  QUIC_CHANNEL * ch = arg;
  ossl_quic_stream_map_update_state(&ch->qsm, s);
}

c_fn static uint64_t min_u64_ignore_0(uint64_t a, uint64_t b) {
  if (a == 0)
    return b;
  if (b == 0)
    return a;
  return a < b ? a : b;
}

c_fn static int ch_on_transport_params(const unsigned char * params, size_t params_len, void * arg) {
  QUIC_CHANNEL * ch = arg;
  PACKET pkt;
  uint64_t id;
  uint64_t v;
  size_t len;
  const unsigned char * body;
  int got_orig_dcid = 0;
  int got_initial_scid = 0;
  int got_retry_scid = 0;
  int got_initial_max_data = 0;
  int got_initial_max_stream_data_bidi_local = 0;
  int got_initial_max_stream_data_bidi_remote = 0;
  int got_initial_max_stream_data_uni = 0;
  int got_initial_max_streams_bidi = 0;
  int got_initial_max_streams_uni = 0;
  int got_stateless_reset_token = 0;
  int got_preferred_addr = 0;
  int got_ack_delay_exp = 0;
  int got_max_ack_delay = 0;
  int got_max_udp_payload_size = 0;
  int got_max_idle_timeout = 0;
  int got_active_conn_id_limit = 0;
  int got_disable_active_migration = 0;
  QUIC_CONN_ID cid;
  const char * reason = "bad transport parameter";
  const void * stateless_reset_token_p = ((void *)0);
  QUIC_PREFERRED_ADDR pfa;
  SSL_CONNECTION * sc = ((ch->tls) == ((void *)0) ? ((void *)0) : ((ch->tls)->type == 0 ? (SSL_CONNECTION *)(ch->tls) : (((((ch->tls)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ch->tls)) : ((void *)0))));
  if (sc == ((void *)0)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (1), (0), ("could not get ssl connection"), ((void *)0), "ssl/quic/quic_channel.c", 1419, __func__);
    return 0;
  }
  if (ch->is_server && sc->hello_retry_request != SSL_HRR_NONE && ch->got_remote_transport_params) {
    ch->max_local_streams_bidi = 0;
    ch->max_local_streams_uni = 0;
    ch->got_local_transport_params = 0;
    CRYPTO_free(ch->local_transport_params, "ssl/quic/quic_channel.c", 1431);
    ch->local_transport_params = ((void *)0);
  } else
    if (ch->got_remote_transport_params) {
      reason = "multiple transport parameter extensions";
      goto malformed;
    }
  if (!PACKET_buf_init(&pkt, params, params_len)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (1), (0), ("internal error (packet buf init)"), ((void *)0), "ssl/quic/quic_channel.c", 1440, __func__);
    return 0;
  }
  while (PACKET_remaining(&pkt) > 0) {
    if (!ossl_quic_wire_peek_transport_param(&pkt, &id))
      goto malformed;
    switch (id) {
    case 0:
      if (got_orig_dcid) {
        reason = "ORIG_DCID appears multiple times";
        goto malformed;
      }
    if (ch->is_server) {
      reason = "ORIG_DCID may not be sent by a client";
      goto malformed;
    }
    if (!ossl_quic_wire_decode_transport_param_cid(&pkt, ((void *)0), &cid)) {
      reason = "ORIG_DCID is malformed";
      goto malformed;
    }
    if (!ossl_quic_conn_id_eq(&ch->init_dcid, &cid)) {
      reason = "ORIG_DCID does not match expected value";
      goto malformed;
    }
    got_orig_dcid = 1;
    break;
    case 16:
      if (ch->is_server) {
        reason = "RETRY_SCID may not be sent by a client";
        goto malformed;
      }
    if (got_retry_scid) {
      reason = "RETRY_SCID appears multiple times";
      goto malformed;
    }
    if (!ch->doing_retry) {
      reason = "RETRY_SCID sent when not performing a retry";
      goto malformed;
    }
    if (!ossl_quic_wire_decode_transport_param_cid(&pkt, ((void *)0), &cid)) {
      reason = "RETRY_SCID is malformed";
      goto malformed;
    }
    if (!ossl_quic_conn_id_eq(&ch->retry_scid, &cid)) {
      reason = "RETRY_SCID does not match expected value";
      goto malformed;
    }
    got_retry_scid = 1;
    break;
    case 15:
      if (got_initial_scid) {
        reason = "INITIAL_SCID appears multiple times";
        goto malformed;
      }
    if (!ossl_quic_wire_decode_transport_param_cid(&pkt, ((void *)0), &cid)) {
      reason = "INITIAL_SCID is malformed";
      goto malformed;
    }
    if (!ossl_quic_conn_id_eq(&ch->init_scid, &cid)) {
      reason = "INITIAL_SCID does not match expected value";
      goto malformed;
    }
    got_initial_scid = 1;
    break;
    case 4:
      if (got_initial_max_data) {
        reason = "INITIAL_MAX_DATA appears multiple times";
        goto malformed;
      }
    if (!ossl_quic_wire_decode_transport_param_int(&pkt, &id, &v)) {
      reason = "INITIAL_MAX_DATA is malformed";
      goto malformed;
    }
    ch->rx_init_max_data = v;
    ossl_quic_txfc_bump_cwm(&ch->conn_txfc, v);
    got_initial_max_data = 1;
    break;
    case 5:
      if (got_initial_max_stream_data_bidi_local) {
        reason = "INITIAL_MAX_STREAM_DATA_BIDI_LOCAL appears multiple times";
        goto malformed;
      }
    if (!ossl_quic_wire_decode_transport_param_int(&pkt, &id, &v)) {
      reason = "INITIAL_MAX_STREAM_DATA_BIDI_LOCAL is malformed";
      goto malformed;
    }
    ch->rx_init_max_stream_data_bidi_remote = v;
    got_initial_max_stream_data_bidi_local = 1;
    break;
    case 6:
      if (got_initial_max_stream_data_bidi_remote) {
        reason = "INITIAL_MAX_STREAM_DATA_BIDI_REMOTE appears multiple times";
        goto malformed;
      }
    if (!ossl_quic_wire_decode_transport_param_int(&pkt, &id, &v)) {
      reason = "INITIAL_MAX_STREAM_DATA_BIDI_REMOTE is malformed";
      goto malformed;
    }
    ch->rx_init_max_stream_data_bidi_local = v;
    ossl_quic_stream_map_visit(&ch->qsm, txfc_bump_cwm_bidi, &v);
    got_initial_max_stream_data_bidi_remote = 1;
    break;
    case 7:
      if (got_initial_max_stream_data_uni) {
        reason = "INITIAL_MAX_STREAM_DATA_UNI appears multiple times";
        goto malformed;
      }
    if (!ossl_quic_wire_decode_transport_param_int(&pkt, &id, &v)) {
      reason = "INITIAL_MAX_STREAM_DATA_UNI is malformed";
      goto malformed;
    }
    ch->rx_init_max_stream_data_uni = v;
    ossl_quic_stream_map_visit(&ch->qsm, txfc_bump_cwm_uni, &v);
    got_initial_max_stream_data_uni = 1;
    break;
    case 10:
      if (got_ack_delay_exp) {
        reason = "ACK_DELAY_EXP appears multiple times";
        goto malformed;
      }
    if (!ossl_quic_wire_decode_transport_param_int(&pkt, &id, &v) || v > 20) {
      reason = "ACK_DELAY_EXP is malformed";
      goto malformed;
    }
    ch->rx_ack_delay_exp = (unsigned char)v;
    got_ack_delay_exp = 1;
    break;
    case 11:
      if (got_max_ack_delay) {
        reason = "MAX_ACK_DELAY appears multiple times";
        goto malformed;
      }
    if (!ossl_quic_wire_decode_transport_param_int(&pkt, &id, &v) || v >= (((uint64_t)1) << 14)) {
      reason = "MAX_ACK_DELAY is malformed";
      goto malformed;
    }
    ch->rx_max_ack_delay = v;
    ossl_ackm_set_rx_max_ack_delay(ch->ackm, ossl_ticks2time((ch->rx_max_ack_delay) * (((uint64_t)1000000000) / 1000)));
    got_max_ack_delay = 1;
    break;
    case 8:
      if (got_initial_max_streams_bidi) {
        reason = "INITIAL_MAX_STREAMS_BIDI appears multiple times";
        goto malformed;
      }
    if (!ossl_quic_wire_decode_transport_param_int(&pkt, &id, &v) || v > (((uint64_t)1) << 60)) {
      reason = "INITIAL_MAX_STREAMS_BIDI is malformed";
      goto malformed;
    }
    ((void)(0));
    ch->max_local_streams_bidi = v;
    ch->rx_init_max_streams_bidi = v;
    got_initial_max_streams_bidi = 1;
    break;
    case 9:
      if (got_initial_max_streams_uni) {
        reason = "INITIAL_MAX_STREAMS_UNI appears multiple times";
        goto malformed;
      }
    if (!ossl_quic_wire_decode_transport_param_int(&pkt, &id, &v) || v > (((uint64_t)1) << 60)) {
      reason = "INITIAL_MAX_STREAMS_UNI is malformed";
      goto malformed;
    }
    ((void)(0));
    ch->max_local_streams_uni = v;
    ch->rx_init_max_streams_uni = v;
    got_initial_max_streams_uni = 1;
    break;
    case 1:
      if (got_max_idle_timeout) {
        reason = "MAX_IDLE_TIMEOUT appears multiple times";
        goto malformed;
      }
    if (!ossl_quic_wire_decode_transport_param_int(&pkt, &id, &v)) {
      reason = "MAX_IDLE_TIMEOUT is malformed";
      goto malformed;
    }
    ch->max_idle_timeout_remote_req = v;
    ch->max_idle_timeout = min_u64_ignore_0(ch->max_idle_timeout_local_req, ch->max_idle_timeout_remote_req);
    ch_update_idle(ch);
    got_max_idle_timeout = 1;
    break;
    case 3:
      if (got_max_udp_payload_size) {
        reason = "MAX_UDP_PAYLOAD_SIZE appears multiple times";
        goto malformed;
      }
    if (!ossl_quic_wire_decode_transport_param_int(&pkt, &id, &v) || v < 1200 || v > 65527) {
      reason = "MAX_UDP_PAYLOAD_SIZE is malformed";
      goto malformed;
    }
    ch->rx_max_udp_payload_size = v;
    got_max_udp_payload_size = 1;
    break;
    case 14:
      if (got_active_conn_id_limit) {
        reason = "ACTIVE_CONN_ID_LIMIT appears multiple times";
        goto malformed;
      }
    if (!ossl_quic_wire_decode_transport_param_int(&pkt, &id, &v) || v < 2) {
      reason = "ACTIVE_CONN_ID_LIMIT is malformed";
      goto malformed;
    }
    ch->rx_active_conn_id_limit = v;
    got_active_conn_id_limit = 1;
    break;
    case 2:
      if (got_stateless_reset_token) {
        reason = "STATELESS_RESET_TOKEN appears multiple times";
        goto malformed;
      }
    if (ch->is_server) {
      reason = "STATELESS_RESET_TOKEN may not be sent by a client";
      goto malformed;
    }
    body = ossl_quic_wire_decode_transport_param_bytes(&pkt, &id, &len);
    if (body == ((void *)0) || len != 16) {
      reason = "STATELESS_RESET_TOKEN is malformed";
      goto malformed;
    }
    if (!ossl_quic_srtm_add(ch->srtm, ch, ch->cur_remote_seq_num, (const QUIC_STATELESS_RESET_TOKEN *)body)) {
      reason = "STATELESS_RESET_TOKEN encountered internal error";
      goto malformed;
    }
    stateless_reset_token_p = body;
    got_stateless_reset_token = 1;
    break;
    case 13:
      if (got_preferred_addr) {
        reason = "PREFERRED_ADDR appears multiple times";
        goto malformed;
      }
    if (ch->is_server) {
      reason = "PREFERRED_ADDR may not be sent by a client";
      goto malformed;
    }
    if (ch->cur_remote_dcid.id_len == 0) {
      reason = "PREFERRED_ADDR provided for zero-length CID";
      goto malformed;
    }
    if (!ossl_quic_wire_decode_transport_param_preferred_addr(&pkt, &pfa)) {
      reason = "PREFERRED_ADDR is malformed";
      goto malformed;
    }
    if (pfa.cid.id_len == 0) {
      reason = "zero-length CID in PREFERRED_ADDR";
      goto malformed;
    }
    got_preferred_addr = 1;
    break;
    case 12:
      if (got_disable_active_migration) {
        reason = "DISABLE_ACTIVE_MIGRATION appears multiple times";
        goto malformed;
      }
    body = ossl_quic_wire_decode_transport_param_bytes(&pkt, &id, &len);
    if (body == ((void *)0) || len > 0) {
      reason = "DISABLE_ACTIVE_MIGRATION is malformed";
      goto malformed;
    }
    ch->rx_disable_active_migration = 1;
    got_disable_active_migration = 1;
    break;
    default:
      body = ossl_quic_wire_decode_transport_param_bytes(&pkt, &id, &len);
    if (body == ((void *)0))
      goto malformed;
    break;
    }
  }
  if (!got_initial_scid) {
    reason = "INITIAL_SCID was not sent but is required";
    goto malformed;
  }
  if (!ch->is_server) {
    if (!got_orig_dcid) {
      reason = "ORIG_DCID was not sent but is required";
      goto malformed;
    }
    if (ch->doing_retry && !got_retry_scid) {
      reason = "RETRY_SCID was not sent but is required";
      goto malformed;
    }
  }
  ch->got_remote_transport_params = 1;
  {
    QLOG * qlog_instance = (ch_get_qlog(ch));
    uint32_t qlog_event_type = QLOG_EVENT_TYPE_transport_parameters_set;
    if (ossl_qlog_event_try_begin(qlog_instance, qlog_event_type, "transport", "parameters_set", "transport:parameters_set")) {
      ossl_qlog_str(qlog_instance, ("owner"), ("remote"));
      if (got_orig_dcid)
        ossl_qlog_bin(qlog_instance, (("original_destination_connection_id")), ((&ch->init_dcid)->id), ((&ch->init_dcid)->id_len));
      if (got_initial_scid)
        ossl_qlog_bin(qlog_instance, (("original_source_connection_id")), ((&ch->init_dcid)->id), ((&ch->init_dcid)->id_len));
      if (got_retry_scid)
        ossl_qlog_bin(qlog_instance, (("retry_source_connection_id")), ((&ch->retry_scid)->id), ((&ch->retry_scid)->id_len));
      if (got_initial_max_data)
        ossl_qlog_u64(qlog_instance, ("initial_max_data"), (ossl_quic_txfc_get_cwm(&ch->conn_txfc)));
      if (got_initial_max_stream_data_bidi_local)
        ossl_qlog_u64(qlog_instance, ("initial_max_stream_data_bidi_local"), (ch->rx_init_max_stream_data_bidi_local));
      if (got_initial_max_stream_data_bidi_remote)
        ossl_qlog_u64(qlog_instance, ("initial_max_stream_data_bidi_remote"), (ch->rx_init_max_stream_data_bidi_remote));
      if (got_initial_max_stream_data_uni)
        ossl_qlog_u64(qlog_instance, ("initial_max_stream_data_uni"), (ch->rx_init_max_stream_data_uni));
      if (got_initial_max_streams_bidi)
        ossl_qlog_u64(qlog_instance, ("initial_max_streams_bidi"), (ch->rx_init_max_streams_bidi));
      if (got_initial_max_streams_uni)
        ossl_qlog_u64(qlog_instance, ("initial_max_streams_uni"), (ch->rx_init_max_streams_uni));
      if (got_ack_delay_exp)
        ossl_qlog_u64(qlog_instance, ("ack_delay_exponent"), (ch->rx_ack_delay_exp));
      if (got_max_ack_delay)
        ossl_qlog_u64(qlog_instance, ("max_ack_delay"), (ch->rx_max_ack_delay));
      if (got_max_udp_payload_size)
        ossl_qlog_u64(qlog_instance, ("max_udp_payload_size"), (ch->rx_max_udp_payload_size));
      if (got_max_idle_timeout)
        ossl_qlog_u64(qlog_instance, ("max_idle_timeout"), (ch->max_idle_timeout_remote_req));
      if (got_active_conn_id_limit)
        ossl_qlog_u64(qlog_instance, ("active_connection_id_limit"), (ch->rx_active_conn_id_limit));
      if (got_stateless_reset_token)
        ossl_qlog_bin(qlog_instance, ("stateless_reset_token"), (stateless_reset_token_p), (16));
      if (got_preferred_addr) {
        {
          ossl_qlog_group_begin(qlog_instance, ("preferred_addr"));
          ossl_qlog_u64(qlog_instance, ("port_v4"), (pfa.ipv4_port));
          ossl_qlog_u64(qlog_instance, ("port_v6"), (pfa.ipv6_port));
          ossl_qlog_bin(qlog_instance, ("ip_v4"), (pfa.ipv4), ((sizeof((pfa.ipv4)))));
          ossl_qlog_bin(qlog_instance, ("ip_v6"), (pfa.ipv6), ((sizeof((pfa.ipv6)))));
          ossl_qlog_bin(qlog_instance, ("stateless_reset_token"), (pfa.stateless_reset.token), ((sizeof((pfa.stateless_reset.token)))));
          ossl_qlog_bin(qlog_instance, (("connection_id")), ((&pfa.cid)->id), ((&pfa.cid)->id_len));
          ossl_qlog_group_end(qlog_instance);
        }
      }
      ossl_qlog_bool(qlog_instance, ("disable_active_migration"), (ch->rx_disable_active_migration));
      ossl_qlog_event_end(qlog_instance);
    }
  }
  if (got_initial_max_data || got_initial_max_stream_data_bidi_remote || got_initial_max_stream_data_uni || got_initial_max_streams_bidi || got_initial_max_streams_uni)
    ossl_quic_stream_map_visit(&ch->qsm, do_update, ch);
  if (ch->is_server && !ch_generate_transport_params(ch)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (1), (0), ("internal error"), ((void *)0), "ssl/quic/quic_channel.c", 1932, __func__);
    return 0;
  }
  return 1;
  malformed:
  ossl_quic_channel_raise_protocol_error_loc((ch), (8), (0), (reason), ((void *)0), "ssl/quic/quic_channel.c", 1940, __func__);
  return 0;
}

c_fn static int ch_generate_transport_params(QUIC_CHANNEL * ch) {
  int ok = 0;
  BUF_MEM * buf_mem = ((void *)0);
  WPACKET wpkt;
  int wpkt_valid = 0;
  size_t buf_len = 0;
  QUIC_CONN_ID * id_to_use = ((void *)0);
  if (ch->odcid.id_len == 0)
    id_to_use = &ch->init_dcid;
  else
    id_to_use = &ch->odcid;
  if (ch->local_transport_params != ((void *)0) || ch->got_local_transport_params)
    goto err;
  if ((buf_mem = BUF_MEM_new()) == ((void *)0))
    goto err;
  if (!WPACKET_init(&wpkt, buf_mem))
    goto err;
  wpkt_valid = 1;
  if (ch->tx_disable_active_migration != 0 && ossl_quic_wire_encode_transport_param_bytes(&wpkt, 12, ((void *)0), 0) == ((void *)0))
    goto err;
  if (ch->is_server) {
    if (!ossl_quic_wire_encode_transport_param_cid(&wpkt, 0, id_to_use))
      goto err;
    if (!ossl_quic_wire_encode_transport_param_cid(&wpkt, 15, &ch->cur_local_cid))
      goto err;
    if (ch->odcid.id_len != 0)
      if (!ossl_quic_wire_encode_transport_param_cid(&wpkt, 16, &ch->init_dcid))
        goto err;
  } else {
    if (!ossl_quic_wire_encode_transport_param_cid(&wpkt, 15, &ch->init_scid))
      goto err;
  }
  if (!ossl_quic_wire_encode_transport_param_int(&wpkt, 1, ch->max_idle_timeout_local_req))
    goto err;
  if (!ossl_quic_wire_encode_transport_param_int(&wpkt, 3, ch->tx_max_udp_payload_size))
    goto err;
  if (!ossl_quic_wire_encode_transport_param_int(&wpkt, 14, ch->tx_active_conn_id_limit))
    goto err;
  if (ch->tx_ack_delay_exp != 3 && !ossl_quic_wire_encode_transport_param_int(&wpkt, 10, ch->tx_ack_delay_exp))
    goto err;
  if (ch->tx_max_ack_delay != 25 && !ossl_quic_wire_encode_transport_param_int(&wpkt, 11, ch->tx_max_ack_delay))
    goto err;
  if (!ossl_quic_wire_encode_transport_param_int(&wpkt, 4, ossl_quic_rxfc_get_cwm(&ch->conn_rxfc)))
    goto err;
  if (!ossl_quic_wire_encode_transport_param_int(&wpkt, 5, ch->tx_init_max_stream_data_bidi_local))
    goto err;
  if (!ossl_quic_wire_encode_transport_param_int(&wpkt, 6, ch->tx_init_max_stream_data_bidi_remote))
    goto err;
  if (!ossl_quic_wire_encode_transport_param_int(&wpkt, 7, ch->tx_init_max_stream_data_uni))
    goto err;
  if (!ossl_quic_wire_encode_transport_param_int(&wpkt, 8, ossl_quic_rxfc_get_cwm(&ch->max_streams_bidi_rxfc)))
    goto err;
  if (!ossl_quic_wire_encode_transport_param_int(&wpkt, 9, ossl_quic_rxfc_get_cwm(&ch->max_streams_uni_rxfc)))
    goto err;
  if (!WPACKET_finish(&wpkt))
    goto err;
  wpkt_valid = 0;
  if (!WPACKET_get_total_written(&wpkt, &buf_len))
    goto err;
  ch->local_transport_params = (unsigned char *)buf_mem->data;
  buf_mem->data = ((void *)0);
  if (!ossl_quic_tls_set_transport_params(ch->qtls, ch->local_transport_params, buf_len))
    goto err;
  {
    QLOG * qlog_instance = (ch_get_qlog(ch));
    uint32_t qlog_event_type = QLOG_EVENT_TYPE_transport_parameters_set;
    if (ossl_qlog_event_try_begin(qlog_instance, qlog_event_type, "transport", "parameters_set", "transport:parameters_set")) {
      ossl_qlog_str(qlog_instance, ("owner"), ("local"));
      ossl_qlog_bool(qlog_instance, ("disable_active_migration"), (ch->tx_disable_active_migration));
      if (ch->is_server) {
        ossl_qlog_bin(qlog_instance, (("original_destination_connection_id")), ((&ch->init_dcid)->id), ((&ch->init_dcid)->id_len));
        ossl_qlog_bin(qlog_instance, (("initial_source_connection_id")), ((&ch->cur_local_cid)->id), ((&ch->cur_local_cid)->id_len));
      } else {
        ossl_qlog_str(qlog_instance, ("initial_source_connection_id"), (""));
      }
      ossl_qlog_u64(qlog_instance, ("max_idle_timeout"), (ch->max_idle_timeout_local_req));
      ossl_qlog_u64(qlog_instance, ("max_udp_payload_size"), (ch->tx_max_udp_payload_size));
      ossl_qlog_u64(qlog_instance, ("active_connection_id_limit"), (ch->tx_active_conn_id_limit));
      if (ch->tx_ack_delay_exp != 3)
        ossl_qlog_u64(qlog_instance, ("ack_delay_exponent"), (ch->tx_ack_delay_exp));
      if (ch->tx_max_ack_delay != 25)
        ossl_qlog_u64(qlog_instance, ("max_ack_delay"), (ch->tx_max_ack_delay));
      ossl_qlog_u64(qlog_instance, ("initial_max_data"), (ossl_quic_rxfc_get_cwm(&ch->conn_rxfc)));
      ossl_qlog_u64(qlog_instance, ("initial_max_stream_data_bidi_local"), (ch->tx_init_max_stream_data_bidi_local));
      ossl_qlog_u64(qlog_instance, ("initial_max_stream_data_bidi_remote"), (ch->tx_init_max_stream_data_bidi_remote));
      ossl_qlog_u64(qlog_instance, ("initial_max_stream_data_uni"), (ch->tx_init_max_stream_data_uni));
      ossl_qlog_u64(qlog_instance, ("initial_max_streams_bidi"), (ossl_quic_rxfc_get_cwm(&ch->max_streams_bidi_rxfc)));
      ossl_qlog_u64(qlog_instance, ("initial_max_streams_uni"), (ossl_quic_rxfc_get_cwm(&ch->max_streams_uni_rxfc)));
      ossl_qlog_event_end(qlog_instance);
    }
  }
  ch->got_local_transport_params = 1;
  ok = 1;
  err:
  if (wpkt_valid)
    WPACKET_cleanup(&wpkt);
  BUF_MEM_free(buf_mem);
  return ok;
}

c_fn void ossl_quic_channel_subtick(QUIC_CHANNEL * ch, QUIC_TICK_RESULT * res, uint32_t flags) {
  OSSL_TIME now;
  OSSL_TIME deadline;
  int channel_only = (flags & (1U << 0)) != 0;
  int notify_other_threads = 0;
  if (ch->state == 0 || ossl_quic_channel_is_terminated(ch)) {
    res->net_read_desired = 0;
    res->net_write_desired = 0;
    res->notify_other_threads = 0;
    res->tick_deadline = ossl_time_infinite();
    return;
  }
  if (ossl_quic_channel_is_terminating(ch)) {
    now = get_time(ch);
    if (ossl_time_compare(now, ch->terminate_deadline) >= 0) {
      ch_on_terminating_timeout(ch);
      res->net_read_desired = 0;
      res->net_write_desired = 0;
      res->notify_other_threads = 1;
      res->tick_deadline = ossl_time_infinite();
      return;
    }
  }
  if (!ch->port->engine->inhibit_tick) {
    ch_rxku_tick(ch);
    do {
      ch->did_tls_tick = 0;
      ch->have_new_rx_secret = 0;
      ch_rx(ch, channel_only, &notify_other_threads);
      if (!ch->did_tls_tick)
        ch_tick_tls(ch, channel_only, &notify_other_threads);
    } while (ch->have_new_rx_secret);
  }
  now = get_time(ch);
  if (ossl_time_compare(now, ch->idle_deadline) >= 0) {
    if (!ch->port->engine->inhibit_tick)
      ch_on_idle_timeout(ch);
    res->net_read_desired = 0;
    res->net_write_desired = 0;
    res->notify_other_threads = 1;
    res->tick_deadline = ossl_time_infinite();
    return;
  }
  if (!ch->port->engine->inhibit_tick) {
    deadline = ossl_ackm_get_loss_detection_deadline(ch->ackm);
    if (!ossl_time_is_zero(deadline) && ossl_time_compare(now, deadline) >= 0)
      ossl_ackm_on_timeout(ch->ackm);
    if (ossl_time_compare(now, ch->ping_deadline) >= 0) {
      int pn_space = ossl_quic_enc_level_to_pn_space(ch->tx_enc_level);
      ossl_quic_tx_packetiser_schedule_ack_eliciting(ch->txp, pn_space);
      ch_update_ping_deadline(ch);
    }
    ch_tx(ch, &notify_other_threads);
    ossl_quic_stream_map_gc(&ch->qsm);
  }
  res->tick_deadline = ch_determine_next_tick_deadline(ch);
  res->net_read_desired = !ossl_quic_channel_is_terminated(ch);
  res->net_write_desired = (!ossl_quic_channel_is_terminated(ch) && ossl_qtx_get_queue_len_datagrams(ch->qtx) > 0);
  res->notify_other_threads = notify_other_threads;
}

c_fn static int ch_tick_tls(QUIC_CHANNEL * ch, int channel_only, int * notify_other_threads) {
  uint64_t error_code;
  const char * error_msg;
  ERR_STATE * error_state = ((void *)0);
  if (channel_only)
    return 1;
  ch->did_tls_tick = 1;
  ossl_quic_tls_tick(ch->qtls);
  if (ossl_quic_tls_get_error(ch->qtls, &error_code, &error_msg, &error_state)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (error_code), (0), (error_msg), (error_state), "ssl/quic/quic_channel.c", 2278, __func__);
    if (notify_other_threads != ((void *)0))
      *notify_other_threads = 1;
    return 0;
  }
  return 1;
}

c_fn static void ch_rx_check_forged_pkt_limit(QUIC_CHANNEL * ch) {
  uint32_t enc_level;
  uint64_t limit = (18446744073709551615UL);
  uint64_t l;
  for (enc_level = QUIC_ENC_LEVEL_INITIAL; enc_level < QUIC_ENC_LEVEL_NUM; ++enc_level) {
    if ((ch->el_discarded & (1U << enc_level)) != 0)
      continue;
    if (enc_level > ch->rx_enc_level)
      break;
    l = ossl_qrx_get_max_forged_pkt_count(ch->qrx, enc_level);
    if (l < limit)
      limit = l;
  }
  if (ossl_qrx_get_cur_forged_pkt_count(ch->qrx) < limit)
    return;
  ossl_quic_channel_raise_protocol_error_loc((ch), (15), (0), ("forgery limit"), ((void *)0), "ssl/quic/quic_channel.c", 2316, __func__);
}

c_fn void ossl_ch_reset_rx_state(QUIC_CHANNEL * ch) {
  ch->did_crypto_frame = 0;
  ch->seen_path_challenge = 0;
}

c_fn static int ch_rx(QUIC_CHANNEL * ch, int channel_only, int * notify_other_threads) {
  int handled_any = 0;
  const int closing = ossl_quic_channel_is_closing(ch);
  if (!ch->is_server && !ch->have_sent_any_pkt)
    return 1;
  for (; ; ) {
    ((void)(0));
    if (!ossl_qrx_read_pkt(ch->qrx, &ch->qrx_pkt))
      break;
    if (closing)
      ossl_quic_tx_packetiser_record_received_closing_bytes(ch->txp, ch->qrx_pkt->hdr->len);
    if (!handled_any) {
      ch_update_idle(ch);
      ch_update_ping_deadline(ch);
    }
    ch_rx_handle_packet(ch, channel_only);
    ossl_qrx_pkt_release(ch->qrx_pkt);
    ch->qrx_pkt = ((void *)0);
    ch->have_sent_ack_eliciting_since_rx = 0;
    handled_any = 1;
  }
  ch_rx_check_forged_pkt_limit(ch);
  if (handled_any && notify_other_threads != ((void *)0))
    *notify_other_threads = 1;
  if (handled_any && closing)
    ch->conn_close_queued = 1;
  return 1;
}

c_fn static int bio_addr_eq(const BIO_ADDR * a, const BIO_ADDR * b) {
  if (BIO_ADDR_family(a) != BIO_ADDR_family(b))
    return 0;
  switch (BIO_ADDR_family(a)) {
  case 2:
    return !memcmp(&a->s_in.sin_addr, &b->s_in.sin_addr, (sizeof((a->s_in.sin_addr)))) && a->s_in.sin_port == b->s_in.sin_port;
  case 10:
    return !memcmp(&a->s_in6.sin6_addr, &b->s_in6.sin6_addr, (sizeof((a->s_in6.sin6_addr)))) && a->s_in6.sin6_port == b->s_in6.sin6_port;
  default:
    return 0;
  }
  return 1;
}

c_fn static void ch_rx_handle_packet(QUIC_CHANNEL * ch, int channel_only) {
  uint32_t enc_level;
  int old_have_processed_any_pkt = ch->have_processed_any_pkt;
  OSSL_QTX_IOVEC iovec;
  PACKET vpkt;
  unsigned long supported_ver;
  ((void)(0));
  if (!ossl_quic_channel_is_active(ch))
    return;
  if (ossl_quic_pkt_type_is_encrypted(ch->qrx_pkt->hdr->type)) {
    if (!ch->have_received_enc_pkt) {
      ch->cur_remote_dcid = ch->init_scid = ch->qrx_pkt->hdr->src_conn_id;
      ch->have_received_enc_pkt = 1;
      ossl_quic_tx_packetiser_set_cur_dcid(ch->txp, &ch->init_scid);
    }
    enc_level = ossl_quic_pkt_type_to_enc_level(ch->qrx_pkt->hdr->type);
    if ((ch->el_discarded & (1U << enc_level)) != 0)
      return;
  }
  if (!ch->is_server && ch->qrx_pkt->peer != ((void *)0) && (BIO_ADDR_family(&ch->cur_peer_addr) == 2 || BIO_ADDR_family(&ch->cur_peer_addr) == 10) && !bio_addr_eq(ch->qrx_pkt->peer, &ch->cur_peer_addr))
    return;
  if (!ch->is_server && ch->have_received_enc_pkt && ossl_quic_pkt_type_has_scid(ch->qrx_pkt->hdr->type)) {
    if (!ossl_quic_conn_id_eq(&ch->qrx_pkt->hdr->src_conn_id, &ch->init_scid))
      return;
  }
  if (ossl_quic_pkt_type_has_version(ch->qrx_pkt->hdr->type) && ch->qrx_pkt->hdr->version != ((uint32_t)1))
    return;
  if (ch->qrx_pkt->hdr->type == 6) {
    if (ch->qrx_pkt->hdr->version != 0)
      return;
    if (!ossl_quic_conn_id_eq(&ch->qrx_pkt->hdr->src_conn_id, &ch->init_dcid))
      return;
    if (old_have_processed_any_pkt == 1) {
      return;
    }
    ch->have_processed_any_pkt = 1;
    if (!PACKET_buf_init(&vpkt, ch->qrx_pkt->hdr->data, ch->qrx_pkt->hdr->len))
      return;
    while (PACKET_remaining(&vpkt) > 0) {
      if (!PACKET_get_net_4(&vpkt, &supported_ver))
        return;
      if (supported_ver == ((uint32_t)1)) {
        ossl_quic_tx_packetiser_set_protocol_version(ch->txp, ((uint32_t)1));
        if (!ch_restart(ch))
          ossl_quic_channel_raise_protocol_error_loc((ch), (1), (0), ("handling ver negotiation packet"), ((void *)0), "ssl/quic/quic_channel.c", 2556, __func__);
        return;
      }
    }
    ossl_quic_channel_raise_protocol_error_loc((ch), (2), (0), ("unsupported protocol version"), ((void *)0), "ssl/quic/quic_channel.c", 2566, __func__);
    return;
  }
  ch->have_processed_any_pkt = 1;
  if (ossl_quic_pkt_type_is_encrypted(ch->qrx_pkt->hdr->type) && ch->qrx_pkt->hdr->reserved != 0) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (10), (0), ("packet header reserved bits"), ((void *)0), "ssl/quic/quic_channel.c", 2580, __func__);
    return;
  }
  iovec.buf = ch->qrx_pkt->hdr->data;
  iovec.buf_len = ch->qrx_pkt->hdr->len;
  ossl_qlog_event_transport_packet_received(ch_get_qlog(ch), ch->qrx_pkt->hdr, ch->qrx_pkt->pn, &iovec, 1, ch->qrx_pkt->datagram_id);
  switch (ch->qrx_pkt->hdr->type) {
  case 4:
    if (ch->doing_retry || ch->is_server)
      return;
  if (ch->have_received_enc_pkt)
    return;
  if (ch->qrx_pkt->hdr->len <= 16)
    return;
  if (!ossl_quic_validate_retry_integrity_tag(ch->port->engine->libctx, ch->port->engine->propq, ch->qrx_pkt->hdr, &ch->init_dcid))
    return;
  if (!ch_retry(ch, ch->qrx_pkt->hdr->data, ch->qrx_pkt->hdr->len - 16, &ch->qrx_pkt->hdr->src_conn_id))
    ossl_quic_channel_raise_protocol_error_loc((ch), (1), (0), ("handling retry packet"), ((void *)0), "ssl/quic/quic_channel.c", 2632, __func__);
  break;
  case 2:
    if (!ch->is_server)
      return;
  break;
  case 1:
  case 3:
  case 5:
    if (ch->is_server && ch->qrx_pkt->hdr->type == 3)
      ch_discard_el(ch, QUIC_ENC_LEVEL_INITIAL);
  if (ch->rxku_in_progress && ch->qrx_pkt->hdr->type == 5 && ch->qrx_pkt->pn >= ch->rxku_trigger_pn && ch->qrx_pkt->key_epoch < ossl_qrx_get_key_epoch(ch->qrx)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (14), (0), ("new packet with old keys"), ((void *)0), "ssl/quic/quic_channel.c", 2670, __func__);
    break;
  }
  if (!ch->is_server && ch->qrx_pkt->hdr->type == 1 && ch->qrx_pkt->hdr->token_len > 0) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (10), (0), ("client received initial token"), ((void *)0), "ssl/quic/quic_channel.c", 2695, __func__);
    break;
  }
  ossl_quic_handle_frames(ch, ch->qrx_pkt);
  if (ch->did_crypto_frame)
    ch_tick_tls(ch, channel_only, ((void *)0));
  break;
  default:
    ((void)(0));
  break;
  }
}

c_fn static int ch_tx(QUIC_CHANNEL * ch, int * notify_other_threads) {
  QUIC_TXP_STATUS status;
  int res;
  if (ossl_quic_channel_is_draining(ch))
    return 0;
  if (ossl_quic_channel_is_closing(ch)) {
    if (!ch->conn_close_queued)
      return 0;
    ch->conn_close_queued = 0;
  }
  ch_maybe_trigger_spontaneous_txku(ch);
  ch->rxku_pending_confirm_done = 0;
  do {
    res = ossl_quic_tx_packetiser_generate(ch->txp, &status);
    if (status.sent_pkt > 0) {
      ch->have_sent_any_pkt = 1;
      ch->port->have_sent_any_pkt = 1;
      if (status.sent_ack_eliciting && !ch->have_sent_ack_eliciting_since_rx) {
        ch_update_idle(ch);
        ch->have_sent_ack_eliciting_since_rx = 1;
      }
      if (!ch->is_server && status.sent_handshake)
        ch_discard_el(ch, QUIC_ENC_LEVEL_INITIAL);
      if (ch->rxku_pending_confirm_done)
        ch->rxku_pending_confirm = 0;
      ch_update_ping_deadline(ch);
    }
    if (!res) {
      ossl_quic_channel_raise_protocol_error_loc((ch), (1), (0), ("internal error (txp generate)"), ((void *)0), "ssl/quic/quic_channel.c", 2804, __func__);
      break;
    }
  } while (status.sent_pkt > 0);
  switch (ossl_qtx_flush_net(ch->qtx)) {
  case 1:
  case (-1):
    break;
  case (-2):
  default:
    ossl_quic_port_raise_net_error(ch->port, ch);
  break;
  }
  if (ossl_qtx_get_queue_len_datagrams(ch->qtx) > 0)
    *notify_other_threads = 1;
  return 1;
}

c_fn static OSSL_TIME ch_determine_next_tick_deadline(QUIC_CHANNEL * ch) {
  OSSL_TIME deadline;
  int i;
  if (ossl_quic_channel_is_terminated(ch))
    return ossl_time_infinite();
  deadline = ossl_ackm_get_loss_detection_deadline(ch->ackm);
  if (ossl_time_is_zero(deadline))
    deadline = ossl_time_infinite();
  for (i = 0; i < QUIC_ENC_LEVEL_NUM; i++) {
    if (ossl_qtx_is_enc_level_provisioned(ch->qtx, i)) {
      deadline = ossl_time_min(deadline, ossl_ackm_get_ack_deadline(ch->ackm, ossl_quic_enc_level_to_pn_space(i)));
    }
  }
  if (!ossl_time_is_infinite(ch->ping_deadline))
    deadline = ossl_time_min(deadline, ch->ping_deadline);
  deadline = ossl_time_min(deadline, ossl_quic_tx_packetiser_get_deadline(ch->txp));
  if (ossl_quic_channel_is_terminating(ch))
    deadline = ossl_time_min(deadline, ch->terminate_deadline);
  else
    if (!ossl_time_is_infinite(ch->idle_deadline))
      deadline = ossl_time_min(deadline, ch->idle_deadline);
  if (ch->rxku_in_progress)
    deadline = ossl_time_min(deadline, ch->rxku_update_end_deadline);
  return deadline;
}

c_fn static void ch_record_state_transition(QUIC_CHANNEL * ch, uint32_t new_state) {
  uint32_t old_state = ch->state;
  ch->state = new_state;
  ossl_qlog_event_connectivity_connection_state_updated(ch_get_qlog(ch), old_state, new_state, ch->handshake_complete, ch->handshake_confirmed);
}

c_fn static void free_peer_token(const unsigned char * token, size_t token_len, void * arg) {
  ossl_quic_free_peer_token((QUIC_TOKEN *)arg);
}

c_fn int ossl_quic_channel_start(QUIC_CHANNEL * ch) {
  QUIC_TOKEN * token;
  if (ch->is_server)
    return 0;
  if (ch->state != 0)
    return 1;
  if (!ossl_quic_tx_packetiser_set_peer(ch->txp, &ch->cur_peer_addr))
    return 0;
  if (!ch->is_server && ossl_quic_get_peer_token(ch->port->channel_ctx, &ch->cur_peer_addr, &token) && !ossl_quic_tx_packetiser_set_initial_token(ch->txp, token->token, token->token_len, free_peer_token, token))
    free_peer_token(((void *)0), 0, token);
  if (!ossl_quic_provide_initial_secret(ch->port->engine->libctx, ch->port->engine->propq, &ch->init_dcid, ch->is_server, ch->qrx, ch->qtx))
    return 0;
  if (!ch->is_server && !ch->got_local_transport_params && !ch_generate_transport_params(ch))
    return 0;
  ch_record_state_transition(ch, 1);
  ch->doing_proactive_ver_neg = 0;
  ossl_qlog_event_connectivity_connection_started(ch_get_qlog(ch), &ch->init_dcid);
  if (!ch_tick_tls(ch, 0, ((void *)0)))
    return 0;
  ossl_quic_reactor_tick(ossl_quic_port_get0_reactor(ch->port), 0);
  return 1;
}

c_fn static void free_token(const unsigned char * token, size_t token_len, void * arg) {
  CRYPTO_free((char *)token, "ssl/quic/quic_channel.c", 2979);
}

c_fn void ossl_quic_channel_local_close(QUIC_CHANNEL * ch, uint64_t app_error_code, const char * app_reason) {
  QUIC_TERMINATE_CAUSE tcause = { 0 };
  if (ossl_quic_channel_is_term_any(ch))
    return;
  tcause.app = 1;
  tcause.error_code = app_error_code;
  tcause.reason = app_reason;
  tcause.reason_len = app_reason != ((void *)0) ? strlen(app_reason) : 0;
  ch_start_terminating(ch, &tcause, 0);
}

c_fn static int ch_mark_initial_pkts_pseudo_lost(QUIC_CHANNEL * ch) {
  OSSL_ACKM * ackm = ch->ackm;
  QUIC_PN pn;
  while (ossl_ackm_get_largest_unacked(ackm, QUIC_PN_SPACE_INITIAL, &pn))
    if (!ossl_ackm_mark_packet_pseudo_lost(ackm, QUIC_PN_SPACE_INITIAL, pn))
      return 0;
  return 1;
}

c_fn static int ch_restart(QUIC_CHANNEL * ch) {
  return ch_mark_initial_pkts_pseudo_lost(ch);
}

c_fn static int ch_retry(QUIC_CHANNEL * ch, const unsigned char * retry_token, size_t retry_token_len, const QUIC_CONN_ID * retry_scid) {
  void * buf;
  if (ossl_quic_conn_id_eq(&ch->init_dcid, retry_scid))
    return 1;
  if (!ossl_quic_tx_packetiser_set_cur_dcid(ch->txp, retry_scid))
    return 0;
  if ((buf = CRYPTO_memdup((retry_token), retry_token_len, "ssl/quic/quic_channel.c", 3059)) == ((void *)0))
    return 0;
  if (!ossl_quic_tx_packetiser_set_initial_token(ch->txp, buf, retry_token_len, free_token, ((void *)0))) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (11), (0), ("received oversize token"), ((void *)0), "ssl/quic/quic_channel.c", 3070, __func__);
    CRYPTO_free(buf, "ssl/quic/quic_channel.c", 3071);
    return 0;
  }
  ch->retry_scid = *retry_scid;
  ch->doing_retry = 1;
  if (!ch_mark_initial_pkts_pseudo_lost(ch))
    return 0;
  if (!ossl_quic_provide_initial_secret(ch->port->engine->libctx, ch->port->engine->propq, &ch->retry_scid, 0, ch->qrx, ch->qtx))
    return 0;
  return 1;
}

c_fn static int ch_discard_el(QUIC_CHANNEL * ch, uint32_t enc_level) {
  if (!__builtin_expect(!!((enc_level < QUIC_ENC_LEVEL_1RTT) != 0), 1))
    return 0;
  if ((ch->el_discarded & (1U << enc_level)) != 0)
    return 1;
  ossl_quic_tx_packetiser_discard_enc_level(ch->txp, enc_level);
  ossl_qrx_discard_enc_level(ch->qrx, enc_level);
  ossl_qtx_discard_enc_level(ch->qtx, enc_level);
  if (enc_level != QUIC_ENC_LEVEL_0RTT) {
    uint32_t pn_space = ossl_quic_enc_level_to_pn_space(enc_level);
    ossl_ackm_on_pkt_space_discarded(ch->ackm, pn_space);
    if (!__builtin_expect(!!((ch->crypto_send[pn_space] != ((void *)0)) != 0), 1) || !__builtin_expect(!!((ch->crypto_recv[pn_space] != ((void *)0)) != 0), 1))
      return 0;
    ossl_quic_sstream_free(ch->crypto_send[pn_space]);
    ch->crypto_send[pn_space] = ((void *)0);
    ossl_quic_rstream_free(ch->crypto_recv[pn_space]);
    ch->crypto_recv[pn_space] = ((void *)0);
  }
  ch->el_discarded |= (1U << enc_level);
  return 1;
}

c_fn int ossl_quic_channel_on_handshake_confirmed(QUIC_CHANNEL * ch) {
  if (ch->handshake_confirmed)
    return 1;
  if (!ch->handshake_complete) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (10), (30), ("handshake cannot be confirmed before it is completed"), ((void *)0), "ssl/quic/quic_channel.c", 3157, __func__);
    return 0;
  }
  ch_discard_el(ch, QUIC_ENC_LEVEL_HANDSHAKE);
  ch->handshake_confirmed = 1;
  ch_record_state_transition(ch, ch->state);
  ossl_ackm_on_handshake_confirmed(ch->ackm);
  return 1;
}

c_fn static void copy_tcause(QUIC_TERMINATE_CAUSE * dst, const QUIC_TERMINATE_CAUSE * src) {
  if (dst->reason != ((void *)0))
    return;
  dst->error_code = src->error_code;
  dst->frame_type = src->frame_type;
  dst->app = src->app;
  dst->remote = src->remote;
  if (src->reason != ((void *)0) && src->reason_len > 0) {
    size_t l = src->reason_len;
    char * r;
    if (l >= (18446744073709551615UL))
      .-l;
    dst->reason = r = CRYPTO_malloc(l + 1, "ssl/quic/quic_channel.c", 3238);
    if (r == ((void *)0))
      return;
    memcpy(r, src->reason, l);
    r[l] = '\x00';
    dst->reason_len = l;
  }
}

c_fn void ossl_quic_channel_set_tcause(QUIC_CHANNEL * ch, uint64_t app_error_code, const char * app_reason) {
  QUIC_TERMINATE_CAUSE tcause = { 0 };
  tcause.app = 1;
  tcause.error_code = app_error_code;
  tcause.reason = app_reason;
  tcause.reason_len = app_reason != ((void *)0) ? strlen(app_reason) : 0;
  copy_tcause(&ch->terminate_cause, &tcause);
}

c_fn static void ch_start_terminating(QUIC_CHANNEL * ch, const QUIC_TERMINATE_CAUSE * tcause, int force_immediate) {
  if (!ch->have_sent_any_pkt)
    force_immediate = 1;
  switch (ch->state) {
  default:
  case 0:
    copy_tcause(&ch->terminate_cause, tcause);
  ch_on_terminating_timeout(ch);
  break;
  case 1:
    copy_tcause(&ch->terminate_cause, tcause);
  ossl_qlog_event_connectivity_connection_closed(ch_get_qlog(ch), tcause);
  if (!force_immediate) {
    ossl_quic_channel_notify_flush_done(ch);
  } else {
    ch_on_terminating_timeout(ch);
  }
  break;
  case 2:
    if (force_immediate)
      ch_on_terminating_timeout(ch);
    else
      if (tcause->remote)
        ch_record_state_transition(ch, 3);
  break;
  case 3:
    if (force_immediate)
      ch_on_terminating_timeout(ch);
  break;
  case 4:
    break;
  }
}

c_fn void ossl_quic_channel_on_remote_conn_close(QUIC_CHANNEL * ch, OSSL_QUIC_FRAME_CONN_CLOSE * f) {
  QUIC_TERMINATE_CAUSE tcause = { 0 };
  if (!ossl_quic_channel_is_active(ch))
    return;
  tcause.remote = 1;
  tcause.app = f->is_app;
  tcause.error_code = f->error_code;
  tcause.frame_type = f->frame_type;
  tcause.reason = f->reason;
  tcause.reason_len = f->reason_len;
  ch_start_terminating(ch, &tcause, 0);
}

c_fn static void free_frame_rtcid(unsigned char * buf, size_t buf_len, void * arg) {
  CFQ_DATA_RETIRE_CID_T * cfq_data_rtcid = (CFQ_DATA_RETIRE_CID_T *)arg;
  QUIC_CHANNEL * ch = cfq_data_rtcid->rtcid_ch;
  if (ch->cur_retire_prior_to < cfq_data_rtcid->rtcid_seq)
    ch->cur_retire_prior_to = cfq_data_rtcid->rtcid_seq;
  CRYPTO_free(buf, "ssl/quic/quic_channel.c", 3343);
  CRYPTO_free(cfq_data_rtcid, "ssl/quic/quic_channel.c", 3344);
}

c_fn static int ch_enqueue_retire_conn_id(QUIC_CHANNEL * ch, uint64_t seq_num) {
  CFQ_DATA_RETIRE_CID_T * cfq_data_rtcid = ((void *)0);
  BUF_MEM * buf_mem = ((void *)0);
  WPACKET wpkt;
  size_t l;
  if (!ossl_quic_srtm_remove(ch->srtm, ch, seq_num, ((void *)0)))
    goto err;
  cfq_data_rtcid = CRYPTO_malloc((sizeof(CFQ_DATA_RETIRE_CID_T)), "ssl/quic/quic_channel.c", 3357);
  if (cfq_data_rtcid == ((void *)0))
    goto err;
  cfq_data_rtcid->rtcid_seq = seq_num;
  cfq_data_rtcid->rtcid_ch = ch;
  if ((buf_mem = BUF_MEM_new()) == ((void *)0))
    goto err;
  if (!WPACKET_init(&wpkt, buf_mem))
    goto err;
  if (!ossl_quic_wire_encode_frame_retire_conn_id(&wpkt, seq_num)) {
    WPACKET_cleanup(&wpkt);
    goto err;
  }
  WPACKET_finish(&wpkt);
  if (!WPACKET_get_total_written(&wpkt, &l))
    goto err;
  if (ossl_quic_cfq_add_frame(ch->cfq, 1, QUIC_PN_SPACE_APP, 25, 0, (unsigned char *)buf_mem->data, l, free_frame_rtcid, cfq_data_rtcid) == ((void *)0))
    goto err;
  buf_mem->data = ((void *)0);
  BUF_MEM_free(buf_mem);
  return 1;
  err:
  ossl_quic_channel_raise_protocol_error_loc((ch), (1), (24), ("internal error enqueueing retire conn id"), ((void *)0), "ssl/quic/quic_channel.c", 3393, __func__);
  BUF_MEM_free(buf_mem);
  CRYPTO_free(cfq_data_rtcid, "ssl/quic/quic_channel.c", 3395);
  return 0;
}

c_fn void ossl_quic_channel_on_new_conn_id(QUIC_CHANNEL * ch, OSSL_QUIC_FRAME_NEW_CONN_ID * f) {
  uint64_t new_remote_seq_num = ch->cur_remote_seq_num;
  uint64_t new_retire_prior_to = ch->cur_retire_prior_to;
  uint64_t retire_prior_to;
  if (!ossl_quic_channel_is_active(ch))
    return;
  if (ch->cur_remote_dcid.id_len == 0) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (10), (24), ("zero length connection id in use"), ((void *)0), "ssl/quic/quic_channel.c", 3415, __func__);
    return;
  }
  if (f->seq_num > new_remote_seq_num)
    new_remote_seq_num = f->seq_num;
  if (f->retire_prior_to > new_retire_prior_to)
    new_retire_prior_to = f->retire_prior_to;
  if (new_remote_seq_num - new_retire_prior_to > 1) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (9), (24), ("active_connection_id limit violated"), ((void *)0), "ssl/quic/quic_channel.c", 3439, __func__);
    return;
  }
  if (new_retire_prior_to - ch->cur_retire_prior_to > 10) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (9), (24), ("retiring connection id limit violated"), ((void *)0), "ssl/quic/quic_channel.c", 3462, __func__);
    return;
  }
  if (new_remote_seq_num == ch->cur_remote_seq_num)
    return;
  ch->on_new_conn_id_handled++;
  if (new_remote_seq_num > ch->cur_remote_seq_num) {
    if (!ossl_quic_srtm_add(ch->srtm, ch, new_remote_seq_num, &f->stateless_reset)) {
      ossl_quic_channel_raise_protocol_error_loc((ch), (9), (24), ("unable to store stateless reset token"), ((void *)0), "ssl/quic/quic_channel.c", 3481, __func__);
      return;
    }
    ch->cur_remote_seq_num = new_remote_seq_num;
    ch->cur_remote_dcid = f->conn_id;
    ossl_quic_tx_packetiser_set_cur_dcid(ch->txp, &ch->cur_remote_dcid);
  }
  retire_prior_to = ch->cur_retire_prior_to;
  while (new_retire_prior_to > retire_prior_to) {
    ch_enqueue_retire_conn_id(ch, retire_prior_to);
    retire_prior_to++;
  }
}

c_fn static void ch_save_err_state(QUIC_CHANNEL * ch) {
  if (ch->err_state == ((void *)0))
    ch->err_state = OSSL_ERR_STATE_new();
  if (ch->err_state == ((void *)0))
    return;
  OSSL_ERR_STATE_save(ch->err_state);
}

c_fn void ossl_quic_channel_inject(QUIC_CHANNEL * ch, QUIC_URXE * e) {
  ossl_qrx_inject_urxe(ch->qrx, e);
}

c_fn void ossl_quic_channel_inject_pkt(QUIC_CHANNEL * ch, OSSL_QRX_PKT * qpkt) {
  ossl_qrx_inject_pkt(ch->qrx, qpkt);
}

c_fn void ossl_quic_channel_on_stateless_reset(QUIC_CHANNEL * ch) {
  QUIC_TERMINATE_CAUSE tcause = { 0 };
  tcause.error_code = 0;
  tcause.remote = 1;
  ch_start_terminating(ch, &tcause, 0);
}

c_fn void ossl_quic_channel_raise_net_error(QUIC_CHANNEL * ch) {
  QUIC_TERMINATE_CAUSE tcause = { 0 };
  if (ch->net_error)
    return;
  ch->net_error = 1;
  tcause.error_code = 1;
  tcause.reason = "network BIO I/O error";
  tcause.reason_len = strlen(tcause.reason);
  ch_start_terminating(ch, &tcause, 1);
}

c_fn int ossl_quic_channel_net_error(QUIC_CHANNEL * ch) {
  return ch->net_error;
}

c_fn void ossl_quic_channel_restore_err_state(QUIC_CHANNEL * ch) {
  if (ch == ((void *)0))
    return;
  if (!ossl_quic_port_is_running(ch->port))
    ossl_quic_port_restore_err_state(ch->port);
  else
    OSSL_ERR_STATE_restore(ch->err_state);
}

c_fn void ossl_quic_channel_raise_protocol_error_loc(QUIC_CHANNEL * ch, uint64_t error_code, uint64_t frame_type, const char * reason, ERR_STATE * err_state, const char * src_file, int src_line, const char * src_func) {
  QUIC_TERMINATE_CAUSE tcause = { 0 };
  int err_reason = error_code == 1 ? (259 | ((1 << 18L) | (2 << 18L))) : 382;
  const char * err_str = ossl_quic_err_to_string(error_code);
  const char * err_str_pfx = " (";
  const char * err_str_sfx = ")";
  const char * ft_str = ((void *)0);
  const char * ft_str_pfx = " (";
  const char * ft_str_sfx = ")";
  if (ch->protocol_error)
    return;
  if (err_str == ((void *)0)) {
    err_str = "";
    err_str_pfx = "";
    err_str_sfx = "";
  }
  if (err_state != ((void *)0))
    OSSL_ERR_STATE_restore(err_state);
  if (frame_type != 0) {
    ft_str = ossl_quic_frame_type_to_string(frame_type);
    if (ft_str == ((void *)0)) {
      ft_str = "";
      ft_str_pfx = "";
      ft_str_sfx = "";
    }
    (ERR_new(), ERR_set_debug("ssl/quic/quic_channel.c", 3626, __func__), ERR_set_error)(20, err_reason, "QUIC error code: 0x%llx%s%s%s (triggered by frame type: 0x%llx%s%s%s), reason: \"%s\"", (unsigned long long)error_code, err_str_pfx, err_str, err_str_sfx, (unsigned long long)frame_type, ft_str_pfx, ft_str, ft_str_sfx, reason);
  } else {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_channel.c", 3635, __func__), ERR_set_error)(20, err_reason, "QUIC error code: 0x%llx%s%s%s, reason: \"%s\"", (unsigned long long)error_code, err_str_pfx, err_str, err_str_sfx, reason);
  }
  if (src_file != ((void *)0))
    ERR_set_debug(src_file, src_line, src_func);
  ch_save_err_state(ch);
  tcause.error_code = error_code;
  tcause.frame_type = frame_type;
  tcause.reason = reason;
  tcause.reason_len = strlen(reason);
  ch->protocol_error = 1;
  ch_start_terminating(ch, &tcause, 0);
}

c_fn static void ch_on_terminating_timeout(QUIC_CHANNEL * ch) {
  ch_record_state_transition(ch, 4);
}

c_fn static OSSL_TIME ch_get_effective_idle_timeout_duration(QUIC_CHANNEL * ch) {
  OSSL_TIME pto;
  if (ch->max_idle_timeout == 0)
    return ossl_time_infinite();
  pto = ossl_ackm_get_pto_duration(ch->ackm);
  return ossl_time_max(ossl_ticks2time((ch->max_idle_timeout) * (((uint64_t)1000000000) / 1000)), ossl_time_multiply(pto, 3));
}

c_fn static void ch_update_idle(QUIC_CHANNEL * ch) {
  ch->idle_deadline = ossl_time_add(get_time(ch), ch_get_effective_idle_timeout_duration(ch));
}

c_fn static void ch_update_ping_deadline(QUIC_CHANNEL * ch) {
  OSSL_TIME max_span;
  OSSL_TIME idle_duration;
  idle_duration = ch_get_effective_idle_timeout_duration(ch);
  if (ossl_time_is_infinite(idle_duration)) {
    ch->ping_deadline = ossl_time_infinite();
    return;
  }
  max_span = ossl_time_divide(idle_duration, 2);
  max_span = ossl_time_min(max_span, (ossl_ticks2time((25000) * (((uint64_t)1000000000) / 1000))));
  ch->ping_deadline = ossl_time_add(get_time(ch), max_span);
}

c_fn static void ch_on_idle_timeout(QUIC_CHANNEL * ch) {
  ch->terminate_cause.app = 0;
  ch->terminate_cause.error_code = ((uint64_t)18446744073709551615ULL);
  ch->terminate_cause.frame_type = 0;
  ch_record_state_transition(ch, 4);
}

c_fn static int ch_on_new_conn_common(QUIC_CHANNEL * ch, const BIO_ADDR * peer, const QUIC_CONN_ID * peer_dcid, const QUIC_CONN_ID * peer_odcid) {
  if (!ossl_quic_channel_set_peer_addr(ch, peer))
    return 0;
  ch->init_dcid = *peer_dcid;
  ch->odcid.id_len = 0;
  if (peer_odcid != ((void *)0))
    ch->odcid = *peer_odcid;
  if (!ossl_quic_tx_packetiser_set_peer(ch->txp, &ch->cur_peer_addr))
    return 0;
  if (!ossl_quic_tx_packetiser_set_cur_dcid(ch->txp, &ch->cur_remote_dcid))
    return 0;
  if (!ossl_quic_tx_packetiser_set_cur_scid(ch->txp, &ch->cur_local_cid))
    return 0;
  ossl_qtx_set_qlog_cb(ch->qtx, ch_get_qlog_cb, ch);
  ossl_quic_tx_packetiser_set_qlog_cb(ch->txp, ch_get_qlog_cb, ch);
  if (!ossl_quic_provide_initial_secret(ch->port->engine->libctx, ch->port->engine->propq, &ch->init_dcid, 1, ((void *)0), ch->qtx))
    return 0;
  if (!ossl_quic_lcidm_enrol_odcid(ch->lcidm, ch, peer_odcid == ((void *)0) ? &ch->init_dcid : peer_odcid))
    return 0;
  ch_record_state_transition(ch, 1);
  ch->doing_proactive_ver_neg = 0;
  return 1;
}

c_fn int ossl_quic_channel_on_new_conn(QUIC_CHANNEL * ch, const BIO_ADDR * peer, const QUIC_CONN_ID * peer_dcid) {
  if (!__builtin_expect(!!((ch->state == 0 && ch->is_server) != 0), 1))
    return 0;
  if (!ossl_quic_lcidm_generate_initial(ch->lcidm, ch, &ch->cur_local_cid))
    return 0;
  return ch_on_new_conn_common(ch, peer, peer_dcid, ((void *)0));
}

c_fn int ossl_quic_bind_channel(QUIC_CHANNEL * ch, const BIO_ADDR * peer, const QUIC_CONN_ID * peer_dcid, const QUIC_CONN_ID * peer_odcid) {
  if (peer_dcid == ((void *)0))
    return 0;
  if (!__builtin_expect(!!((ch->state == 0 && ch->is_server) != 0), 1))
    return 0;
  if (!ossl_quic_lcidm_bind_channel(ch->lcidm, ch, peer_dcid))
    return 0;
  ch->cur_local_cid = *peer_dcid;
  return ch_on_new_conn_common(ch, peer, peer_dcid, peer_odcid);
}

c_fn SSL * ossl_quic_channel_get0_ssl(QUIC_CHANNEL * ch) {
  return ch->tls;
}

c_fn static int ch_init_new_stream(QUIC_CHANNEL * ch, QUIC_STREAM * qs, int can_send, int can_recv) {
  uint64_t rxfc_wnd;
  int server_init = ossl_quic_stream_is_server_init(qs);
  int local_init = (ch->is_server == server_init);
  int is_uni = !ossl_quic_stream_is_bidi(qs);
  if (can_send)
    if ((qs->sstream = ossl_quic_sstream_new(8192)) == ((void *)0))
      goto err;
  if (can_recv)
    if ((qs->rstream = ossl_quic_rstream_new(((void *)0), ((void *)0), ch->rsqp)) == ((void *)0))
      goto err;
  if (!ossl_quic_txfc_init(&qs->txfc, &ch->conn_txfc))
    goto err;
  if (ch->got_remote_transport_params) {
    if (can_send) {
      uint64_t cwm;
      if (is_uni)
        cwm = ch->rx_init_max_stream_data_uni;
      else
        if (local_init)
          cwm = ch->rx_init_max_stream_data_bidi_local;
        else
          cwm = ch->rx_init_max_stream_data_bidi_remote;
      ossl_quic_txfc_bump_cwm(&qs->txfc, cwm);
    }
  }
  if (!can_recv)
    rxfc_wnd = 0;
  else
    if (is_uni)
      rxfc_wnd = ch->tx_init_max_stream_data_uni;
    else
      if (local_init)
        rxfc_wnd = ch->tx_init_max_stream_data_bidi_local;
      else
        rxfc_wnd = ch->tx_init_max_stream_data_bidi_remote;
  if (!ossl_quic_rxfc_init(&qs->rxfc, &ch->conn_rxfc, rxfc_wnd, 12 * rxfc_wnd, get_time, ch))
    goto err;
  return 1;
  err:
  ossl_quic_sstream_free(qs->sstream);
  qs->sstream = ((void *)0);
  ossl_quic_rstream_free(qs->rstream);
  qs->rstream = ((void *)0);
  return 0;
}

c_fn static uint64_t * ch_get_local_stream_next_ordinal_ptr(QUIC_CHANNEL * ch, int is_uni) {
  return is_uni ? &ch->next_local_stream_ordinal_uni : &ch->next_local_stream_ordinal_bidi;
}

c_fn static const uint64_t * ch_get_local_stream_max_ptr(const QUIC_CHANNEL * ch, int is_uni) {
  return is_uni ? &ch->max_local_streams_uni : &ch->max_local_streams_bidi;
}

c_fn static const QUIC_RXFC * ch_get_remote_stream_count_rxfc(const QUIC_CHANNEL * ch, int is_uni) {
  return is_uni ? &ch->max_streams_uni_rxfc : &ch->max_streams_bidi_rxfc;
}

c_fn int ossl_quic_channel_is_new_local_stream_admissible(QUIC_CHANNEL * ch, int is_uni) {
  const uint64_t * p_next_ordinal = ch_get_local_stream_next_ordinal_ptr(ch, is_uni);
  return ossl_quic_stream_map_is_local_allowed_by_stream_limit(&ch->qsm, *p_next_ordinal, is_uni);
}

c_fn uint64_t ossl_quic_channel_get_local_stream_count_avail(const QUIC_CHANNEL * ch, int is_uni) {
  const uint64_t * p_next_ordinal;
  const uint64_t * p_max;
  p_next_ordinal = ch_get_local_stream_next_ordinal_ptr((QUIC_CHANNEL *)ch, is_uni);
  p_max = ch_get_local_stream_max_ptr(ch, is_uni);
  return *p_max - *p_next_ordinal;
}

c_fn uint64_t ossl_quic_channel_get_remote_stream_count_avail(const QUIC_CHANNEL * ch, int is_uni) {
  return ossl_quic_rxfc_get_credit(ch_get_remote_stream_count_rxfc(ch, is_uni));
}

c_fn QUIC_STREAM * ossl_quic_channel_new_stream_local(QUIC_CHANNEL * ch, int is_uni) {
  QUIC_STREAM * qs;
  int type;
  uint64_t stream_id;
  uint64_t * p_next_ordinal;
  type = ch->is_server ? 1 : 0;
  p_next_ordinal = ch_get_local_stream_next_ordinal_ptr(ch, is_uni);
  if (is_uni)
    type |= 2;
  else
    type |= 0;
  if (*p_next_ordinal >= ((uint64_t)1) << 62)
    return ((void *)0);
  stream_id = ((*p_next_ordinal) << 2) | type;
  if ((qs = ossl_quic_stream_map_alloc(&ch->qsm, stream_id, type)) == ((void *)0))
    return ((void *)0);
  if (!ch_init_new_stream(ch, qs, 1, !is_uni))
    goto err;
  ++*p_next_ordinal;
  return qs;
  err:
  ossl_quic_stream_map_release(&ch->qsm, qs);
  return ((void *)0);
}

c_fn QUIC_STREAM * ossl_quic_channel_new_stream_remote(QUIC_CHANNEL * ch, uint64_t stream_id) {
  uint64_t peer_role;
  int is_uni;
  QUIC_STREAM * qs;
  peer_role = ch->is_server ? 0 : 1;
  if ((stream_id & 1) != peer_role)
    return ((void *)0);
  is_uni = ((stream_id & 2) == 2);
  qs = ossl_quic_stream_map_alloc(&ch->qsm, stream_id, stream_id & (1 | 2));
  if (qs == ((void *)0))
    return ((void *)0);
  if (!ch_init_new_stream(ch, qs, !is_uni, 1))
    goto err;
  if (ch->incoming_stream_auto_reject)
    ossl_quic_channel_reject_stream(ch, qs);
  else
    ossl_quic_stream_map_push_accept_queue(&ch->qsm, qs);
  return qs;
  err:
  ossl_quic_stream_map_release(&ch->qsm, qs);
  return ((void *)0);
}

c_fn void ossl_quic_channel_set_incoming_stream_auto_reject(QUIC_CHANNEL * ch, int enable, uint64_t aec) {
  ch->incoming_stream_auto_reject = (enable != 0);
  ch->incoming_stream_auto_reject_aec = aec;
}

c_fn void ossl_quic_channel_reject_stream(QUIC_CHANNEL * ch, QUIC_STREAM * qs) {
  OSSL_RTT_INFO rtt_info;
  ossl_quic_stream_map_stop_sending_recv_part(&ch->qsm, qs, ch->incoming_stream_auto_reject_aec);
  ossl_quic_stream_map_reset_stream_send_part(&ch->qsm, qs, ch->incoming_stream_auto_reject_aec);
  qs->deleted = 1;
  ossl_statm_get_rtt_info(ossl_quic_channel_get_statm(ch), &rtt_info);
  ossl_quic_stream_map_retire_stream_credit(&ch->qsm, qs, rtt_info.smoothed_rtt);
  ossl_quic_stream_map_update_state(&ch->qsm, qs);
}

c_fn int ossl_quic_channel_replace_local_cid(QUIC_CHANNEL * ch, const QUIC_CONN_ID * conn_id) {
  if (!ossl_quic_lcidm_debug_remove(ch->lcidm, &ch->cur_local_cid))
    return 0;
  ch->cur_local_cid = *conn_id;
  if (!ossl_quic_tx_packetiser_set_cur_scid(ch->txp, &ch->cur_local_cid))
    return 0;
  if (!ossl_quic_lcidm_debug_add(ch->lcidm, ch, &ch->cur_local_cid, 100))
    return 0;
  return 1;
}

c_fn void ossl_quic_channel_set_msg_callback(QUIC_CHANNEL * ch, ossl_msg_cb msg_callback, SSL * msg_callback_ssl) {
  ch->msg_callback = msg_callback;
  ch->msg_callback_ssl = msg_callback_ssl;
  ossl_qtx_set_msg_callback(ch->qtx, msg_callback, msg_callback_ssl);
  ossl_quic_tx_packetiser_set_msg_callback(ch->txp, msg_callback, msg_callback_ssl);
  if (ch->is_tserver_ch == 0)
    ossl_qrx_set_msg_callback(ch->qrx, msg_callback, msg_callback_ssl);
}

c_fn void ossl_quic_channel_set_msg_callback_arg(QUIC_CHANNEL * ch, void * msg_callback_arg) {
  ch->msg_callback_arg = msg_callback_arg;
  ossl_qtx_set_msg_callback_arg(ch->qtx, msg_callback_arg);
  ossl_quic_tx_packetiser_set_msg_callback_arg(ch->txp, msg_callback_arg);
  if (ch->is_tserver_ch == 0)
    ossl_qrx_set_msg_callback_arg(ch->qrx, msg_callback_arg);
}

c_fn void ossl_quic_channel_set_txku_threshold_override(QUIC_CHANNEL * ch, uint64_t tx_pkt_threshold) {
  ch->txku_threshold_override = tx_pkt_threshold;
}

c_fn uint64_t ossl_quic_channel_get_tx_key_epoch(QUIC_CHANNEL * ch) {
  return ossl_qtx_get_key_epoch(ch->qtx);
}

c_fn uint64_t ossl_quic_channel_get_rx_key_epoch(QUIC_CHANNEL * ch) {
  return ossl_qrx_get_key_epoch(ch->qrx);
}

c_fn int ossl_quic_channel_trigger_txku(QUIC_CHANNEL * ch) {
  if (!txku_allowed(ch))
    return 0;
  ch->ku_locally_initiated = 1;
  ch_trigger_txku(ch);
  return 1;
}

c_fn int ossl_quic_channel_ping(QUIC_CHANNEL * ch) {
  int pn_space = ossl_quic_enc_level_to_pn_space(ch->tx_enc_level);
  ossl_quic_tx_packetiser_schedule_ack_eliciting(ch->txp, pn_space);
  return 1;
}

c_fn uint16_t ossl_quic_channel_get_diag_num_rx_ack(QUIC_CHANNEL * ch) {
  return ch->diag_num_rx_ack;
}

c_fn void ossl_quic_channel_get_diag_local_cid(QUIC_CHANNEL * ch, QUIC_CONN_ID * cid) {
  *cid = ch->cur_local_cid;
}

c_fn int ossl_quic_channel_have_generated_transport_params(const QUIC_CHANNEL * ch) {
  return ch->got_local_transport_params;
}

c_fn int ossl_quic_channel_set_max_idle_timeout_request(QUIC_CHANNEL * ch, uint64_t ms) {
  if (ossl_quic_channel_have_generated_transport_params(ch))
    return 0;
  ch->max_idle_timeout_local_req = ms;
  return 1;
}

c_fn uint64_t ossl_quic_channel_get_max_idle_timeout_request(const QUIC_CHANNEL * ch) {
  return ch->max_idle_timeout_local_req;
}

c_fn uint64_t ossl_quic_channel_get_max_idle_timeout_peer_request(const QUIC_CHANNEL * ch) {
  return ch->max_idle_timeout_remote_req;
}

c_fn uint64_t ossl_quic_channel_get_max_idle_timeout_actual(const QUIC_CHANNEL * ch) {
  return ch->max_idle_timeout;
}

c_fn int ossl_quic_channel_set_max_udp_payload_size_request(QUIC_CHANNEL * ch, uint64_t size) {
  if (ossl_quic_channel_have_generated_transport_params(ch))
    return 0;
  ch->tx_max_udp_payload_size = size;
  return 1;
}

c_fn uint64_t ossl_quic_channel_get_max_udp_payload_size_request(const QUIC_CHANNEL * ch) {
  return ch->tx_max_udp_payload_size;
}

c_fn uint64_t ossl_quic_channel_get_max_udp_payload_size_peer_request(const QUIC_CHANNEL * ch) {
  return ch->rx_max_udp_payload_size;
}

c_fn int ossl_quic_channel_set_max_data_request(QUIC_CHANNEL * ch, uint64_t max_data) {
  if (ossl_quic_channel_have_generated_transport_params(ch))
    return 0;
  if (max_data > (18446744073709551615UL) / 20)
    return 0;
  if (!ossl_quic_rxfc_init(&ch->conn_rxfc, ((void *)0), max_data, 20 * max_data, get_time, ch))
    return 0;
  ch->tx_init_max_data = max_data;
  return 1;
}

c_fn uint64_t ossl_quic_channel_get_max_data_request(const QUIC_CHANNEL * ch) {
  return ch->tx_init_max_data;
}

c_fn uint64_t ossl_quic_channel_get_max_data_peer_request(const QUIC_CHANNEL * ch) {
  return ch->rx_init_max_data;
}

c_fn int ossl_quic_channel_set_max_stream_data_request(QUIC_CHANNEL * ch, uint64_t max_data, int is_uni, int is_remote) {
  if (ossl_quic_channel_have_generated_transport_params(ch))
    return 0;
  if (is_uni) {
    ch->tx_init_max_stream_data_uni = max_data;
  } else {
    if (is_remote)
      ch->tx_init_max_stream_data_bidi_remote = max_data;
    else
      ch->tx_init_max_stream_data_bidi_local = max_data;
  }
  return 1;
}

c_fn uint64_t ossl_quic_channel_get_max_stream_data_request(const QUIC_CHANNEL * ch, int is_uni, int is_remote) {
  if (is_uni)
    return ch->tx_init_max_stream_data_uni;
  else
    return is_remote ? ch->tx_init_max_stream_data_bidi_remote : ch->tx_init_max_stream_data_bidi_local;
}

c_fn uint64_t ossl_quic_channel_get_max_stream_data_peer_request(const QUIC_CHANNEL * ch, int is_uni, int is_remote) {
  if (is_uni)
    return ch->rx_init_max_stream_data_uni;
  else
    return is_remote ? ch->rx_init_max_stream_data_bidi_remote : ch->rx_init_max_stream_data_bidi_local;
}

c_fn int ossl_quic_channel_set_max_streams_request(QUIC_CHANNEL * ch, uint64_t max_streams, int is_uni) {
  if (ossl_quic_channel_have_generated_transport_params(ch))
    return 0;
  if (is_uni) {
    if (!ossl_quic_rxfc_init_standalone(&ch->max_streams_uni_rxfc, max_streams, get_time, ch))
      return 0;
    ch->tx_init_max_streams_uni = max_streams;
  } else {
    if (!ossl_quic_rxfc_init_standalone(&ch->max_streams_bidi_rxfc, max_streams, get_time, ch))
      return 0;
    ch->tx_init_max_streams_bidi = max_streams;
  }
  return 1;
}

c_fn uint64_t ossl_quic_channel_get_max_streams_request(const QUIC_CHANNEL * ch, int is_uni) {
  return is_uni ? ch->tx_init_max_streams_uni : ch->tx_init_max_streams_bidi;
}

c_fn uint64_t ossl_quic_channel_get_max_streams_peer_request(const QUIC_CHANNEL * ch, int is_uni) {
  return is_uni ? ch->rx_init_max_streams_uni : ch->rx_init_max_streams_bidi;
}

c_fn int ossl_quic_channel_set_ack_delay_exponent_request(QUIC_CHANNEL * ch, uint64_t exp) {
  if (ossl_quic_channel_have_generated_transport_params(ch))
    return 0;
  if (exp > (127 * 2 + 1))
    return 0;
  if (!ossl_quic_tx_packetiser_set_ack_delay_exponent(ch->txp, (uint32_t)exp))
    return 0;
  ch->tx_ack_delay_exp = (unsigned char)exp;
  return 1;
}

c_fn uint64_t ossl_quic_channel_get_ack_delay_exponent_request(const QUIC_CHANNEL * ch) {
  return ch->tx_ack_delay_exp;
}

c_fn uint64_t ossl_quic_channel_get_ack_delay_exponent_peer_request(const QUIC_CHANNEL * ch) {
  return ch->rx_ack_delay_exp;
}

c_fn int ossl_quic_channel_set_max_ack_delay_request(QUIC_CHANNEL * ch, uint64_t ms) {
  if (ossl_quic_channel_have_generated_transport_params(ch))
    return 0;
  ch->tx_max_ack_delay = ms;
  ossl_ackm_set_tx_max_ack_delay(ch->ackm, ossl_ticks2time((ch->tx_max_ack_delay) * (((uint64_t)1000000000) / 1000)));
  return 1;
}

c_fn uint64_t ossl_quic_channel_get_max_ack_delay_request(const QUIC_CHANNEL * ch) {
  return ch->tx_max_ack_delay;
}

c_fn uint64_t ossl_quic_channel_get_max_ack_delay_peer_request(const QUIC_CHANNEL * ch) {
  return ch->rx_max_ack_delay;
}

c_fn int ossl_quic_channel_set_disable_active_migration_request(QUIC_CHANNEL * ch, uint64_t disable) {
  if (ossl_quic_channel_have_generated_transport_params(ch))
    return 0;
  if (disable > (127 * 2 + 1))
    return 0;
  ch->tx_disable_active_migration = (unsigned char)disable;
  return 1;
}

c_fn uint64_t ossl_quic_channel_get_disable_active_migration_request(const QUIC_CHANNEL * ch) {
  return ch->tx_disable_active_migration;
}

c_fn uint64_t ossl_quic_channel_get_disable_active_migration_peer_request(const QUIC_CHANNEL * ch) {
  return ch->rx_disable_active_migration;
}

c_fn int ossl_quic_channel_set_active_conn_id_limit_request(QUIC_CHANNEL * ch, uint64_t limit) {
  if (ossl_quic_channel_have_generated_transport_params(ch))
    return 0;
  ch->tx_active_conn_id_limit = limit;
  return 1;
}

c_fn uint64_t ossl_quic_channel_get_active_conn_id_limit_request(const QUIC_CHANNEL * ch) {
  return ch->tx_active_conn_id_limit;
}

c_fn uint64_t ossl_quic_channel_get_active_conn_id_limit_peer_request(const QUIC_CHANNEL * ch) {
  return ch->rx_active_conn_id_limit;
}

c_fn uint64_t ossl_quic_channel_get_path_challenge_count(const QUIC_CHANNEL * ch) {
  return ch->path_challenge_rx;
}

c_fn uint64_t ossl_quic_channel_get_path_response_count(const QUIC_CHANNEL * ch) {
  return ch->path_response_tx;
}

c_fn uint64_t ossl_quic_channel_get_on_new_conn_id_handled(const QUIC_CHANNEL * ch) {
  return ch->on_new_conn_id_handled;
}

c_fn const QUIC_CONN_ID * ossl_quic_channel_get_init_dcid(const QUIC_CHANNEL * ch) {
  return &ch->init_dcid;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicChannel
