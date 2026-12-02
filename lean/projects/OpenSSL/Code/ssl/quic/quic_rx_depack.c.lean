import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicRxDepack

open C99

c_tu_begin sourceTU "ssl/quic/quic_rx_depack.c"


c_typedef unsigned long size_t;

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

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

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

c_fn static inline int WPACKET_init_static_len(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  return WPACKET_init_static_len_int(pkt, buf, len, lenbytes);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline void WPACKET_cleanup(WPACKET * pkt) {
  WPACKET_cleanup_int(pkt);
}

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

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

c_struct quic_conn_id_st {
  unsigned char id_len;
  unsigned char id[20];
};

c_typedef struct quic_conn_id_st QUIC_CONN_ID;

c_typedef struct {
  unsigned char token[16];
} QUIC_STATELESS_RESET_TOKEN;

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

c_struct ossl_quic_frame_stream_st {
  uint64_t stream_id;
  uint64_t offset;
  uint64_t len;
  const unsigned char * data;
  unsigned int has_explicit_len : 1;
  unsigned int is_fin : 1;
};

c_typedef struct ossl_quic_frame_stream_st OSSL_QUIC_FRAME_STREAM;

c_struct ossl_quic_frame_crypto_st {
  uint64_t offset;
  uint64_t len;
  const unsigned char * data;
};

c_typedef struct ossl_quic_frame_crypto_st OSSL_QUIC_FRAME_CRYPTO;

c_struct ossl_quic_frame_reset_stream_st {
  uint64_t stream_id;
  uint64_t app_error_code;
  uint64_t final_size;
};

c_typedef struct ossl_quic_frame_reset_stream_st OSSL_QUIC_FRAME_RESET_STREAM;

c_struct ossl_quic_frame_stop_sending_st {
  uint64_t stream_id;
  uint64_t app_error_code;
};

c_typedef struct ossl_quic_frame_stop_sending_st OSSL_QUIC_FRAME_STOP_SENDING;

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

c_proto int ossl_quic_wire_encode_frame_path_response(WPACKET * pkt, uint64_t data);

c_proto int ossl_quic_wire_peek_frame_header(PACKET * pkt, uint64_t * type, int * was_minimal);

c_proto int ossl_quic_wire_peek_frame_ack_num_ranges(const PACKET * pkt, uint64_t * total_ranges);

c_proto int ossl_quic_wire_decode_frame_ack(PACKET * pkt, uint32_t ack_delay_exponent, OSSL_QUIC_FRAME_ACK * ack, uint64_t * total_ranges);

c_proto int ossl_quic_wire_decode_frame_reset_stream(PACKET * pkt, OSSL_QUIC_FRAME_RESET_STREAM * f);

c_proto int ossl_quic_wire_decode_frame_stop_sending(PACKET * pkt, OSSL_QUIC_FRAME_STOP_SENDING * f);

c_proto int ossl_quic_wire_decode_frame_crypto(PACKET * pkt, int nodata, OSSL_QUIC_FRAME_CRYPTO * f);

c_proto int ossl_quic_wire_decode_frame_new_token(PACKET * pkt, const unsigned char * * token, size_t * token_len);

c_proto int ossl_quic_wire_decode_frame_stream(PACKET * pkt, int nodata, OSSL_QUIC_FRAME_STREAM * f);

c_proto int ossl_quic_wire_decode_frame_max_data(PACKET * pkt, uint64_t * max_data);

c_proto int ossl_quic_wire_decode_frame_max_stream_data(PACKET * pkt, uint64_t * stream_id, uint64_t * max_stream_data);

c_proto int ossl_quic_wire_decode_frame_max_streams(PACKET * pkt, uint64_t * max_streams);

c_proto int ossl_quic_wire_decode_frame_data_blocked(PACKET * pkt, uint64_t * max_data);

c_proto int ossl_quic_wire_decode_frame_stream_data_blocked(PACKET * pkt, uint64_t * stream_id, uint64_t * max_stream_data);

c_proto int ossl_quic_wire_decode_frame_streams_blocked(PACKET * pkt, uint64_t * max_streams);

c_proto int ossl_quic_wire_decode_frame_new_conn_id(PACKET * pkt, OSSL_QUIC_FRAME_NEW_CONN_ID * f);

c_proto int ossl_quic_wire_decode_frame_retire_conn_id(PACKET * pkt, uint64_t * seq_num);

c_proto int ossl_quic_wire_decode_frame_path_challenge(PACKET * pkt, uint64_t * data);

c_proto int ossl_quic_wire_decode_frame_path_response(PACKET * pkt, uint64_t * data);

c_proto int ossl_quic_wire_decode_frame_conn_close(PACKET * pkt, OSSL_QUIC_FRAME_CONN_CLOSE * f);

c_proto size_t ossl_quic_wire_decode_padding(PACKET * pkt);

c_proto int ossl_quic_wire_decode_frame_ping(PACKET * pkt);

c_proto int ossl_quic_wire_decode_frame_handshake_done(PACKET * pkt);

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

c_fwd struct ossl_statm_st;

c_typedef struct ossl_statm_st OSSL_STATM;

c_fwd struct ossl_qrx_st;

c_typedef struct ossl_qrx_st OSSL_QRX;

c_fwd struct ossl_qrx_pkt_st;

c_typedef struct ossl_qrx_pkt_st OSSL_QRX_PKT;

c_fwd struct quic_srtm_st;

c_typedef struct quic_srtm_st QUIC_SRTM;

c_fwd struct quic_lcidm_st;

c_typedef struct quic_lcidm_st QUIC_LCIDM;

c_fwd struct quic_rstream_qparm_st;

c_typedef struct quic_rstream_qparm_st QUIC_RSTREAM_QPARM;

c_fwd struct ossl_qtx_st;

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

c_proto uint64_t ossl_qrx_get_key_epoch(OSSL_QRX * qrx);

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

c_struct ossl_ackm_rx_pkt_st {
  QUIC_PN pkt_num;
  OSSL_TIME time;
  unsigned int pkt_space : 2;
  unsigned int is_ack_eliciting : 1;
  unsigned int ecn : 2;
};

c_typedef struct ossl_ackm_rx_pkt_st OSSL_ACKM_RX_PKT;

c_proto int ossl_ackm_on_rx_packet(OSSL_ACKM * ackm, const OSSL_ACKM_RX_PKT * pkt);

c_proto int ossl_ackm_on_rx_ack_frame(OSSL_ACKM * ackm, const OSSL_QUIC_FRAME_ACK * ack, int pkt_space, OSSL_TIME rx_time);

c_fwd struct qlog_st;

c_typedef struct qlog_st QLOG;

c_typedef struct ossl_qtx_st OSSL_QTX;

c_fwd struct crypto_mutex_st;

c_typedef struct crypto_mutex_st CRYPTO_MUTEX;

c_struct quic_terminate_cause_st {
  uint64_t error_code;
  uint64_t frame_type;
  const char * reason;
  size_t reason_len;
  unsigned int app : 1;
  unsigned int remote : 1;
};

c_typedef struct quic_terminate_cause_st QUIC_TERMINATE_CAUSE;

c_proto int ossl_quic_channel_on_handshake_confirmed(QUIC_CHANNEL * ch);

c_proto void ossl_quic_channel_raise_protocol_error_loc(QUIC_CHANNEL * ch, uint64_t error_code, uint64_t frame_type, const char * reason, ERR_STATE * err_state, const char * src_file, int src_line, const char * src_func);

c_proto void ossl_quic_channel_on_remote_conn_close(QUIC_CHANNEL * ch, OSSL_QUIC_FRAME_CONN_CLOSE * f);

c_proto void ossl_quic_channel_on_new_conn_id(QUIC_CHANNEL * ch, OSSL_QUIC_FRAME_NEW_CONN_ID * f);

c_proto QUIC_STREAM * ossl_quic_channel_new_stream_remote(QUIC_CHANNEL * ch, uint64_t stream_id);

c_proto void ossl_ch_reset_rx_state(QUIC_CHANNEL * ch);

c_fwd struct quic_txfc_st;

c_typedef struct quic_txfc_st QUIC_TXFC;

c_struct quic_txfc_st {
  QUIC_TXFC * parent;
  uint64_t swm;
  uint64_t cwm;
  char has_become_blocked;
};

c_proto int ossl_quic_txfc_bump_cwm(QUIC_TXFC * txfc, uint64_t cwm);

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

c_proto int ossl_quic_rxfc_on_rx_stream_frame(QUIC_RXFC * rxfc, uint64_t end, int is_fin);

c_proto int ossl_quic_rxfc_get_error(QUIC_RXFC * rxfc, int clear);

c_proto int ossl_quic_rxfc_get_final_size(const QUIC_RXFC * rxfc, uint64_t * final_size);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_proto int ossl_quic_set_peer_token(SSL_CTX * ctx, BIO_ADDR * peer, const uint8_t * token, size_t token_len);

c_fwd struct quic_cfq_item_st;

c_typedef struct quic_cfq_item_st QUIC_CFQ_ITEM;

c_struct quic_cfq_item_st {
  QUIC_CFQ_ITEM * pkt_prev;
  QUIC_CFQ_ITEM * pkt_next;
};

c_typedef_fn void cfq_free_cb(unsigned char *, size_t, void *);

c_proto QUIC_CFQ_ITEM * ossl_quic_cfq_add_frame(QUIC_CFQ * cfq, uint32_t priority, uint32_t pn_space, uint64_t frame_type, uint32_t flags, const unsigned char * encoded, size_t encoded_len, cfq_free_cb * free_cb, void * free_cb_arg);

c_proto int ossl_quic_rstream_queue_data(QUIC_RSTREAM * qrs, OSSL_QRX_PKT * pkt, uint64_t offset, const unsigned char * data, uint64_t data_len, int fin);

c_proto int ossl_quic_rstream_available(QUIC_RSTREAM * qrs, size_t * avail, int * fin);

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
c_fn static inline int ossl_quic_stream_is_bidi(const QUIC_STREAM * s) {
  return (s->type & 2) == 0;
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
c_fn static inline int ossl_quic_stream_recv_get_final_size(const QUIC_STREAM * s, uint64_t * final_size) {
  switch (s->recv_state) {
  default:
    ((void)(0));
  case 0:
  case 1:
    return 0;
  case 2:
  case 3:
  case 4:
  case 5:
  case 6:
    if (!__builtin_expect(!!((ossl_quic_rxfc_get_final_size(&s->rxfc, final_size)) != 0), 1))
      return 0;
  return 1;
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

c_proto void ossl_quic_stream_map_visit(QUIC_STREAM_MAP * qsm, void (*visit_cb)(QUIC_STREAM *, void *), void * visit_cb_arg);

c_proto QUIC_STREAM * ossl_quic_stream_map_get_by_id(QUIC_STREAM_MAP * qsm, uint64_t stream_id);

c_proto void ossl_quic_stream_map_update_state(QUIC_STREAM_MAP * qsm, QUIC_STREAM * s);

c_proto int ossl_quic_stream_map_reset_stream_send_part(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs, uint64_t aec);

c_proto int ossl_quic_stream_map_notify_size_known_recv_part(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs, uint64_t final_size);

c_proto int ossl_quic_stream_map_notify_totally_received(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs);

c_proto int ossl_quic_stream_map_notify_reset_recv_part(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs, uint64_t app_error_code, uint64_t final_size);

c_proto void ossl_quic_tx_packetiser_set_validated(OSSL_QUIC_TX_PACKETISER * txp);

c_proto void ossl_quic_tx_packetiser_schedule_ack_eliciting(OSSL_QUIC_TX_PACKETISER * txp, uint32_t pn_space);

c_fwd struct quic_tls_st;

c_typedef struct quic_tls_st QUIC_TLS;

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

c_proto SSL_CTX * ossl_quic_port_get_channel_ctx(QUIC_PORT * port);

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

c_proto static int depack_do_implicit_stream_create(QUIC_CHANNEL * ch, uint64_t stream_id, uint64_t frame_type, QUIC_STREAM * * result);

c_fn static int depack_do_frame_padding(PACKET * pkt) {
  ossl_quic_wire_decode_padding(pkt);
  return 1;
}

c_fn static int depack_do_frame_ping(PACKET * pkt, QUIC_CHANNEL * ch, uint32_t enc_level, OSSL_ACKM_RX_PKT * ackm_data) {
  if (!ossl_quic_wire_decode_frame_ping(pkt)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (1), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 53, __func__);
    return 0;
  }
  ossl_quic_tx_packetiser_schedule_ack_eliciting(ch->txp, enc_level);
  return 1;
}

c_fn static int depack_do_frame_ack(PACKET * pkt, QUIC_CHANNEL * ch, int packet_space, OSSL_TIME received, uint64_t frame_type, OSSL_QRX_PKT * qpacket) {
  OSSL_QUIC_FRAME_ACK ack;
  OSSL_QUIC_ACK_RANGE * p;
  uint64_t total_ranges = 0;
  uint32_t ack_delay_exp = ch->rx_ack_delay_exp;
  if (!ossl_quic_wire_peek_frame_ack_num_ranges(pkt, &total_ranges) || total_ranges > (18446744073709551615UL) / (sizeof(OSSL_QUIC_ACK_RANGE)))
    goto malformed;
  if (ch->num_ack_range_scratch < (size_t)total_ranges) {
    if ((p = CRYPTO_realloc(ch->ack_range_scratch, (sizeof(OSSL_QUIC_ACK_RANGE)) * (size_t)total_ranges, "ssl/quic/quic_rx_depack.c", 79)) == ((void *)0))
      goto malformed;
    ch->ack_range_scratch = p;
    ch->num_ack_range_scratch = (size_t)total_ranges;
  }
  ack.ack_ranges = ch->ack_range_scratch;
  ack.num_ack_ranges = (size_t)total_ranges;
  if (!ossl_quic_wire_decode_frame_ack(pkt, ack_delay_exp, &ack, ((void *)0)))
    goto malformed;
  if (qpacket->hdr->type == 5 && (qpacket->key_epoch < ossl_qrx_get_key_epoch(ch->qrx) || ch->rxku_expected) && ack.ack_ranges[0].end >= ch->txku_pn) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (14), (frame_type), ("acked packet which initiated a key update without a corresponding key update"), ((void *)0), "ssl/quic/quic_rx_depack.c", 123, __func__);
    return 0;
  }
  if (!ossl_ackm_on_rx_ack_frame(ch->ackm, &ack, packet_space, received)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("ACK for unsent packet number"), ((void *)0), "ssl/quic/quic_rx_depack.c", 138, __func__);
    return 0;
  }
  ++ch->diag_num_rx_ack;
  return 1;
  malformed:
  ossl_quic_channel_raise_protocol_error_loc((ch), (7), (frame_type), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 149, __func__);
  return 0;
}

c_fn static int depack_do_frame_reset_stream(PACKET * pkt, QUIC_CHANNEL * ch, OSSL_ACKM_RX_PKT * ackm_data) {
  OSSL_QUIC_FRAME_RESET_STREAM frame_data;
  QUIC_STREAM * stream = ((void *)0);
  uint64_t fce;
  if (!ossl_quic_wire_decode_frame_reset_stream(pkt, &frame_data)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (4), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 165, __func__);
    return 0;
  }
  if (!depack_do_implicit_stream_create(ch, frame_data.stream_id, 4, &stream))
    return 0;
  if (stream == ((void *)0))
    return 1;
  if (!ossl_quic_stream_has_recv(stream)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (5), (4), ("RESET_STREAM frame for TX only stream"), ((void *)0), "ssl/quic/quic_rx_depack.c", 182, __func__);
    return 0;
  }
  if (!ossl_quic_rxfc_on_rx_stream_frame(&stream->rxfc, frame_data.final_size, 1)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (1), (4), ("internal error (flow control)"), ((void *)0), "ssl/quic/quic_rx_depack.c", 201, __func__);
    return 0;
  }
  fce = ossl_quic_rxfc_get_error(&stream->rxfc, 0);
  if (fce != 0) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (fce), (4), ("flow control violation"), ((void *)0), "ssl/quic/quic_rx_depack.c", 211, __func__);
    return 0;
  }
  ossl_quic_stream_map_notify_reset_recv_part(&ch->qsm, stream, frame_data.app_error_code, frame_data.final_size);
  ossl_quic_stream_map_update_state(&ch->qsm, stream);
  return 1;
}

c_fn static int depack_do_frame_stop_sending(PACKET * pkt, QUIC_CHANNEL * ch, OSSL_ACKM_RX_PKT * ackm_data) {
  OSSL_QUIC_FRAME_STOP_SENDING frame_data;
  QUIC_STREAM * stream = ((void *)0);
  if (!ossl_quic_wire_decode_frame_stop_sending(pkt, &frame_data)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (5), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 240, __func__);
    return 0;
  }
  if (!depack_do_implicit_stream_create(ch, frame_data.stream_id, 5, &stream))
    return 0;
  if (stream == ((void *)0))
    return 1;
  if (!ossl_quic_stream_has_send(stream)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (5), (5), ("STOP_SENDING frame for RX only stream"), ((void *)0), "ssl/quic/quic_rx_depack.c", 257, __func__);
    return 0;
  }
  stream->peer_stop_sending = 1;
  stream->peer_stop_sending_aec = frame_data.app_error_code;
  ossl_quic_stream_map_reset_stream_send_part(&ch->qsm, stream, frame_data.app_error_code);
  return 1;
}

c_fn static int depack_do_frame_crypto(PACKET * pkt, QUIC_CHANNEL * ch, OSSL_QRX_PKT * parent_pkt, OSSL_ACKM_RX_PKT * ackm_data, uint64_t * datalen) {
  OSSL_QUIC_FRAME_CRYPTO f;
  QUIC_RSTREAM * rstream;
  QUIC_RXFC * rxfc;
  *datalen = 0;
  if (!ossl_quic_wire_decode_frame_crypto(pkt, 0, &f)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (6), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 289, __func__);
    return 0;
  }
  if (f.len == 0)
    return 1;
  rstream = ch->crypto_recv[ackm_data->pkt_space];
  if (!__builtin_expect(!!((rstream != ((void *)0)) != 0), 1))
    return 0;
  rxfc = &ch->crypto_rxfc[ackm_data->pkt_space];
  if (!ossl_quic_rxfc_on_rx_stream_frame(rxfc, f.offset + f.len, 0)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (1), (6), ("internal error (crypto RXFC)"), ((void *)0), "ssl/quic/quic_rx_depack.c", 312, __func__);
    return 0;
  }
  if (ossl_quic_rxfc_get_error(rxfc, 0) != 0) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (13), (6), ("exceeded maximum crypto buffer"), ((void *)0), "ssl/quic/quic_rx_depack.c", 319, __func__);
    return 0;
  }
  if (!ossl_quic_rstream_queue_data(rstream, parent_pkt, f.offset, f.data, f.len, 0)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (1), (6), ("internal error (rstream queue)"), ((void *)0), "ssl/quic/quic_rx_depack.c", 328, __func__);
    return 0;
  }
  ch->did_crypto_frame = 1;
  *datalen = f.len;
  return 1;
}

c_fn static int depack_do_frame_new_token(PACKET * pkt, QUIC_CHANNEL * ch, OSSL_ACKM_RX_PKT * ackm_data) {
  const uint8_t * token;
  size_t token_len;
  if (!ossl_quic_wire_decode_frame_new_token(pkt, &token, &token_len)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (7), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 348, __func__);
    return 0;
  }
  if (token_len == 0) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (7), ("zero-length NEW_TOKEN"), ((void *)0), "ssl/quic/quic_rx_depack.c", 361, __func__);
    return 0;
  }
  if (!ossl_quic_set_peer_token(ossl_quic_port_get_channel_ctx(ch->port), &ch->cur_peer_addr, token, token_len))
    return 0;
  return 1;
}

c_fn static int depack_do_implicit_stream_create(QUIC_CHANNEL * ch, uint64_t stream_id, uint64_t frame_type, QUIC_STREAM * * result) {
  QUIC_STREAM * stream;
  uint64_t peer_role;
  uint64_t stream_ordinal;
  uint64_t * p_next_ordinal_local;
  uint64_t * p_next_ordinal_remote;
  QUIC_RXFC * max_streams_fc;
  int is_uni;
  int is_remote_init;
  stream = ossl_quic_stream_map_get_by_id(&ch->qsm, stream_id);
  if (stream != ((void *)0)) {
    *result = stream;
    return 1;
  }
  peer_role = ch->is_server ? 0 : 1;
  is_remote_init = ((stream_id & 1) == peer_role);
  is_uni = ((stream_id & 2) == 2);
  stream_ordinal = stream_id >> 2;
  if (is_remote_init) {
    p_next_ordinal_remote = is_uni ? &ch->next_remote_stream_ordinal_uni : &ch->next_remote_stream_ordinal_bidi;
    max_streams_fc = is_uni ? &ch->max_streams_uni_rxfc : &ch->max_streams_bidi_rxfc;
    if (!ossl_quic_rxfc_on_rx_stream_frame(max_streams_fc, stream_ordinal + 1, 0)) {
      ossl_quic_channel_raise_protocol_error_loc((ch), (1), (frame_type), ("internal error (stream count RXFC)"), ((void *)0), "ssl/quic/quic_rx_depack.c", 445, __func__);
      return 0;
    }
    if (ossl_quic_rxfc_get_error(max_streams_fc, 0) != 0) {
      ossl_quic_channel_raise_protocol_error_loc((ch), (4), (frame_type), ("exceeded maximum allowed streams"), ((void *)0), "ssl/quic/quic_rx_depack.c", 452, __func__);
      return 0;
    }
    while (*p_next_ordinal_remote <= stream_ordinal) {
      uint64_t cur_stream_id = (*p_next_ordinal_remote << 2) | (stream_id & (2 | 1));
      stream = ossl_quic_channel_new_stream_remote(ch, cur_stream_id);
      if (stream == ((void *)0)) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (1), (frame_type), ("internal error (stream allocation)"), ((void *)0), "ssl/quic/quic_rx_depack.c", 468, __func__);
        return 0;
      }
      ++*p_next_ordinal_remote;
    }
    *result = stream;
  } else {
    p_next_ordinal_local = is_uni ? &ch->next_local_stream_ordinal_uni : &ch->next_local_stream_ordinal_bidi;
    if (stream_ordinal >= *p_next_ordinal_local) {
      ossl_quic_channel_raise_protocol_error_loc((ch), (5), (frame_type), ("STREAM frame for nonexistent stream"), ((void *)0), "ssl/quic/quic_rx_depack.c", 491, __func__);
      return 0;
    }
    *result = ((void *)0);
  }
  return 1;
}

c_fn static int depack_do_frame_stream(PACKET * pkt, QUIC_CHANNEL * ch, OSSL_QRX_PKT * parent_pkt, OSSL_ACKM_RX_PKT * ackm_data, uint64_t frame_type, uint64_t * datalen) {
  OSSL_QUIC_FRAME_STREAM frame_data;
  QUIC_STREAM * stream;
  uint64_t fce;
  size_t rs_avail;
  int rs_fin = 0;
  *datalen = 0;
  if (!ossl_quic_wire_decode_frame_stream(pkt, 0, &frame_data)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (frame_type), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 525, __func__);
    return 0;
  }
  if (!depack_do_implicit_stream_create(ch, frame_data.stream_id, frame_type, &stream))
    return 0;
  if (stream == ((void *)0))
    return 1;
  if (!ossl_quic_stream_has_recv(stream)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (5), (frame_type), ("STREAM frame for TX only stream"), ((void *)0), "ssl/quic/quic_rx_depack.c", 545, __func__);
    return 0;
  }
  if (!ossl_quic_rxfc_on_rx_stream_frame(&stream->rxfc, frame_data.offset + frame_data.len, frame_data.is_fin)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (1), (frame_type), ("internal error (flow control)"), ((void *)0), "ssl/quic/quic_rx_depack.c", 556, __func__);
    return 0;
  }
  fce = ossl_quic_rxfc_get_error(&stream->rxfc, 0);
  if (fce != 0) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (fce), (frame_type), ("flow control violation"), ((void *)0), "ssl/quic/quic_rx_depack.c", 566, __func__);
    return 0;
  }
  switch (stream->recv_state) {
  case 1:
  case 2:
    break;
  case 3:
  case 4:
  case 5:
  case 6:
  default:
    return 1;
  }
  if (frame_data.is_fin && !ossl_quic_stream_recv_get_final_size(stream, ((void *)0))) {
    ossl_quic_stream_map_notify_size_known_recv_part(&ch->qsm, stream, frame_data.offset + frame_data.len);
  }
  if (stream->stop_sending)
    return 1;
  if ((frame_data.len > 0 || frame_data.is_fin) && !ossl_quic_rstream_queue_data(stream->rstream, parent_pkt, frame_data.offset, frame_data.data, frame_data.len, frame_data.is_fin)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (1), (frame_type), ("internal error (rstream queue)"), ((void *)0), "ssl/quic/quic_rx_depack.c", 628, __func__);
    return 0;
  }
  if (stream->recv_state == 2 && !ossl_quic_rstream_available(stream->rstream, &rs_avail, &rs_fin)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (1), (frame_type), ("internal error (rstream available)"), ((void *)0), "ssl/quic/quic_rx_depack.c", 643, __func__);
    return 0;
  }
  if (rs_fin)
    ossl_quic_stream_map_notify_totally_received(&ch->qsm, stream);
  *datalen = frame_data.len;
  return 1;
}

c_fn static void update_streams(QUIC_STREAM * s, void * arg) {
  QUIC_CHANNEL * ch = arg;
  ossl_quic_stream_map_update_state(&ch->qsm, s);
}

c_fn static void update_streams_bidi(QUIC_STREAM * s, void * arg) {
  QUIC_CHANNEL * ch = arg;
  if (!ossl_quic_stream_is_bidi(s))
    return;
  ossl_quic_stream_map_update_state(&ch->qsm, s);
}

c_fn static void update_streams_uni(QUIC_STREAM * s, void * arg) {
  QUIC_CHANNEL * ch = arg;
  if (ossl_quic_stream_is_bidi(s))
    return;
  ossl_quic_stream_map_update_state(&ch->qsm, s);
}

c_fn static int depack_do_frame_max_data(PACKET * pkt, QUIC_CHANNEL * ch, OSSL_ACKM_RX_PKT * ackm_data) {
  uint64_t max_data = 0;
  if (!ossl_quic_wire_decode_frame_max_data(pkt, &max_data)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (16), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 691, __func__);
    return 0;
  }
  ossl_quic_txfc_bump_cwm(&ch->conn_txfc, max_data);
  ossl_quic_stream_map_visit(&ch->qsm, update_streams, ch);
  return 1;
}

c_fn static int depack_do_frame_max_stream_data(PACKET * pkt, QUIC_CHANNEL * ch, OSSL_ACKM_RX_PKT * ackm_data) {
  uint64_t stream_id = 0;
  uint64_t max_stream_data = 0;
  QUIC_STREAM * stream;
  if (!ossl_quic_wire_decode_frame_max_stream_data(pkt, &stream_id, &max_stream_data)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (17), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 713, __func__);
    return 0;
  }
  if (!depack_do_implicit_stream_create(ch, stream_id, 17, &stream))
    return 0;
  if (stream == ((void *)0))
    return 1;
  if (!ossl_quic_stream_has_send(stream)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (5), (17), ("MAX_STREAM_DATA for TX only stream"), ((void *)0), "ssl/quic/quic_rx_depack.c", 730, __func__);
    return 0;
  }
  ossl_quic_txfc_bump_cwm(&stream->txfc, max_stream_data);
  ossl_quic_stream_map_update_state(&ch->qsm, stream);
  return 1;
}

c_fn static int depack_do_frame_max_streams(PACKET * pkt, QUIC_CHANNEL * ch, OSSL_ACKM_RX_PKT * ackm_data, uint64_t frame_type) {
  uint64_t max_streams = 0;
  if (!ossl_quic_wire_decode_frame_max_streams(pkt, &max_streams)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (frame_type), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 750, __func__);
    return 0;
  }
  if (max_streams > (((uint64_t)1) << 60)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (frame_type), ("invalid max streams value"), ((void *)0), "ssl/quic/quic_rx_depack.c", 758, __func__);
    return 0;
  }
  switch (frame_type) {
  case 18:
    if (max_streams > ch->max_local_streams_bidi)
      ch->max_local_streams_bidi = max_streams;
  ossl_quic_stream_map_visit(&ch->qsm, update_streams_bidi, ch);
  break;
  case 19:
    if (max_streams > ch->max_local_streams_uni)
      ch->max_local_streams_uni = max_streams;
  ossl_quic_stream_map_visit(&ch->qsm, update_streams_uni, ch);
  break;
  default:
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (frame_type), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 781, __func__);
  return 0;
  }
  return 1;
}

c_fn static int depack_do_frame_data_blocked(PACKET * pkt, QUIC_CHANNEL * ch, OSSL_ACKM_RX_PKT * ackm_data) {
  uint64_t max_data = 0;
  if (!ossl_quic_wire_decode_frame_data_blocked(pkt, &max_data)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (20), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 798, __func__);
    return 0;
  }
  return 1;
}

c_fn static int depack_do_frame_stream_data_blocked(PACKET * pkt, QUIC_CHANNEL * ch, OSSL_ACKM_RX_PKT * ackm_data) {
  uint64_t stream_id = 0;
  uint64_t max_data = 0;
  QUIC_STREAM * stream;
  if (!ossl_quic_wire_decode_frame_stream_data_blocked(pkt, &stream_id, &max_data)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (21), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 819, __func__);
    return 0;
  }
  if (!depack_do_implicit_stream_create(ch, stream_id, 21, &stream))
    return 0;
  if (stream == ((void *)0))
    return 1;
  if (!ossl_quic_stream_has_recv(stream)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (5), (21), ("STREAM_DATA_BLOCKED frame for TX only stream"), ((void *)0), "ssl/quic/quic_rx_depack.c", 845, __func__);
    return 0;
  }
  return 1;
}

c_fn static int depack_do_frame_streams_blocked(PACKET * pkt, QUIC_CHANNEL * ch, OSSL_ACKM_RX_PKT * ackm_data, uint64_t frame_type) {
  uint64_t max_data = 0;
  if (!ossl_quic_wire_decode_frame_streams_blocked(pkt, &max_data)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (frame_type), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 864, __func__);
    return 0;
  }
  if (max_data > (((uint64_t)1) << 60)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (4), (frame_type), ("invalid stream count limit"), ((void *)0), "ssl/quic/quic_rx_depack.c", 878, __func__);
    return 0;
  }
  return 1;
}

c_fn static int depack_do_frame_new_conn_id(PACKET * pkt, QUIC_CHANNEL * ch, OSSL_ACKM_RX_PKT * ackm_data) {
  OSSL_QUIC_FRAME_NEW_CONN_ID frame_data;
  if (!ossl_quic_wire_decode_frame_new_conn_id(pkt, &frame_data)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (24), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 896, __func__);
    return 0;
  }
  ossl_quic_channel_on_new_conn_id(ch, &frame_data);
  return 1;
}

c_fn static int depack_do_frame_retire_conn_id(PACKET * pkt, QUIC_CHANNEL * ch, OSSL_ACKM_RX_PKT * ackm_data) {
  uint64_t seq_num;
  if (!ossl_quic_wire_decode_frame_retire_conn_id(pkt, &seq_num)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (25), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 915, __func__);
    return 0;
  }
  if (!ch->is_server) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (10), (25), ("conn has zero-length CID"), ((void *)0), "ssl/quic/quic_rx_depack.c", 936, __func__);
    return 0;
  }
  return 1;
}

c_fn static void free_path_response(unsigned char * buf, size_t buf_len, void * arg) {
  QUIC_CHANNEL * ch = (QUIC_CHANNEL *)arg;
  ((void)(0));
  ch->path_response_limit.-;
  ch->path_response_tx++;
  CRYPTO_free(buf, "ssl/quic/quic_rx_depack.c", 961);
}

c_fn static int depack_do_frame_path_challenge(PACKET * pkt, QUIC_CHANNEL * ch, OSSL_ACKM_RX_PKT * ackm_data) {
  uint64_t frame_data = 0;
  unsigned char * encoded = ((void *)0);
  size_t encoded_len;
  WPACKET wpkt;
  if (!ossl_quic_wire_decode_frame_path_challenge(pkt, &frame_data)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (26), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 977, __func__);
    return 0;
  }
  if (ch->seen_path_challenge == 0 && ch->path_response_limit < 32) {
    encoded_len = (sizeof(uint64_t)) + 1;
    if ((encoded = CRYPTO_malloc(encoded_len, "ssl/quic/quic_rx_depack.c", 992)) == ((void *)0))
      goto err;
    if (!WPACKET_init_static_len(&wpkt, encoded, encoded_len, 0))
      goto err;
    if (!ossl_quic_wire_encode_frame_path_response(&wpkt, frame_data)) {
      WPACKET_cleanup(&wpkt);
      goto err;
    }
    WPACKET_finish(&wpkt);
    if (!ossl_quic_cfq_add_frame(ch->cfq, 0, QUIC_PN_SPACE_APP, 27, (1U << 0), encoded, encoded_len, free_path_response, ch))
      goto err;
    ch->seen_path_challenge = 1;
    ch->path_response_limit++;
  }
  ch->path_challenge_rx++;
  return 1;
  err:
  CRYPTO_free(encoded, "ssl/quic/quic_rx_depack.c", 1020);
  ossl_quic_channel_raise_protocol_error_loc((ch), (1), (26), ("internal error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1023, __func__);
  return 0;
}

c_fn static int depack_do_frame_path_response(PACKET * pkt, QUIC_CHANNEL * ch, OSSL_ACKM_RX_PKT * ackm_data) {
  uint64_t frame_data = 0;
  if (!ossl_quic_wire_decode_frame_path_response(pkt, &frame_data)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (27), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1037, __func__);
    return 0;
  }
  return 1;
}

c_fn static int depack_do_frame_conn_close(PACKET * pkt, QUIC_CHANNEL * ch, uint64_t frame_type) {
  OSSL_QUIC_FRAME_CONN_CLOSE frame_data;
  if (!ossl_quic_wire_decode_frame_conn_close(pkt, &frame_data)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (7), (frame_type), ("decode error"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1055, __func__);
    return 0;
  }
  ossl_quic_channel_on_remote_conn_close(ch, &frame_data);
  return 1;
}

c_fn static int depack_do_frame_handshake_done(PACKET * pkt, QUIC_CHANNEL * ch, OSSL_ACKM_RX_PKT * ackm_data) {
  if (!ossl_quic_wire_decode_frame_handshake_done(pkt)) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (1), (30), ("internal error (decode frame handshake done)"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1072, __func__);
    return 0;
  }
  ossl_quic_channel_on_handshake_confirmed(ch);
  return 1;
}

c_fn static int depack_process_frames(QUIC_CHANNEL * ch, PACKET * pkt, OSSL_QRX_PKT * parent_pkt, uint32_t enc_level, OSSL_TIME received, OSSL_ACKM_RX_PKT * ackm_data) {
  uint32_t pkt_type = parent_pkt->hdr->type;
  uint32_t packet_space = ossl_quic_enc_level_to_pn_space(enc_level);
  if (PACKET_remaining(pkt) == 0) {
    ossl_quic_channel_raise_protocol_error_loc((ch), (10), (0), ("empty packet payload"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1098, __func__);
    return 0;
  }
  while (PACKET_remaining(pkt) > 0) {
    int was_minimal;
    uint64_t frame_type;
    const unsigned char * sof = ((void *)0);
    uint64_t datalen = 0;
    if (ch->msg_callback != ((void *)0))
      sof = PACKET_data(pkt);
    if (!ossl_quic_wire_peek_frame_header(pkt, &frame_type, &was_minimal)) {
      ossl_quic_channel_raise_protocol_error_loc((ch), (10), (0), ("malformed frame header"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1115, __func__);
      return 0;
    }
    if (!was_minimal) {
      ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("non-minimal frame type encoding"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1123, __func__);
      return 0;
    }
    switch (frame_type) {
    case 0:
    case 2:
    case 3:
    case 28:
    case 29:
      break;
    default:
      ackm_data->is_ack_eliciting = 1;
    break;
    }
    switch (frame_type) {
    case 1:
      if (!depack_do_frame_ping(pkt, ch, enc_level, ackm_data))
        return 0;
    break;
    case 0:
      if (!depack_do_frame_padding(pkt))
        return 0;
    break;
    case 2:
    case 3:
      if (pkt_type == 2) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("ACK not valid in 0-RTT"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1164, __func__);
        return 0;
      }
    if (!depack_do_frame_ack(pkt, ch, packet_space, received, frame_type, parent_pkt))
      return 0;
    break;
    case 4:
      if (pkt_type != 2 && pkt_type != 5) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("RESET_STREAM not valid in INITIAL/HANDSHAKE"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1180, __func__);
        return 0;
      }
    if (!depack_do_frame_reset_stream(pkt, ch, ackm_data))
      return 0;
    break;
    case 5:
      if (pkt_type != 2 && pkt_type != 5) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("STOP_SENDING not valid in INITIAL/HANDSHAKE"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1194, __func__);
        return 0;
      }
    if (!depack_do_frame_stop_sending(pkt, ch, ackm_data))
      return 0;
    break;
    case 6:
      if (pkt_type == 2) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("CRYPTO frame not valid in 0-RTT"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1206, __func__);
        return 0;
      }
    if (!depack_do_frame_crypto(pkt, ch, parent_pkt, ackm_data, &datalen))
      return 0;
    break;
    case 7:
      if (pkt_type != 5) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("NEW_TOKEN valid only in 1-RTT"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1218, __func__);
        return 0;
      }
    if (ch->is_server) {
      ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("NEW_TOKEN can only be sent by a server"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1230, __func__);
      return 0;
    }
    if (!depack_do_frame_new_token(pkt, ch, ackm_data))
      return 0;
    break;
    case 8:
    case (8 | 1):
    case (8 | 2):
    case (8 | 2 | 1):
    case (8 | 4):
    case (8 | 4 | 1):
    case (8 | 4 | 2):
    case (8 | 4 | 2 | 1):
      if (pkt_type != 2 && pkt_type != 5) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("STREAM valid only in 0/1-RTT"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1252, __func__);
        return 0;
      }
    if (!depack_do_frame_stream(pkt, ch, parent_pkt, ackm_data, frame_type, &datalen))
      return 0;
    break;
    case 16:
      if (pkt_type != 2 && pkt_type != 5) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("MAX_DATA valid only in 0/1-RTT"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1267, __func__);
        return 0;
      }
    if (!depack_do_frame_max_data(pkt, ch, ackm_data))
      return 0;
    break;
    case 17:
      if (pkt_type != 2 && pkt_type != 5) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("MAX_STREAM_DATA valid only in 0/1-RTT"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1280, __func__);
        return 0;
      }
    if (!depack_do_frame_max_stream_data(pkt, ch, ackm_data))
      return 0;
    break;
    case 18:
    case 19:
      if (pkt_type != 2 && pkt_type != 5) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("MAX_STREAMS valid only in 0/1-RTT"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1295, __func__);
        return 0;
      }
    if (!depack_do_frame_max_streams(pkt, ch, ackm_data, frame_type))
      return 0;
    break;
    case 20:
      if (pkt_type != 2 && pkt_type != 5) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("DATA_BLOCKED valid only in 0/1-RTT"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1310, __func__);
        return 0;
      }
    if (!depack_do_frame_data_blocked(pkt, ch, ackm_data))
      return 0;
    break;
    case 21:
      if (pkt_type != 2 && pkt_type != 5) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("STREAM_DATA_BLOCKED valid only in 0/1-RTT"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1323, __func__);
        return 0;
      }
    if (!depack_do_frame_stream_data_blocked(pkt, ch, ackm_data))
      return 0;
    break;
    case 22:
    case 23:
      if (pkt_type != 2 && pkt_type != 5) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("STREAMS valid only in 0/1-RTT"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1338, __func__);
        return 0;
      }
    if (!depack_do_frame_streams_blocked(pkt, ch, ackm_data, frame_type))
      return 0;
    break;
    case 24:
      if (pkt_type != 2 && pkt_type != 5) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("NEW_CONN_ID valid only in 0/1-RTT"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1353, __func__);
        return 0;
      }
    if (!depack_do_frame_new_conn_id(pkt, ch, ackm_data))
      return 0;
    break;
    case 25:
      if (pkt_type != 2 && pkt_type != 5) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("RETIRE_CONN_ID valid only in 0/1-RTT"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1366, __func__);
        return 0;
      }
    if (!depack_do_frame_retire_conn_id(pkt, ch, ackm_data))
      return 0;
    break;
    case 26:
      if (pkt_type != 2 && pkt_type != 5) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("PATH_CHALLENGE valid only in 0/1-RTT"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1379, __func__);
        return 0;
      }
    if (!depack_do_frame_path_challenge(pkt, ch, ackm_data))
      return 0;
    break;
    case 27:
      if (pkt_type != 5) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("PATH_CHALLENGE valid only in 1-RTT"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1392, __func__);
        return 0;
      }
    if (!depack_do_frame_path_response(pkt, ch, ackm_data))
      return 0;
    break;
    case 29:
      if (pkt_type != 2 && pkt_type != 5) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("CONN_CLOSE (APP) valid only in 0/1-RTT"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1406, __func__);
        return 0;
      }
    case 28:
      if (!depack_do_frame_conn_close(pkt, ch, frame_type))
        return 0;
    break;
    case 30:
      if (pkt_type != 5) {
        ossl_quic_channel_raise_protocol_error_loc((ch), (10), (frame_type), ("HANDSHAKE_DONE valid only in 1-RTT"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1422, __func__);
        return 0;
      }
    if (!depack_do_frame_handshake_done(pkt, ch, ackm_data))
      return 0;
    break;
    default:
      ossl_quic_channel_raise_protocol_error_loc((ch), (7), (frame_type), ("Unknown frame type received"), ((void *)0), "ssl/quic/quic_rx_depack.c", 1434, __func__);
    return 0;
    }
    if (ch->msg_callback != ((void *)0)) {
      int ctype = 514;
      size_t framelen = PACKET_data(pkt) - sof;
      if (frame_type == 0) {
        ctype = 516;
      } else
        if ((((frame_type) & ~((uint64_t)7)) == 8) || frame_type == 6) {
          ctype = 515;
          framelen -= (size_t)datalen;
        }
      ch->msg_callback(0, 1, ctype, sof, framelen, ch->msg_callback_ssl, ch->msg_callback_arg);
    }
  }
  return 1;
}

c_fn int ossl_quic_handle_frames(QUIC_CHANNEL * ch, OSSL_QRX_PKT * qpacket) {
  PACKET pkt;
  OSSL_ACKM_RX_PKT ackm_data;
  uint32_t enc_level;
  if (ch == ((void *)0))
    return 0;
  ossl_ch_reset_rx_state(ch);
  memset(&ackm_data, 0, (sizeof((ackm_data))));
  ackm_data.pkt_num = qpacket->pn;
  ackm_data.time = qpacket->time;
  enc_level = ossl_quic_pkt_type_to_enc_level(qpacket->hdr->type);
  if (enc_level >= QUIC_ENC_LEVEL_NUM)
    return 0;
  ackm_data.pkt_space = ossl_quic_enc_level_to_pn_space(enc_level);
  if (enc_level == QUIC_ENC_LEVEL_HANDSHAKE)
    ossl_quic_tx_packetiser_set_validated(ch->txp);
  if (!PACKET_buf_init(&pkt, qpacket->hdr->data, qpacket->hdr->len) || !depack_process_frames(ch, &pkt, qpacket, enc_level, qpacket->time, &ackm_data))
    return 0;
  ossl_ackm_on_rx_packet(ch->ackm, &ackm_data);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicRxDepack
