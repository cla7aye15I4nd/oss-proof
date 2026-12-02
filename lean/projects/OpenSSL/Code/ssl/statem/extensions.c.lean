import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslStatem.Extensions

open C99

c_tu_begin sourceTU "ssl/statem/extensions.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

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

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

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

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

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

c_fwd struct ocsp_response_st;

c_typedef struct ocsp_response_st OCSP_RESPONSE;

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

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_fwd struct stack_st_SSL_COMP;

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto int EVP_DigestSignInit_ex(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const char * mdname, OSSL_LIB_CTX * libctx, const char * props, EVP_PKEY * pkey, const OSSL_PARAM * params);

c_proto int EVP_DigestSignUpdate(EVP_MD_CTX * ctx, const void * data, size_t dsize);

c_proto int EVP_DigestSignFinal(EVP_MD_CTX * ctx, unsigned char * sigret, size_t * siglen);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto EVP_PKEY * EVP_PKEY_new_raw_private_key_ex(OSSL_LIB_CTX * libctx, const char * keytype, const char * propq, const unsigned char * priv, size_t len);

c_fwd struct stack_st_X509_NAME;

c_typedef void (*sk_X509_NAME_freefunc)(X509_NAME *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_NAME_sk_type(const struct stack_st_X509_NAME * sk) {
  return (const OPENSSL_STACK *)sk;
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

c_typedef void (*sk_OCSP_RESPONSE_freefunc)(OCSP_RESPONSE *);

c_fn static inline void sk_OCSP_RESPONSE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OCSP_RESPONSE_freefunc freefunc = (sk_OCSP_RESPONSE_freefunc)freefunc_arg;
  freefunc((OCSP_RESPONSE *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OCSP_RESPONSE_pop_free(struct stack_st_OCSP_RESPONSE * sk, sk_OCSP_RESPONSE_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OCSP_RESPONSE_freefunc_thunk;
  sk = (struct stack_st_OCSP_RESPONSE *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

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

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_proto SSL_SESSION * SSL_get_session(const SSL * ssl);

c_typedef int (*ssl_ct_validation_cb)(const CT_POLICY_EVAL_CTX *, const struct stack_st_SCT *, void *);

c_typedef int SSL_TICKET_STATUS;

c_typedef int SSL_TICKET_RETURN;

c_typedef int (*SSL_CTX_generate_session_ticket_fn)(SSL *, void *);

c_typedef SSL_TICKET_RETURN (*SSL_CTX_decrypt_session_ticket_fn)(SSL *, SSL_SESSION *, const unsigned char *, size_t, SSL_TICKET_STATUS, void *);

c_typedef unsigned int (*DTLS_timer_cb)(SSL *, unsigned int);

c_typedef int (*SSL_allow_early_data_cb_fn)(SSL *, void *);

c_fwd struct ssl_token_store_st;

c_typedef struct ssl_token_store_st SSL_TOKEN_STORE;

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
c_fn static inline int WPACKET_set_flags_int(WPACKET * pkt, unsigned int flags) {
  if (!__builtin_expect(!!((pkt->subs != ((void *)0)) != 0), 1))
    return 0;
  pkt->subs->flags = (pkt->subs->flags & 8) | flags;
  return 1;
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

c_fn static inline int PACKET_memdup(const PACKET * pkt, unsigned char * * data, size_t * len) {
  size_t length;
  CRYPTO_free(*data, "include/internal/packet.h", 519);
  *data = ((void *)0);
  *len = 0;
  length = PACKET_remaining(pkt);
  if (length == 0)
    return 1;
  *data = CRYPTO_memdup((pkt->curr), length, "include/internal/packet.h", 528);
  if (*data == ((void *)0))
    return 0;
  *len = length;
  return 1;
}

c_fn static inline int PACKET_forward(PACKET * pkt, size_t len) {
  if (PACKET_remaining(pkt) < len)
    return 0;
  packet_forward(pkt, len);
  return 1;
}

c_fn static inline int PACKET_as_length_prefixed_1(PACKET * pkt, PACKET * subpkt) {
  unsigned int length;
  const unsigned char * data;
  PACKET tmp = *pkt;
  if (!PACKET_get_1(&tmp, &length) || !PACKET_get_bytes(&tmp, &data, (size_t)length) || PACKET_remaining(&tmp) != 0) {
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

c_fn static inline int PACKET_get_length_prefixed_3(PACKET * pkt, PACKET * subpkt) {
  unsigned long length;
  const unsigned char * data;
  PACKET tmp = *pkt;
  if (!PACKET_get_net_3(&tmp, &length) || !PACKET_get_bytes(&tmp, &data, (size_t)length)) {
    return 0;
  }
  *pkt = tmp;
  subpkt->curr = data;
  subpkt->msgstart = pkt->msgstart;
  subpkt->remaining = length;
  return 1;
}

c_fn static inline int WPACKET_set_flags(WPACKET * pkt, unsigned int flags) {
  return WPACKET_set_flags_int(pkt, flags);
}

c_fn static inline int WPACKET_close(WPACKET * pkt) {
  return WPACKET_close_int(pkt);
}

c_fn static inline int WPACKET_start_sub_packet_len__(WPACKET * pkt, size_t lenbytes) {
  return WPACKET_start_sub_packet_len___int(pkt, lenbytes);
}

c_fn static inline int WPACKET_put_bytes__(WPACKET * pkt, uint64_t val, size_t bytes) {
  return WPACKET_put_bytes___int(pkt, val, bytes);
}

c_fn static inline int WPACKET_sub_memcpy__(WPACKET * pkt, const void * src, size_t len, size_t lenbytes) {
  return WPACKET_sub_memcpy___int(pkt, src, len, lenbytes);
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

c_proto int ossl_ech_2bcompressed(size_t ind);

c_proto int ossl_ech_copy_inner2outer(SSL_CONNECTION * s, uint16_t ext_type, int ind, WPACKET * pkt);

c_proto int ossl_ech_intbuf_fetch(SSL_CONNECTION * s, unsigned char * * buf, size_t * blen);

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

c_enum tlsext_index_en {
  TLSEXT_IDX_renegotiate,
  TLSEXT_IDX_server_name,
  TLSEXT_IDX_max_fragment_length,
  TLSEXT_IDX_srp,
  TLSEXT_IDX_ec_point_formats,
  TLSEXT_IDX_supported_groups,
  TLSEXT_IDX_session_ticket,
  TLSEXT_IDX_status_request,
  TLSEXT_IDX_next_proto_neg,
  TLSEXT_IDX_application_layer_protocol_negotiation,
  TLSEXT_IDX_use_srtp,
  TLSEXT_IDX_encrypt_then_mac,
  TLSEXT_IDX_signed_certificate_timestamp,
  TLSEXT_IDX_extended_master_secret,
  TLSEXT_IDX_signature_algorithms_cert,
  TLSEXT_IDX_post_handshake_auth,
  TLSEXT_IDX_client_cert_type,
  TLSEXT_IDX_server_cert_type,
  TLSEXT_IDX_signature_algorithms,
  TLSEXT_IDX_supported_versions,
  TLSEXT_IDX_psk_kex_modes,
  TLSEXT_IDX_key_share,
  TLSEXT_IDX_cookie,
  TLSEXT_IDX_cryptopro_bug,
  TLSEXT_IDX_compress_certificate,
  TLSEXT_IDX_early_data,
  TLSEXT_IDX_certificate_authorities,
  TLSEXT_IDX_ech,
  TLSEXT_IDX_outer_extensions,
  TLSEXT_IDX_grease1,
  TLSEXT_IDX_grease2,
  TLSEXT_IDX_psk,
  TLSEXT_IDX_num_builtins
};

c_typedef enum tlsext_index_en TLSEXT_INDEX;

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

c_proto int ssl_generate_session_id(SSL_CONNECTION * s, SSL_SESSION * ss);

c_proto unsigned int ssl_get_max_send_fragment(const SSL_CONNECTION * sc);

c_proto int ssl3_send_alert(SSL_CONNECTION * s, int level, int desc);

c_proto int ssl_version_cmp(const SSL_CONNECTION * s, int versiona, int versionb);

c_proto int ssl_get_min_max_version(const SSL_CONNECTION * s, int * min_version, int * max_version, int * real_max);

c_proto int tls13_change_cipher_state(SSL_CONNECTION * s, int which);

c_proto int tls13_hkdf_expand(SSL_CONNECTION * s, const EVP_MD * md, const unsigned char * secret, const unsigned char * label, size_t labellen, const unsigned char * data, size_t datalen, unsigned char * out, size_t outlen, int fatal);

c_proto int tls13_derive_finishedkey(SSL_CONNECTION * s, const EVP_MD * md, const unsigned char * secret, unsigned char * fin, size_t finlen);

c_proto int tls13_generate_secret(SSL_CONNECTION * s, const EVP_MD * md, const unsigned char * prevsecret, const unsigned char * insecret, size_t insecretlen, unsigned char * outsecret);

c_proto int tls13_generate_handshake_secret(SSL_CONNECTION * s, const unsigned char * insecret, size_t insecretlen);

c_proto custom_ext_method * custom_ext_find(const custom_ext_methods * exts, ENDPOINT role, unsigned int ext_type, size_t * idx);

c_proto void custom_ext_init(custom_ext_methods * meths);

c_proto int custom_ext_parse(SSL_CONNECTION * s, unsigned int context, unsigned int ext_type, const unsigned char * ext_data, size_t ext_size, X509 * x, size_t chainidx);

c_proto int custom_ext_add(SSL_CONNECTION * s, int context, WPACKET * pkt, X509 * x, size_t chainidx, int maxversion);

c_pp "__attribute__((unused))"
c_fn static inline int ssl_tsan_lock(const SSL_CTX * ctx) {
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void ssl_tsan_unlock(const SSL_CTX * ctx) {
}

c_pp "__attribute__((unused))"
c_fn static inline void ssl_tsan_counter(const SSL_CTX * ctx, _Atomic(int) * stat) {
  if (ssl_tsan_lock(ctx)) {
    __c11_atomic_fetch_add(((stat)), (1), memory_order_relaxed);
    ssl_tsan_unlock(ctx);
  }
}

c_proto int parse_ca_names(SSL_CONNECTION * s, PACKET * pkt);

c_proto const struct stack_st_X509_NAME * get_ca_names(SSL_CONNECTION * s);

c_proto int construct_ca_names(SSL_CONNECTION * s, const struct stack_st_X509_NAME * ca_sk, WPACKET * pkt);

c_enum ext_return_en { EXT_RETURN_FAIL, EXT_RETURN_SENT, EXT_RETURN_NOT_SENT };

c_typedef enum ext_return_en EXT_RETURN;

c_proto int extension_is_relevant(SSL_CONNECTION * s, unsigned int extctx, unsigned int thisctx);

c_proto int tls_parse_extension(SSL_CONNECTION * s, TLSEXT_INDEX idx, int context, RAW_EXTENSION * exts, X509 * x, size_t chainidx);

c_proto int should_add_extension(SSL_CONNECTION * s, unsigned int extctx, unsigned int thisctx, int max_version);

c_proto int tls_hrr_cookie_required(const SSL_CONNECTION * s);

c_proto int tls_parse_ctos_renegotiate(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_server_name(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_maxfragmentlen(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_srp(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_early_data(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_supported_groups(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidxl);

c_proto int tls_parse_ctos_session_ticket(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_sig_algs_cert(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_sig_algs(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_status_request(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_npn(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_alpn(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_use_srtp(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_etm(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_key_share(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_cookie(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_ems(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_psk_kex_modes(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_psk(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_post_handshake_auth(SSL_CONNECTION * arg0, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_renegotiate(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_server_name(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_early_data(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_maxfragmentlen(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_ec_pt_formats(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_supported_groups(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_session_ticket(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_status_request(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_next_proto_neg(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_alpn(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_use_srtp(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_etm(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_ems(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_supported_versions(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_key_share(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_cookie(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_cryptopro_bug(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_psk(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_renegotiate(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_server_name(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_maxfragmentlen(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_srp(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_ec_pt_formats(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_supported_groups(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_early_data(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_session_ticket(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_sig_algs(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_status_request(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_npn(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_alpn(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_use_srtp(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_etm(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_sct(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_ems(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_supported_versions(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_key_share(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_psk_kex_modes(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_cookie(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_grease1(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_grease2(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_psk(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_post_handshake_auth(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_renegotiate(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_server_name(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_early_data(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_maxfragmentlen(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_session_ticket(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_status_request(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_sct(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_npn(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_alpn(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_use_srtp(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_etm(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_ems(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_supported_versions(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_key_share(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_cookie(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_psk(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_handle_alpn(SSL_CONNECTION * s);

c_proto EXT_RETURN tls_construct_ctos_client_cert_type(SSL_CONNECTION * sc, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_client_cert_type(SSL_CONNECTION * sc, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_client_cert_type(SSL_CONNECTION * sc, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_client_cert_type(SSL_CONNECTION * sc, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_server_cert_type(SSL_CONNECTION * sc, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_server_cert_type(SSL_CONNECTION * sc, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_server_cert_type(SSL_CONNECTION * sc, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_server_cert_type(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_ctos_ech(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_ctos_ech(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto EXT_RETURN tls_construct_stoc_ech(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_parse_stoc_ech(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_fwd struct stack_st_OCSP_RESPID;

c_proto extern void OCSP_RESPONSE_free(OCSP_RESPONSE * a);

c_global extern const char *const OSSL_MAC_PARAM_properties;

c_proto static int init_ech(SSL_CONNECTION * s, unsigned int context);

c_proto static int final_ech(SSL_CONNECTION * s, unsigned int context, int sent);

c_proto static int final_renegotiate(SSL_CONNECTION * s, unsigned int context, int sent);

c_proto static int init_server_name(SSL_CONNECTION * s, unsigned int context);

c_proto static int final_server_name(SSL_CONNECTION * s, unsigned int context, int sent);

c_proto static int init_session_ticket(SSL_CONNECTION * s, unsigned int context);

c_proto static int init_status_request(SSL_CONNECTION * s, unsigned int context);

c_proto static int init_npn(SSL_CONNECTION * s, unsigned int context);

c_proto static int init_alpn(SSL_CONNECTION * s, unsigned int context);

c_proto static int final_alpn(SSL_CONNECTION * s, unsigned int context, int sent);

c_proto static int init_sig_algs_cert(SSL_CONNECTION * s, unsigned int context);

c_proto static int init_sig_algs(SSL_CONNECTION * s, unsigned int context);

c_proto static int init_server_cert_type(SSL_CONNECTION * sc, unsigned int context);

c_proto static int init_client_cert_type(SSL_CONNECTION * sc, unsigned int context);

c_proto static int init_certificate_authorities(SSL_CONNECTION * s, unsigned int context);

c_proto static EXT_RETURN tls_construct_certificate_authorities(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto static int tls_parse_certificate_authorities(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto static int init_srp(SSL_CONNECTION * s, unsigned int context);

c_proto static int init_ec_point_formats(SSL_CONNECTION * s, unsigned int context);

c_proto static int init_etm(SSL_CONNECTION * s, unsigned int context);

c_proto static int init_ems(SSL_CONNECTION * s, unsigned int context);

c_proto static int final_ems(SSL_CONNECTION * s, unsigned int context, int sent);

c_proto static int init_psk_kex_modes(SSL_CONNECTION * s, unsigned int context);

c_proto static int final_key_share(SSL_CONNECTION * s, unsigned int context, int sent);

c_proto static int init_srtp(SSL_CONNECTION * s, unsigned int context);

c_proto static int final_sig_algs(SSL_CONNECTION * s, unsigned int context, int sent);

c_proto static int final_supported_versions(SSL_CONNECTION * s, unsigned int context, int sent);

c_proto static int final_early_data(SSL_CONNECTION * s, unsigned int context, int sent);

c_proto static int final_maxfragmentlen(SSL_CONNECTION * s, unsigned int context, int sent);

c_proto static int init_post_handshake_auth(SSL_CONNECTION * s, unsigned int context);

c_proto static int final_psk(SSL_CONNECTION * s, unsigned int context, int sent);

c_proto static int tls_init_compress_certificate(SSL_CONNECTION * sc, unsigned int context);

c_proto static EXT_RETURN tls_construct_compress_certificate(SSL_CONNECTION * sc, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto static int tls_parse_compress_certificate(SSL_CONNECTION * sc, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto static int tls_parse_ec_pt_formats(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_struct extensions_definition_st {
  unsigned int type;
  unsigned int context;
  int ech_handling;
  int (*init)(SSL_CONNECTION *, unsigned int);
  int (*parse_ctos)(SSL_CONNECTION *, PACKET *, unsigned int, X509 *, size_t);
  int (*parse_stoc)(SSL_CONNECTION *, PACKET *, unsigned int, X509 *, size_t);
  EXT_RETURN (*construct_stoc)(SSL_CONNECTION *, WPACKET *, unsigned int, X509 *, size_t);
  EXT_RETURN (*construct_ctos)(SSL_CONNECTION *, WPACKET *, unsigned int, X509 *, size_t);
  int (*final)(SSL_CONNECTION *, unsigned int, int);
};

c_typedef struct extensions_definition_st EXTENSION_DEFINITION;

c_global static const EXTENSION_DEFINITION ext_defs[32] = {
  {
    65281, 128 | 256 | 16, 2, ((void *)0), tls_parse_ctos_renegotiate, tls_parse_stoc_renegotiate, tls_construct_stoc_renegotiate, tls_construct_ctos_renegotiate,
    final_renegotiate
  }, {
    0, 128 | 256 | 1024, 1, init_server_name, tls_parse_ctos_server_name, tls_parse_stoc_server_name, tls_construct_stoc_server_name, tls_construct_ctos_server_name,
    final_server_name
  }, {
    1, 128 | 256 | 1024, 2, ((void *)0), tls_parse_ctos_maxfragmentlen, tls_parse_stoc_maxfragmentlen, tls_construct_stoc_maxfragmentlen, tls_construct_ctos_maxfragmentlen,
    final_maxfragmentlen
  }, {
    12, 128 | 16, 2, init_srp, tls_parse_ctos_srp, ((void *)0), ((void *)0), tls_construct_ctos_srp,
    ((void *)0)
  }, {
    11, 128 | 256 | 16, 2, init_ec_point_formats, tls_parse_ec_pt_formats, tls_parse_ec_pt_formats, tls_construct_stoc_ec_pt_formats, tls_construct_ctos_ec_pt_formats,
    ((void *)0)
  }, {
    10, 128 | 1024 | 256, 2, ((void *)0), tls_parse_ctos_supported_groups, ((void *)0), tls_construct_stoc_supported_groups, tls_construct_ctos_supported_groups,
    ((void *)0)
  }, {
    35, 128 | 256 | 16, 2, init_session_ticket, tls_parse_ctos_session_ticket, tls_parse_stoc_session_ticket, tls_construct_stoc_session_ticket, tls_construct_ctos_session_ticket,
    ((void *)0)
  }, {
    5, 128 | 256 | 4096 | 16384, 2, init_status_request, tls_parse_ctos_status_request, tls_parse_stoc_status_request, tls_construct_stoc_status_request, tls_construct_ctos_status_request,
    ((void *)0)
  },
  {
    13172, 128 | 256 | 16, 2, init_npn, tls_parse_ctos_npn, tls_parse_stoc_npn, tls_construct_stoc_next_proto_neg, tls_construct_ctos_npn,
    ((void *)0)
  }, {
    16, 128 | 256 | 1024, 1, init_alpn, tls_parse_ctos_alpn, tls_parse_stoc_alpn, tls_construct_stoc_alpn, tls_construct_ctos_alpn,
    final_alpn
  }, {
    14, 128 | 256 | 1024 | 2, 2, init_srtp, tls_parse_ctos_use_srtp, tls_parse_stoc_use_srtp, tls_construct_stoc_use_srtp, tls_construct_ctos_use_srtp,
    ((void *)0)
  }, {
    22, 128 | 256 | 16, 2, init_etm, tls_parse_ctos_etm, tls_parse_stoc_etm, tls_construct_stoc_etm, tls_construct_ctos_etm,
    ((void *)0)
  }, {
    18, 128 | 256 | 4096 | 16384, 2, ((void *)0), ((void *)0), tls_parse_stoc_sct, ((void *)0), tls_construct_ctos_sct,
    ((void *)0)
  }, {
    23, 128 | 256 | 16, 2, init_ems, tls_parse_ctos_ems, tls_parse_stoc_ems, tls_construct_stoc_ems, tls_construct_ctos_ems,
    final_ems
  }, {
    50, 128 | 16384, 2, init_sig_algs_cert, tls_parse_ctos_sig_algs_cert, tls_parse_ctos_sig_algs_cert, ((void *)0), ((void *)0),
    ((void *)0)
  }, {
    49, 128 | 32, 2, init_post_handshake_auth, tls_parse_ctos_post_handshake_auth, ((void *)0), ((void *)0), tls_construct_ctos_post_handshake_auth,
    ((void *)0)
  },
  {
    19, 128 | 1024 | 256, 1, init_client_cert_type, tls_parse_ctos_client_cert_type, tls_parse_stoc_client_cert_type, tls_construct_stoc_client_cert_type, tls_construct_ctos_client_cert_type,
    ((void *)0)
  }, {
    20, 128 | 1024 | 256, 1, init_server_cert_type, tls_parse_ctos_server_cert_type, tls_parse_stoc_server_cert_type, tls_construct_stoc_server_cert_type, tls_construct_ctos_server_cert_type,
    ((void *)0)
  }, {
    13, 128 | 16384, 2, init_sig_algs, tls_parse_ctos_sig_algs, tls_parse_ctos_sig_algs, tls_construct_ctos_sig_algs, tls_construct_ctos_sig_algs,
    final_sig_algs
  }, {
    43, 128 | 512 | 2048, 2, ((void *)0), ((void *)0), tls_parse_stoc_supported_versions, tls_construct_stoc_supported_versions, tls_construct_ctos_supported_versions,
    final_supported_versions
  }, {
    45, 128 | 32, 2, init_psk_kex_modes, tls_parse_ctos_psk_kex_modes, ((void *)0), ((void *)0), tls_construct_ctos_psk_kex_modes,
    ((void *)0)
  }, {
    51, 128 | 512 | 2048 | 32, 2, ((void *)0), tls_parse_ctos_key_share, tls_parse_stoc_key_share, tls_construct_stoc_key_share, tls_construct_ctos_key_share,
    final_key_share
  }, {
    44, 128 | 2048 | 32, 2, ((void *)0), tls_parse_ctos_cookie, tls_parse_stoc_cookie, tls_construct_stoc_cookie, tls_construct_ctos_cookie,
    ((void *)0)
  }, {
    65000, 128 | 256 | 16, 2, ((void *)0), ((void *)0), ((void *)0), tls_construct_stoc_cryptopro_bug, ((void *)0),
    ((void *)0)
  },
  {
    27, 128 | 16384 | 32, 2, tls_init_compress_certificate, tls_parse_compress_certificate, tls_parse_compress_certificate, tls_construct_compress_certificate, tls_construct_compress_certificate,
    ((void *)0)
  }, {
    42, 128 | 1024 | 8192 | 32, 1, ((void *)0), tls_parse_ctos_early_data, tls_parse_stoc_early_data, tls_construct_stoc_early_data, tls_construct_ctos_early_data,
    final_early_data
  }, {
    47, 128 | 16384 | 32, 2, init_certificate_authorities, tls_parse_certificate_authorities, tls_parse_certificate_authorities, tls_construct_certificate_authorities, tls_construct_certificate_authorities,
    ((void *)0)
  }, {
    65037, 128 | 32 | 1024 | 2048, 1, init_ech, tls_parse_ctos_ech, tls_parse_stoc_ech, tls_construct_stoc_ech, tls_construct_ctos_ech,
    final_ech
  }, {
    64768, 128 | 32, 1, ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0),
    ((void *)0)
  }, {
    65538, 128, 0, ((void *)0), ((void *)0), ((void *)0), ((void *)0), tls_construct_ctos_grease1,
    ((void *)0)
  }, {
    65539, 128, 0, ((void *)0), ((void *)0), ((void *)0), ((void *)0), tls_construct_ctos_grease2,
    ((void *)0)
  }, {
    41, 128 | 512 | 32, 1, ((void *)0), tls_parse_ctos_psk, tls_parse_stoc_psk, tls_construct_stoc_psk, tls_construct_ctos_psk,
    final_psk
  }
};

c_fn int ossl_ech_copy_inner2outer(SSL_CONNECTION * s, uint16_t ext_type, int ind, WPACKET * pkt) {
  RAW_EXTENSION * myext = ((void *)0);
  RAW_EXTENSION * raws = ((void *)0);
  if (s == ((void *)0) || s->clienthello == ((void *)0))
    return 0;
  raws = s->clienthello->pre_proc_exts;
  if (raws == ((void *)0))
    return 0;
  myext = &raws[ind];
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "inner2outer: Copying ext type %d to outer\x0a", ext_type);
    }
  } while (0);
  if (PACKET_data(&myext->data) != ((void *)0) && PACKET_remaining(&myext->data) > 0) {
    if (!WPACKET_put_bytes__((pkt), (ext_type), 2) || !WPACKET_sub_memcpy__((pkt), (PACKET_data(&myext->data)), (PACKET_remaining(&myext->data)), 2))
      return 0;
  } else {
    if (!WPACKET_put_bytes__((pkt), (ext_type), 2) || !WPACKET_put_bytes__((pkt), (0), 2))
      return 0;
  }
  return 1;
}

c_fn int ossl_ech_same_key_share(void) {
  return ext_defs[TLSEXT_IDX_key_share].ech_handling != 1;
}

c_fn int ossl_ech_2bcompressed(size_t ind) {
  const size_t nexts = ((sizeof((ext_defs))) / (sizeof(((ext_defs)[0]))));
  if (ind >= nexts)
    return -1;
  return ext_defs[ind].ech_handling == 2;
}

c_fn int ossl_ech_same_ext(SSL_CONNECTION * s, WPACKET * pkt) {
  unsigned int type = 0;
  int tind = 0;
  int nexts = ((sizeof((ext_defs))) / (sizeof(((ext_defs)[0]))));
  if (s == ((void *)0) || s->ext.ech.es == ((void *)0))
    return 2;
  tind = s->ext.ech.ext_ind;
  if (tind < 0 || tind >= nexts)
    return 0;
  type = ext_defs[tind].type;
  if (s->ext.ech.ch_depth == 1) {
    if (ext_defs[tind].ech_handling != 2)
      return 2;
    if (s->ext.ech.n_outer_only >= 20)
      return 0;
    s->ext.ech.outer_only[s->ext.ech.n_outer_only] = type;
    s->ext.ech.n_outer_only++;
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "ech_same_ext: Marking (type %u, ind %d tot-comp %d) for compression\x0a", type, tind, (int)s->ext.ech.n_outer_only);
      }
    } while (0);
    return 2;
  } else {
    if (s->clienthello == ((void *)0) || pkt == ((void *)0))
      return 0;
    if (ext_defs[tind].ech_handling == 1)
      return 2;
    else
      return ossl_ech_copy_inner2outer(s, type, tind, pkt);
  }
  return 0;
}

c_fn unsigned int ossl_get_extension_type(size_t idx) {
  size_t num_exts = ((sizeof((ext_defs))) / (sizeof(((ext_defs)[0]))));
  if (idx >= num_exts)
    return 65537;
  return ext_defs[idx].type;
}

c_fn static int validate_context(SSL_CONNECTION * s, unsigned int extctx, unsigned int thisctx) {
  if ((thisctx & extctx) == 0)
    return 0;
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    if ((extctx & 1) != 0)
      return 0;
  } else
    if ((extctx & 2) != 0) {
      return 0;
    }
  return 1;
}

c_fn int tls_validate_all_contexts(SSL_CONNECTION * s, unsigned int thisctx, RAW_EXTENSION * exts) {
  size_t i;
  size_t num_exts;
  size_t builtin_num = ((sizeof((ext_defs))) / (sizeof(((ext_defs)[0]))));
  size_t offset;
  RAW_EXTENSION * thisext;
  unsigned int context;
  ENDPOINT role = ENDPOINT_BOTH;
  if ((thisctx & 128) != 0)
    role = ENDPOINT_SERVER;
  else
    if ((thisctx & 256) != 0)
      role = ENDPOINT_CLIENT;
  num_exts = builtin_num + s->cert->custext.meths_count;
  for (thisext = exts, i = 0; i < num_exts; i++, thisext++) {
    if (!thisext->present)
      continue;
    if (i < builtin_num) {
      context = ext_defs[i].context;
    } else {
      custom_ext_method * meth = ((void *)0);
      meth = custom_ext_find(&s->cert->custext, role, thisext->type, &offset);
      if (!__builtin_expect(!!((meth != ((void *)0)) != 0), 1))
        return 0;
      context = meth->context;
    }
    if (!validate_context(s, context, thisctx))
      return 0;
  }
  return 1;
}

c_fn static int verify_extension(SSL_CONNECTION * s, unsigned int context, unsigned int type, custom_ext_methods * meths, RAW_EXTENSION * rawexlist, RAW_EXTENSION * * found) {
  size_t i;
  size_t builtin_num = ((sizeof((ext_defs))) / (sizeof(((ext_defs)[0]))));
  const EXTENSION_DEFINITION * thisext;
  for (i = 0, thisext = ext_defs; i < builtin_num; i++, thisext++) {
    if (type == thisext->type) {
      if (!validate_context(s, thisext->context, context))
        return 0;
      *found = &rawexlist[i];
      return 1;
    }
  }
  if (meths != ((void *)0)) {
    size_t offset = 0;
    ENDPOINT role = ENDPOINT_BOTH;
    custom_ext_method * meth = ((void *)0);
    if ((context & 128) != 0) {
      if (s->ext.ech.attempted == 1 && s->ext.ech.ch_depth == 1)
        role = ENDPOINT_CLIENT;
      else
        role = ENDPOINT_SERVER;
    } else
      if ((context & 256) != 0)
        role = ENDPOINT_CLIENT;
    meth = custom_ext_find(meths, role, type, &offset);
    if (meth != ((void *)0)) {
      if (!validate_context(s, meth->context, context))
        return 0;
      *found = &rawexlist[offset + builtin_num];
      return 1;
    }
  }
  *found = ((void *)0);
  return 1;
}

c_fn static int tls_parse_ec_pt_formats(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  PACKET list;
  if (!PACKET_as_length_prefixed_1(pkt, &list) || PACKET_remaining(&list) == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 765, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if (!s->hit && !PACKET_memdup(&list, &s->ext.peer_ecpointformats, &s->ext.peer_ecpointformats_len)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 771, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!s->server) {
    unsigned long alg_k = s->s3.tmp.new_cipher->algorithm_mkey;
    unsigned long alg_a = s->s3.tmp.new_cipher->algorithm_auth;
    if (((alg_k & 4U) || (alg_a & 8U)) && memchr(PACKET_data(&list), 0, PACKET_remaining(&list)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 785, __func__), ossl_statem_fatal)((s), (47), (157), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn int tls_validate_no_unknown_extensions(SSL_CONNECTION * s, PACKET * packet, unsigned int context) {
  PACKET extensions = *packet;
  custom_ext_methods * exts = &s->cert->custext;
  ENDPOINT role = ENDPOINT_BOTH;
  if ((context & 128) != 0) {
    if (s->ext.ech.attempted == 1 && s->ext.ech.ch_depth == 1)
      role = ENDPOINT_CLIENT;
    else
      role = ENDPOINT_SERVER;
  } else
    if ((context & 256) != 0) {
      role = ENDPOINT_CLIENT;
    }
  while (PACKET_remaining(&extensions) > 0) {
    unsigned int type;
    size_t i;
    PACKET extension;
    const EXTENSION_DEFINITION * thisext;
    if (!PACKET_get_net_2(&extensions, &type) || !PACKET_get_length_prefixed_2(&extensions, &extension)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 826, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
      return 0;
    }
    for (i = 0, thisext = ext_defs; i < ((sizeof((ext_defs))) / (sizeof(((ext_defs)[0])))); i++, thisext++) {
      if (type == thisext->type)
        break;
    }
    if (i < ((sizeof((ext_defs))) / (sizeof(((ext_defs)[0])))))
      continue;
    if (exts != ((void *)0) && custom_ext_find(exts, role, type, ((void *)0)) != ((void *)0))
      continue;
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 842, __func__), ossl_statem_fatal)((s), (110), (217), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int extension_is_relevant(SSL_CONNECTION * s, unsigned int extctx, unsigned int thisctx) {
  int is_version13;
  if ((thisctx & 2048) != 0)
    is_version13 = 1;
  else
    is_version13 = ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536));
  if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (extctx & 4) != 0) || (is_version13 && (extctx & 16) != 0) || (!is_version13 && (extctx & 32) != 0 && (thisctx & 128) == 0) || (s->server && !is_version13 && (extctx & 32) != 0) || (s->hit && (extctx & 64) != 0))
    return 0;
  return 1;
}

c_fn int tls_collect_extensions(SSL_CONNECTION * s, PACKET * packet, unsigned int context, RAW_EXTENSION * * res, size_t * len, int init) {
  PACKET extensions = *packet;
  size_t i = 0;
  size_t num_exts;
  custom_ext_methods * exts = &s->cert->custext;
  RAW_EXTENSION * raw_extensions = ((void *)0);
  const EXTENSION_DEFINITION * thisexd;
  *res = ((void *)0);
  if ((context & 128) != 0 && s->ext.ech.attempted == 0)
    custom_ext_init(&s->cert->custext);
  num_exts = ((sizeof((ext_defs))) / (sizeof(((ext_defs)[0])))) + (exts != ((void *)0) ? exts->meths_count : 0);
  raw_extensions = CRYPTO_calloc(num_exts, (sizeof((*raw_extensions))), "ssl/statem/extensions.c", 929);
  if (raw_extensions == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 931, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  i = 0;
  while (PACKET_remaining(&extensions) > 0) {
    unsigned int type;
    unsigned int idx;
    PACKET extension;
    RAW_EXTENSION * thisex;
    if (!PACKET_get_net_2(&extensions, &type) || !PACKET_get_length_prefixed_2(&extensions, &extension)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 942, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
      goto err;
    }
    if (!verify_extension(s, context, type, exts, raw_extensions, &thisex) || (thisex != ((void *)0) && thisex->present == 1) || (type == 41 && (context & 128) != 0 && PACKET_remaining(&extensions) != 0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 955, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
      goto err;
    }
    if (thisex == ((void *)0))
      continue;
    idx = (unsigned int)(thisex - raw_extensions);
    if (idx < ((sizeof((ext_defs))) / (sizeof(((ext_defs)[0])))) && (context & (128 | 16384 | 8192)) == 0 && type != 44 && type != 65281 && type != 18 && (s->ext.extflags[idx] & 2) == 0 && !((context & 256) != 0 && type == 65000)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 989, __func__), ossl_statem_fatal)((s), (110), (217), ((void *)0));
      goto err;
    }
    thisex->data = extension;
    thisex->present = 1;
    thisex->type = type;
    thisex->received_order = i++;
    if (s->ext.debug_cb)
      s->ext.debug_cb(((s)->user_ssl), !s->server, thisex->type, PACKET_data(&thisex->data), (int)PACKET_remaining(&thisex->data), s->ext.debug_arg);
  }
  if (init) {
    for (thisexd = ext_defs, i = 0; i < ((sizeof((ext_defs))) / (sizeof(((ext_defs)[0])))); i++, thisexd++) {
      if (thisexd->init != ((void *)0) && (thisexd->context & context) != 0 && extension_is_relevant(s, thisexd->context, context) && !thisexd->init(s, context)) {
        goto err;
      }
    }
  }
  *res = raw_extensions;
  if (len != ((void *)0))
    *len = num_exts;
  return 1;
  err:
  CRYPTO_free(raw_extensions, "ssl/statem/extensions.c", 1025);
  return 0;
}

c_fn int tls_parse_extension(SSL_CONNECTION * s, TLSEXT_INDEX idx, int context, RAW_EXTENSION * exts, X509 * x, size_t chainidx) {
  RAW_EXTENSION * currext = &exts[idx];
  int (*parser)(SSL_CONNECTION *, PACKET *, unsigned int, X509 *, size_t) = ((void *)0);
  if (!currext->present)
    return 1;
  if (currext->parsed)
    return 1;
  currext->parsed = 1;
  if (idx < ((sizeof((ext_defs))) / (sizeof(((ext_defs)[0]))))) {
    const EXTENSION_DEFINITION * extdef = &ext_defs[idx];
    if (!extension_is_relevant(s, extdef->context, context))
      return 1;
    parser = s->server ? extdef->parse_ctos : extdef->parse_stoc;
    if (parser != ((void *)0))
      return parser(s, &currext->data, context, x, chainidx);
  }
  return custom_ext_parse(s, context, currext->type, PACKET_data(&currext->data), PACKET_remaining(&currext->data), x, chainidx);
}

c_fn int tls_parse_all_extensions(SSL_CONNECTION * s, int context, RAW_EXTENSION * exts, X509 * x, size_t chainidx, int fin) {
  size_t i;
  size_t numexts = ((sizeof((ext_defs))) / (sizeof(((ext_defs)[0]))));
  const EXTENSION_DEFINITION * thisexd;
  numexts += s->cert->custext.meths_count;
  for (i = 0; i < numexts; i++) {
    if (!tls_parse_extension(s, i, context, exts, x, chainidx)) {
      return 0;
    }
  }
  if (fin) {
    for (i = 0, thisexd = ext_defs; i < ((sizeof((ext_defs))) / (sizeof(((ext_defs)[0])))); i++, thisexd++) {
      if (thisexd->final != ((void *)0) && (thisexd->context & context) != 0 && !thisexd->final(s, context, exts[i].present)) {
        return 0;
      }
    }
  }
  return 1;
}

c_fn int should_add_extension(SSL_CONNECTION * s, unsigned int extctx, unsigned int thisctx, int max_version) {
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  if ((extctx & thisctx) == 0)
    return 0;
  if (!extension_is_relevant(s, extctx, thisctx) || ((extctx & 32) != 0 && (thisctx & 128) != 0 && ssl_version_cmp(s, max_version, version1_3) < 0))
    return 0;
  return 1;
}

c_fn int tls_construct_extensions(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  size_t i;
  int min_version;
  int max_version = 0;
  int reason;
  const EXTENSION_DEFINITION * thisexd;
  int for_comp = (context & 32768) != 0;
  int pass;
  if (!WPACKET_start_sub_packet_len__((pkt), 2) || ((context & (128 | 256)) != 0 && !WPACKET_set_flags(pkt, 2))) {
    if (!for_comp)
      (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1175, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((context & 128) != 0) {
    reason = ssl_get_min_max_version(s, &min_version, &max_version, ((void *)0));
    if (reason != 0) {
      if (!for_comp)
        (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1183, __func__), ossl_statem_fatal)((s), (80), (reason), ((void *)0));
      return 0;
    }
  }
  if ((context & 128) != 0 && (s->ext.ech.attempted == 0 || s->ext.ech.ch_depth == 1))
    custom_ext_init(&s->cert->custext);
  if (!custom_ext_add(s, context, pkt, x, chainidx, max_version)) {
    return 0;
  }
  for (pass = 0; pass <= 1; pass++)
    for (i = 0, thisexd = ext_defs; i < ((sizeof((ext_defs))) / (sizeof(((ext_defs)[0])))); i++, thisexd++) {
      EXT_RETURN (*construct)(SSL_CONNECTION *, WPACKET *, unsigned int, X509 *, size_t);
      EXT_RETURN ret;
      if (ossl_ech_2bcompressed((int)i) == pass)
        continue;
      s->ext.ech.ext_ind = (int)i;
      if (!should_add_extension(s, thisexd->context, context, max_version))
        continue;
      construct = s->server ? thisexd->construct_stoc : thisexd->construct_ctos;
      if (construct == ((void *)0))
        continue;
      ret = construct(s, pkt, context, x, chainidx);
      if (ret == EXT_RETURN_FAIL) {
        return 0;
      }
      if (ret == EXT_RETURN_SENT && (context & (128 | 16384 | 8192)) != 0)
        s->ext.extflags[i] |= 2;
    }
  if (s->server || context != 128 || s->ext.ech.attempted == 0 || s->ext.ech.ch_depth == 1 || s->ext.ech.grease == 1) {
    if (!WPACKET_close(pkt)) {
      if (!for_comp)
        (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1269, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn static int final_renegotiate(SSL_CONNECTION * s, unsigned int context, int sent) {
  if (!s->server) {
    if (!(s->options & ((uint64_t)1 << (uint64_t)2)) && !(s->options & ((uint64_t)1 << (uint64_t)18)) && !sent) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1301, __func__), ossl_statem_fatal)((s), (40), (338), ((void *)0));
      return 0;
    }
    return 1;
  }
  if (s->renegotiate && !(s->options & ((uint64_t)1 << (uint64_t)18)) && !sent) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1313, __func__), ossl_statem_fatal)((s), (40), (338), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static inline void ssl_tsan_decr(const SSL_CTX * ctx, _Atomic(int) * stat) {
  if (ssl_tsan_lock(ctx)) {
    __c11_atomic_fetch_add(((stat)), (-1), memory_order_relaxed);
    ssl_tsan_unlock(ctx);
  }
}

c_fn static int init_server_name(SSL_CONNECTION * s, unsigned int context) {
  if (s->server) {
    s->servername_done = 0;
    CRYPTO_free(s->ext.hostname, "ssl/statem/extensions.c", 1334);
    s->ext.hostname = ((void *)0);
  }
  return 1;
}

c_fn static int init_ech(SSL_CONNECTION * s, unsigned int context) {
  const int nexts = ((sizeof((ext_defs))) / (sizeof(((ext_defs)[0]))));
  if (!__builtin_expect(!!((TLSEXT_IDX_num_builtins == nexts) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1352, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((context & 128) != 0)
    s->ext.ech.done = 0;
  return 1;
}

c_fn static int final_ech(SSL_CONNECTION * s, unsigned int context, int sent) {
  if (s->server && s->ext.ech.success == 1 && s->ext.ech.inner_ech_seen_ok != 1) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1364, __func__), ossl_statem_fatal)((s), (47), (424), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int final_server_name(SSL_CONNECTION * s, unsigned int context, int sent) {
  int ret = 3;
  int altmp = 112;
  SSL * ssl = (&(s)->ssl);
  SSL * ussl = ((s)->user_ssl);
  SSL_CTX * sctx = ((s)->ssl.ctx);
  int was_ticket = (SSL_get_options(ssl) & ((uint64_t)1 << (uint64_t)14)) == 0;
  if (!__builtin_expect(!!((sctx != ((void *)0)) != 0), 1) || !__builtin_expect(!!((s->session_ctx != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1381, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (sctx->ext.servername_cb != ((void *)0))
    ret = sctx->ext.servername_cb(ussl, &altmp, sctx->ext.servername_arg);
  else
    if (s->session_ctx->ext.servername_cb != ((void *)0))
      ret = s->session_ctx->ext.servername_cb(ussl, &altmp, s->session_ctx->ext.servername_arg);
  if (s->server) {
    if (sent && ret == 0 && !s->hit) {
      CRYPTO_free(s->session->ext.hostname, "ssl/statem/extensions.c", 1403);
      s->session->ext.hostname = CRYPTO_strdup(s->ext.hostname, "ssl/statem/extensions.c", 1404);
      if (s->session->ext.hostname == ((void *)0) && s->ext.hostname != ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1406, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      }
    }
  }
  if (((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0) && sctx != s->session_ctx && s->hello_retry_request == SSL_HRR_NONE) {
    ssl_tsan_counter(sctx, &sctx->stats.sess_accept);
    ssl_tsan_decr(s->session_ctx, &s->session_ctx->stats.sess_accept);
  }
  if (ret == 0 && s->ext.ticket_expected && was_ticket && (SSL_get_options(ssl) & ((uint64_t)1 << (uint64_t)14)) != 0) {
    s->ext.ticket_expected = 0;
    if (!s->hit) {
      SSL_SESSION * ss = SSL_get_session(ssl);
      if (ss != ((void *)0)) {
        CRYPTO_free(ss->ext.tick, "ssl/statem/extensions.c", 1435);
        ss->ext.tick = ((void *)0);
        ss->ext.ticklen = 0;
        ss->ext.tick_lifetime_hint = 0;
        ss->ext.tick_age_add = 0;
        if (!ssl_generate_session_id(s, ss)) {
          return 0;
        }
      } else {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1445, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
    }
  }
  switch (ret) {
  case 2:
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1453, __func__), ossl_statem_fatal)((s), (altmp), (234), ((void *)0));
  return 0;
  case 1:
    if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)))
      ssl3_send_alert(s, 1, altmp);
  s->servername_done = 0;
  return 1;
  case 3:
    s->servername_done = 0;
  return 1;
  default:
    return 1;
  }
}

c_fn static int init_session_ticket(SSL_CONNECTION * s, unsigned int context) {
  if (!s->server)
    s->ext.ticket_expected = 0;
  return 1;
}

c_fn static int init_status_request(SSL_CONNECTION * s, unsigned int context) {
  if (s->server) {
    s->ext.status_type = -1;
  } else {
    CRYPTO_free(s->ext.ocsp.resp, "ssl/statem/extensions.c", 1490);
    s->ext.ocsp.resp = ((void *)0);
    s->ext.ocsp.resp_len = 0;
    sk_OCSP_RESPONSE_pop_free(s->ext.ocsp.resp_ex, OCSP_RESPONSE_free);
    s->ext.ocsp.resp_ex = ((void *)0);
  }
  return 1;
}

c_fn static int init_npn(SSL_CONNECTION * s, unsigned int context) {
  s->s3.npn_seen = 0;
  return 1;
}

c_fn static int init_alpn(SSL_CONNECTION * s, unsigned int context) {
  CRYPTO_free(s->s3.alpn_selected, "ssl/statem/extensions.c", 1513);
  s->s3.alpn_selected = ((void *)0);
  s->s3.alpn_selected_len = 0;
  if (s->server) {
    CRYPTO_free(s->s3.alpn_proposed, "ssl/statem/extensions.c", 1517);
    s->s3.alpn_proposed = ((void *)0);
    s->s3.alpn_proposed_len = 0;
  }
  return 1;
}

c_fn static int final_alpn(SSL_CONNECTION * s, unsigned int context, int sent) {
  if (!s->server && !sent && s->session->ext.alpn_selected != ((void *)0))
    s->ext.early_data_ok = 0;
  if (!s->server || !((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)))
    return 1;
  return tls_handle_alpn(s);
}

c_fn static int init_sig_algs(SSL_CONNECTION * s, unsigned int context) {
  CRYPTO_free(s->s3.tmp.peer_sigalgs, "ssl/statem/extensions.c", 1547);
  s->s3.tmp.peer_sigalgs = ((void *)0);
  s->s3.tmp.peer_sigalgslen = 0;
  return 1;
}

c_fn static int init_sig_algs_cert(SSL_CONNECTION * s, unsigned int context) {
  CRYPTO_free(s->s3.tmp.peer_cert_sigalgs, "ssl/statem/extensions.c", 1558);
  s->s3.tmp.peer_cert_sigalgs = ((void *)0);
  s->s3.tmp.peer_cert_sigalgslen = 0;
  return 1;
}

c_fn static int init_srp(SSL_CONNECTION * s, unsigned int context) {
  CRYPTO_free(s->srp_ctx.login, "ssl/statem/extensions.c", 1568);
  s->srp_ctx.login = ((void *)0);
  return 1;
}

c_fn static int init_ec_point_formats(SSL_CONNECTION * s, unsigned int context) {
  CRYPTO_free(s->ext.peer_ecpointformats, "ssl/statem/extensions.c", 1577);
  s->ext.peer_ecpointformats = ((void *)0);
  s->ext.peer_ecpointformats_len = 0;
  return 1;
}

c_fn static int init_etm(SSL_CONNECTION * s, unsigned int context) {
  s->ext.use_etm = 0;
  return 1;
}

c_fn static int init_ems(SSL_CONNECTION * s, unsigned int context) {
  if (s->s3.flags & 512) {
    s->s3.flags &= ~512;
    s->s3.flags |= 4096;
  }
  return 1;
}

c_fn static int final_ems(SSL_CONNECTION * s, unsigned int context, int sent) {
  if (!(s->s3.flags & 512) && (s->s3.flags & 4096)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1609, __func__), ossl_statem_fatal)((s), (40), (104), ((void *)0));
    return 0;
  }
  if (!s->server && s->hit) {
    if (!(s->s3.flags & 512) != !(s->session->flags & 1)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1618, __func__), ossl_statem_fatal)((s), (40), (104), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn static int init_certificate_authorities(SSL_CONNECTION * s, unsigned int context) {
  OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(s->s3.tmp.peer_ca_names), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
  s->s3.tmp.peer_ca_names = ((void *)0);
  return 1;
}

c_fn static EXT_RETURN tls_construct_certificate_authorities(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  const struct stack_st_X509_NAME * ca_sk = get_ca_names(s);
  if (ca_sk == ((void *)0) || OPENSSL_sk_num(ossl_check_const_X509_NAME_sk_type(ca_sk)) == 0)
    return EXT_RETURN_NOT_SENT;
  if (!WPACKET_put_bytes__((pkt), (47), 2) || !WPACKET_start_sub_packet_len__((pkt), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1646, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (!construct_ca_names(s, ca_sk, pkt)) {
    return EXT_RETURN_FAIL;
  }
  if (!WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1656, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn static int tls_parse_certificate_authorities(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (!parse_ca_names(s, pkt))
    return 0;
  if (PACKET_remaining(pkt) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1670, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int init_srtp(SSL_CONNECTION * s, unsigned int context) {
  if (s->server)
    s->srtp_profile = ((void *)0);
  return 1;
}

c_fn static int final_sig_algs(SSL_CONNECTION * s, unsigned int context, int sent) {
  if (!sent && ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && !s->hit) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1690, __func__), ossl_statem_fatal)((s), (109), (112), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int final_supported_versions(SSL_CONNECTION * s, unsigned int context, int sent) {
  if (!sent && context == 2048) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1702, __func__), ossl_statem_fatal)((s), (109), (420), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int tls_hrr_cookie_required(const SSL_CONNECTION * s) {
  if ((s->s3.flags & 2048) != 0)
    return 1;
  return ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (s->options & ((uint64_t)1 << (uint64_t)13)) != 0;
}

c_fn static int final_key_share(SSL_CONNECTION * s, unsigned int context, int sent) {
  if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)))
    return 1;
  if ((context & 2048) != 0)
    return 1;
  if (!s->server && !sent) {
    if (!s->hit) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1749, __func__), ossl_statem_fatal)((s), (109), (101), ((void *)0));
      return 0;
    }
    if ((s->ext.psk_kex_mode & 1) == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1753, __func__), ossl_statem_fatal)((s), (47), (101), ((void *)0));
      return 0;
    }
  }
  if (s->server) {
    if (s->clienthello != ((void *)0)) {
      const RAW_EXTENSION * groups = &s->clienthello->pre_proc_exts[TLSEXT_IDX_supported_groups];
      if ((sent != 0) != (groups->present != 0)) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1804, __func__), ossl_statem_fatal)((s), (109), (sent ? 209 : 101), ((void *)0));
        return 0;
      }
    }
    if (s->s3.peer_tmp != ((void *)0)) {
      if (tls_hrr_cookie_required(s) && !s->ext.cookieok) {
        if (s->hello_retry_request != SSL_HRR_NONE) {
          (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1814, __func__), ossl_statem_fatal)((s), (47), (308), ((void *)0));
          return 0;
        }
        s->hello_retry_request = SSL_HRR_PENDING;
        return 1;
      }
    } else {
      if (s->hello_retry_request == SSL_HRR_NONE && sent && (!s->hit || (s->ext.psk_kex_mode & 2) != 0)) {
        if (s->s3.group_id_candidate != 0) {
          s->s3.group_id = s->s3.group_id_candidate;
          s->hello_retry_request = SSL_HRR_PENDING;
          return 1;
        }
      }
      if (!s->hit || (s->ext.psk_kex_mode & 1) == 0) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1838, __func__), ossl_statem_fatal)((s), (sent ? 40 : 109), (101), ((void *)0));
        return 0;
      }
      if (tls_hrr_cookie_required(s) && !s->ext.cookieok) {
        if (s->hello_retry_request != SSL_HRR_NONE) {
          (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1845, __func__), ossl_statem_fatal)((s), (47), (308), ((void *)0));
          return 0;
        }
        s->hello_retry_request = SSL_HRR_PENDING;
        return 1;
      }
    }
    if (s->hello_retry_request == SSL_HRR_PENDING)
      s->hello_retry_request = SSL_HRR_COMPLETE;
  } else {
    if (!sent && !tls13_generate_handshake_secret(s, ((void *)0), 0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1866, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn static int init_psk_kex_modes(SSL_CONNECTION * s, unsigned int context) {
  s->ext.psk_kex_mode = 0;
  return 1;
}

c_fn int tls_psk_do_binder(SSL_CONNECTION * s, const EVP_MD * md, const unsigned char * msgstart, size_t binderoffset, const unsigned char * binderin, unsigned char * binderout, SSL_SESSION * sess, int sign, int external) {
  EVP_PKEY * mackey = ((void *)0);
  EVP_MD_CTX * mctx = ((void *)0);
  unsigned char hash[64];
  unsigned char binderkey[64];
  unsigned char finishedkey[64];
  unsigned char tmpbinder[64];
  unsigned char * early_secret;
  static const unsigned char resumption_label[11] = "res binder";
  static const unsigned char external_label[11] = "ext binder";
  const unsigned char * label;
  const unsigned char * msgbodystart;
  size_t bindersize;
  size_t labelsize;
  size_t hashsize;
  size_t msgbodylen;
  int hashsizei = EVP_MD_get_size(md);
  int ret = -1;
  int usepskfored = 0;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  if (!__builtin_expect(!!((hashsizei > 0) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1905, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  hashsize = (size_t)hashsizei;
  if (external && s->early_data_state == SSL_EARLY_DATA_CONNECTING && sess == s->ext.early_data_session)
    usepskfored = 1;
  if (external) {
    label = external_label;
    labelsize = (sizeof((external_label))) - 1;
  } else {
    label = resumption_label;
    labelsize = (sizeof((resumption_label))) - 1;
  }
  if (s->server || !external || usepskfored)
    early_secret = (unsigned char *)s->early_secret;
  else
    early_secret = (unsigned char *)sess->early_secret;
  if (!tls13_generate_secret(s, md, ((void *)0), sess->master_key, sess->master_key_length, early_secret)) {
    goto err;
  }
  if (!s->server && early_secret == (unsigned char *)s->early_secret)
    s->ext.early_secret_derived = 1;
  mctx = EVP_MD_CTX_new();
  if (mctx == ((void *)0) || EVP_DigestInit_ex(mctx, md, ((void *)0)) <= 0 || EVP_DigestFinal_ex(mctx, hash, ((void *)0)) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1960, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (!tls13_hkdf_expand(s, md, early_secret, label, labelsize, hash, hashsize, binderkey, hashsize, 1)) {
    goto err;
  }
  if (!tls13_derive_finishedkey(s, md, binderkey, finishedkey, hashsize)) {
    goto err;
  }
  if (EVP_DigestInit_ex(mctx, md, ((void *)0)) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1978, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (s->hello_retry_request == SSL_HRR_PENDING) {
    size_t hdatalen;
    long hdatalen_l;
    unsigned char * hdata;
    if (s->ext.ech.attempted == 1 && s->ext.ech.ch_depth == 1) {
      if (ossl_ech_intbuf_fetch(s, (unsigned char * *)&hdata, &hdatalen) != 1) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 1996, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
    } else {
      hdatalen = hdatalen_l = BIO_ctrl(s->s3.handshake_buffer, 3, 0, (char *)(&hdata));
      if (hdatalen_l <= 0) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 2003, __func__), ossl_statem_fatal)((s), (80), (332), ((void *)0));
        goto err;
      }
    }
    if (s->negotiated_version == 65276) {
      PACKET hashprefix;
      PACKET msg;
      unsigned long dtlsbodylen;
      unsigned int dtls_offset = 12 - 4;
      if (!PACKET_buf_init(&hashprefix, hdata, hdatalen) || !PACKET_forward(&hashprefix, 1) || !PACKET_get_length_prefixed_3(&hashprefix, &msg) || !PACKET_forward(&hashprefix, 1) || !PACKET_get_net_3(&hashprefix, &dtlsbodylen)) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 2030, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      hdatalen -= PACKET_remaining(&hashprefix);
      if (EVP_DigestUpdate(mctx, hdata, hdatalen) <= 0) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 2037, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      if (EVP_DigestUpdate(mctx, hdata + hdatalen + dtls_offset, dtlsbodylen) <= 0) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 2046, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
    } else {
      if (s->server) {
        PACKET hashprefix;
        PACKET msg;
        if (!PACKET_buf_init(&hashprefix, hdata, hdatalen) || !PACKET_forward(&hashprefix, 1) || !PACKET_get_length_prefixed_3(&hashprefix, &msg) || !PACKET_forward(&hashprefix, 1) || !PACKET_get_length_prefixed_3(&hashprefix, &msg)) {
          (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 2063, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          goto err;
        }
        hdatalen -= PACKET_remaining(&hashprefix);
      }
      if (EVP_DigestUpdate(mctx, hdata, hdatalen) <= 0) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 2070, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
    }
  }
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    msgbodystart = msgstart + 12;
    msgbodylen = binderoffset - 12;
  } else {
    msgbodystart = msgstart + 4;
    msgbodylen = binderoffset - 4;
  }
  if (EVP_DigestUpdate(mctx, msgstart, 4) <= 0 || EVP_DigestUpdate(mctx, msgbodystart, msgbodylen) <= 0 || EVP_DigestFinal_ex(mctx, hash, ((void *)0)) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 2094, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  mackey = EVP_PKEY_new_raw_private_key_ex(sctx->libctx, "HMAC", sctx->propq, finishedkey, hashsize);
  if (mackey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 2102, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (!sign)
    binderout = tmpbinder;
  if (sctx->propq != ((void *)0))
    params[0] = OSSL_PARAM_construct_utf8_string(OSSL_MAC_PARAM_properties, (char *)sctx->propq, 0);
  bindersize = hashsize;
  if (EVP_DigestSignInit_ex(mctx, ((void *)0), EVP_MD_get0_name(md), sctx->libctx, sctx->propq, mackey, params) <= 0 || EVP_DigestSignUpdate(mctx, hash, hashsize) <= 0 || EVP_DigestSignFinal(mctx, binderout, &bindersize) <= 0 || bindersize != hashsize) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 2119, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (sign) {
    ret = 1;
  } else {
    ret = (CRYPTO_memcmp(binderin, binderout, hashsize) == 0);
    if (!ret)
      (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 2129, __func__), ossl_statem_fatal)((s), (51), (253), ((void *)0));
  }
  err:
  OPENSSL_cleanse(binderkey, (sizeof((binderkey))));
  OPENSSL_cleanse(finishedkey, (sizeof((finishedkey))));
  EVP_PKEY_free(mackey);
  EVP_MD_CTX_free(mctx);
  return ret;
}

c_fn static int final_early_data(SSL_CONNECTION * s, unsigned int context, int sent) {
  if (!sent)
    return 1;
  if (!s->server) {
    if (context == 1024 && sent && !s->ext.early_data_ok) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 2154, __func__), ossl_statem_fatal)((s), (47), (233), ((void *)0));
      return 0;
    }
    return 1;
  }
  if (s->max_early_data == 0 || !s->hit || s->early_data_state != SSL_EARLY_DATA_ACCEPTING || !s->ext.early_data_ok || s->hello_retry_request != SSL_HRR_NONE || (s->allow_early_data_cb != ((void *)0) && !s->allow_early_data_cb(((s)->user_ssl), s->allow_early_data_cb_data))) {
    s->ext.early_data = 1;
  } else {
    s->ext.early_data = 2;
    if (!tls13_change_cipher_state(s, 64 | (32 | 1))) {
      return 0;
    }
  }
  return 1;
}

c_fn static int final_maxfragmentlen(SSL_CONNECTION * s, unsigned int context, int sent) {
  if (s->session == ((void *)0))
    return 1;
  if (s->session->ext.max_fragment_len_mode == 255)
    s->session->ext.max_fragment_len_mode = 0;
  if ((((s->session->ext.max_fragment_len_mode) >= 1) && ((s->session->ext.max_fragment_len_mode) <= 4))) {
    s->rlayer.rrlmethod->set_max_frag_len(s->rlayer.rrl, (512U << (s->session->ext.max_fragment_len_mode - 1)));
    s->rlayer.wrlmethod->set_max_frag_len(s->rlayer.wrl, ssl_get_max_send_fragment(s));
  }
  return 1;
}

c_fn static int init_post_handshake_auth(SSL_CONNECTION * s, unsigned int context) {
  s->post_handshake_auth = SSL_PHA_NONE;
  return 1;
}

c_fn static int final_psk(SSL_CONNECTION * s, unsigned int context, int sent) {
  if (s->server && sent && s->clienthello != ((void *)0) && !s->clienthello->pre_proc_exts[TLSEXT_IDX_psk_kex_modes].present) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions.c", 2220, __func__), ossl_statem_fatal)((s), (109), (310), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int tls_init_compress_certificate(SSL_CONNECTION * sc, unsigned int context) {
  memset(sc->ext.compress_certificate_from_peer, 0, (sizeof((sc->ext.compress_certificate_from_peer))));
  return 1;
}

c_fn static EXT_RETURN tls_construct_compress_certificate(SSL_CONNECTION * sc, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  return EXT_RETURN_NOT_SENT;
}

c_fn static int tls_parse_compress_certificate(SSL_CONNECTION * sc, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  return 1;
}

c_fn static int init_server_cert_type(SSL_CONNECTION * sc, unsigned int context) {
  if (sc->server) {
    sc->ext.server_cert_type_ctos = 0;
    sc->ext.server_cert_type = 0;
  }
  return 1;
}

c_fn static int init_client_cert_type(SSL_CONNECTION * sc, unsigned int context) {
  if (sc->server) {
    sc->ext.client_cert_type_ctos = 0;
    sc->ext.client_cert_type = 0;
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.SslStatem.Extensions
