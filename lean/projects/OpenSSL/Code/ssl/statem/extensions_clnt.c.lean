import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslStatem.ExtensionsClnt

open C99

c_tu_begin sourceTU "ssl/statem/extensions_clnt.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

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

c_fwd struct ocsp_responder_id_st;

c_typedef struct ocsp_responder_id_st OCSP_RESPID;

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

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto EVP_PKEY * EVP_PKEY_new(void);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_copy_parameters(EVP_PKEY * to, const EVP_PKEY * from);

c_proto size_t EVP_PKEY_get1_encoded_public_key(EVP_PKEY * pkey, unsigned char * * ppub);

c_fwd struct stack_st_X509_NAME;

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_fwd struct stack_st_OCSP_RESPONSE;

c_proto extern int i2d_X509_EXTENSIONS(const X509_EXTENSIONS * a, unsigned char * * out);

c_fwd struct stack_st_OCSP_RESPID;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OCSP_RESPID_sk_type(const struct stack_st_OCSP_RESPID * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto extern int i2d_OCSP_RESPID(const OCSP_RESPID * a, unsigned char * * out);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_fwd struct async_job_st;

c_typedef struct async_job_st ASYNC_JOB;

c_fwd struct async_wait_ctx_st;

c_typedef struct async_wait_ctx_st ASYNC_WAIT_CTX;

c_fwd struct stack_st_SCT;

c_typedef struct {
  uint16_t kem_id;
  uint16_t kdf_id;
  uint16_t aead_id;
} OSSL_HPKE_SUITE;

c_fwd struct ossl_hpke_ctx_st;

c_typedef struct ossl_hpke_ctx_st OSSL_HPKE_CTX;

c_proto OSSL_HPKE_CTX * OSSL_HPKE_CTX_new(int mode, OSSL_HPKE_SUITE suite, int role, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int OSSL_HPKE_encap(OSSL_HPKE_CTX * ctx, unsigned char * enc, size_t * enclen, const unsigned char * pub, size_t publen, const unsigned char * info, size_t infolen);

c_proto size_t OSSL_HPKE_get_ciphertext_size(OSSL_HPKE_SUITE suite, size_t clearlen);

c_proto size_t OSSL_HPKE_get_public_encap_size(OSSL_HPKE_SUITE suite);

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

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type(const struct stack_st_SRTP_PROTECTION_PROFILE * sk) {
  return (const OPENSSL_STACK *)sk;
}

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

c_proto struct stack_st_SRTP_PROTECTION_PROFILE * SSL_get_srtp_profiles(SSL * ssl);

c_pp "__attribute__((unused))"
c_fn static inline const SSL_CIPHER * ossl_check_SSL_CIPHER_type(const SSL_CIPHER * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SSL_CIPHER_sk_type(const struct stack_st_SSL_CIPHER * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_SSL_CIPHER_sk_type(struct stack_st_SSL_CIPHER * sk) {
  return (OPENSSL_STACK *)sk;
}

c_typedef enum { TLS_ST_BEFORE, TLS_ST_OK, DTLS_ST_CR_HELLO_VERIFY_REQUEST, TLS_ST_CR_SRVR_HELLO, TLS_ST_CR_CERT, TLS_ST_CR_COMP_CERT, TLS_ST_CR_CERT_STATUS, TLS_ST_CR_KEY_EXCH, TLS_ST_CR_CERT_REQ, TLS_ST_CR_SRVR_DONE, TLS_ST_CR_SESSION_TICKET, TLS_ST_CR_CHANGE, TLS_ST_CR_FINISHED, TLS_ST_CW_CLNT_HELLO, TLS_ST_CW_CERT, TLS_ST_CW_COMP_CERT, TLS_ST_CW_KEY_EXCH, TLS_ST_CW_CERT_VRFY, TLS_ST_CW_CHANGE, TLS_ST_CW_NEXT_PROTO, TLS_ST_CW_FINISHED, TLS_ST_SW_HELLO_REQ, TLS_ST_SR_CLNT_HELLO, DTLS_ST_SW_HELLO_VERIFY_REQUEST, TLS_ST_SW_SRVR_HELLO, TLS_ST_SW_CERT, TLS_ST_SW_COMP_CERT, TLS_ST_SW_KEY_EXCH, TLS_ST_SW_CERT_REQ, TLS_ST_SW_SRVR_DONE, TLS_ST_SR_CERT, TLS_ST_SR_COMP_CERT, TLS_ST_SR_KEY_EXCH, TLS_ST_SR_CERT_VRFY, TLS_ST_SR_NEXT_PROTO, TLS_ST_SR_CHANGE, TLS_ST_SR_FINISHED, TLS_ST_SW_SESSION_TICKET, TLS_ST_SW_CERT_STATUS, TLS_ST_SW_CHANGE, TLS_ST_SW_FINISHED, TLS_ST_SW_ENCRYPTED_EXTENSIONS, TLS_ST_CR_ENCRYPTED_EXTENSIONS, TLS_ST_CR_CERT_VRFY, TLS_ST_SW_CERT_VRFY, TLS_ST_CR_HELLO_REQ, TLS_ST_SW_KEY_UPDATE, TLS_ST_CW_KEY_UPDATE, TLS_ST_SR_KEY_UPDATE, TLS_ST_CR_KEY_UPDATE, TLS_ST_EARLY_DATA, TLS_ST_PENDING_EARLY_DATA_END, TLS_ST_CW_END_OF_EARLY_DATA, TLS_ST_SR_END_OF_EARLY_DATA, TLS_ST_CR_ACK, TLS_ST_CW_ACK, TLS_ST_SR_ACK, TLS_ST_SW_ACK } OSSL_HANDSHAKE_STATE;

c_proto int SSL_SESSION_set_protocol_version(SSL_SESSION * s, int version);

c_proto int SSL_SESSION_set_cipher(SSL_SESSION * s, const SSL_CIPHER * cipher);

c_proto SSL_SESSION * SSL_SESSION_new(void);

c_proto int SSL_SESSION_up_ref(SSL_SESSION * ses);

c_proto void SSL_SESSION_free(SSL_SESSION * ses);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_proto struct stack_st_SSL_CIPHER * SSL_get1_supported_ciphers(SSL * s);

c_proto int SSL_SESSION_set1_master_key(SSL_SESSION * sess, const unsigned char * in, size_t len);

c_proto const SSL_CIPHER * SSL_CIPHER_find(SSL * ssl, const unsigned char * ptr);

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
c_fn static inline int WPACKET_memset_int(WPACKET * pkt, int ch, size_t len) {
  unsigned char * dest;
  if (len == 0)
    return 1;
  if (!WPACKET_allocate_bytes_int(pkt, len, &dest))
    return 0;
  if (dest != ((void *)0))
    memset(dest, ch, len);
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
c_fn static inline int WPACKET_fill_lengths_int(WPACKET * pkt) {
  WPACKET_SUB * sub;
  if (!__builtin_expect(!!((pkt->subs != ((void *)0)) != 0), 1))
    return 0;
  for (sub = pkt->subs; sub != ((void *)0); sub = sub->parent) {
    if (!wpacket_intern_close(pkt, sub, 0))
      return 0;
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
c_fn static inline int WPACKET_sub_allocate_bytes___int(WPACKET * pkt, size_t len, unsigned char * * allocbytes, size_t lenbytes) {
  if (!WPACKET_start_sub_packet_len___int(pkt, lenbytes) || !WPACKET_allocate_bytes_int(pkt, len, allocbytes) || !WPACKET_close_int(pkt))
    return 0;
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

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_get_total_written_int(WPACKET * pkt, size_t * written) {
  if (!__builtin_expect(!!((written != ((void *)0)) != 0), 1))
    return 0;
  *written = pkt->written;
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

c_fn static inline int PACKET_equal(const PACKET * pkt, const void * ptr, size_t num) {
  if (PACKET_remaining(pkt) != num)
    return 0;
  return CRYPTO_memcmp(pkt->curr, ptr, num) == 0;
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

c_fn static inline int PACKET_get_net_2_len(PACKET * pkt, size_t * data) {
  unsigned int i;
  int ret = PACKET_get_net_2(pkt, &i);
  if (ret)
    *data = (size_t)i;
  return ret;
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

c_fn static inline int PACKET_get_1_len(PACKET * pkt, size_t * data) {
  unsigned int i;
  int ret = PACKET_get_1(pkt, &i);
  if (ret)
    *data = (size_t)i;
  return ret;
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

c_fn static inline int WPACKET_set_flags(WPACKET * pkt, unsigned int flags) {
  return WPACKET_set_flags_int(pkt, flags);
}

c_fn static inline int WPACKET_close(WPACKET * pkt) {
  return WPACKET_close_int(pkt);
}

c_fn static inline int WPACKET_fill_lengths(WPACKET * pkt) {
  return WPACKET_fill_lengths_int(pkt);
}

c_fn static inline int WPACKET_start_sub_packet_len__(WPACKET * pkt, size_t lenbytes) {
  return WPACKET_start_sub_packet_len___int(pkt, lenbytes);
}

c_fn static inline int WPACKET_allocate_bytes(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  return WPACKET_allocate_bytes_int(pkt, len, allocbytes);
}

c_fn static inline int WPACKET_sub_allocate_bytes__(WPACKET * pkt, size_t len, unsigned char * * allocbytes, size_t lenbytes) {
  return WPACKET_sub_allocate_bytes___int(pkt, len, allocbytes, lenbytes);
}

c_fn static inline int WPACKET_put_bytes__(WPACKET * pkt, uint64_t val, size_t bytes) {
  return WPACKET_put_bytes___int(pkt, val, bytes);
}

c_fn static inline int WPACKET_memcpy(WPACKET * pkt, const void * src, size_t len) {
  return WPACKET_memcpy_int(pkt, src, len);
}

c_fn static inline int WPACKET_memset(WPACKET * pkt, int ch, size_t len) {
  return WPACKET_memset_int(pkt, ch, len);
}

c_fn static inline int WPACKET_sub_memcpy__(WPACKET * pkt, const void * src, size_t len, size_t lenbytes) {
  return WPACKET_sub_memcpy___int(pkt, src, len, lenbytes);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
}

c_fn static inline unsigned char * WPACKET_get_curr(WPACKET * pkt) {
  return WPACKET_get_curr_int(pkt);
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

c_proto int ssl_set_record_protocol_version(SSL_CONNECTION * s, int vers);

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

c_fwd struct stack_st_OSSL_ECHEXT;

c_struct ossl_echstore_entry_st {
  uint16_t version;
  char * public_name;
  size_t pub_len;
  unsigned char * pub;
  unsigned int nsuites;
  OSSL_HPKE_SUITE * suites;
  uint8_t max_name_length;
  uint8_t config_id;
  struct stack_st_OSSL_ECHEXT * exts;
  time_t loadtime;
  EVP_PKEY * keyshare;
  int for_retry;
  size_t encoded_len;
  unsigned char * encoded;
};

c_typedef struct ossl_echstore_entry_st OSSL_ECHSTORE_ENTRY;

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

c_proto void ossl_ech_pbuf(const char * msg, const unsigned char * buf, const size_t blen);

c_proto int ossl_ech_send_grease(SSL_CONNECTION * s, WPACKET * pkt);

c_proto int ossl_ech_pick_matching_cfg(SSL_CONNECTION * s, OSSL_ECHSTORE_ENTRY * * ee, OSSL_HPKE_SUITE * suite);

c_proto int ossl_ech_encode_inner(SSL_CONNECTION * s, unsigned char * * encoded, size_t * encoded_len);

c_proto int ossl_ech_same_ext(SSL_CONNECTION * s, WPACKET * pkt);

c_proto size_t ossl_ech_calc_padding(SSL_CONNECTION * s, OSSL_ECHSTORE_ENTRY * ee, size_t encoded_len);

c_proto int ossl_ech_stash_keyshares(SSL_CONNECTION * s);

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

c_proto int tls13_set_encoded_pub_key(EVP_PKEY * pkey, const unsigned char * enckey, size_t enckeylen);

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

c_proto SSL_SESSION * ssl_session_dup(const SSL_SESSION * src, int ticket);

c_proto int ssl_security(const SSL_CONNECTION * s, int op, int bits, int nid, void * other);

c_proto struct stack_st_SSL_CIPHER * ssl_get_ciphers_by_id(SSL_CONNECTION * sc);

c_proto uint16_t ossl_grease_value(SSL_CONNECTION * s, int index);

c_fn static inline int ossl_is_grease_value(uint16_t val) {
  return (val & 3855) == 2570 && (val >> 8) == (val & 255);
}

c_proto int ssl_derive(SSL_CONNECTION * s, EVP_PKEY * privkey, EVP_PKEY * pubkey, int genmaster);

c_proto int ssl_decapsulate(SSL_CONNECTION * s, EVP_PKEY * privkey, const unsigned char * ct, size_t ctlen, int gensecret);

c_proto int ssl_version_cmp(const SSL_CONNECTION * s, int versiona, int versionb);

c_proto int ssl_get_min_max_version(const SSL_CONNECTION * s, int * min_version, int * max_version, int * real_max);

c_proto const TLS_GROUP_INFO * tls1_group_id_lookup(SSL_CTX * ctx, uint16_t curve_id);

c_proto EVP_PKEY * ssl_generate_pkey_group(SSL_CONNECTION * s, uint16_t id);

c_proto int tls_valid_group(SSL_CONNECTION * s, uint16_t group_id, int minversion, int maxversion, int * okfortls13, const TLS_GROUP_INFO * * giptr);

c_proto void tls1_get_formatlist(SSL_CONNECTION * s, const unsigned char * * pformats, size_t * num_formats);

c_proto int tls_group_allowed(SSL_CONNECTION * s, uint16_t curve, int op);

c_proto void tls1_get_supported_groups(SSL_CONNECTION * s, const uint16_t * * pgroups, size_t * pgroupslen);

c_proto void tls1_get_requested_keyshare_groups(SSL_CONNECTION * s, const uint16_t * * pgroups, size_t * pgroupslen);

c_proto int tls_use_ticket(SSL_CONNECTION * s);

c_proto int tls12_copy_sigalgs(SSL_CONNECTION * s, WPACKET * pkt, const uint16_t * psig, size_t psiglen);

c_proto size_t tls12_get_psigalgs(SSL_CONNECTION * s, int sent, const uint16_t * * psigs);

c_proto int ssl_cipher_disabled(const SSL_CONNECTION * s, const SSL_CIPHER * c, int op);

c_proto const EVP_MD * ssl_md(SSL_CTX * ctx, int idx);

c_proto int ssl_cipher_get_handshake_digest_nid(const SSL_CIPHER * c);

c_proto const EVP_MD * ssl_handshake_md(SSL_CONNECTION * s);

c_proto custom_ext_method * custom_ext_find(const custom_ext_methods * exts, ENDPOINT role, unsigned int ext_type, size_t * idx);

c_proto int custom_ext_parse(SSL_CONNECTION * s, unsigned int context, unsigned int ext_type, const unsigned char * ext_data, size_t ext_size, X509 * x, size_t chainidx);

c_fn static inline int is_ecdhe_group(const uint16_t group_id) {
  return group_id < 256;
}

c_fn static inline int is_ffdhe_group(const uint16_t group_id) {
  return group_id >= 256 && group_id <= 511;
}

c_proto int tls_process_cert_status_body(SSL_CONNECTION * s, size_t chainidx, PACKET * pkt);

c_enum ext_return_en { EXT_RETURN_FAIL, EXT_RETURN_SENT, EXT_RETURN_NOT_SENT };

c_typedef enum ext_return_en EXT_RETURN;

c_proto int tls_psk_do_binder(SSL_CONNECTION * s, const EVP_MD * md, const unsigned char * msgstart, size_t binderoffset, const unsigned char * binderin, unsigned char * binderout, SSL_SESSION * sess, int sign, int external);

c_proto int ossl_ech_make_enc_info(const unsigned char * encoding, size_t encoding_length, unsigned char * info, size_t * info_len);

c_typedef enum { ffdhe_check, ecdhe_check, ptfmt_check } dhe_check_t;

c_fn EXT_RETURN tls_construct_ctos_renegotiate(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (!s->renegotiate) {
    const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
    if ((s->min_proto_version != 0 && ssl_version_cmp(s, s->min_proto_version, version1_3) >= 0) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && ssl_security(s, (9 | 0), 0, 769, ((void *)0)) && s->min_proto_version <= 769)) {
      return EXT_RETURN_NOT_SENT;
    }
    if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
      int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
      if (ech_iosame_rv == 0)
        return EXT_RETURN_FAIL;
      if (ech_iosame_rv == 1)
        return EXT_RETURN_SENT;
    }
    if (!WPACKET_put_bytes__((pkt), (65281), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (0), 1) || !WPACKET_close(pkt)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 58, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    return EXT_RETURN_SENT;
  }
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (65281), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_sub_memcpy__((pkt), (s->s3.previous_client_finished), (s->s3.previous_client_finished_len), 1) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 75, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_server_name(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  char * chosen = s->ext.hostname;
  OSSL_HPKE_SUITE suite;
  OSSL_ECHSTORE_ENTRY * ee = ((void *)0);
  if (s->ext.ech.es != ((void *)0)) {
    if (ossl_ech_pick_matching_cfg(s, &ee, &suite) != 1) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 93, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_NOT_SENT;
    }
    if (s->ext.ech.ch_depth == 0 && s->ext.ech.no_outer == 1)
      return EXT_RETURN_NOT_SENT;
    if (s->ext.ech.ch_depth == 1)
      chosen = s->ext.hostname;
    if (s->ext.ech.ch_depth == 0) {
      if (s->ext.ech.outer_hostname != ((void *)0))
        chosen = s->ext.ech.outer_hostname;
      else
        chosen = ee->public_name;
    }
  }
  if (chosen == ((void *)0))
    return EXT_RETURN_NOT_SENT;
  if (!WPACKET_put_bytes__((pkt), (0), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (0), 1) || !WPACKET_sub_memcpy__((pkt), (chosen), (strlen(chosen)), 2) || !WPACKET_close(pkt) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 121, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_maxfragmentlen(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (s->ext.max_fragment_len_mode == 0)
    return EXT_RETURN_NOT_SENT;
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (1), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (s->ext.max_fragment_len_mode), 1) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 148, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_srp(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (s->srp_ctx.login == ((void *)0))
    return EXT_RETURN_NOT_SENT;
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (12), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_start_sub_packet_len__((pkt), 1) || !WPACKET_set_flags(pkt, 1) || !WPACKET_memcpy(pkt, s->srp_ctx.login, strlen(s->srp_ctx.login)) || !WPACKET_close(pkt) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 177, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn static int negotiate_dhe(SSL_CONNECTION * s, dhe_check_t check_type, int min_version, int max_version) {
  int i;
  int end;
  int ret = 0;
  struct stack_st_SSL_CIPHER * cipher_stack = ((void *)0);
  const uint16_t * pgroups = ((void *)0);
  size_t num_groups;
  size_t j;
  SSL * ssl = (&(s)->ssl);
  int dtls = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8);
  cipher_stack = SSL_get1_supported_ciphers(ssl);
  if (cipher_stack == ((void *)0))
    return -1;
  end = OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(cipher_stack));
  for (i = 0; i < end; i++) {
    const SSL_CIPHER * c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(cipher_stack), (i)));
    unsigned long alg_k = c->algorithm_mkey;
    unsigned long alg_a = c->algorithm_auth;
    int is_ffdhe_ciphersuite = (alg_k & (2U | 256U));
    int is_ec_ciphersuite = ((alg_k & (4U | 128U)) || (alg_a & 8U));
    int is_tls13 = (dtls ? ((((c->min_dtls) == 256) ? 65280 : (c->min_dtls)) < (((65277) == 256) ? 65280 : (65277))) : (c->min_tls > 771));
    if ((check_type == ffdhe_check && (is_ffdhe_ciphersuite || is_tls13)) || (check_type == ecdhe_check && (is_ec_ciphersuite || is_tls13)) || (check_type == ptfmt_check && is_ec_ciphersuite)) {
      ret = 1;
      break;
    }
  }
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(cipher_stack));
  if (ret == 0)
    return 0;
  tls1_get_supported_groups(s, &pgroups, &num_groups);
  for (j = 0; j < num_groups; j++) {
    uint16_t ctmp = pgroups[j];
    const TLS_GROUP_INFO * ginfo = ((void *)0);
    if (!tls_valid_group(s, ctmp, min_version, max_version, ((void *)0), &ginfo))
      continue;
    if (check_type == ffdhe_check && is_ffdhe_group(ginfo->group_id) && tls_group_allowed(s, ctmp, (4 | (2 << 16))))
      return 1;
    if (check_type != ffdhe_check && is_ecdhe_group(ginfo->group_id) && tls_group_allowed(s, ctmp, (4 | (2 << 16))))
      return 1;
  }
  return 0;
}

c_fn EXT_RETURN tls_construct_ctos_ec_pt_formats(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  const unsigned char * pformats;
  size_t num_formats;
  int reason;
  int min_version;
  int max_version;
  int dhe_result;
  reason = ssl_get_min_max_version(s, &min_version, &max_version, ((void *)0));
  if (reason != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 274, __func__), ossl_statem_fatal)((s), (80), (reason), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  dhe_result = negotiate_dhe(s, ptfmt_check, min_version, max_version);
  if (dhe_result == 0)
    return EXT_RETURN_NOT_SENT;
  if (dhe_result < 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 281, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  tls1_get_formatlist(s, &pformats, &num_formats);
  if (num_formats == 0)
    return EXT_RETURN_NOT_SENT;
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (11), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_sub_memcpy__((pkt), (pformats), (num_formats), 1) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 298, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_supported_groups(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  const uint16_t * pgroups = ((void *)0);
  size_t num_groups = 0;
  size_t i;
  size_t tls13added = 0;
  size_t added = 0;
  int min_version;
  int max_version;
  int reason;
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  int dtls = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8);
  int use_ecdhe;
  int use_ffdhe;
  reason = ssl_get_min_max_version(s, &min_version, &max_version, ((void *)0));
  if (reason != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 318, __func__), ossl_statem_fatal)((s), (80), (reason), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  use_ecdhe = negotiate_dhe(s, ecdhe_check, min_version, max_version);
  use_ffdhe = negotiate_dhe(s, ffdhe_check, min_version, max_version);
  if (use_ecdhe < 0 || use_ffdhe < 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 328, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (use_ecdhe == 0 && use_ffdhe == 0 && (dtls ? ((((max_version) == 256) ? 65280 : (max_version)) >= (((65277) == 256) ? 65280 : (65277))) : (max_version <= 771)))
    return EXT_RETURN_NOT_SENT;
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  tls1_get_supported_groups(s, &pgroups, &num_groups);
  if (!WPACKET_put_bytes__((pkt), (10), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_set_flags(pkt, 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 349, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if ((s->options & ((uint64_t)1 << (uint64_t)41)) && !s->server) {
    if (!WPACKET_put_bytes__((pkt), (ossl_grease_value(s, 1)), 2)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 356, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
  }
  for (i = 0; i < num_groups; i++) {
    const TLS_GROUP_INFO * ginfo = ((void *)0);
    uint16_t ctmp = pgroups[i];
    int okfortls13;
    if (!tls_valid_group(s, ctmp, min_version, max_version, &okfortls13, &ginfo) || (!use_ecdhe && is_ecdhe_group(ginfo->group_id)) || (!use_ffdhe && is_ffdhe_group(ginfo->group_id)) || !tls_group_allowed(s, ctmp, (4 | (2 << 16))))
      continue;
    if (!WPACKET_put_bytes__((pkt), (ctmp), 2)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 375, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    if (okfortls13 && max_version == version1_3)
      tls13added++;
    added++;
  }
  if (!WPACKET_close(pkt) || !WPACKET_close(pkt)) {
    if (added == 0)
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 384, __func__), ossl_statem_fatal)(s, 80, 295, "No groups enabled for max supported SSL/TLS version");
    else
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 387, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (tls13added == 0 && max_version == version1_3) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 392, __func__), ossl_statem_fatal)(s, 80, 295, "No groups enabled for max supported SSL/TLS version");
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_session_ticket(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  size_t ticklen;
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  if (!tls_use_ticket(s))
    return EXT_RETURN_NOT_SENT;
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!s->new_session && s->session != ((void *)0) && s->session->ext.tick != ((void *)0) && s->session->ssl_version != version1_3) {
    ticklen = s->session->ext.ticklen;
  } else
    if (s->session && s->ext.session_ticket != ((void *)0) && s->ext.session_ticket->data != ((void *)0)) {
      ticklen = s->ext.session_ticket->length;
      s->session->ext.tick = CRYPTO_malloc(ticklen, "ssl/statem/extensions_clnt.c", 420);
      if (s->session->ext.tick == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 422, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return EXT_RETURN_FAIL;
      }
      memcpy(s->session->ext.tick, s->ext.session_ticket->data, ticklen);
      s->session->ext.ticklen = ticklen;
    } else {
      ticklen = 0;
    }
  if (ticklen == 0 && s->ext.session_ticket != ((void *)0) && s->ext.session_ticket->data == ((void *)0))
    return EXT_RETURN_NOT_SENT;
  if (!WPACKET_put_bytes__((pkt), (35), 2) || !WPACKET_sub_memcpy__((pkt), (s->session->ext.tick), (ticklen), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 437, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_sig_algs(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  size_t salglen;
  const uint16_t * salg;
  if (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    if (s->client_version < 771 || (s->ssl.method->version != 65536 && s->version < 771))
      return EXT_RETURN_NOT_SENT;
  } else {
    if (((((s->client_version) == 256) ? 65280 : (s->client_version)) > (((65277) == 256) ? 65280 : (65277))) || (s->ssl.method->version != 131071 && ((((s->version) == 256) ? 65280 : (s->version)) > (((65277) == 256) ? 65280 : (65277)))))
      return EXT_RETURN_NOT_SENT;
  }
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  salglen = tls12_get_psigalgs(s, 1, &salg);
  if (!WPACKET_put_bytes__((pkt), (13), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !tls12_copy_sigalgs(s, pkt, salg, salglen)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 479, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if ((s->options & ((uint64_t)1 << (uint64_t)41)) && !s->server) {
    if (!WPACKET_put_bytes__((pkt), (ossl_grease_value(s, 5)), 2)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 486, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
  }
  if (!WPACKET_close(pkt) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 492, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_status_request(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  int i;
  if (x != ((void *)0))
    return EXT_RETURN_NOT_SENT;
  if (s->ext.status_type != 1)
    return EXT_RETURN_NOT_SENT;
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (5), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (1), 1) || !WPACKET_start_sub_packet_len__((pkt), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 522, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OCSP_RESPID_sk_type(s->ext.ocsp.ids)); i++) {
    unsigned char * idbytes;
    OCSP_RESPID * id = ((OCSP_RESPID *)OPENSSL_sk_value(ossl_check_const_OCSP_RESPID_sk_type(s->ext.ocsp.ids), (i)));
    int idlen = i2d_OCSP_RESPID(id, ((void *)0));
    if (idlen <= 0 || !WPACKET_sub_allocate_bytes__((pkt), (idlen), (&idbytes), 2) || i2d_OCSP_RESPID(id, &idbytes) != idlen) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 534, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
  }
  if (!WPACKET_close(pkt) || !WPACKET_start_sub_packet_len__((pkt), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 540, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (s->ext.ocsp.exts) {
    unsigned char * extbytes;
    int extlen = i2d_X509_EXTENSIONS(s->ext.ocsp.exts, ((void *)0));
    if (extlen < 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 548, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    if (!WPACKET_allocate_bytes(pkt, extlen, &extbytes) || i2d_X509_EXTENSIONS(s->ext.ocsp.exts, &extbytes) != extlen) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 554, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
  }
  if (!WPACKET_close(pkt) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 559, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_npn(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (((s)->ssl.ctx)->ext.npn_select_cb == ((void *)0) || !((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0))
    return EXT_RETURN_NOT_SENT;
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (13172), 2) || !WPACKET_put_bytes__((pkt), (0), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 585, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_alpn(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  unsigned char * aval = s->ext.alpn;
  size_t alen = s->ext.alpn_len;
  s->s3.alpn_sent = 0;
  if (!((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0))
    return EXT_RETURN_NOT_SENT;
  if (s->ext.ech.ch_depth == 1 && s->ext.alpn == ((void *)0))
    return EXT_RETURN_NOT_SENT;
  if (s->ext.ech.ch_depth == 0 && s->ext.alpn == ((void *)0) && s->ext.ech.alpn_outer == ((void *)0))
    return EXT_RETURN_NOT_SENT;
  if (s->ext.ech.ch_depth == 0 && s->ext.ech.alpn_outer != ((void *)0)) {
    aval = s->ext.ech.alpn_outer;
    alen = s->ext.ech.alpn_outer_len;
  }
  if (aval == ((void *)0))
    return EXT_RETURN_NOT_SENT;
  if (!WPACKET_put_bytes__((pkt), (16), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_sub_memcpy__((pkt), (aval), (alen), 2) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 633, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  s->s3.alpn_sent = 1;
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_use_srtp(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  SSL * ssl = (&(s)->ssl);
  struct stack_st_SRTP_PROTECTION_PROFILE * clnt = SSL_get_srtp_profiles(ssl);
  int i;
  int end;
  if (clnt == ((void *)0))
    return EXT_RETURN_NOT_SENT;
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (14), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_start_sub_packet_len__((pkt), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 660, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  end = OPENSSL_sk_num(ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type(clnt));
  for (i = 0; i < end; i++) {
    const SRTP_PROTECTION_PROFILE * prof = ((SRTP_PROTECTION_PROFILE *)OPENSSL_sk_value(ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type(clnt), (i)));
    if (prof == ((void *)0) || !WPACKET_put_bytes__((pkt), (prof->id), 2)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 669, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
  }
  if (!WPACKET_close(pkt) || !WPACKET_put_bytes__((pkt), (0), 1) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 677, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_etm(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (s->options & ((uint64_t)1 << (uint64_t)19))
    return EXT_RETURN_NOT_SENT;
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (22), 2) || !WPACKET_put_bytes__((pkt), (0), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 697, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_sct(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (s->ct_validation_callback == ((void *)0))
    return EXT_RETURN_NOT_SENT;
  if (x != ((void *)0))
    return EXT_RETURN_NOT_SENT;
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (18), 2) || !WPACKET_put_bytes__((pkt), (0), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 721, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_ems(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (s->options & ((uint64_t)1 << (uint64_t)0))
    return EXT_RETURN_NOT_SENT;
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (23), 2) || !WPACKET_put_bytes__((pkt), (0), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 741, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_supported_versions(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  int currv;
  int min_version;
  int max_version;
  int reason;
  const int isdtls = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8);
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  reason = ssl_get_min_max_version(s, &min_version, &max_version, ((void *)0));
  if (reason != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 758, __func__), ossl_statem_fatal)((s), (80), (reason), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (ssl_version_cmp(s, max_version, version1_3) < 0)
    return EXT_RETURN_NOT_SENT;
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (43), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_start_sub_packet_len__((pkt), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 774, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if ((s->options & ((uint64_t)1 << (uint64_t)41)) && !s->server) {
    if (!WPACKET_put_bytes__((pkt), (ossl_grease_value(s, 4)), 2)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 782, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
  }
  for (currv = max_version; ssl_version_cmp(s, currv, min_version) >= 0; isdtls ? currv++ : currv.-) {
    if (!WPACKET_put_bytes__((pkt), (currv), 2)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 789, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
  }
  if (!WPACKET_close(pkt) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 794, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_psk_kex_modes(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  int nodhe = s->options & ((uint64_t)1 << (uint64_t)10);
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (45), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_start_sub_packet_len__((pkt), 1) || !WPACKET_put_bytes__((pkt), (1), 1) || (nodhe && !WPACKET_put_bytes__((pkt), (0), 1)) || !WPACKET_close(pkt) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 822, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  s->ext.psk_kex_mode = 2;
  if (nodhe)
    s->ext.psk_kex_mode |= 1;
  return EXT_RETURN_SENT;
}

c_fn static int add_key_share(SSL_CONNECTION * s, WPACKET * pkt, unsigned int group_id, size_t loop_num) {
  unsigned char * encoded_pubkey = ((void *)0);
  EVP_PKEY * key_share_key = ((void *)0);
  size_t encodedlen;
  if (loop_num < s->s3.tmp.num_ks_pkey) {
    if (!__builtin_expect(!!((s->hello_retry_request == SSL_HRR_PENDING || s->d1->hello_verify_request == SSL_HVR_RECEIVED) != 0), 1) || !__builtin_expect(!!((s->s3.tmp.ks_pkey[loop_num] != ((void *)0)) != 0), 1)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 845, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    key_share_key = s->s3.tmp.ks_pkey[loop_num];
  } else {
    key_share_key = ssl_generate_pkey_group(s, group_id);
    if (key_share_key == ((void *)0)) {
      return 0;
    }
  }
  encodedlen = EVP_PKEY_get1_encoded_public_key(key_share_key, &encoded_pubkey);
  if (encodedlen == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 865, __func__), ossl_statem_fatal)((s), (80), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!WPACKET_put_bytes__((pkt), (group_id), 2) || !WPACKET_sub_memcpy__((pkt), (encoded_pubkey), (encodedlen), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 872, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (loop_num == 0) {
    s->s3.tmp.pkey = key_share_key;
    s->s3.group_id = group_id;
  }
  s->s3.tmp.ks_pkey[loop_num] = key_share_key;
  s->s3.tmp.ks_group_id[loop_num] = group_id;
  if (loop_num >= s->s3.tmp.num_ks_pkey)
    s->s3.tmp.num_ks_pkey++;
  CRYPTO_free(encoded_pubkey, "ssl/statem/extensions_clnt.c", 887);
  return 1;
  err:
  if (key_share_key != s->s3.tmp.ks_pkey[loop_num])
    EVP_PKEY_free(key_share_key);
  CRYPTO_free(encoded_pubkey, "ssl/statem/extensions_clnt.c", 892);
  return 0;
}

c_fn EXT_RETURN tls_construct_ctos_key_share(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  size_t i;
  size_t num_groups = 0;
  const uint16_t * pgroups = ((void *)0);
  uint16_t group_id = 0;
  int add_only_one = 0;
  size_t valid_keyshare = 0;
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (51), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_start_sub_packet_len__((pkt), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 918, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if ((s->options & ((uint64_t)1 << (uint64_t)41)) && !s->server && !(s->hello_retry_request == SSL_HRR_PENDING && s->s3.group_id != 0 && s->s3.tmp.pkey == ((void *)0))) {
    uint16_t grease_group = ossl_grease_value(s, 1);
    if (!WPACKET_put_bytes__((pkt), (grease_group), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (0), 1) || !WPACKET_close(pkt)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 936, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
  }
  tls1_get_requested_keyshare_groups(s, &pgroups, &num_groups);
  if (num_groups == 1 && pgroups[0] == 0) {
    tls1_get_supported_groups(s, &pgroups, &num_groups);
    add_only_one = 1;
  }
  if (num_groups == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 949, __func__), ossl_statem_fatal)((s), (80), (101), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (s->s3.group_id != 0 && s->s3.tmp.pkey == ((void *)0)) {
    group_id = s->s3.group_id;
    s->s3.tmp.num_ks_pkey = 0;
    if (!add_key_share(s, pkt, group_id, 0)) {
      return EXT_RETURN_FAIL;
    }
    valid_keyshare++;
  } else {
    if (s->ext.supportedgroups == ((void *)0))
      add_only_one = 1;
    for (i = 0; i < num_groups; i++) {
      const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
      if (!tls_group_allowed(s, pgroups[i], (4 | (2 << 16))))
        continue;
      if (!tls_valid_group(s, pgroups[i], version1_3, version1_3, ((void *)0), ((void *)0)))
        continue;
      group_id = pgroups[i];
      if (group_id == 0) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 982, __func__), ossl_statem_fatal)((s), (80), (101), ((void *)0));
        return EXT_RETURN_FAIL;
      }
      if (!add_key_share(s, pkt, group_id, valid_keyshare)) {
        return EXT_RETURN_FAIL;
      }
      valid_keyshare++;
      if (add_only_one)
        break;
    }
  }
  if (valid_keyshare == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 997, __func__), ossl_statem_fatal)((s), (80), (101), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (s->ext.ech.ch_depth == 1 && ossl_ech_stash_keyshares(s) != 1) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1004, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (!WPACKET_close(pkt) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1010, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_cookie(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  EXT_RETURN ret = EXT_RETURN_FAIL;
  if (s->ext.tls13_cookie_len == 0)
    return EXT_RETURN_NOT_SENT;
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (44), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_sub_memcpy__((pkt), (s->ext.tls13_cookie), (s->ext.tls13_cookie_len), 2) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1038, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto end;
  }
  ret = EXT_RETURN_SENT;
  end:
  CRYPTO_free(s->ext.tls13_cookie, "ssl/statem/extensions_clnt.c", 1044);
  s->ext.tls13_cookie = ((void *)0);
  s->ext.tls13_cookie_len = 0;
  return ret;
}

c_fn static int tls13_check_tick_lifetime_hint(SSL_CONNECTION * s) {
  OSSL_TIME t;
  uint32_t agesec;
  unsigned long lifetime;
  if (s->ext.tick_age_checked)
    return s->ext.tick_age_ok;
  s->ext.tick_age_ok = 1;
  t = ossl_time_subtract(ossl_time_now(), s->session->time);
  agesec = (uint32_t)(ossl_time2ticks(t) / ((uint64_t)1000000000));
  if (agesec > 0)
    agesec.-;
  s->ext.tick_age_ms = agesec * (uint32_t)1000;
  lifetime = s->session->ext.tick_lifetime_hint;
  if (lifetime > 604800)
    lifetime = 604800;
  if (lifetime == 0 || ossl_time_compare(t, ossl_ticks2time((lifetime) * ((uint64_t)1000000000))) > 0)
    s->ext.tick_age_ok = 0;
  else
    if (agesec != 0 && s->ext.tick_age_ms / (uint32_t)1000 != agesec)
      s->ext.tick_age_ok = 0;
  s->ext.tick_age_checked = 1;
  return s->ext.tick_age_ok;
}

c_fn static int tls13_digest_offered(SSL_CONNECTION * s, const SSL_CIPHER * cipher) {
  struct stack_st_SSL_CIPHER * ciphers;
  int i;
  int n;
  int want;
  if (cipher == ((void *)0) || cipher->min_tls <= 771)
    return 0;
  want = ssl_cipher_get_handshake_digest_nid(cipher);
  if (want == 0)
    return 0;
  ciphers = ssl_get_ciphers_by_id(s);
  n = OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(ciphers));
  for (i = 0; i < n; i++) {
    const SSL_CIPHER * c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(ciphers), (i)));
    if (c->min_tls > 771 && ssl_cipher_get_handshake_digest_nid(c) == want && !ssl_cipher_disabled(s, c, (1 | (1 << 16))))
      return 1;
  }
  return 0;
}

c_fn static int tls13_check_resumption_psk(SSL_CONNECTION * s, const EVP_MD * handmd) {
  SSL_CTX * sctx = ((s)->ssl.ctx);
  const EVP_MD * mdres;
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  if (s->session == ((void *)0) || s->session->ssl_version != version1_3 || s->session->ext.ticklen == 0 || s->session->cipher == ((void *)0))
    return 0;
  mdres = ssl_md(sctx, s->session->cipher->algorithm2);
  if (mdres == ((void *)0))
    return 0;
  if (s->hello_retry_request == SSL_HRR_PENDING && mdres != handmd)
    return 0;
  if (!tls13_digest_offered(s, s->session->cipher))
    return 0;
  if (tls13_check_tick_lifetime_hint(s) == 0)
    return 0;
  return 1;
}

c_fn static int tls13_early_cipher_offered(SSL_CONNECTION * s, const SSL_SESSION * sess) {
  const SSL_CIPHER * c = sess->cipher;
  return c != ((void *)0) && !ssl_cipher_disabled(s, c, (1 | (1 << 16))) && OPENSSL_sk_find(ossl_check_SSL_CIPHER_sk_type(ssl_get_ciphers_by_id(s)), ossl_check_SSL_CIPHER_type(c)) >= 0;
}

c_fn static int tls13_early_alpn_offered(SSL_CONNECTION * s, const SSL_SESSION * sess) {
  PACKET prots;
  PACKET alpnpkt;
  if (sess->ext.alpn_selected == ((void *)0))
    return 1;
  if (s->ext.alpn == ((void *)0) || !PACKET_buf_init(&prots, s->ext.alpn, s->ext.alpn_len))
    return 0;
  while (PACKET_get_length_prefixed_1(&prots, &alpnpkt)) {
    if (PACKET_equal(&alpnpkt, sess->ext.alpn_selected, sess->ext.alpn_selected_len))
      return 1;
  }
  return 0;
}

c_fn EXT_RETURN tls_construct_ctos_early_data(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  char identity[257];
  const unsigned char * id = ((void *)0);
  size_t idlen = 0;
  SSL_SESSION * psksess = ((void *)0);
  SSL_SESSION * edsess = ((void *)0);
  const EVP_MD * handmd = ((void *)0);
  SSL * ussl = ((s)->user_ssl);
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  s->ext.tick_age_checked = 0;
  if (s->ext.ech.es != ((void *)0) && s->ext.ech.ch_depth == 0) {
    if (s->ext.early_data == 1 && s->ext.early_data_ok == 1) {
      if (!WPACKET_put_bytes__((pkt), (42), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_close(pkt)) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1259, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return EXT_RETURN_FAIL;
      }
      return EXT_RETURN_SENT;
    } else {
      return EXT_RETURN_NOT_SENT;
    }
  }
  s->ext.early_secret_derived = 0;
  if (s->hello_retry_request == SSL_HRR_PENDING)
    handmd = ssl_handshake_md(s);
  if (s->psk_use_session_cb != ((void *)0) && (!s->psk_use_session_cb(ussl, handmd, &id, &idlen, &psksess) || (psksess != ((void *)0) && (psksess->ssl_version != version1_3 || psksess->master_key_length == 0)))) {
    SSL_SESSION_free(psksess);
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1285, __func__), ossl_statem_fatal)((s), (80), (219), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (psksess == ((void *)0) && s->psk_client_callback != ((void *)0)) {
    unsigned char psk[512];
    size_t psklen = 0;
    memset(identity, 0, (sizeof((identity))));
    psklen = s->psk_client_callback(ussl, ((void *)0), identity, (sizeof((identity))) - 1, psk, (sizeof((psk))));
    if (psklen > 512) {
      OPENSSL_cleanse(psk, (sizeof((psk))));
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1301, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    if (psklen > 0) {
      const unsigned char tls13_aes128gcmsha256_id[2] = { 19, 1 };
      const SSL_CIPHER * cipher;
      idlen = strlen(identity);
      if (idlen > 256) {
        OPENSSL_cleanse(psk, (sizeof((psk))));
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1311, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return EXT_RETURN_FAIL;
      }
      id = (unsigned char *)identity;
      cipher = SSL_CIPHER_find((&(s)->ssl), tls13_aes128gcmsha256_id);
      if (cipher == ((void *)0)) {
        OPENSSL_cleanse(psk, (sizeof((psk))));
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1324, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return EXT_RETURN_FAIL;
      }
      psksess = SSL_SESSION_new();
      if (psksess == ((void *)0) || !SSL_SESSION_set1_master_key(psksess, psk, psklen) || !SSL_SESSION_set_cipher(psksess, cipher) || !SSL_SESSION_set_protocol_version(psksess, version1_3)) {
        SSL_SESSION_free(psksess);
        OPENSSL_cleanse(psk, (sizeof((psk))));
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1336, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return EXT_RETURN_FAIL;
      }
      OPENSSL_cleanse(psk, psklen);
    }
  }
  if (psksess != ((void *)0) && !tls13_digest_offered(s, psksess->cipher)) {
    SSL_SESSION_free(psksess);
    psksess = ((void *)0);
  }
  SSL_SESSION_free(s->psksession);
  s->psksession = psksess;
  if (psksess != ((void *)0)) {
    CRYPTO_free(s->psksession_id, "ssl/statem/extensions_clnt.c", 1358);
    s->psksession_id = CRYPTO_memdup((id), idlen, "ssl/statem/extensions_clnt.c", 1359);
    if (s->psksession_id == ((void *)0)) {
      s->psksession_id_len = 0;
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1362, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    s->psksession_id_len = idlen;
  }
  s->ext.psk_resumption_offered = tls13_check_resumption_psk(s, handmd);
  edsess = s->ext.psk_resumption_offered ? s->session : psksess;
  if (s->early_data_state != SSL_EARLY_DATA_CONNECTING || edsess == ((void *)0) || edsess->ext.max_early_data == 0 || !tls13_early_cipher_offered(s, edsess) || !tls13_early_alpn_offered(s, edsess)) {
    s->max_early_data = 0;
    if (s->early_data_state == SSL_EARLY_DATA_CONNECTING) {
      s->ext.early_data_suppressed = 1;
      s->ext.early_data = 1;
    }
    s->early_data_state = SSL_EARLY_DATA_NONE;
    return EXT_RETURN_NOT_SENT;
  }
  s->max_early_data = edsess->ext.max_early_data;
  SSL_SESSION_free(s->ext.early_data_session);
  s->ext.early_data_session = edsess;
  if (!SSL_SESSION_up_ref(edsess)) {
    s->ext.early_data_session = ((void *)0);
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1427, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (edsess->ext.hostname != ((void *)0)) {
    if (s->ext.hostname == ((void *)0) || (s->ext.hostname != ((void *)0) && strcmp(s->ext.hostname, edsess->ext.hostname) != 0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1436, __func__), ossl_statem_fatal)((s), (80), (231), ((void *)0));
      return EXT_RETURN_FAIL;
    }
  }
  if (!WPACKET_put_bytes__((pkt), (42), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1444, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  s->ext.early_data = 1;
  s->ext.early_data_ok = 1;
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_psk(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  uint32_t agems = 0;
  size_t binderoffset;
  size_t msglen;
  size_t resbinder_end_offset = 0;
  size_t pskbinder_end_offset = 0;
  int reshashsize = 0;
  int pskhashsize = 0;
  unsigned char * resbinder = ((void *)0);
  unsigned char * pskbinder = ((void *)0);
  unsigned char * msgstart = ((void *)0);
  const EVP_MD * handmd = ((void *)0);
  const EVP_MD * mdres = ((void *)0);
  const EVP_MD * mdpsk = ((void *)0);
  int dores = 0;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  s->ext.tick_identity = 0;
  if (s->session->ssl_version != version1_3 || (s->session->ext.ticklen == 0 && s->psksession == ((void *)0)))
    return EXT_RETURN_NOT_SENT;
  if (s->hello_retry_request == SSL_HRR_PENDING && (s->ext.extflags[TLSEXT_IDX_psk] & 2) == 0)
    return EXT_RETURN_NOT_SENT;
  if (s->hello_retry_request == SSL_HRR_PENDING)
    handmd = ssl_handshake_md(s);
  if (s->session->ext.ticklen != 0) {
    if (s->session->cipher == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1505, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    mdres = ssl_md(sctx, s->session->cipher->algorithm2);
    if (mdres == ((void *)0)) {
      goto dopsksess;
    }
    if (s->hello_retry_request == SSL_HRR_PENDING && mdres != handmd) {
      goto dopsksess;
    }
    if (s->ext.ech.es != ((void *)0) && s->ext.ech.ch_depth == 0) {
      s->ext.tick_identity = s->ext.ech.tick_identity;
      dores = (s->ext.tick_identity > 0);
      goto dopsksess;
    }
    if (!s->ext.psk_resumption_offered)
      goto dopsksess;
    if (tls13_check_tick_lifetime_hint(s) == 0)
      goto dopsksess;
    agems = s->ext.tick_age_ms;
    agems += s->session->ext.tick_age_add;
    reshashsize = EVP_MD_get_size(mdres);
    if (reshashsize <= 0)
      goto dopsksess;
    s->ext.tick_identity++;
    if (s->ext.ech.es != ((void *)0) && s->ext.ech.ch_depth == 1)
      s->ext.ech.tick_identity = s->ext.tick_identity;
    dores = 1;
  }
  dopsksess:
  if (!dores && s->psksession == ((void *)0))
    return EXT_RETURN_NOT_SENT;
  if (s->psksession != ((void *)0)) {
    mdpsk = ssl_md(sctx, s->psksession->cipher->algorithm2);
    if (mdpsk == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1581, __func__), ossl_statem_fatal)((s), (80), (219), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    if (s->hello_retry_request == SSL_HRR_PENDING && mdpsk != handmd) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1590, __func__), ossl_statem_fatal)((s), (80), (219), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    pskhashsize = EVP_MD_get_size(mdpsk);
    if (pskhashsize <= 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1596, __func__), ossl_statem_fatal)((s), (80), (219), ((void *)0));
      return EXT_RETURN_FAIL;
    }
  }
  if (!WPACKET_put_bytes__((pkt), (41), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_start_sub_packet_len__((pkt), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1605, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  if (s->ext.ech.es != ((void *)0) && s->ext.ech.ch_depth == 0) {
    unsigned char * rndbuf = ((void *)0);
    unsigned char * rndbufp = ((void *)0);
    size_t totalrndsize = 0;
    totalrndsize = s->session->ext.ticklen + (sizeof((agems))) + s->psksession_id_len + reshashsize + pskhashsize;
    rndbuf = CRYPTO_malloc(totalrndsize, "ssl/statem/extensions_clnt.c", 1625);
    if (rndbuf == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1627, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    if (RAND_bytes_ex(sctx->libctx, rndbuf, totalrndsize, 0) <= 0) {
      CRYPTO_free(rndbuf, "ssl/statem/extensions_clnt.c", 1632);
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1633, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    rndbufp = rndbuf;
    memcpy(&agems, rndbufp, (sizeof((agems))));
    rndbufp += (sizeof((agems)));
    if (dores != 0) {
      if (!WPACKET_sub_memcpy__((pkt), (rndbufp), (s->session->ext.ticklen), 2) || !WPACKET_put_bytes__((pkt), (agems), 4)) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1644, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        CRYPTO_free(rndbuf, "ssl/statem/extensions_clnt.c", 1645);
        return EXT_RETURN_FAIL;
      }
      rndbufp += s->session->ext.ticklen;
    }
    if (s->psksession != ((void *)0)) {
      if (!WPACKET_sub_memcpy__((pkt), (rndbufp), (s->psksession_id_len), 2) || !WPACKET_put_bytes__((pkt), (0), 4)) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1653, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        CRYPTO_free(rndbuf, "ssl/statem/extensions_clnt.c", 1654);
        return EXT_RETURN_FAIL;
      }
      rndbufp += s->psksession_id_len;
    }
    if (!WPACKET_close(pkt) || !WPACKET_start_sub_packet_len__((pkt), 2) || (dores == 1 && !WPACKET_sub_memcpy__((pkt), (rndbufp), (reshashsize), 1)) || (s->psksession != ((void *)0) && !WPACKET_sub_memcpy__((pkt), (rndbufp), (pskhashsize), 1)) || !WPACKET_close(pkt) || !WPACKET_close(pkt)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1667, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      CRYPTO_free(rndbuf, "ssl/statem/extensions_clnt.c", 1668);
      return EXT_RETURN_FAIL;
    }
    CRYPTO_free(rndbuf, "ssl/statem/extensions_clnt.c", 1671);
    return EXT_RETURN_SENT;
  }
  if (dores) {
    if (!WPACKET_sub_memcpy__((pkt), (s->session->ext.tick), (s->session->ext.ticklen), 2) || !WPACKET_put_bytes__((pkt), (agems), 4)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1679, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
  }
  if (s->psksession != ((void *)0)) {
    if (!WPACKET_sub_memcpy__((pkt), (s->psksession_id), (s->psksession_id_len), 2) || !WPACKET_put_bytes__((pkt), (0), 4)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1688, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    s->ext.tick_identity++;
  }
  if (!WPACKET_close(pkt) || !WPACKET_get_total_written(pkt, &binderoffset) || !WPACKET_start_sub_packet_len__((pkt), 2) || (dores && (!WPACKET_sub_allocate_bytes__((pkt), (reshashsize), (((void *)0)), 1) || !WPACKET_get_total_written(pkt, &resbinder_end_offset))) || (s->psksession != ((void *)0) && (!WPACKET_sub_allocate_bytes__((pkt), (pskhashsize), (((void *)0)), 1) || !WPACKET_get_total_written(pkt, &pskbinder_end_offset))) || !WPACKET_close(pkt) || !WPACKET_close(pkt) || !WPACKET_get_total_written(pkt, &msglen) || !WPACKET_fill_lengths(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1711, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  msgstart = WPACKET_get_curr(pkt) - msglen;
  if (dores)
    resbinder = msgstart + resbinder_end_offset - reshashsize;
  if (s->psksession != ((void *)0))
    pskbinder = msgstart + pskbinder_end_offset - pskhashsize;
  if (dores && tls_psk_do_binder(s, mdres, msgstart, binderoffset, ((void *)0), resbinder, s->session, 1, 0) != 1) {
    return EXT_RETURN_FAIL;
  }
  if (s->psksession != ((void *)0) && tls_psk_do_binder(s, mdpsk, msgstart, binderoffset, ((void *)0), pskbinder, s->psksession, 1, 1) != 1) {
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_post_handshake_auth(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (!s->pha_enabled)
    return EXT_RETURN_NOT_SENT;
  if (context == 128 && !s->server && s->ext.ech.es != ((void *)0) && s->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(s, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (49), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1757, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  s->post_handshake_auth = SSL_PHA_EXT_SENT;
  return EXT_RETURN_SENT;
}

c_fn int tls_parse_stoc_renegotiate(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  size_t expected_len = s->s3.previous_client_finished_len + s->s3.previous_server_finished_len;
  size_t ilen;
  const unsigned char * data;
  if (!__builtin_expect(!!((expected_len == 0 || s->s3.previous_client_finished_len != 0) != 0), 1) || !__builtin_expect(!!((expected_len == 0 || s->s3.previous_server_finished_len != 0) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1786, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!PACKET_get_1_len(pkt, &ilen)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1792, __func__), ossl_statem_fatal)((s), (50), (336), ((void *)0));
    return 0;
  }
  if (PACKET_remaining(pkt) != ilen) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1798, __func__), ossl_statem_fatal)((s), (50), (336), ((void *)0));
    return 0;
  }
  if (ilen != expected_len) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1804, __func__), ossl_statem_fatal)((s), (47), (337), ((void *)0));
    return 0;
  }
  if (!PACKET_get_bytes(pkt, &data, s->s3.previous_client_finished_len) || memcmp(data, s->s3.previous_client_finished, s->s3.previous_client_finished_len) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1812, __func__), ossl_statem_fatal)((s), (47), (337), ((void *)0));
    return 0;
  }
  if (!PACKET_get_bytes(pkt, &data, s->s3.previous_server_finished_len) || memcmp(data, s->s3.previous_server_finished, s->s3.previous_server_finished_len) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1820, __func__), ossl_statem_fatal)((s), (47), (337), ((void *)0));
    return 0;
  }
  s->s3.send_connection_binding = 1;
  return 1;
}

c_fn int tls_parse_stoc_maxfragmentlen(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  unsigned int value;
  if (PACKET_remaining(pkt) != 1 || !PACKET_get_1(pkt, &value)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1836, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if (!(((value) >= 1) && ((value) <= 4))) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1843, __func__), ossl_statem_fatal)((s), (47), (232), ((void *)0));
    return 0;
  }
  if (value != s->ext.max_fragment_len_mode) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1855, __func__), ossl_statem_fatal)((s), (47), (232), ((void *)0));
    return 0;
  }
  s->session->ext.max_fragment_len_mode = value;
  return 1;
}

c_fn int tls_parse_stoc_server_name(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  char * eff_sni = s->ext.hostname;
  if (s->ext.ech.es != ((void *)0) && s->ext.ech.success == 0)
    eff_sni = s->ext.ech.outer_hostname;
  if (eff_sni == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1880, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (PACKET_remaining(pkt) > 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1884, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if (!s->hit) {
    if (s->session->ext.hostname != ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1889, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    s->session->ext.hostname = CRYPTO_strdup(eff_sni, "ssl/statem/extensions_clnt.c", 1892);
    if (s->session->ext.hostname == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1894, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn int tls_parse_stoc_session_ticket(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  SSL * ssl = ((s)->user_ssl);
  if (s->ext.session_ticket_cb != ((void *)0) && !s->ext.session_ticket_cb(ssl, PACKET_data(pkt), (int)PACKET_remaining(pkt), s->ext.session_ticket_cb_arg)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1908, __func__), ossl_statem_fatal)((s), (40), (110), ((void *)0));
    return 0;
  }
  if (!tls_use_ticket(s)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1913, __func__), ossl_statem_fatal)((s), (110), (110), ((void *)0));
    return 0;
  }
  if (PACKET_remaining(pkt) > 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1917, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  s->ext.ticket_expected = 1;
  return 1;
}

c_fn int tls_parse_stoc_status_request(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (context == 16384) {
    return 1;
  }
  if (s->ext.status_type != 1) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1941, __func__), ossl_statem_fatal)((s), (110), (110), ((void *)0));
    return 0;
  }
  if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && PACKET_remaining(pkt) > 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1945, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    return tls_process_cert_status_body(s, chainidx, pkt);
  }
  s->ext.status_expected = 1;
  return 1;
}

c_fn int tls_parse_stoc_sct(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (context == 16384) {
    return 1;
  }
  if (s->ct_validation_callback != ((void *)0)) {
    size_t size = PACKET_remaining(pkt);
    CRYPTO_free(s->ext.scts, "ssl/statem/extensions_clnt.c", 1979);
    s->ext.scts = ((void *)0);
    s->ext.scts_len = (uint16_t)size;
    if (size > 0) {
      s->ext.scts = CRYPTO_malloc(size, "ssl/statem/extensions_clnt.c", 1984);
      if (s->ext.scts == ((void *)0)) {
        s->ext.scts_len = 0;
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1987, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
        return 0;
      }
      if (!PACKET_copy_bytes(pkt, s->ext.scts, size)) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 1991, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
    }
  } else {
    ENDPOINT role = (context & 256) != 0 ? ENDPOINT_CLIENT : ENDPOINT_BOTH;
    if (custom_ext_find(&s->cert->custext, role, 18, ((void *)0)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2008, __func__), ossl_statem_fatal)((s), (110), (110), ((void *)0));
      return 0;
    }
    if (!custom_ext_parse(s, context, 18, PACKET_data(pkt), PACKET_remaining(pkt), x, chainidx)) {
      return 0;
    }
  }
  return 1;
}

c_fn static int ssl_next_proto_validate(SSL_CONNECTION * s, PACKET * pkt) {
  PACKET tmp_protocol;
  while (PACKET_remaining(pkt)) {
    if (!PACKET_get_length_prefixed_1(pkt, &tmp_protocol) || PACKET_remaining(&tmp_protocol) == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2038, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn int tls_parse_stoc_npn(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  unsigned char * selected;
  unsigned char selected_len;
  PACKET tmppkt;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (!((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0))
    return 1;
  if (sctx->ext.npn_select_cb == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2060, __func__), ossl_statem_fatal)((s), (110), (110), ((void *)0));
    return 0;
  }
  tmppkt = *pkt;
  if (!ssl_next_proto_validate(s, &tmppkt)) {
    return 0;
  }
  if (sctx->ext.npn_select_cb(((s)->user_ssl), &selected, &selected_len, PACKET_data(pkt), (unsigned int)PACKET_remaining(pkt), sctx->ext.npn_select_cb_arg) != 0 || selected_len == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2076, __func__), ossl_statem_fatal)((s), (40), (110), ((void *)0));
    return 0;
  }
  CRYPTO_free(s->ext.npn, "ssl/statem/extensions_clnt.c", 2084);
  s->ext.npn = CRYPTO_malloc(selected_len, "ssl/statem/extensions_clnt.c", 2085);
  if (s->ext.npn == ((void *)0)) {
    s->ext.npn_len = 0;
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2088, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  memcpy(s->ext.npn, selected, selected_len);
  s->ext.npn_len = selected_len;
  s->s3.npn_seen = 1;
  return 1;
}

c_fn int tls_parse_stoc_alpn(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  size_t len;
  PACKET confpkt;
  PACKET protpkt;
  int valid = 0;
  size_t eff_alpn_len = 0;
  unsigned char * eff_alpn = ((void *)0);
  if (!s->s3.alpn_sent) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2111, __func__), ossl_statem_fatal)((s), (110), (110), ((void *)0));
    return 0;
  }
  if (!PACKET_get_net_2_len(pkt, &len) || PACKET_remaining(pkt) != len || !PACKET_get_1_len(pkt, &len) || PACKET_remaining(pkt) != len) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2123, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  eff_alpn = s->ext.alpn;
  eff_alpn_len = s->ext.alpn_len;
  if (s->ext.ech.es != ((void *)0) && s->ext.ech.success == 0 && s->ext.ech.alpn_outer != ((void *)0)) {
    eff_alpn = s->ext.ech.alpn_outer;
    eff_alpn_len = s->ext.ech.alpn_outer_len;
  }
  if (!PACKET_buf_init(&confpkt, eff_alpn, eff_alpn_len)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2142, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  while (PACKET_get_length_prefixed_1(&confpkt, &protpkt)) {
    if (PACKET_remaining(&protpkt) != len)
      continue;
    if (memcmp(PACKET_data(pkt), PACKET_data(&protpkt), len) == 0) {
      valid = 1;
      break;
    }
  }
  if (!valid) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2157, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  CRYPTO_free(s->s3.alpn_selected, "ssl/statem/extensions_clnt.c", 2161);
  s->s3.alpn_selected = CRYPTO_malloc(len, "ssl/statem/extensions_clnt.c", 2162);
  if (s->s3.alpn_selected == ((void *)0)) {
    s->s3.alpn_selected_len = 0;
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2165, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!PACKET_copy_bytes(pkt, s->s3.alpn_selected, len)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2169, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  s->s3.alpn_selected_len = len;
  if (s->session->ext.alpn_selected == ((void *)0) || s->session->ext.alpn_selected_len != len || memcmp(s->session->ext.alpn_selected, s->s3.alpn_selected, len) != 0) {
    s->ext.early_data_ok = 0;
  }
  if (!s->hit) {
    if (!__builtin_expect(!!((s->session->ext.alpn_selected == ((void *)0)) != 0), 1)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2187, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    s->session->ext.alpn_selected = CRYPTO_memdup((s->s3.alpn_selected), s->s3.alpn_selected_len, "ssl/statem/extensions_clnt.c", 2190);
    if (s->session->ext.alpn_selected == ((void *)0)) {
      s->session->ext.alpn_selected_len = 0;
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2193, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    s->session->ext.alpn_selected_len = s->s3.alpn_selected_len;
  }
  return 1;
}

c_fn int tls_parse_stoc_use_srtp(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  unsigned int id;
  unsigned int ct;
  unsigned int mki;
  int i;
  struct stack_st_SRTP_PROTECTION_PROFILE * clnt;
  SRTP_PROTECTION_PROFILE * prof;
  if (!PACKET_get_net_2(pkt, &ct) || ct != 2 || !PACKET_get_net_2(pkt, &id) || !PACKET_get_1(pkt, &mki) || PACKET_remaining(pkt) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2216, __func__), ossl_statem_fatal)((s), (50), (353), ((void *)0));
    return 0;
  }
  if (mki != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2222, __func__), ossl_statem_fatal)((s), (47), (352), ((void *)0));
    return 0;
  }
  clnt = SSL_get_srtp_profiles((&(s)->ssl));
  if (clnt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2229, __func__), ossl_statem_fatal)((s), (47), (359), ((void *)0));
    return 0;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type(clnt)); i++) {
    prof = ((SRTP_PROTECTION_PROFILE *)OPENSSL_sk_value(ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type(clnt), (i)));
    if (prof->id == id) {
      s->srtp_profile = prof;
      return 1;
    }
  }
  (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2247, __func__), ossl_statem_fatal)((s), (47), (353), ((void *)0));
  return 0;
}

c_fn int tls_parse_stoc_etm(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (!(s->options & ((uint64_t)1 << (uint64_t)19)) && s->s3.tmp.new_cipher->algorithm_mac != 64U && s->s3.tmp.new_cipher->algorithm_enc != (1U << 1) && s->s3.tmp.new_cipher->algorithm_enc != (1U << 8) && s->s3.tmp.new_cipher->algorithm_enc != (1U << 16) && s->s3.tmp.new_cipher->algorithm_enc != (1U << 20) && s->s3.tmp.new_cipher->algorithm_enc != (1U << 21))
    s->ext.use_etm = 1;
  return 1;
}

c_fn int tls_parse_stoc_ems(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (s->options & ((uint64_t)1 << (uint64_t)0))
    return 1;
  s->s3.flags |= 512;
  if (!s->hit)
    s->session->flags |= 1;
  return 1;
}

c_fn int tls_parse_stoc_supported_versions(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  unsigned int version;
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  if (!PACKET_get_net_2(pkt, &version) || PACKET_remaining(pkt) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2289, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  if ((int)version != version1_3) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2299, __func__), ossl_statem_fatal)((s), (47), (116), ((void *)0));
    return 0;
  }
  if (context == 2048)
    return 1;
  s->version = version;
  if (!ssl_set_record_protocol_version(s, version)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2310, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int tls_parse_stoc_key_share(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  unsigned int group_id;
  PACKET encoded_pt;
  EVP_PKEY * ckey = s->s3.tmp.pkey;
  EVP_PKEY * skey = ((void *)0);
  const TLS_GROUP_INFO * ginf = ((void *)0);
  uint16_t valid_ks_id = 0;
  size_t i;
  if (ckey == ((void *)0) || s->s3.peer_tmp != ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2331, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!PACKET_get_net_2(pkt, &group_id)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2337, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  if (ossl_is_grease_value(group_id)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2343, __func__), ossl_statem_fatal)((s), (47), (108), ((void *)0));
    return 0;
  }
  if ((context & 2048) != 0) {
    const uint16_t * pgroups = ((void *)0);
    size_t num_groups;
    const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
    if (PACKET_remaining(pkt) != 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2354, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      return 0;
    }
    for (i = 0; i < s->s3.tmp.num_ks_pkey; i++) {
      if (s->s3.tmp.ks_group_id[i] == group_id) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2364, __func__), ossl_statem_fatal)((s), (47), (108), ((void *)0));
        return 0;
      }
    }
    tls1_get_supported_groups(s, &pgroups, &num_groups);
    for (i = 0; i < num_groups; i++) {
      if (group_id == pgroups[i])
        break;
    }
    if (i >= num_groups || !tls_group_allowed(s, group_id, (4 | (2 << 16))) || !tls_valid_group(s, group_id, version1_3, version1_3, ((void *)0), ((void *)0))) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2379, __func__), ossl_statem_fatal)((s), (47), (108), ((void *)0));
      return 0;
    }
    s->s3.group_id = group_id;
    for (i = 0; i < s->s3.tmp.num_ks_pkey; i++) {
      if (s->s3.tmp.ks_pkey[i] != ((void *)0)) {
        EVP_PKEY_free(s->s3.tmp.ks_pkey[i]);
        s->s3.tmp.ks_pkey[i] = ((void *)0);
      }
    }
    s->s3.tmp.num_ks_pkey = 0;
    s->s3.tmp.pkey = ((void *)0);
    return 1;
  }
  for (i = 0; i < s->s3.tmp.num_ks_pkey; i++) {
    if (s->s3.tmp.ks_group_id[i] == group_id) {
      valid_ks_id = group_id;
      ckey = s->s3.tmp.ks_pkey[i];
      s->s3.group_id = group_id;
      s->s3.tmp.pkey = ckey;
      break;
    }
  }
  if (valid_ks_id == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2417, __func__), ossl_statem_fatal)((s), (47), (108), ((void *)0));
    return 0;
  }
  if (!s->hit) {
    s->session->kex_group = group_id;
  } else
    if (group_id != s->session->kex_group) {
      SSL_SESSION * new_sess;
      if ((new_sess = ssl_session_dup(s->session, 0)) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2435, __func__), ossl_statem_fatal)((s), (80), ((20 | (2 << 18L))), ((void *)0));
        return 0;
      }
      SSL_SESSION_free(s->session);
      s->session = new_sess;
      s->session->kex_group = group_id;
    }
  if ((ginf = tls1_group_id_lookup(((s)->ssl.ctx), group_id)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2446, __func__), ossl_statem_fatal)((s), (47), (108), ((void *)0));
    return 0;
  }
  if (!PACKET_as_length_prefixed_2(pkt, &encoded_pt) || PACKET_remaining(&encoded_pt) == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2452, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  ;
  if (!ginf->is_kem) {
    skey = EVP_PKEY_new();
    if (skey == ((void *)0) || EVP_PKEY_copy_parameters(skey, ckey) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2463, __func__), ossl_statem_fatal)((s), (80), (296), ((void *)0));
      EVP_PKEY_free(skey);
      return 0;
    }
    if (tls13_set_encoded_pub_key(skey, PACKET_data(&encoded_pt), PACKET_remaining(&encoded_pt)) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2471, __func__), ossl_statem_fatal)((s), (47), (108), ((void *)0));
      EVP_PKEY_free(skey);
      return 0;
    }
    if (ssl_derive(s, ckey, skey, 1) == 0) {
      EVP_PKEY_free(skey);
      return 0;
    }
    s->s3.peer_tmp = skey;
  } else {
    const unsigned char * ct = PACKET_data(&encoded_pt);
    size_t ctlen = PACKET_remaining(&encoded_pt);
    if (ssl_decapsulate(s, ckey, ct, ctlen, 1) == 0) {
      return 0;
    }
  }
  s->s3.did_kex = 1;
  return 1;
}

c_fn int tls_parse_stoc_cookie(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  PACKET cookie;
  if (!PACKET_as_length_prefixed_2(pkt, &cookie) || PACKET_remaining(&cookie) == 0 || !PACKET_memdup(&cookie, &s->ext.tls13_cookie, &s->ext.tls13_cookie_len)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2507, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int tls_parse_stoc_early_data(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  if (context == 8192) {
    unsigned long max_early_data;
    if (!PACKET_get_net_4(pkt, &max_early_data) || PACKET_remaining(pkt) != 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2523, __func__), ossl_statem_fatal)((s), (50), (174), ((void *)0));
      return 0;
    }
    s->session->ext.max_early_data = max_early_data;
    if ((((s)->s3.flags & 8192) != 0) && max_early_data != 4294967295U) {
      s->session->ext.max_early_data = 1;
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2541, __func__), ossl_statem_fatal)((s), (47), (174), ((void *)0));
      return 0;
    }
    return 1;
  }
  if (PACKET_remaining(pkt) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2549, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if (!s->ext.early_data_ok || !s->hit) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2560, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
    return 0;
  }
  s->ext.early_data = 2;
  return 1;
}

c_fn int tls_parse_stoc_psk(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  SSL_SESSION * sesstmp;
  unsigned int identity;
  if (!PACKET_get_net_2(pkt, &identity) || PACKET_remaining(pkt) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2578, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  if (identity >= (unsigned int)s->ext.tick_identity) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2583, __func__), ossl_statem_fatal)((s), (47), (114), ((void *)0));
    return 0;
  }
  if (identity == 0 && (s->psksession == ((void *)0) || s->ext.tick_identity == 2)) {
    s->hit = 1;
    SSL_SESSION_free(s->psksession);
    s->psksession = ((void *)0);
    return 1;
  }
  if (s->psksession == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2601, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((s->early_data_state != SSL_EARLY_DATA_WRITE_RETRY && s->early_data_state != SSL_EARLY_DATA_FINISHED_WRITING) || s->ext.early_data_session != s->psksession)
    memcpy(s->early_secret, s->psksession->early_secret, 64);
  if ((sesstmp = ssl_session_dup(s->psksession, 0)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2620, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  SSL_SESSION_free(s->psksession);
  s->psksession = sesstmp;
  memcpy(s->psksession->sid_ctx, s->sid_ctx, s->sid_ctx_length);
  s->psksession->sid_ctx_length = s->sid_ctx_length;
  SSL_SESSION_free(s->session);
  s->session = s->psksession;
  s->psksession = ((void *)0);
  s->hit = 1;
  if (identity != 0)
    s->ext.early_data_ok = 0;
  return 1;
}

c_fn EXT_RETURN tls_construct_ctos_client_cert_type(SSL_CONNECTION * sc, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  sc->ext.client_cert_type_ctos = 0;
  if (sc->client_cert_type == ((void *)0))
    return EXT_RETURN_NOT_SENT;
  if (context == 128 && !sc->server && sc->ext.ech.es != ((void *)0) && sc->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(sc, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (19), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_sub_memcpy__((pkt), (sc->client_cert_type), (sc->client_cert_type_len), 1) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2661, __func__), ossl_statem_fatal)((sc), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  sc->ext.client_cert_type_ctos = 1;
  return EXT_RETURN_SENT;
}

c_fn int tls_parse_stoc_client_cert_type(SSL_CONNECTION * sc, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  unsigned int type;
  if (PACKET_remaining(pkt) != 1) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2675, __func__), ossl_statem_fatal)((sc), (50), (110), ((void *)0));
    return 0;
  }
  if (!PACKET_get_1(pkt, &type)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2679, __func__), ossl_statem_fatal)((sc), (50), (110), ((void *)0));
    return 0;
  }
  if (!__builtin_expect(!!((sc->ext.client_cert_type_ctos == 1) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2684, __func__), ossl_statem_fatal)((sc), (50), (110), ((void *)0));
    return 0;
  }
  if (sc->client_cert_type == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2689, __func__), ossl_statem_fatal)((sc), (50), (110), ((void *)0));
    return 0;
  }
  if (memchr(sc->client_cert_type, type, sc->client_cert_type_len) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2694, __func__), ossl_statem_fatal)((sc), (50), (384), ((void *)0));
    return 0;
  }
  sc->ext.client_cert_type = type;
  return 1;
}

c_fn EXT_RETURN tls_construct_ctos_server_cert_type(SSL_CONNECTION * sc, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  sc->ext.server_cert_type_ctos = 0;
  if (sc->server_cert_type == ((void *)0))
    return EXT_RETURN_NOT_SENT;
  if (context == 128 && !sc->server && sc->ext.ech.es != ((void *)0) && sc->ext.ech.grease == 0) {
    int ech_iosame_rv = ossl_ech_same_ext(sc, pkt);
    if (ech_iosame_rv == 0)
      return EXT_RETURN_FAIL;
    if (ech_iosame_rv == 1)
      return EXT_RETURN_SENT;
  }
  if (!WPACKET_put_bytes__((pkt), (20), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_sub_memcpy__((pkt), (sc->server_cert_type), (sc->server_cert_type_len), 1) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2716, __func__), ossl_statem_fatal)((sc), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  sc->ext.server_cert_type_ctos = 1;
  return EXT_RETURN_SENT;
}

c_fn int tls_parse_stoc_server_cert_type(SSL_CONNECTION * sc, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  unsigned int type;
  if (PACKET_remaining(pkt) != 1) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2730, __func__), ossl_statem_fatal)((sc), (50), (110), ((void *)0));
    return 0;
  }
  if (!PACKET_get_1(pkt, &type)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2734, __func__), ossl_statem_fatal)((sc), (50), (110), ((void *)0));
    return 0;
  }
  if (!__builtin_expect(!!((sc->ext.server_cert_type_ctos == 1) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2739, __func__), ossl_statem_fatal)((sc), (50), (110), ((void *)0));
    return 0;
  }
  if (sc->server_cert_type == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2744, __func__), ossl_statem_fatal)((sc), (50), (110), ((void *)0));
    return 0;
  }
  if (memchr(sc->server_cert_type, type, sc->server_cert_type_len) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2749, __func__), ossl_statem_fatal)((sc), (50), (384), ((void *)0));
    return 0;
  }
  sc->ext.server_cert_type = type;
  return 1;
}

c_fn EXT_RETURN tls_construct_ctos_ech(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  int rv = 0;
  int hpke_mode = 0;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  OSSL_ECHSTORE_ENTRY * ee = ((void *)0);
  OSSL_HPKE_SUITE hpke_suite = { 32, 1, 1 };
  unsigned char config_id_to_use = 0;
  unsigned char info[1508];
  unsigned char * encoded = ((void *)0);
  unsigned char * mypub = ((void *)0);
  size_t cipherlen = 0;
  size_t aad_len = 0;
  size_t lenclen = 0;
  size_t mypub_len = 0;
  size_t info_len = (1500 + 8);
  size_t clear_len = 0;
  size_t encoded_len = 0;
  int grease_opt_set = (s->ext.ech.attempted != 1 && ((s->ext.ech.grease == 1) || ((s->options & ((uint64_t)1 << (uint64_t)37)) != 0)));
  if (s->ext.ech.attempted_type != 65037 && grease_opt_set == 0)
    return EXT_RETURN_NOT_SENT;
  if (grease_opt_set == 1) {
    if (s->hello_retry_request == SSL_HRR_PENDING && s->ext.ech.sent != ((void *)0)) {
      if (WPACKET_memcpy(pkt, s->ext.ech.sent, s->ext.ech.sent_len) != 1) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2785, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return EXT_RETURN_FAIL;
      }
      return EXT_RETURN_SENT;
    }
    if (s->ext.ech.attempted_type == 65535)
      s->ext.ech.attempted_type = 65037;
    if (ossl_ech_send_grease(s, pkt) != 1) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2794, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    return EXT_RETURN_SENT;
  }
  if (s->ext.ech.ch_depth == 1) {
    if (!WPACKET_put_bytes__((pkt), (65037), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (1), 1) || !WPACKET_close(pkt)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2806, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return EXT_RETURN_FAIL;
    }
    return EXT_RETURN_SENT;
  }
  if (s->ext.ech.ch_depth != 0)
    return EXT_RETURN_NOT_SENT;
  if (ossl_ech_encode_inner(s, &encoded, &encoded_len) != 1) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2823, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  s->ext.ech.encoded_inner = encoded;
  s->ext.ech.encoded_inner_len = encoded_len;
  ossl_ech_pbuf("encoded inner CH", encoded, encoded_len);
  rv = ossl_ech_pick_matching_cfg(s, &ee, &hpke_suite);
  if (rv != 1 || ee == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2833, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  s->ext.ech.attempted_type = ee->version;
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "EAAE: selected: version: %4x, config %2x\x0a", ee->version, ee->config_id);
    }
  } while (0);
  config_id_to_use = ee->config_id;
  if ((s->options & ((uint64_t)1 << (uint64_t)39)) != 0) {
    int max_iters = 1000;
    int i = 0;
    while (config_id_to_use == ee->config_id) {
      if (i > 0) {
        do {
          BIO * trc_out = ((void *)0);
          if (0) {
            BIO_printf(trc_out, "EAAE: rejected random-config %02x\x0a", config_id_to_use);
          }
        } while (0);
      }
      if (RAND_bytes_ex(sctx->libctx, &config_id_to_use, 1, 0) <= 0) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2860, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
      if (i++ >= max_iters) {
        (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2864, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
    }
    ossl_ech_pbuf("EAAE: random config_id", &config_id_to_use, 1);
  }
  s->ext.ech.attempted_cid = config_id_to_use;
  ossl_ech_pbuf("EAAE: peer pub", ee->pub, ee->pub_len);
  ossl_ech_pbuf("EAAE: clear", encoded, encoded_len);
  ossl_ech_pbuf("EAAE: ECHConfig", ee->encoded, ee->encoded_len);
  clear_len = ossl_ech_calc_padding(s, ee, encoded_len);
  if (clear_len == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2889, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  lenclen = OSSL_HPKE_get_public_encap_size(hpke_suite);
  if (s->ext.ech.hpke_ctx == ((void *)0)) {
    if (ossl_ech_make_enc_info(ee->encoded, ee->encoded_len, info, &info_len) != 1) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2897, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    ossl_ech_pbuf("EAAE info", info, info_len);
    s->ext.ech.hpke_ctx = OSSL_HPKE_CTX_new(hpke_mode, hpke_suite, 0, sctx->libctx, sctx->propq);
    if (s->ext.ech.hpke_ctx == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2907, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    mypub = CRYPTO_malloc(lenclen, "ssl/statem/extensions_clnt.c", 2910);
    if (mypub == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2912, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    mypub_len = lenclen;
    rv = OSSL_HPKE_encap(s->ext.ech.hpke_ctx, mypub, &mypub_len, ee->pub, ee->pub_len, info, info_len);
    if (rv != 1) {
      CRYPTO_free(mypub, "ssl/statem/extensions_clnt.c", 2919);
      mypub = ((void *)0);
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2921, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    s->ext.ech.pub = mypub;
    s->ext.ech.pub_len = mypub_len;
  } else {
    mypub = s->ext.ech.pub;
    mypub_len = s->ext.ech.pub_len;
    if (mypub == ((void *)0) || mypub_len == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2930, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  }
  ossl_ech_pbuf("EAAE: mypub", mypub, mypub_len);
  WPACKET_get_total_written(pkt, &aad_len);
  ossl_ech_pbuf("EAAE pkt b4", WPACKET_get_curr(pkt) - aad_len, aad_len);
  cipherlen = OSSL_HPKE_get_ciphertext_size(hpke_suite, clear_len);
  if (cipherlen <= clear_len || cipherlen > 1500) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2941, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  s->ext.ech.clearlen = clear_len;
  s->ext.ech.cipherlen = cipherlen;
  if (!WPACKET_put_bytes__((pkt), (65037), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (0), 1) || !WPACKET_put_bytes__((pkt), (hpke_suite.kdf_id), 2) || !WPACKET_put_bytes__((pkt), (hpke_suite.aead_id), 2) || !WPACKET_put_bytes__((pkt), (config_id_to_use), 1) || (s->hello_retry_request == SSL_HRR_PENDING && !WPACKET_put_bytes__((pkt), (0), 2)) || (s->hello_retry_request != SSL_HRR_PENDING && !WPACKET_sub_memcpy__((pkt), (mypub), (mypub_len), 2)) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_get_total_written(pkt, &s->ext.ech.cipher_offset) || !WPACKET_memset(pkt, 0, cipherlen) || !WPACKET_close(pkt) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2961, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  s->ext.ech.cipher_offset -= 4;
  return EXT_RETURN_SENT;
  err:
  return EXT_RETURN_FAIL;
}

c_fn int tls_parse_stoc_ech(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  size_t rlen = 0;
  const unsigned char * rval = ((void *)0);
  unsigned char * srval = ((void *)0);
  PACKET rcfgs_pkt;
  if (context == 2048) {
    if (PACKET_remaining(pkt) != 8) {
      (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2986, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      return 0;
    }
    s->ext.ech.hrrsignal_p = (unsigned char *)PACKET_data(pkt);
    memcpy(s->ext.ech.hrrsignal, s->ext.ech.hrrsignal_p, 8);
    return 1;
  }
  if (!PACKET_get_length_prefixed_2(pkt, &rcfgs_pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 2996, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  rval = PACKET_data(&rcfgs_pkt);
  rlen = (unsigned int)PACKET_remaining(&rcfgs_pkt);
  CRYPTO_free(s->ext.ech.returned, "ssl/statem/extensions_clnt.c", 3001);
  s->ext.ech.returned = ((void *)0);
  srval = CRYPTO_malloc(rlen + 2, "ssl/statem/extensions_clnt.c", 3003);
  if (srval == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 3005, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  srval[0] = (rlen >> 8) & 255;
  srval[1] = rlen & 255;
  memcpy(srval + 2, rval, rlen);
  s->ext.ech.returned = srval;
  s->ext.ech.returned_len = rlen + 2;
  return 1;
}

c_fn EXT_RETURN tls_construct_ctos_grease1(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  uint16_t grease_type;
  if (!(s->options & ((uint64_t)1 << (uint64_t)41)) || s->server)
    return EXT_RETURN_NOT_SENT;
  grease_type = ossl_grease_value(s, 2);
  if (!WPACKET_put_bytes__((pkt), (grease_type), 2) || !WPACKET_put_bytes__((pkt), (0), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 3034, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_fn EXT_RETURN tls_construct_ctos_grease2(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx) {
  uint16_t grease_type;
  if (!(s->options & ((uint64_t)1 << (uint64_t)41)) || s->server)
    return EXT_RETURN_NOT_SENT;
  grease_type = ossl_grease_value(s, 3);
  if (!WPACKET_put_bytes__((pkt), (grease_type), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (0), 1) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/extensions_clnt.c", 3062, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return EXT_RETURN_FAIL;
  }
  return EXT_RETURN_SENT;
}

c_tu_end sourceTU

end OpenSSL.SslStatem.ExtensionsClnt
