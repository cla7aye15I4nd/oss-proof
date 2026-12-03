import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.T1Trce

open C99

c_tu_begin sourceTU "ssl/t1_trce.c"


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

c_fwd struct asn1_pctx_st;

c_typedef struct asn1_pctx_st ASN1_PCTX;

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

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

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

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_indent(BIO * b, int indent, int max);

c_proto int BIO_dump_indent(BIO * b, const void * bytes, int len, int indent);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_print_public(BIO * out, const EVP_PKEY * pkey, int indent, ASN1_PCTX * pctx);

c_fwd struct stack_st_X509_NAME;

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_fwd struct stack_st_OCSP_RESPONSE;

c_proto EVP_PKEY * d2i_PUBKEY_ex(EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern void X509_NAME_free(X509_NAME * a);

c_proto extern X509_NAME * d2i_X509_NAME(X509_NAME * * a, const unsigned char * * in, long len);

c_proto extern void X509_free(X509 * a);

c_proto extern X509 * d2i_X509(X509 * * a, const unsigned char * * in, long len);

c_proto X509 * X509_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto int X509_NAME_print_ex(BIO * out, const X509_NAME * nm, int indent, unsigned long flags);

c_proto int X509_print_ex(BIO * bp, const X509 * x, unsigned long nmflag, unsigned long cflag);

c_proto extern int PEM_write_bio_X509(BIO * out, const X509 * x);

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

c_proto const char * SSL_alert_type_string_long(int value);

c_proto const char * SSL_alert_desc_string_long(int value);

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

c_fwd struct quic_obj_st;

c_typedef struct quic_obj_st QUIC_OBJ;

c_fwd struct quic_conn_st;

c_typedef struct quic_conn_st QUIC_CONNECTION;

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

c_proto struct ssl_connection_st * ossl_quic_obj_get0_handshake_layer(QUIC_OBJ * obj);

c_proto int ossl_quic_trace(int write_p, int version, int content_type, const void * buf, size_t msglen, SSL * ssl, void * arg);

c_typedef struct {
  int num;
  const char * name;
} ssl_trace_tbl;

c_fn static const char * do_ssl_trace_str(int val, const ssl_trace_tbl * tbl, size_t ntbl) {
  size_t i;
  for (i = 0; i < ntbl; i++, tbl++) {
    if (tbl->num == val)
      return tbl->name;
  }
  return "UNKNOWN";
}

c_fn static int do_ssl_trace_list(BIO * bio, int indent, const unsigned char * msg, size_t msglen, size_t vlen, const ssl_trace_tbl * tbl, size_t ntbl) {
  int val;
  if (msglen % vlen)
    return 0;
  while (msglen) {
    val = msg[0];
    if (vlen == 2)
      val = (val << 8) | msg[1];
    BIO_indent(bio, indent, 80);
    BIO_printf(bio, "%s (%d)\x0a", do_ssl_trace_str(val, tbl, ntbl), val);
    msg += vlen;
    msglen -= vlen;
  }
  return 1;
}

c_global static const ssl_trace_tbl ssl_version_tbl[8] = { { 769, "TLS 1.0" }, { 770, "TLS 1.1" }, { 771, "TLS 1.2" }, { 772, "TLS 1.3" }, { 65279, "DTLS 1.0" }, { 65277, "DTLS 1.2" }, { 65276, "DTLS 1.3" }, { 256, "DTLS 1.0 (bad)" } };

c_global static const ssl_trace_tbl ssl_content_tbl[4] = { { 20, "ChangeCipherSpec" }, { 21, "Alert" }, { 22, "Handshake" }, { 23, "ApplicationData" } };

c_global static const ssl_trace_tbl ssl_handshake_tbl[21] = {
  { 0, "HelloRequest" }, { 1, "ClientHello" }, { 2, "ServerHello" }, { 3, "HelloVerifyRequest" }, { 4, "NewSessionTicket" }, { 5, "EndOfEarlyData" }, { 8, "EncryptedExtensions" }, { 11, "Certificate" },
  { 12, "ServerKeyExchange" }, { 13, "CertificateRequest" }, { 14, "ServerHelloDone" }, { 15, "CertificateVerify" }, { 16, "ClientKeyExchange" }, { 20, "Finished" }, { 21, "CertificateUrl" }, { 22, "CertificateStatus" },
  { 23, "SupplementalData" }, { 24, "KeyUpdate" }, { 25, "CompressedCertificate" }, { 67, "NextProto" }, { 254, "MessageHash" }
};

c_global static const ssl_trace_tbl ssl_ciphers_tbl[345] = {
  { 0, "TLS_NULL_WITH_NULL_NULL" }, { 1, "TLS_RSA_WITH_NULL_MD5" }, { 2, "TLS_RSA_WITH_NULL_SHA" }, { 3, "TLS_RSA_EXPORT_WITH_RC4_40_MD5" }, { 4, "TLS_RSA_WITH_RC4_128_MD5" }, { 5, "TLS_RSA_WITH_RC4_128_SHA" }, { 6, "TLS_RSA_EXPORT_WITH_RC2_CBC_40_MD5" }, { 7, "TLS_RSA_WITH_IDEA_CBC_SHA" },
  { 8, "TLS_RSA_EXPORT_WITH_DES40_CBC_SHA" }, { 9, "TLS_RSA_WITH_DES_CBC_SHA" }, { 10, "TLS_RSA_WITH_3DES_EDE_CBC_SHA" }, { 11, "TLS_DH_DSS_EXPORT_WITH_DES40_CBC_SHA" }, { 12, "TLS_DH_DSS_WITH_DES_CBC_SHA" }, { 13, "TLS_DH_DSS_WITH_3DES_EDE_CBC_SHA" }, { 14, "TLS_DH_RSA_EXPORT_WITH_DES40_CBC_SHA" }, { 15, "TLS_DH_RSA_WITH_DES_CBC_SHA" },
  { 16, "TLS_DH_RSA_WITH_3DES_EDE_CBC_SHA" }, { 17, "TLS_DHE_DSS_EXPORT_WITH_DES40_CBC_SHA" }, { 18, "TLS_DHE_DSS_WITH_DES_CBC_SHA" }, { 19, "TLS_DHE_DSS_WITH_3DES_EDE_CBC_SHA" }, { 20, "TLS_DHE_RSA_EXPORT_WITH_DES40_CBC_SHA" }, { 21, "TLS_DHE_RSA_WITH_DES_CBC_SHA" }, { 22, "TLS_DHE_RSA_WITH_3DES_EDE_CBC_SHA" }, { 23, "TLS_DH_anon_EXPORT_WITH_RC4_40_MD5" },
  { 24, "TLS_DH_anon_WITH_RC4_128_MD5" }, { 25, "TLS_DH_anon_EXPORT_WITH_DES40_CBC_SHA" }, { 26, "TLS_DH_anon_WITH_DES_CBC_SHA" }, { 27, "TLS_DH_anon_WITH_3DES_EDE_CBC_SHA" }, { 29, "SSL_FORTEZZA_KEA_WITH_FORTEZZA_CBC_SHA" }, { 30, "SSL_FORTEZZA_KEA_WITH_RC4_128_SHA" }, { 31, "TLS_KRB5_WITH_3DES_EDE_CBC_SHA" }, { 32, "TLS_KRB5_WITH_RC4_128_SHA" },
  { 33, "TLS_KRB5_WITH_IDEA_CBC_SHA" }, { 34, "TLS_KRB5_WITH_DES_CBC_MD5" }, { 35, "TLS_KRB5_WITH_3DES_EDE_CBC_MD5" }, { 36, "TLS_KRB5_WITH_RC4_128_MD5" }, { 37, "TLS_KRB5_WITH_IDEA_CBC_MD5" }, { 38, "TLS_KRB5_EXPORT_WITH_DES_CBC_40_SHA" }, { 39, "TLS_KRB5_EXPORT_WITH_RC2_CBC_40_SHA" }, { 40, "TLS_KRB5_EXPORT_WITH_RC4_40_SHA" },
  { 41, "TLS_KRB5_EXPORT_WITH_DES_CBC_40_MD5" }, { 42, "TLS_KRB5_EXPORT_WITH_RC2_CBC_40_MD5" }, { 43, "TLS_KRB5_EXPORT_WITH_RC4_40_MD5" }, { 44, "TLS_PSK_WITH_NULL_SHA" }, { 45, "TLS_DHE_PSK_WITH_NULL_SHA" }, { 46, "TLS_RSA_PSK_WITH_NULL_SHA" }, { 47, "TLS_RSA_WITH_AES_128_CBC_SHA" }, { 48, "TLS_DH_DSS_WITH_AES_128_CBC_SHA" },
  { 49, "TLS_DH_RSA_WITH_AES_128_CBC_SHA" }, { 50, "TLS_DHE_DSS_WITH_AES_128_CBC_SHA" }, { 51, "TLS_DHE_RSA_WITH_AES_128_CBC_SHA" }, { 52, "TLS_DH_anon_WITH_AES_128_CBC_SHA" }, { 53, "TLS_RSA_WITH_AES_256_CBC_SHA" }, { 54, "TLS_DH_DSS_WITH_AES_256_CBC_SHA" }, { 55, "TLS_DH_RSA_WITH_AES_256_CBC_SHA" }, { 56, "TLS_DHE_DSS_WITH_AES_256_CBC_SHA" },
  { 57, "TLS_DHE_RSA_WITH_AES_256_CBC_SHA" }, { 58, "TLS_DH_anon_WITH_AES_256_CBC_SHA" }, { 59, "TLS_RSA_WITH_NULL_SHA256" }, { 60, "TLS_RSA_WITH_AES_128_CBC_SHA256" }, { 61, "TLS_RSA_WITH_AES_256_CBC_SHA256" }, { 62, "TLS_DH_DSS_WITH_AES_128_CBC_SHA256" }, { 63, "TLS_DH_RSA_WITH_AES_128_CBC_SHA256" }, { 64, "TLS_DHE_DSS_WITH_AES_128_CBC_SHA256" },
  { 65, "TLS_RSA_WITH_CAMELLIA_128_CBC_SHA" }, { 66, "TLS_DH_DSS_WITH_CAMELLIA_128_CBC_SHA" }, { 67, "TLS_DH_RSA_WITH_CAMELLIA_128_CBC_SHA" }, { 68, "TLS_DHE_DSS_WITH_CAMELLIA_128_CBC_SHA" }, { 69, "TLS_DHE_RSA_WITH_CAMELLIA_128_CBC_SHA" }, { 70, "TLS_DH_anon_WITH_CAMELLIA_128_CBC_SHA" }, { 103, "TLS_DHE_RSA_WITH_AES_128_CBC_SHA256" }, { 104, "TLS_DH_DSS_WITH_AES_256_CBC_SHA256" },
  { 105, "TLS_DH_RSA_WITH_AES_256_CBC_SHA256" }, { 106, "TLS_DHE_DSS_WITH_AES_256_CBC_SHA256" }, { 107, "TLS_DHE_RSA_WITH_AES_256_CBC_SHA256" }, { 108, "TLS_DH_anon_WITH_AES_128_CBC_SHA256" }, { 109, "TLS_DH_anon_WITH_AES_256_CBC_SHA256" }, { 129, "TLS_GOSTR341001_WITH_28147_CNT_IMIT" }, { 131, "TLS_GOSTR341001_WITH_NULL_GOSTR3411" }, { 132, "TLS_RSA_WITH_CAMELLIA_256_CBC_SHA" },
  { 133, "TLS_DH_DSS_WITH_CAMELLIA_256_CBC_SHA" }, { 134, "TLS_DH_RSA_WITH_CAMELLIA_256_CBC_SHA" }, { 135, "TLS_DHE_DSS_WITH_CAMELLIA_256_CBC_SHA" }, { 136, "TLS_DHE_RSA_WITH_CAMELLIA_256_CBC_SHA" }, { 137, "TLS_DH_anon_WITH_CAMELLIA_256_CBC_SHA" }, { 138, "TLS_PSK_WITH_RC4_128_SHA" }, { 139, "TLS_PSK_WITH_3DES_EDE_CBC_SHA" }, { 140, "TLS_PSK_WITH_AES_128_CBC_SHA" },
  { 141, "TLS_PSK_WITH_AES_256_CBC_SHA" }, { 142, "TLS_DHE_PSK_WITH_RC4_128_SHA" }, { 143, "TLS_DHE_PSK_WITH_3DES_EDE_CBC_SHA" }, { 144, "TLS_DHE_PSK_WITH_AES_128_CBC_SHA" }, { 145, "TLS_DHE_PSK_WITH_AES_256_CBC_SHA" }, { 146, "TLS_RSA_PSK_WITH_RC4_128_SHA" }, { 147, "TLS_RSA_PSK_WITH_3DES_EDE_CBC_SHA" }, { 148, "TLS_RSA_PSK_WITH_AES_128_CBC_SHA" },
  { 149, "TLS_RSA_PSK_WITH_AES_256_CBC_SHA" }, { 150, "TLS_RSA_WITH_SEED_CBC_SHA" }, { 151, "TLS_DH_DSS_WITH_SEED_CBC_SHA" }, { 152, "TLS_DH_RSA_WITH_SEED_CBC_SHA" }, { 153, "TLS_DHE_DSS_WITH_SEED_CBC_SHA" }, { 154, "TLS_DHE_RSA_WITH_SEED_CBC_SHA" }, { 155, "TLS_DH_anon_WITH_SEED_CBC_SHA" }, { 156, "TLS_RSA_WITH_AES_128_GCM_SHA256" },
  { 157, "TLS_RSA_WITH_AES_256_GCM_SHA384" }, { 158, "TLS_DHE_RSA_WITH_AES_128_GCM_SHA256" }, { 159, "TLS_DHE_RSA_WITH_AES_256_GCM_SHA384" }, { 160, "TLS_DH_RSA_WITH_AES_128_GCM_SHA256" }, { 161, "TLS_DH_RSA_WITH_AES_256_GCM_SHA384" }, { 162, "TLS_DHE_DSS_WITH_AES_128_GCM_SHA256" }, { 163, "TLS_DHE_DSS_WITH_AES_256_GCM_SHA384" }, { 164, "TLS_DH_DSS_WITH_AES_128_GCM_SHA256" },
  { 165, "TLS_DH_DSS_WITH_AES_256_GCM_SHA384" }, { 166, "TLS_DH_anon_WITH_AES_128_GCM_SHA256" }, { 167, "TLS_DH_anon_WITH_AES_256_GCM_SHA384" }, { 168, "TLS_PSK_WITH_AES_128_GCM_SHA256" }, { 169, "TLS_PSK_WITH_AES_256_GCM_SHA384" }, { 170, "TLS_DHE_PSK_WITH_AES_128_GCM_SHA256" }, { 171, "TLS_DHE_PSK_WITH_AES_256_GCM_SHA384" }, { 172, "TLS_RSA_PSK_WITH_AES_128_GCM_SHA256" },
  { 173, "TLS_RSA_PSK_WITH_AES_256_GCM_SHA384" }, { 174, "TLS_PSK_WITH_AES_128_CBC_SHA256" }, { 175, "TLS_PSK_WITH_AES_256_CBC_SHA384" }, { 176, "TLS_PSK_WITH_NULL_SHA256" }, { 177, "TLS_PSK_WITH_NULL_SHA384" }, { 178, "TLS_DHE_PSK_WITH_AES_128_CBC_SHA256" }, { 179, "TLS_DHE_PSK_WITH_AES_256_CBC_SHA384" }, { 180, "TLS_DHE_PSK_WITH_NULL_SHA256" },
  { 181, "TLS_DHE_PSK_WITH_NULL_SHA384" }, { 182, "TLS_RSA_PSK_WITH_AES_128_CBC_SHA256" }, { 183, "TLS_RSA_PSK_WITH_AES_256_CBC_SHA384" }, { 184, "TLS_RSA_PSK_WITH_NULL_SHA256" }, { 185, "TLS_RSA_PSK_WITH_NULL_SHA384" }, { 186, "TLS_RSA_WITH_CAMELLIA_128_CBC_SHA256" }, { 187, "TLS_DH_DSS_WITH_CAMELLIA_128_CBC_SHA256" }, { 188, "TLS_DH_RSA_WITH_CAMELLIA_128_CBC_SHA256" },
  { 189, "TLS_DHE_DSS_WITH_CAMELLIA_128_CBC_SHA256" }, { 190, "TLS_DHE_RSA_WITH_CAMELLIA_128_CBC_SHA256" }, { 191, "TLS_DH_anon_WITH_CAMELLIA_128_CBC_SHA256" }, { 192, "TLS_RSA_WITH_CAMELLIA_256_CBC_SHA256" }, { 193, "TLS_DH_DSS_WITH_CAMELLIA_256_CBC_SHA256" }, { 194, "TLS_DH_RSA_WITH_CAMELLIA_256_CBC_SHA256" }, { 195, "TLS_DHE_DSS_WITH_CAMELLIA_256_CBC_SHA256" }, { 196, "TLS_DHE_RSA_WITH_CAMELLIA_256_CBC_SHA256" },
  { 197, "TLS_DH_anon_WITH_CAMELLIA_256_CBC_SHA256" }, { 198, "TLS_SM4_GCM_SM3" }, { 199, "TLS_SM4_CCM_SM3" }, { 255, "TLS_EMPTY_RENEGOTIATION_INFO_SCSV" }, { 22016, "TLS_FALLBACK_SCSV" }, { 49153, "TLS_ECDH_ECDSA_WITH_NULL_SHA" }, { 49154, "TLS_ECDH_ECDSA_WITH_RC4_128_SHA" }, { 49155, "TLS_ECDH_ECDSA_WITH_3DES_EDE_CBC_SHA" },
  { 49156, "TLS_ECDH_ECDSA_WITH_AES_128_CBC_SHA" }, { 49157, "TLS_ECDH_ECDSA_WITH_AES_256_CBC_SHA" }, { 49158, "TLS_ECDHE_ECDSA_WITH_NULL_SHA" }, { 49159, "TLS_ECDHE_ECDSA_WITH_RC4_128_SHA" }, { 49160, "TLS_ECDHE_ECDSA_WITH_3DES_EDE_CBC_SHA" }, { 49161, "TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA" }, { 49162, "TLS_ECDHE_ECDSA_WITH_AES_256_CBC_SHA" }, { 49163, "TLS_ECDH_RSA_WITH_NULL_SHA" },
  { 49164, "TLS_ECDH_RSA_WITH_RC4_128_SHA" }, { 49165, "TLS_ECDH_RSA_WITH_3DES_EDE_CBC_SHA" }, { 49166, "TLS_ECDH_RSA_WITH_AES_128_CBC_SHA" }, { 49167, "TLS_ECDH_RSA_WITH_AES_256_CBC_SHA" }, { 49168, "TLS_ECDHE_RSA_WITH_NULL_SHA" }, { 49169, "TLS_ECDHE_RSA_WITH_RC4_128_SHA" }, { 49170, "TLS_ECDHE_RSA_WITH_3DES_EDE_CBC_SHA" }, { 49171, "TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA" },
  { 49172, "TLS_ECDHE_RSA_WITH_AES_256_CBC_SHA" }, { 49173, "TLS_ECDH_anon_WITH_NULL_SHA" }, { 49174, "TLS_ECDH_anon_WITH_RC4_128_SHA" }, { 49175, "TLS_ECDH_anon_WITH_3DES_EDE_CBC_SHA" }, { 49176, "TLS_ECDH_anon_WITH_AES_128_CBC_SHA" }, { 49177, "TLS_ECDH_anon_WITH_AES_256_CBC_SHA" }, { 49178, "TLS_SRP_SHA_WITH_3DES_EDE_CBC_SHA" }, { 49179, "TLS_SRP_SHA_RSA_WITH_3DES_EDE_CBC_SHA" },
  { 49180, "TLS_SRP_SHA_DSS_WITH_3DES_EDE_CBC_SHA" }, { 49181, "TLS_SRP_SHA_WITH_AES_128_CBC_SHA" }, { 49182, "TLS_SRP_SHA_RSA_WITH_AES_128_CBC_SHA" }, { 49183, "TLS_SRP_SHA_DSS_WITH_AES_128_CBC_SHA" }, { 49184, "TLS_SRP_SHA_WITH_AES_256_CBC_SHA" }, { 49185, "TLS_SRP_SHA_RSA_WITH_AES_256_CBC_SHA" }, { 49186, "TLS_SRP_SHA_DSS_WITH_AES_256_CBC_SHA" }, { 49187, "TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA256" },
  { 49188, "TLS_ECDHE_ECDSA_WITH_AES_256_CBC_SHA384" }, { 49189, "TLS_ECDH_ECDSA_WITH_AES_128_CBC_SHA256" }, { 49190, "TLS_ECDH_ECDSA_WITH_AES_256_CBC_SHA384" }, { 49191, "TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA256" }, { 49192, "TLS_ECDHE_RSA_WITH_AES_256_CBC_SHA384" }, { 49193, "TLS_ECDH_RSA_WITH_AES_128_CBC_SHA256" }, { 49194, "TLS_ECDH_RSA_WITH_AES_256_CBC_SHA384" }, { 49195, "TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256" },
  { 49196, "TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384" }, { 49197, "TLS_ECDH_ECDSA_WITH_AES_128_GCM_SHA256" }, { 49198, "TLS_ECDH_ECDSA_WITH_AES_256_GCM_SHA384" }, { 49199, "TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256" }, { 49200, "TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384" }, { 49201, "TLS_ECDH_RSA_WITH_AES_128_GCM_SHA256" }, { 49202, "TLS_ECDH_RSA_WITH_AES_256_GCM_SHA384" }, { 49203, "TLS_ECDHE_PSK_WITH_RC4_128_SHA" },
  { 49204, "TLS_ECDHE_PSK_WITH_3DES_EDE_CBC_SHA" }, { 49205, "TLS_ECDHE_PSK_WITH_AES_128_CBC_SHA" }, { 49206, "TLS_ECDHE_PSK_WITH_AES_256_CBC_SHA" }, { 49207, "TLS_ECDHE_PSK_WITH_AES_128_CBC_SHA256" }, { 49208, "TLS_ECDHE_PSK_WITH_AES_256_CBC_SHA384" }, { 49209, "TLS_ECDHE_PSK_WITH_NULL_SHA" }, { 49210, "TLS_ECDHE_PSK_WITH_NULL_SHA256" }, { 49211, "TLS_ECDHE_PSK_WITH_NULL_SHA384" },
  { 49212, "TLS_RSA_WITH_ARIA_128_CBC_SHA256" }, { 49213, "TLS_RSA_WITH_ARIA_256_CBC_SHA384" }, { 49214, "TLS_DH_DSS_WITH_ARIA_128_CBC_SHA256" }, { 49215, "TLS_DH_DSS_WITH_ARIA_256_CBC_SHA384" }, { 49216, "TLS_DH_RSA_WITH_ARIA_128_CBC_SHA256" }, { 49217, "TLS_DH_RSA_WITH_ARIA_256_CBC_SHA384" }, { 49218, "TLS_DHE_DSS_WITH_ARIA_128_CBC_SHA256" }, { 49219, "TLS_DHE_DSS_WITH_ARIA_256_CBC_SHA384" },
  { 49220, "TLS_DHE_RSA_WITH_ARIA_128_CBC_SHA256" }, { 49221, "TLS_DHE_RSA_WITH_ARIA_256_CBC_SHA384" }, { 49222, "TLS_DH_anon_WITH_ARIA_128_CBC_SHA256" }, { 49223, "TLS_DH_anon_WITH_ARIA_256_CBC_SHA384" }, { 49224, "TLS_ECDHE_ECDSA_WITH_ARIA_128_CBC_SHA256" }, { 49225, "TLS_ECDHE_ECDSA_WITH_ARIA_256_CBC_SHA384" }, { 49226, "TLS_ECDH_ECDSA_WITH_ARIA_128_CBC_SHA256" }, { 49227, "TLS_ECDH_ECDSA_WITH_ARIA_256_CBC_SHA384" },
  { 49228, "TLS_ECDHE_RSA_WITH_ARIA_128_CBC_SHA256" }, { 49229, "TLS_ECDHE_RSA_WITH_ARIA_256_CBC_SHA384" }, { 49230, "TLS_ECDH_RSA_WITH_ARIA_128_CBC_SHA256" }, { 49231, "TLS_ECDH_RSA_WITH_ARIA_256_CBC_SHA384" }, { 49232, "TLS_RSA_WITH_ARIA_128_GCM_SHA256" }, { 49233, "TLS_RSA_WITH_ARIA_256_GCM_SHA384" }, { 49234, "TLS_DHE_RSA_WITH_ARIA_128_GCM_SHA256" }, { 49235, "TLS_DHE_RSA_WITH_ARIA_256_GCM_SHA384" },
  { 49236, "TLS_DH_RSA_WITH_ARIA_128_GCM_SHA256" }, { 49237, "TLS_DH_RSA_WITH_ARIA_256_GCM_SHA384" }, { 49238, "TLS_DHE_DSS_WITH_ARIA_128_GCM_SHA256" }, { 49239, "TLS_DHE_DSS_WITH_ARIA_256_GCM_SHA384" }, { 49240, "TLS_DH_DSS_WITH_ARIA_128_GCM_SHA256" }, { 49241, "TLS_DH_DSS_WITH_ARIA_256_GCM_SHA384" }, { 49242, "TLS_DH_anon_WITH_ARIA_128_GCM_SHA256" }, { 49243, "TLS_DH_anon_WITH_ARIA_256_GCM_SHA384" },
  { 49244, "TLS_ECDHE_ECDSA_WITH_ARIA_128_GCM_SHA256" }, { 49245, "TLS_ECDHE_ECDSA_WITH_ARIA_256_GCM_SHA384" }, { 49246, "TLS_ECDH_ECDSA_WITH_ARIA_128_GCM_SHA256" }, { 49247, "TLS_ECDH_ECDSA_WITH_ARIA_256_GCM_SHA384" }, { 49248, "TLS_ECDHE_RSA_WITH_ARIA_128_GCM_SHA256" }, { 49249, "TLS_ECDHE_RSA_WITH_ARIA_256_GCM_SHA384" }, { 49250, "TLS_ECDH_RSA_WITH_ARIA_128_GCM_SHA256" }, { 49251, "TLS_ECDH_RSA_WITH_ARIA_256_GCM_SHA384" },
  { 49252, "TLS_PSK_WITH_ARIA_128_CBC_SHA256" }, { 49253, "TLS_PSK_WITH_ARIA_256_CBC_SHA384" }, { 49254, "TLS_DHE_PSK_WITH_ARIA_128_CBC_SHA256" }, { 49255, "TLS_DHE_PSK_WITH_ARIA_256_CBC_SHA384" }, { 49256, "TLS_RSA_PSK_WITH_ARIA_128_CBC_SHA256" }, { 49257, "TLS_RSA_PSK_WITH_ARIA_256_CBC_SHA384" }, { 49258, "TLS_PSK_WITH_ARIA_128_GCM_SHA256" }, { 49259, "TLS_PSK_WITH_ARIA_256_GCM_SHA384" },
  { 49260, "TLS_DHE_PSK_WITH_ARIA_128_GCM_SHA256" }, { 49261, "TLS_DHE_PSK_WITH_ARIA_256_GCM_SHA384" }, { 49262, "TLS_RSA_PSK_WITH_ARIA_128_GCM_SHA256" }, { 49263, "TLS_RSA_PSK_WITH_ARIA_256_GCM_SHA384" }, { 49264, "TLS_ECDHE_PSK_WITH_ARIA_128_CBC_SHA256" }, { 49265, "TLS_ECDHE_PSK_WITH_ARIA_256_CBC_SHA384" }, { 49266, "TLS_ECDHE_ECDSA_WITH_CAMELLIA_128_CBC_SHA256" }, { 49267, "TLS_ECDHE_ECDSA_WITH_CAMELLIA_256_CBC_SHA384" },
  { 49268, "TLS_ECDH_ECDSA_WITH_CAMELLIA_128_CBC_SHA256" }, { 49269, "TLS_ECDH_ECDSA_WITH_CAMELLIA_256_CBC_SHA384" }, { 49270, "TLS_ECDHE_RSA_WITH_CAMELLIA_128_CBC_SHA256" }, { 49271, "TLS_ECDHE_RSA_WITH_CAMELLIA_256_CBC_SHA384" }, { 49272, "TLS_ECDH_RSA_WITH_CAMELLIA_128_CBC_SHA256" }, { 49273, "TLS_ECDH_RSA_WITH_CAMELLIA_256_CBC_SHA384" }, { 49274, "TLS_RSA_WITH_CAMELLIA_128_GCM_SHA256" }, { 49275, "TLS_RSA_WITH_CAMELLIA_256_GCM_SHA384" },
  { 49276, "TLS_DHE_RSA_WITH_CAMELLIA_128_GCM_SHA256" }, { 49277, "TLS_DHE_RSA_WITH_CAMELLIA_256_GCM_SHA384" }, { 49278, "TLS_DH_RSA_WITH_CAMELLIA_128_GCM_SHA256" }, { 49279, "TLS_DH_RSA_WITH_CAMELLIA_256_GCM_SHA384" }, { 49280, "TLS_DHE_DSS_WITH_CAMELLIA_128_GCM_SHA256" }, { 49281, "TLS_DHE_DSS_WITH_CAMELLIA_256_GCM_SHA384" }, { 49282, "TLS_DH_DSS_WITH_CAMELLIA_128_GCM_SHA256" }, { 49283, "TLS_DH_DSS_WITH_CAMELLIA_256_GCM_SHA384" },
  { 49284, "TLS_DH_anon_WITH_CAMELLIA_128_GCM_SHA256" }, { 49285, "TLS_DH_anon_WITH_CAMELLIA_256_GCM_SHA384" }, { 49286, "TLS_ECDHE_ECDSA_WITH_CAMELLIA_128_GCM_SHA256" }, { 49287, "TLS_ECDHE_ECDSA_WITH_CAMELLIA_256_GCM_SHA384" }, { 49288, "TLS_ECDH_ECDSA_WITH_CAMELLIA_128_GCM_SHA256" }, { 49289, "TLS_ECDH_ECDSA_WITH_CAMELLIA_256_GCM_SHA384" }, { 49290, "TLS_ECDHE_RSA_WITH_CAMELLIA_128_GCM_SHA256" }, { 49291, "TLS_ECDHE_RSA_WITH_CAMELLIA_256_GCM_SHA384" },
  { 49292, "TLS_ECDH_RSA_WITH_CAMELLIA_128_GCM_SHA256" }, { 49293, "TLS_ECDH_RSA_WITH_CAMELLIA_256_GCM_SHA384" }, { 49294, "TLS_PSK_WITH_CAMELLIA_128_GCM_SHA256" }, { 49295, "TLS_PSK_WITH_CAMELLIA_256_GCM_SHA384" }, { 49296, "TLS_DHE_PSK_WITH_CAMELLIA_128_GCM_SHA256" }, { 49297, "TLS_DHE_PSK_WITH_CAMELLIA_256_GCM_SHA384" }, { 49298, "TLS_RSA_PSK_WITH_CAMELLIA_128_GCM_SHA256" }, { 49299, "TLS_RSA_PSK_WITH_CAMELLIA_256_GCM_SHA384" },
  { 49300, "TLS_PSK_WITH_CAMELLIA_128_CBC_SHA256" }, { 49301, "TLS_PSK_WITH_CAMELLIA_256_CBC_SHA384" }, { 49302, "TLS_DHE_PSK_WITH_CAMELLIA_128_CBC_SHA256" }, { 49303, "TLS_DHE_PSK_WITH_CAMELLIA_256_CBC_SHA384" }, { 49304, "TLS_RSA_PSK_WITH_CAMELLIA_128_CBC_SHA256" }, { 49305, "TLS_RSA_PSK_WITH_CAMELLIA_256_CBC_SHA384" }, { 49306, "TLS_ECDHE_PSK_WITH_CAMELLIA_128_CBC_SHA256" }, { 49307, "TLS_ECDHE_PSK_WITH_CAMELLIA_256_CBC_SHA384" },
  { 49308, "TLS_RSA_WITH_AES_128_CCM" }, { 49309, "TLS_RSA_WITH_AES_256_CCM" }, { 49310, "TLS_DHE_RSA_WITH_AES_128_CCM" }, { 49311, "TLS_DHE_RSA_WITH_AES_256_CCM" }, { 49312, "TLS_RSA_WITH_AES_128_CCM_8" }, { 49313, "TLS_RSA_WITH_AES_256_CCM_8" }, { 49314, "TLS_DHE_RSA_WITH_AES_128_CCM_8" }, { 49315, "TLS_DHE_RSA_WITH_AES_256_CCM_8" },
  { 49316, "TLS_PSK_WITH_AES_128_CCM" }, { 49317, "TLS_PSK_WITH_AES_256_CCM" }, { 49318, "TLS_DHE_PSK_WITH_AES_128_CCM" }, { 49319, "TLS_DHE_PSK_WITH_AES_256_CCM" }, { 49320, "TLS_PSK_WITH_AES_128_CCM_8" }, { 49321, "TLS_PSK_WITH_AES_256_CCM_8" }, { 49322, "TLS_PSK_DHE_WITH_AES_128_CCM_8" }, { 49323, "TLS_PSK_DHE_WITH_AES_256_CCM_8" },
  { 49324, "TLS_ECDHE_ECDSA_WITH_AES_128_CCM" }, { 49325, "TLS_ECDHE_ECDSA_WITH_AES_256_CCM" }, { 49326, "TLS_ECDHE_ECDSA_WITH_AES_128_CCM_8" }, { 49327, "TLS_ECDHE_ECDSA_WITH_AES_256_CCM_8" }, { 49410, "IANA-GOST2012-GOST8912-GOST8912" }, { 52392, "TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256" }, { 52393, "TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256" }, { 52394, "TLS_DHE_RSA_WITH_CHACHA20_POLY1305_SHA256" },
  { 52395, "TLS_PSK_WITH_CHACHA20_POLY1305_SHA256" }, { 52396, "TLS_ECDHE_PSK_WITH_CHACHA20_POLY1305_SHA256" }, { 52397, "TLS_DHE_PSK_WITH_CHACHA20_POLY1305_SHA256" }, { 52398, "TLS_RSA_PSK_WITH_CHACHA20_POLY1305_SHA256" }, { 4865, "TLS_AES_128_GCM_SHA256" }, { 4866, "TLS_AES_256_GCM_SHA384" }, { 4867, "TLS_CHACHA20_POLY1305_SHA256" }, { 4868, "TLS_AES_128_CCM_SHA256" },
  { 4869, "TLS_AES_128_CCM_8_SHA256" }, { 65278, "SSL_RSA_FIPS_WITH_DES_CBC_SHA" }, { 65279, "SSL_RSA_FIPS_WITH_3DES_EDE_CBC_SHA" }, { 65413, "LEGACY-GOST2012-GOST8912-GOST8912" }, { 65415, "GOST2012-NULL-GOST12" }, { 49332, "TLS_SHA256_SHA256" }, { 49333, "TLS_SHA384_SHA384" }, { 49408, "GOST2012-KUZNYECHIK-KUZNYECHIKOMAC" },
  { 49409, "GOST2012-MAGMA-MAGMAOMAC" }
};

c_global static const ssl_trace_tbl ssl_comp_tbl[2] = { { 0, "No Compression" }, { 1, "Zlib Compression" } };

c_global static const ssl_trace_tbl ssl_exts_tbl[37] = {
  { 0, "server_name" }, { 1, "max_fragment_length" }, { 2, "client_certificate_url" }, { 3, "trusted_ca_keys" }, { 4, "truncated_hmac" }, { 5, "status_request" }, { 6, "user_mapping" }, { 7, "client_authz" },
  { 8, "server_authz" }, { 9, "cert_type" }, { 10, "supported_groups" }, { 11, "ec_point_formats" }, { 12, "srp" }, { 13, "signature_algorithms" }, { 14, "use_srtp" }, { 16, "application_layer_protocol_negotiation" },
  { 18, "signed_certificate_timestamps" }, { 19, "client_cert_type" }, { 20, "server_cert_type" }, { 21, "padding" }, { 22, "encrypt_then_mac" }, { 23, "extended_master_secret" }, { 27, "compress_certificate" }, { 35, "session_ticket" },
  { 41, "psk" }, { 42, "early_data" }, { 43, "supported_versions" }, { 44, "cookie_ext" }, { 45, "psk_key_exchange_modes" }, { 47, "certificate_authorities" }, { 49, "post_handshake_auth" }, { 50, "signature_algorithms_cert" },
  { 51, "key_share" }, { 65281, "renegotiate" }, { 13172, "next_proto_neg" }, { 65037, "encrypted_client_hello" }, { 64768, "outer_extension" }
};

c_global static const ssl_trace_tbl ssl_groups_tbl[57] = {
  { 1, "sect163k1 (K-163)" }, { 2, "sect163r1" }, { 3, "sect163r2 (B-163)" }, { 4, "sect193r1" }, { 5, "sect193r2" }, { 6, "sect233k1 (K-233)" }, { 7, "sect233r1 (B-233)" }, { 8, "sect239k1" },
  { 9, "sect283k1 (K-283)" }, { 10, "sect283r1 (B-283)" }, { 11, "sect409k1 (K-409)" }, { 12, "sect409r1 (B-409)" }, { 13, "sect571k1 (K-571)" }, { 14, "sect571r1 (B-571)" }, { 15, "secp160k1" }, { 16, "secp160r1" },
  { 17, "secp160r2" }, { 18, "secp192k1" }, { 19, "secp192r1 (P-192)" }, { 20, "secp224k1" }, { 21, "secp224r1 (P-224)" }, { 22, "secp256k1" }, { 23, "secp256r1 (P-256)" }, { 24, "secp384r1 (P-384)" },
  { 25, "secp521r1 (P-521)" }, { 26, "brainpoolP256r1" }, { 27, "brainpoolP384r1" }, { 28, "brainpoolP512r1" }, { 29, "ecdh_x25519" }, { 30, "ecdh_x448" }, { 31, "brainpoolP256r1tls13" }, { 32, "brainpoolP384r1tls13" },
  { 33, "brainpoolP512r1tls13" }, { 34, "GC256A" }, { 35, "GC256B" }, { 36, "GC256C" }, { 37, "GC256D" }, { 38, "GC512A" }, { 39, "GC512B" }, { 40, "GC512C" },
  { 41, "curveSM2" }, { 256, "ffdhe2048" }, { 257, "ffdhe3072" }, { 258, "ffdhe4096" }, { 259, "ffdhe6144" }, { 260, "ffdhe8192" }, { 512, "MLKEM512" }, { 513, "MLKEM768" },
  { 514, "MLKEM1024" }, { 4587, "SecP256r1MLKEM768" }, { 4588, "X25519MLKEM768" }, { 4589, "SecP384r1MLKEM1024" }, { 4590, "curveSM2MLKEM768" }, { 25497, "X25519Kyber768Draft00" }, { 25498, "SecP256r1Kyber768Draft00" }, { 65281, "arbitrary_explicit_prime_curves" },
  { 65282, "arbitrary_explicit_char2_curves" }
};

c_global static const ssl_trace_tbl ssl_point_tbl[3] = { { 0, "uncompressed" }, { 1, "ansiX962_compressed_prime" }, { 2, "ansiX962_compressed_char2" } };

c_global static const ssl_trace_tbl ssl_mfl_tbl[5] = { { 0, "disabled" }, { 1, "max_fragment_length := 2^9 (512 bytes)" }, { 2, "max_fragment_length := 2^10 (1024 bytes)" }, { 3, "max_fragment_length := 2^11 (2048 bytes)" }, { 4, "max_fragment_length := 2^12 (4096 bytes)" } };

c_global static const ssl_trace_tbl ssl_sigalg_tbl[47] = {
  { 1027, "ecdsa_secp256r1_sha256" }, { 1283, "ecdsa_secp384r1_sha384" }, { 1539, "ecdsa_secp521r1_sha512" }, { 771, "ecdsa_sha224" }, { 515, "ecdsa_sha1" }, { 2052, "rsa_pss_rsae_sha256" }, { 2053, "rsa_pss_rsae_sha384" }, { 2054, "rsa_pss_rsae_sha512" },
  { 2057, "rsa_pss_pss_sha256" }, { 2058, "rsa_pss_pss_sha384" }, { 2059, "rsa_pss_pss_sha512" }, { 1025, "rsa_pkcs1_sha256" }, { 1281, "rsa_pkcs1_sha384" }, { 1537, "rsa_pkcs1_sha512" }, { 769, "rsa_pkcs1_sha224" }, { 513, "rsa_pkcs1_sha1" },
  { 1026, "dsa_sha256" }, { 1282, "dsa_sha384" }, { 1538, "dsa_sha512" }, { 770, "dsa_sha224" }, { 514, "dsa_sha1" }, { 2112, "gostr34102012_256" }, { 2113, "gostr34102012_512" }, { 61166, "gost2012_256" },
  { 61423, "gost2012_512" }, { 60909, "gost2001_gost94" }, { 1800, "sm2sig_sm3" }, { 2055, "ed25519" }, { 2056, "ed448" }, { 2074, "ecdsa_brainpoolP256r1tls13_sha256" }, { 2075, "ecdsa_brainpoolP384r1tls13_sha384" }, { 2076, "ecdsa_brainpoolP512r1tls13_sha512" },
  { 2308, "mldsa44" }, { 2309, "mldsa65" }, { 2310, "mldsa87" }, { 2321, "slhdsa_sha2_128s" }, { 2322, "slhdsa_sha2_128f" }, { 2323, "slhdsa_sha2_192s" }, { 2324, "slhdsa_sha2_192f" }, { 2325, "slhdsa_sha2_256s" },
  { 2326, "slhdsa_sha2_256f" }, { 2327, "slhdsa_shake_128s" }, { 2328, "slhdsa_shake_128f" }, { 2329, "slhdsa_shake_192s" }, { 2330, "slhdsa_shake_192f" }, { 2331, "slhdsa_shake_256s" }, { 2332, "slhdsa_shake_256f" }
};

c_global static const ssl_trace_tbl ssl_ctype_tbl[12] = {
  { 1, "rsa_sign" }, { 2, "dss_sign" }, { 3, "rsa_fixed_dh" }, { 4, "dss_fixed_dh" }, { 5, "rsa_ephemeral_dh" }, { 6, "dss_ephemeral_dh" }, { 20, "fortezza_dms" }, { 64, "ecdsa_sign" },
  { 65, "rsa_fixed_ecdh" }, { 66, "ecdsa_fixed_ecdh" }, { 67, "gost_sign256" }, { 68, "gost_sign512" }
};

c_global static const ssl_trace_tbl ssl_psk_kex_modes_tbl[2] = { { 0, "psk_ke" }, { 1, "psk_dhe_ke" } };

c_global static const ssl_trace_tbl ssl_key_update_tbl[2] = { { 0, "update_not_requested" }, { 1, "update_requested" } };

c_global static const ssl_trace_tbl ssl_comp_cert_tbl[4] = { { 0, "none" }, { 1, "zlib" }, { 2, "brotli" }, { 3, "zstd" } };

c_global static const ssl_trace_tbl ssl_cert_type_tbl[4] = { { 0, "x509" }, { 1, "pgp" }, { 2, "rpk" }, { 3, "1609dot2" } };

c_fn static void ssl_print_hex(BIO * bio, int indent, const char * name, const unsigned char * msg, size_t msglen) {
  size_t i;
  BIO_indent(bio, indent, 80);
  BIO_printf(bio, "%s (len=%zu): ", name, msglen);
  for (i = 0; i < msglen; i++)
    BIO_printf(bio, "%02X", msg[i]);
  BIO_puts(bio, "\x0a");
}

c_fn static int ssl_print_hexbuf(BIO * bio, int indent, const char * name, size_t nlen, const unsigned char * * pmsg, size_t * pmsglen) {
  size_t blen;
  const unsigned char * p = *pmsg;
  if (*pmsglen < nlen)
    return 0;
  blen = p[0];
  if (nlen > 1)
    blen = (blen << 8) | p[1];
  if (*pmsglen < nlen + blen)
    return 0;
  p += nlen;
  ssl_print_hex(bio, indent, name, p, blen);
  *pmsg += blen + nlen;
  *pmsglen -= blen + nlen;
  return 1;
}

c_fn static int ssl_print_version(BIO * bio, int indent, const char * name, const unsigned char * * pmsg, size_t * pmsglen, unsigned int * version) {
  int vers;
  if (*pmsglen < 2)
    return 0;
  vers = ((*pmsg)[0] << 8) | (*pmsg)[1];
  if (version != ((void *)0))
    *version = vers;
  BIO_indent(bio, indent, 80);
  BIO_printf(bio, "%s=0x%x (%s)\x0a", name, vers, do_ssl_trace_str(vers, ssl_version_tbl, ((sizeof((ssl_version_tbl))) / (sizeof(((ssl_version_tbl)[0]))))));
  *pmsg += 2;
  *pmsglen -= 2;
  return 1;
}

c_fn static int ssl_print_random(BIO * bio, int indent, const unsigned char * * pmsg, size_t * pmsglen) {
  unsigned int tm;
  const unsigned char * p = *pmsg;
  if (*pmsglen < 32)
    return 0;
  tm = ((unsigned int)p[0] << 24) | ((unsigned int)p[1] << 16) | ((unsigned int)p[2] << 8) | (unsigned int)p[3];
  p += 4;
  BIO_indent(bio, indent, 80);
  BIO_puts(bio, "Random:\x0a");
  BIO_indent(bio, indent + 2, 80);
  BIO_printf(bio, "gmt_unix_time=0x%08X\x0a", tm);
  ssl_print_hex(bio, indent + 2, "random_bytes", p, 28);
  *pmsg += 32;
  *pmsglen -= 32;
  return 1;
}

c_fn static int ssl_print_signature(BIO * bio, int indent, const SSL_CONNECTION * sc, const unsigned char * * pmsg, size_t * pmsglen) {
  if (*pmsglen < 2)
    return 0;
  if (((&(sc)->ssl)->method->ssl3_enc->enc_flags & 2)) {
    const unsigned char * p = *pmsg;
    unsigned int sigalg = (p[0] << 8) | p[1];
    BIO_indent(bio, indent, 80);
    BIO_printf(bio, "Signature Algorithm: %s (0x%04x)\x0a", do_ssl_trace_str(sigalg, ssl_sigalg_tbl, ((sizeof((ssl_sigalg_tbl))) / (sizeof(((ssl_sigalg_tbl)[0]))))), sigalg);
    *pmsg += 2;
    *pmsglen -= 2;
  }
  return ssl_print_hexbuf(bio, indent, "Signature", 2, pmsg, pmsglen);
}

c_fn static int ssl_print_extension(BIO * bio, int indent, int server, unsigned char mt, int extype, const unsigned char * ext, size_t extlen) {
  size_t xlen;
  size_t share_len;
  unsigned int sigalg;
  uint32_t max_early_data;
  BIO_indent(bio, indent, 80);
  BIO_printf(bio, "extension_type=%s(%d), length=%zu\x0a", do_ssl_trace_str(extype, ssl_exts_tbl, ((sizeof((ssl_exts_tbl))) / (sizeof(((ssl_exts_tbl)[0]))))), extype, extlen);
  switch (extype) {
  case 27:
    if (extlen < 1)
      return 0;
  xlen = ext[0];
  if (extlen != xlen + 1)
    return 0;
  return do_ssl_trace_list(bio, indent + 2, ext + 1, xlen, 2, ssl_comp_cert_tbl, ((sizeof((ssl_comp_cert_tbl))) / (sizeof(((ssl_comp_cert_tbl)[0])))));
  case 1:
    if (extlen < 1)
      return 0;
  xlen = extlen;
  return do_ssl_trace_list(bio, indent + 2, ext, xlen, 1, ssl_mfl_tbl, ((sizeof((ssl_mfl_tbl))) / (sizeof(((ssl_mfl_tbl)[0])))));
  case 11:
    if (extlen < 1)
      return 0;
  xlen = ext[0];
  if (extlen != xlen + 1)
    return 0;
  return do_ssl_trace_list(bio, indent + 2, ext + 1, xlen, 1, ssl_point_tbl, ((sizeof((ssl_point_tbl))) / (sizeof(((ssl_point_tbl)[0])))));
  case 10:
    if (extlen < 2)
      return 0;
  xlen = (ext[0] << 8) | ext[1];
  if (extlen != xlen + 2)
    return 0;
  return do_ssl_trace_list(bio, indent + 2, ext + 2, xlen, 2, ssl_groups_tbl, ((sizeof((ssl_groups_tbl))) / (sizeof(((ssl_groups_tbl)[0])))));
  case 16:
    if (extlen < 2)
      return 0;
  xlen = (ext[0] << 8) | ext[1];
  if (extlen != xlen + 2)
    return 0;
  ext += 2;
  while (xlen > 0) {
    size_t plen = *ext++;
    if (plen + 1 > xlen)
      return 0;
    BIO_indent(bio, indent + 2, 80);
    BIO_write(bio, ext, (int)plen);
    BIO_puts(bio, "\x0a");
    ext += plen;
    xlen -= plen + 1;
  }
  return 1;
  case 13:
    if (extlen < 2)
      return 0;
  xlen = (ext[0] << 8) | ext[1];
  if (extlen != xlen + 2)
    return 0;
  if (xlen & 1)
    return 0;
  ext += 2;
  while (xlen > 0) {
    BIO_indent(bio, indent + 2, 80);
    sigalg = (ext[0] << 8) | ext[1];
    BIO_printf(bio, "%s (0x%04x)\x0a", do_ssl_trace_str(sigalg, ssl_sigalg_tbl, ((sizeof((ssl_sigalg_tbl))) / (sizeof(((ssl_sigalg_tbl)[0]))))), sigalg);
    xlen -= 2;
    ext += 2;
  }
  break;
  case 65281:
    if (extlen < 1)
      return 0;
  xlen = ext[0];
  if (xlen + 1 != extlen)
    return 0;
  ext++;
  if (xlen) {
    if (server) {
      if (xlen & 1)
        return 0;
      xlen >>= 1;
    }
    ssl_print_hex(bio, indent + 4, "client_verify_data", ext, xlen);
    if (server) {
      ext += xlen;
      ssl_print_hex(bio, indent + 4, "server_verify_data", ext, xlen);
    }
  } else {
    BIO_indent(bio, indent + 4, 80);
    BIO_puts(bio, "<EMPTY>\x0a");
  }
  break;
  case 35:
    if (extlen != 0)
      ssl_print_hex(bio, indent + 4, "ticket", ext, extlen);
  break;
  case 51:
    if (server && extlen == 2) {
      int group_id;
      group_id = (ext[0] << 8) | ext[1];
      BIO_indent(bio, indent + 4, 80);
      BIO_printf(bio, "NamedGroup: %s (%d)\x0a", do_ssl_trace_str(group_id, ssl_groups_tbl, ((sizeof((ssl_groups_tbl))) / (sizeof(((ssl_groups_tbl)[0]))))), group_id);
      break;
    }
  if (extlen < 2)
    return 0;
  if (server) {
    xlen = extlen;
  } else {
    xlen = (ext[0] << 8) | ext[1];
    if (extlen != xlen + 2)
      return 0;
    ext += 2;
  }
  for (; xlen > 0; ext += share_len, xlen -= share_len) {
    int group_id;
    if (xlen < 4)
      return 0;
    group_id = (ext[0] << 8) | ext[1];
    share_len = (ext[2] << 8) | ext[3];
    ext += 4;
    xlen -= 4;
    if (xlen < share_len)
      return 0;
    BIO_indent(bio, indent + 4, 80);
    BIO_printf(bio, "NamedGroup: %s (%d)\x0a", do_ssl_trace_str(group_id, ssl_groups_tbl, ((sizeof((ssl_groups_tbl))) / (sizeof(((ssl_groups_tbl)[0]))))), group_id);
    ssl_print_hex(bio, indent + 4, "key_exchange: ", ext, share_len);
  }
  break;
  case 43:
    if (server) {
      int version;
      if (extlen != 2)
        return 0;
      version = (ext[0] << 8) | ext[1];
      BIO_indent(bio, indent + 4, 80);
      BIO_printf(bio, "%s (%d)\x0a", do_ssl_trace_str(version, ssl_version_tbl, ((sizeof((ssl_version_tbl))) / (sizeof(((ssl_version_tbl)[0]))))), version);
      break;
    }
  if (extlen < 1)
    return 0;
  xlen = ext[0];
  if (extlen != xlen + 1)
    return 0;
  return do_ssl_trace_list(bio, indent + 2, ext + 1, xlen, 2, ssl_version_tbl, ((sizeof((ssl_version_tbl))) / (sizeof(((ssl_version_tbl)[0])))));
  case 45:
    if (extlen < 1)
      return 0;
  xlen = ext[0];
  if (extlen != xlen + 1)
    return 0;
  return do_ssl_trace_list(bio, indent + 2, ext + 1, xlen, 1, ssl_psk_kex_modes_tbl, ((sizeof((ssl_psk_kex_modes_tbl))) / (sizeof(((ssl_psk_kex_modes_tbl)[0])))));
  case 42:
    if (mt != 4)
      break;
  if (extlen != 4)
    return 0;
  max_early_data = ((unsigned int)ext[0] << 24) | ((unsigned int)ext[1] << 16) | ((unsigned int)ext[2] << 8) | (unsigned int)ext[3];
  BIO_indent(bio, indent + 2, 80);
  BIO_printf(bio, "max_early_data=%u\x0a", (unsigned int)max_early_data);
  break;
  case 20:
  case 19:
    if (server) {
      if (extlen != 1)
        return 0;
      return do_ssl_trace_list(bio, indent + 2, ext, 1, 1, ssl_cert_type_tbl, ((sizeof((ssl_cert_type_tbl))) / (sizeof(((ssl_cert_type_tbl)[0])))));
    }
  if (extlen < 1)
    return 0;
  xlen = ext[0];
  if (extlen != xlen + 1)
    return 0;
  return do_ssl_trace_list(bio, indent + 2, ext + 1, xlen, 1, ssl_cert_type_tbl, ((sizeof((ssl_cert_type_tbl))) / (sizeof(((ssl_cert_type_tbl)[0])))));
  default:
    BIO_dump_indent(bio, (const char *)ext, (int)extlen, indent + 2);
  }
  return 1;
}

c_fn static int ssl_print_extensions(BIO * bio, int indent, int server, unsigned char mt, const unsigned char * * msgin, size_t * msginlen) {
  size_t extslen;
  size_t msglen = *msginlen;
  const unsigned char * msg = *msgin;
  BIO_indent(bio, indent, 80);
  if (msglen == 0) {
    BIO_puts(bio, "No extensions\x0a");
    return 1;
  }
  if (msglen < 2)
    return 0;
  extslen = (msg[0] << 8) | msg[1];
  msglen -= 2;
  msg += 2;
  if (extslen == 0) {
    BIO_puts(bio, "No extensions\x0a");
    *msgin = msg;
    *msginlen = msglen;
    return 1;
  }
  if (extslen > msglen)
    return 0;
  BIO_printf(bio, "extensions, length = %zu\x0a", extslen);
  msglen -= extslen;
  while (extslen > 0) {
    int extype;
    size_t extlen;
    if (extslen < 4)
      return 0;
    extype = (msg[0] << 8) | msg[1];
    extlen = (msg[2] << 8) | msg[3];
    if (extslen < extlen + 4) {
      BIO_printf(bio, "extensions, extype = %d, extlen = %zu\x0a", extype, extlen);
      BIO_dump_indent(bio, (const char *)msg, (int)extslen, indent + 2);
      return 0;
    }
    msg += 4;
    if (!ssl_print_extension(bio, indent + 2, server, mt, extype, msg, extlen))
      return 0;
    msg += extlen;
    extslen -= extlen + 4;
  }
  *msgin = msg;
  *msginlen = msglen;
  return 1;
}

c_fn static int ssl_print_client_hello(BIO * bio, const SSL_CONNECTION * sc, int indent, const unsigned char * msg, size_t msglen) {
  size_t len;
  unsigned int cs;
  if (!ssl_print_version(bio, indent, "client_version", &msg, &msglen, ((void *)0)))
    return 0;
  if (!ssl_print_random(bio, indent, &msg, &msglen))
    return 0;
  if (!ssl_print_hexbuf(bio, indent, "session_id", 1, &msg, &msglen))
    return 0;
  if (((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    if (!ssl_print_hexbuf(bio, indent, "cookie", 1, &msg, &msglen))
      return 0;
  }
  if (msglen < 2)
    return 0;
  len = (msg[0] << 8) | msg[1];
  msg += 2;
  msglen -= 2;
  BIO_indent(bio, indent, 80);
  BIO_printf(bio, "cipher_suites (len=%zu)\x0a", len);
  if (msglen < len || len & 1)
    return 0;
  while (len > 0) {
    cs = (msg[0] << 8) | msg[1];
    BIO_indent(bio, indent + 2, 80);
    BIO_printf(bio, "{0x%02X, 0x%02X} %s\x0a", msg[0], msg[1], do_ssl_trace_str(cs, ssl_ciphers_tbl, ((sizeof((ssl_ciphers_tbl))) / (sizeof(((ssl_ciphers_tbl)[0]))))));
    msg += 2;
    msglen -= 2;
    len -= 2;
  }
  if (msglen < 1)
    return 0;
  len = msg[0];
  msg++;
  msglen.-;
  if (msglen < len)
    return 0;
  BIO_indent(bio, indent, 80);
  BIO_printf(bio, "compression_methods (len=%zu)\x0a", len);
  while (len > 0) {
    BIO_indent(bio, indent + 2, 80);
    BIO_printf(bio, "%s (0x%02X)\x0a", do_ssl_trace_str(msg[0], ssl_comp_tbl, ((sizeof((ssl_comp_tbl))) / (sizeof(((ssl_comp_tbl)[0]))))), msg[0]);
    msg++;
    msglen.-;
    len.-;
  }
  if (!ssl_print_extensions(bio, indent, 0, 1, &msg, &msglen))
    return 0;
  return 1;
}

c_fn static int dtls_print_hello_vfyrequest(BIO * bio, int indent, const unsigned char * msg, size_t msglen) {
  if (!ssl_print_version(bio, indent, "server_version", &msg, &msglen, ((void *)0)))
    return 0;
  if (!ssl_print_hexbuf(bio, indent, "cookie", 1, &msg, &msglen))
    return 0;
  return 1;
}

c_fn static int ssl_print_server_hello(BIO * bio, int indent, const unsigned char * msg, size_t msglen) {
  unsigned int cs;
  unsigned int vers;
  if (!ssl_print_version(bio, indent, "server_version", &msg, &msglen, &vers))
    return 0;
  if (!ssl_print_random(bio, indent, &msg, &msglen))
    return 0;
  if (vers != 772 && vers != 65276 && !ssl_print_hexbuf(bio, indent, "session_id", 1, &msg, &msglen))
    return 0;
  if (msglen < 2)
    return 0;
  cs = (msg[0] << 8) | msg[1];
  BIO_indent(bio, indent, 80);
  BIO_printf(bio, "cipher_suite {0x%02X, 0x%02X} %s\x0a", msg[0], msg[1], do_ssl_trace_str(cs, ssl_ciphers_tbl, ((sizeof((ssl_ciphers_tbl))) / (sizeof(((ssl_ciphers_tbl)[0]))))));
  msg += 2;
  msglen -= 2;
  if (vers != 772 && vers != 65276) {
    if (msglen < 1)
      return 0;
    BIO_indent(bio, indent, 80);
    BIO_printf(bio, "compression_method: %s (0x%02X)\x0a", do_ssl_trace_str(msg[0], ssl_comp_tbl, ((sizeof((ssl_comp_tbl))) / (sizeof(((ssl_comp_tbl)[0]))))), msg[0]);
    msg++;
    msglen.-;
  }
  if (!ssl_print_extensions(bio, indent, 1, 2, &msg, &msglen))
    return 0;
  return 1;
}

c_fn static int ssl_get_keyex(const char * * pname, const SSL_CONNECTION * sc) {
  unsigned long alg_k;
  if (sc->s3.tmp.new_cipher == ((void *)0)) {
    *pname = "UNKNOWN";
    return 0;
  }
  alg_k = sc->s3.tmp.new_cipher->algorithm_mkey;
  if (alg_k & 1U) {
    *pname = "rsa";
    return 1U;
  }
  if (alg_k & 2U) {
    *pname = "DHE";
    return 2U;
  }
  if (alg_k & 4U) {
    *pname = "ECDHE";
    return 4U;
  }
  if (alg_k & 8U) {
    *pname = "PSK";
    return 8U;
  }
  if (alg_k & 64U) {
    *pname = "RSAPSK";
    return 64U;
  }
  if (alg_k & 256U) {
    *pname = "DHEPSK";
    return 256U;
  }
  if (alg_k & 128U) {
    *pname = "ECDHEPSK";
    return 128U;
  }
  if (alg_k & 32U) {
    *pname = "SRP";
    return 32U;
  }
  if (alg_k & 16U) {
    *pname = "GOST";
    return 16U;
  }
  if (alg_k & 512U) {
    *pname = "GOST18";
    return 512U;
  }
  *pname = "UNKNOWN";
  return 0;
}

c_fn static int ssl_print_client_keyex(BIO * bio, int indent, const SSL_CONNECTION * sc, const unsigned char * msg, size_t msglen) {
  const char * algname;
  int id = ssl_get_keyex(&algname, sc);
  BIO_indent(bio, indent, 80);
  BIO_printf(bio, "KeyExchangeAlgorithm=%s\x0a", algname);
  if (id & (8U | 64U | 128U | 256U)) {
    if (!ssl_print_hexbuf(bio, indent + 2, "psk_identity", 2, &msg, &msglen))
      return 0;
  }
  switch (id) {
  case 1U:
  case 64U:
    if (!ssl_print_hexbuf(bio, indent + 2, "EncryptedPreMasterSecret", 2, &msg, &msglen))
      return 0;
  break;
  case 2U:
  case 256U:
    if (!ssl_print_hexbuf(bio, indent + 2, "dh_Yc", 2, &msg, &msglen))
      return 0;
  break;
  case 4U:
  case 128U:
    if (!ssl_print_hexbuf(bio, indent + 2, "ecdh_Yc", 1, &msg, &msglen))
      return 0;
  break;
  case 16U:
    ssl_print_hex(bio, indent + 2, "GostKeyTransportBlob", msg, msglen);
  msglen = 0;
  break;
  case 512U:
    ssl_print_hex(bio, indent + 2, "GOST-wrapped PreMasterSecret", msg, msglen);
  msglen = 0;
  break;
  }
  return !msglen;
}

c_fn static int ssl_print_server_keyex(BIO * bio, int indent, const SSL_CONNECTION * sc, const unsigned char * msg, size_t msglen) {
  const char * algname;
  int id = ssl_get_keyex(&algname, sc);
  BIO_indent(bio, indent, 80);
  BIO_printf(bio, "KeyExchangeAlgorithm=%s\x0a", algname);
  if (id & (8U | 64U | 128U | 256U)) {
    if (!ssl_print_hexbuf(bio, indent + 2, "psk_identity_hint", 2, &msg, &msglen))
      return 0;
  }
  switch (id) {
  case 1U:
    if (!ssl_print_hexbuf(bio, indent + 2, "rsa_modulus", 2, &msg, &msglen))
      return 0;
  if (!ssl_print_hexbuf(bio, indent + 2, "rsa_exponent", 2, &msg, &msglen))
    return 0;
  break;
  case 2U:
  case 256U:
    if (!ssl_print_hexbuf(bio, indent + 2, "dh_p", 2, &msg, &msglen))
      return 0;
  if (!ssl_print_hexbuf(bio, indent + 2, "dh_g", 2, &msg, &msglen))
    return 0;
  if (!ssl_print_hexbuf(bio, indent + 2, "dh_Ys", 2, &msg, &msglen))
    return 0;
  break;
  case 4U:
  case 128U:
    if (msglen < 1)
      return 0;
  BIO_indent(bio, indent + 2, 80);
  if (msg[0] == 1)
    BIO_puts(bio, "explicit_prime\x0a");
  else
    if (msg[0] == 2)
      BIO_puts(bio, "explicit_char2\x0a");
    else
      if (msg[0] == 3) {
        int curve;
        if (msglen < 3)
          return 0;
        curve = (msg[1] << 8) | msg[2];
        BIO_printf(bio, "named_curve: %s (%d)\x0a", do_ssl_trace_str(curve, ssl_groups_tbl, ((sizeof((ssl_groups_tbl))) / (sizeof(((ssl_groups_tbl)[0]))))), curve);
        msg += 3;
        msglen -= 3;
        if (!ssl_print_hexbuf(bio, indent + 2, "point", 1, &msg, &msglen))
          return 0;
      } else {
        BIO_printf(bio, "UNKNOWN CURVE PARAMETER TYPE %d\x0a", msg[0]);
        return 0;
      }
  break;
  case 8U:
  case 64U:
    break;
  }
  if (!(id & (8U | 64U | 128U | 256U)))
    ssl_print_signature(bio, indent, sc, &msg, &msglen);
  return !msglen;
}

c_fn static int ssl_print_certificate(BIO * bio, const SSL_CONNECTION * sc, int indent, const unsigned char * * pmsg, size_t * pmsglen) {
  size_t msglen = *pmsglen;
  size_t clen;
  X509 * x;
  const unsigned char * p = *pmsg;
  const unsigned char * q;
  SSL_CTX * ctx = ((sc)->ssl.ctx);
  if (msglen < 3)
    return 0;
  clen = (p[0] << 16) | (p[1] << 8) | p[2];
  if (msglen < clen + 3)
    return 0;
  q = p + 3;
  BIO_indent(bio, indent, 80);
  BIO_printf(bio, "ASN.1Cert, length=%zu", clen);
  x = X509_new_ex(ctx->libctx, ctx->propq);
  if (x != ((void *)0) && d2i_X509(&x, &q, (long)clen) == ((void *)0)) {
    X509_free(x);
    x = ((void *)0);
  }
  if (x == ((void *)0))
    BIO_puts(bio, "<UNPARSABLE CERTIFICATE>\x0a");
  else {
    BIO_puts(bio, "\x0a------details-----\x0a");
    X509_print_ex(bio, x, ((1 | 2 | 4 | 16 | 256 | 512) | 8 | (2 << 16) | (1 << 23) | 0), 0);
    PEM_write_bio_X509(bio, x);
    BIO_puts(bio, "------------------\x0a");
    X509_free(x);
  }
  if (q != p + 3 + clen) {
    BIO_puts(bio, "<TRAILING GARBAGE AFTER CERTIFICATE>\x0a");
  }
  *pmsg += clen + 3;
  *pmsglen -= clen + 3;
  return 1;
}

c_fn static int ssl_print_raw_public_key(BIO * bio, const SSL_CONNECTION * sc, int server, int indent, const unsigned char * * pmsg, size_t * pmsglen) {
  EVP_PKEY * pkey;
  size_t clen;
  const unsigned char * msg = *pmsg;
  size_t msglen = *pmsglen;
  int has_spki_len;
  has_spki_len = ((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) ? ((((sc->version) == 256) ? 65280 : (sc->version)) < (((65277) == 256) ? 65280 : (65277))) : sc->version > 771;
  if (has_spki_len) {
    if (msglen < 3)
      return 0;
    clen = (msg[0] << 16) | (msg[1] << 8) | msg[2];
    if (msglen < clen + 3)
      return 0;
    msg += 3;
    *pmsg += clen + 3;
    *pmsglen -= clen + 3;
  } else {
    clen = msglen;
    *pmsg += msglen;
    *pmsglen -= msglen;
  }
  BIO_indent(bio, indent, 80);
  BIO_printf(bio, "raw_public_key, length=%zu\x0a", clen);
  pkey = d2i_PUBKEY_ex(((void *)0), &msg, (long)clen, sc->ssl.ctx->libctx, sc->ssl.ctx->propq);
  if (pkey == ((void *)0))
    return 0;
  EVP_PKEY_print_public(bio, pkey, indent + 2, ((void *)0));
  EVP_PKEY_free(pkey);
  return 1;
}

c_fn static int ssl_print_certificates(BIO * bio, const SSL_CONNECTION * sc, int server, int indent, const unsigned char * msg, size_t msglen) {
  size_t clen;
  if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536)) && !ssl_print_hexbuf(bio, indent, "context", 1, &msg, &msglen))
    return 0;
  if (msglen < 3)
    return 0;
  clen = (msg[0] << 16) | (msg[1] << 8) | msg[2];
  if (msglen != clen + 3)
    return 0;
  msg += 3;
  if ((server && sc->ext.server_cert_type == 2) || (!server && sc->ext.client_cert_type == 2)) {
    if (!ssl_print_raw_public_key(bio, sc, server, indent, &msg, &clen))
      return 0;
    if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536)) && !ssl_print_extensions(bio, indent + 2, server, 11, &msg, &clen))
      return 0;
    return 1;
  }
  BIO_indent(bio, indent, 80);
  BIO_printf(bio, "certificate_list, length=%zu\x0a", clen);
  while (clen > 0) {
    if (!ssl_print_certificate(bio, sc, indent + 2, &msg, &clen))
      return 0;
    if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536)) && !ssl_print_extensions(bio, indent + 2, server, 11, &msg, &clen))
      return 0;
  }
  return 1;
}

c_fn static int ssl_print_compressed_certificates(BIO * bio, const SSL_CONNECTION * sc, int server, int indent, const unsigned char * msg, size_t msglen) {
  size_t uclen;
  size_t clen;
  unsigned int alg;
  int ret = 1;
  if (msglen < 8)
    return 0;
  alg = (msg[0] << 8) | msg[1];
  uclen = (msg[2] << 16) | (msg[3] << 8) | msg[4];
  clen = (msg[5] << 16) | (msg[6] << 8) | msg[7];
  if (msglen != clen + 8)
    return 0;
  msg += 8;
  BIO_indent(bio, indent, 80);
  BIO_printf(bio, "Compression type=%s (0x%04x)\x0a", do_ssl_trace_str(alg, ssl_comp_cert_tbl, ((sizeof((ssl_comp_cert_tbl))) / (sizeof(((ssl_comp_cert_tbl)[0]))))), alg);
  BIO_indent(bio, indent, 80);
  BIO_printf(bio, "Uncompressed length=%zu\x0a", uclen);
  BIO_indent(bio, indent, 80);
  if (clen > 0)
    BIO_printf(bio, "Compressed length=%zu, Ratio=%f:1\x0a", clen, (float)uclen / (float)clen);
  else
    BIO_printf(bio, "Compressed length=%zu, Ratio=unknown\x0a", clen);
  BIO_dump_indent(bio, (const char *)msg, (int)clen, indent);
  return ret;
}

c_fn static int ssl_print_cert_request(BIO * bio, int indent, const SSL_CONNECTION * sc, const unsigned char * msg, size_t msglen) {
  size_t xlen;
  unsigned int sigalg;
  if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536))) {
    if (!ssl_print_hexbuf(bio, indent, "request_context", 1, &msg, &msglen))
      return 0;
    if (!ssl_print_extensions(bio, indent, 1, 13, &msg, &msglen))
      return 0;
    return 1;
  } else {
    if (msglen < 1)
      return 0;
    xlen = msg[0];
    if (msglen < xlen + 1)
      return 0;
    msg++;
    BIO_indent(bio, indent, 80);
    BIO_printf(bio, "certificate_types (len=%zu)\x0a", xlen);
    if (!do_ssl_trace_list(bio, indent + 2, msg, xlen, 1, ssl_ctype_tbl, ((sizeof((ssl_ctype_tbl))) / (sizeof(((ssl_ctype_tbl)[0]))))))
      return 0;
    msg += xlen;
    msglen -= xlen + 1;
  }
  if (((&(sc)->ssl)->method->ssl3_enc->enc_flags & 2)) {
    if (msglen < 2)
      return 0;
    xlen = (msg[0] << 8) | msg[1];
    if (msglen < xlen + 2 || (xlen & 1))
      return 0;
    msg += 2;
    msglen -= xlen + 2;
    BIO_indent(bio, indent, 80);
    BIO_printf(bio, "signature_algorithms (len=%zu)\x0a", xlen);
    while (xlen > 0) {
      BIO_indent(bio, indent + 2, 80);
      sigalg = (msg[0] << 8) | msg[1];
      BIO_printf(bio, "%s (0x%04x)\x0a", do_ssl_trace_str(sigalg, ssl_sigalg_tbl, ((sizeof((ssl_sigalg_tbl))) / (sizeof(((ssl_sigalg_tbl)[0]))))), sigalg);
      xlen -= 2;
      msg += 2;
    }
    msg += xlen;
  }
  if (msglen < 2)
    return 0;
  xlen = (msg[0] << 8) | msg[1];
  BIO_indent(bio, indent, 80);
  if (msglen < xlen + 2)
    return 0;
  msg += 2;
  msglen -= 2 + xlen;
  BIO_printf(bio, "certificate_authorities (len=%zu)\x0a", xlen);
  while (xlen > 0) {
    size_t dlen;
    X509_NAME * nm;
    const unsigned char * p;
    if (xlen < 2)
      return 0;
    dlen = (msg[0] << 8) | msg[1];
    if (xlen < dlen + 2)
      return 0;
    msg += 2;
    BIO_indent(bio, indent + 2, 80);
    BIO_printf(bio, "DistinguishedName (len=%zu): ", dlen);
    p = msg;
    nm = d2i_X509_NAME(((void *)0), &p, (long)dlen);
    if (!nm) {
      BIO_puts(bio, "<UNPARSABLE DN>\x0a");
    } else {
      X509_NAME_print_ex(bio, nm, 0, ((1 | 2 | 4 | 16 | 256 | 512) | 8 | (2 << 16) | (1 << 23) | 0));
      BIO_puts(bio, "\x0a");
      X509_NAME_free(nm);
    }
    xlen -= dlen + 2;
    msg += dlen;
  }
  if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536))) {
    if (!ssl_print_hexbuf(bio, indent, "request_extensions", 2, &msg, &msglen))
      return 0;
  }
  return msglen == 0;
}

c_fn static int ssl_print_ticket(BIO * bio, int indent, const SSL_CONNECTION * sc, const unsigned char * msg, size_t msglen) {
  unsigned int tick_life;
  if (msglen == 0) {
    BIO_indent(bio, indent + 2, 80);
    BIO_puts(bio, "No Ticket\x0a");
    return 1;
  }
  if (msglen < 4)
    return 0;
  tick_life = ((unsigned int)msg[0] << 24) | ((unsigned int)msg[1] << 16) | ((unsigned int)msg[2] << 8) | (unsigned int)msg[3];
  msglen -= 4;
  msg += 4;
  BIO_indent(bio, indent + 2, 80);
  BIO_printf(bio, "ticket_lifetime_hint=%u\x0a", tick_life);
  if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536))) {
    unsigned int ticket_age_add;
    if (msglen < 4)
      return 0;
    ticket_age_add = ((unsigned int)msg[0] << 24) | ((unsigned int)msg[1] << 16) | ((unsigned int)msg[2] << 8) | (unsigned int)msg[3];
    msglen -= 4;
    msg += 4;
    BIO_indent(bio, indent + 2, 80);
    BIO_printf(bio, "ticket_age_add=%u\x0a", ticket_age_add);
    if (!ssl_print_hexbuf(bio, indent + 2, "ticket_nonce", 1, &msg, &msglen))
      return 0;
  }
  if (!ssl_print_hexbuf(bio, indent + 2, "ticket", 2, &msg, &msglen))
    return 0;
  if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536)) && !ssl_print_extensions(bio, indent + 2, 0, 4, &msg, &msglen))
    return 0;
  if (msglen)
    return 0;
  return 1;
}

c_fn static int ssl_print_handshake(BIO * bio, const SSL_CONNECTION * sc, int server, const unsigned char * msg, size_t msglen, int indent) {
  size_t hlen;
  unsigned char htype;
  if (msglen < 4)
    return 0;
  htype = msg[0];
  hlen = (msg[1] << 16) | (msg[2] << 8) | msg[3];
  BIO_indent(bio, indent, 80);
  BIO_printf(bio, "%s, Length=%zu\x0a", do_ssl_trace_str(htype, ssl_handshake_tbl, ((sizeof((ssl_handshake_tbl))) / (sizeof(((ssl_handshake_tbl)[0]))))), hlen);
  msg += 4;
  msglen -= 4;
  if (((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    if (msglen < 8)
      return 0;
    BIO_indent(bio, indent, 80);
    BIO_printf(bio, "message_seq=%d, fragment_offset=%d, fragment_length=%d\x0a", (msg[0] << 8) | msg[1], (msg[2] << 16) | (msg[3] << 8) | msg[4], (msg[5] << 16) | (msg[6] << 8) | msg[7]);
    msg += 8;
    msglen -= 8;
  }
  if (msglen < hlen)
    return 0;
  switch (htype) {
  case 1:
    if (!ssl_print_client_hello(bio, sc, indent + 2, msg, msglen))
      return 0;
  break;
  case 3:
    if (!dtls_print_hello_vfyrequest(bio, indent + 2, msg, msglen))
      return 0;
  break;
  case 2:
    if (!ssl_print_server_hello(bio, indent + 2, msg, msglen))
      return 0;
  break;
  case 12:
    if (!ssl_print_server_keyex(bio, indent + 2, sc, msg, msglen))
      return 0;
  break;
  case 16:
    if (!ssl_print_client_keyex(bio, indent + 2, sc, msg, msglen))
      return 0;
  break;
  case 11:
    if (!ssl_print_certificates(bio, sc, server, indent + 2, msg, msglen))
      return 0;
  break;
  case 25:
    if (!ssl_print_compressed_certificates(bio, sc, server, indent + 2, msg, msglen))
      return 0;
  break;
  case 15:
    if (!ssl_print_signature(bio, indent + 2, sc, &msg, &msglen))
      return 0;
  break;
  case 13:
    if (!ssl_print_cert_request(bio, indent + 2, sc, msg, msglen))
      return 0;
  break;
  case 20:
    ssl_print_hex(bio, indent + 2, "verify_data", msg, msglen);
  break;
  case 5:
  case 14:
    if (msglen != 0)
      ssl_print_hex(bio, indent + 2, "unexpected value", msg, msglen);
  break;
  case 4:
    if (!ssl_print_ticket(bio, indent + 2, sc, msg, msglen))
      return 0;
  break;
  case 8:
    if (!ssl_print_extensions(bio, indent + 2, 1, 8, &msg, &msglen))
      return 0;
  break;
  case 24:
    if (msglen != 1) {
      ssl_print_hex(bio, indent + 2, "unexpected value", msg, msglen);
      return 0;
    }
  if (!do_ssl_trace_list(bio, indent + 2, msg, msglen, 1, ssl_key_update_tbl, ((sizeof((ssl_key_update_tbl))) / (sizeof(((ssl_key_update_tbl)[0]))))))
    return 0;
  break;
  default:
    BIO_indent(bio, indent + 2, 80);
  BIO_puts(bio, "Unsupported, hex dump follows:\x0a");
  BIO_dump_indent(bio, (const char *)msg, (int)msglen, indent + 4);
  }
  return 1;
}

c_fn void SSL_trace(int write_p, int version, int content_type, const void * buf, size_t msglen, SSL * ssl, void * arg) {
  const unsigned char * msg = buf;
  BIO * bio = arg;
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  QUIC_CONNECTION * qc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 128 ? (QUIC_CONNECTION *)(ssl) : ((void *)0)));
  if (qc != ((void *)0)) {
    if (ossl_quic_trace(write_p, version, content_type, buf, msglen, ssl, arg))
      return;
  }
  if (sc == ((void *)0))
    return;
  if (bio == ((void *)0) || (msg == ((void *)0) && msglen > 0))
    return;
  switch (content_type) {
  case 256:
    {
      int hvers;
      if (msglen < (size_t)(((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) ? 13 : 5)) {
        BIO_puts(bio, write_p ? "Sent" : "Received");
        ssl_print_hex(bio, 0, " too short message", msg, msglen);
        break;
      }
      hvers = msg[1] << 8 | msg[2];
      BIO_puts(bio, write_p ? "Sent" : "Received");
      BIO_printf(bio, " TLS Record\x0aHeader:\x0a  Version = %s (0x%x)\x0a", do_ssl_trace_str(hvers, ssl_version_tbl, ((sizeof((ssl_version_tbl))) / (sizeof(((ssl_version_tbl)[0]))))), hvers);
      if (((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8)) {
        BIO_printf(bio, "  epoch=%d, sequence_number=%04x%04x%04x\x0a", (msg[3] << 8 | msg[4]), (msg[5] << 8 | msg[6]), (msg[7] << 8 | msg[8]), (msg[9] << 8 | msg[10]));
      }
      BIO_printf(bio, "  Content Type = %s (%d)\x0a  Length = %d", do_ssl_trace_str(msg[0], ssl_content_tbl, ((sizeof((ssl_content_tbl))) / (sizeof(((ssl_content_tbl)[0]))))), msg[0], msg[msglen - 2] << 8 | msg[msglen - 1]);
    }
  break;
  case 257:
    if (msglen < 1 || msg == ((void *)0))
      BIO_puts(bio, "  Inner Content Type = <EMPTY>");
    else
      BIO_printf(bio, "  Inner Content Type = %s (%d)", do_ssl_trace_str(msg[0], ssl_content_tbl, ((sizeof((ssl_content_tbl))) / (sizeof(((ssl_content_tbl)[0]))))), msg[0]);
  break;
  case 22:
    if (!ssl_print_handshake(bio, sc, sc->server ? write_p : !write_p, msg, msglen, 4))
      BIO_printf(bio, "Message length parse error!\x0a");
  break;
  case 20:
    if (msglen == 1 && msg[0] == 1)
      BIO_puts(bio, "    change_cipher_spec (1)\x0a");
    else
      ssl_print_hex(bio, 4, "unknown value", msg, msglen);
  break;
  case 21:
    if (msglen != 2)
      BIO_puts(bio, "    Illegal Alert Length\x0a");
    else {
      BIO_printf(bio, "    Level=%s(%d), description=%s(%d)\x0a", SSL_alert_type_string_long(msg[0] << 8), msg[0], SSL_alert_desc_string_long(msg[1]), msg[1]);
    }
  }
  BIO_puts(bio, "\x0a");
}

c_tu_end sourceTU

end OpenSSL.Ssl.T1Trce
