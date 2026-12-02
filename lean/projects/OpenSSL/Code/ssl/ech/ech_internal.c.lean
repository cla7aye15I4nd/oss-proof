import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslEch.EchInternal

open C99

c_tu_begin sourceTU "ssl/ech/ech_internal.c"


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

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto OPENSSL_STACK * OPENSSL_sk_deep_copy(const OPENSSL_STACK * arg0, OPENSSL_sk_copyfunc c, OPENSSL_sk_freefunc f);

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

c_proto int OPENSSL_strncasecmp(const char * s1, const char * s2, size_t n);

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

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_typedef_fn int BIO_info_cb(BIO *, int, int);

c_struct bio_msg_st {
  void * data;
  size_t data_len;
  BIO_ADDR * peer;
  BIO_ADDR * local;
  uint64_t flags;
};

c_typedef struct bio_msg_st BIO_MSG;

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_proto int BIO_dump_indent(BIO * b, const void * bytes, int len, int indent);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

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

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto int EVP_PKEY_up_ref(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_name(OSSL_LIB_CTX * libctx, const char * name, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_derive_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_derive(EVP_PKEY_CTX * ctx, unsigned char * key, size_t * keylen);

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

c_typedef struct {
  uint16_t kem_id;
  uint16_t kdf_id;
  uint16_t aead_id;
} OSSL_HPKE_SUITE;

c_fwd struct ossl_hpke_ctx_st;

c_typedef struct ossl_hpke_ctx_st OSSL_HPKE_CTX;

c_proto OSSL_HPKE_CTX * OSSL_HPKE_CTX_new(int mode, OSSL_HPKE_SUITE suite, int role, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void OSSL_HPKE_CTX_free(OSSL_HPKE_CTX * ctx);

c_proto int OSSL_HPKE_seal(OSSL_HPKE_CTX * ctx, unsigned char * ct, size_t * ctlen, const unsigned char * aad, size_t aadlen, const unsigned char * pt, size_t ptlen);

c_proto int OSSL_HPKE_decap(OSSL_HPKE_CTX * ctx, const unsigned char * enc, size_t enclen, EVP_PKEY * recippriv, const unsigned char * info, size_t infolen);

c_proto int OSSL_HPKE_open(OSSL_HPKE_CTX * ctx, unsigned char * pt, size_t * ptlen, const unsigned char * aad, size_t aadlen, const unsigned char * ct, size_t ctlen);

c_proto int OSSL_HPKE_CTX_set_seq(OSSL_HPKE_CTX * ctx, uint64_t seq);

c_proto int OSSL_HPKE_suite_check(OSSL_HPKE_SUITE suite);

c_proto int OSSL_HPKE_get_grease_value(const OSSL_HPKE_SUITE * suite_in, OSSL_HPKE_SUITE * suite, unsigned char * enc, size_t * enclen, unsigned char * ct, size_t ctlen, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int OSSL_HPKE_str2suite(const char * str, OSSL_HPKE_SUITE * suite);

c_proto void OSSL_ECHSTORE_free(OSSL_ECHSTORE * es);

c_proto int OSSL_ECHSTORE_get1_info(OSSL_ECHSTORE * es, int index, time_t * loaded_secs, char * * public_name, char * * echconfig, int * has_private, int * for_retry);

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

c_proto struct stack_st_SSL_CIPHER * SSL_get_ciphers(const SSL * s);

c_typedef int (*ssl_ct_validation_cb)(const CT_POLICY_EVAL_CTX *, const struct stack_st_SCT *, void *);

c_typedef int SSL_TICKET_STATUS;

c_typedef int SSL_TICKET_RETURN;

c_typedef int (*SSL_CTX_generate_session_ticket_fn)(SSL *, void *);

c_typedef SSL_TICKET_RETURN (*SSL_CTX_decrypt_session_ticket_fn)(SSL *, SSL_SESSION *, const unsigned char *, size_t, SSL_TICKET_STATUS, void *);

c_typedef unsigned int (*DTLS_timer_cb)(SSL *, unsigned int);

c_typedef int (*SSL_allow_early_data_cb_fn)(SSL *, void *);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto int EVP_PKEY_CTX_set_hkdf_md(EVP_PKEY_CTX * ctx, const EVP_MD * md);

c_proto int EVP_PKEY_CTX_set1_hkdf_salt(EVP_PKEY_CTX * ctx, const unsigned char * salt, int saltlen);

c_proto int EVP_PKEY_CTX_set1_hkdf_key(EVP_PKEY_CTX * ctx, const unsigned char * key, int keylen);

c_proto int EVP_PKEY_CTX_set_hkdf_mode(EVP_PKEY_CTX * ctx, int mode);

c_proto int ossl_ech_make_enc_info(const unsigned char * encoding, size_t encoding_length, unsigned char * info, size_t * info_len);

c_proto int ossl_ech_helper_get_ch_offsets(const unsigned char * ch, size_t ch_len, size_t * sessid_off, size_t * exts_off, size_t * exts_len, size_t * ech_off, uint16_t * echtype, size_t * ech_len, size_t * sni_off, size_t * sni_len, int * inner);

c_fwd struct ssl_token_store_st;

c_typedef struct ssl_token_store_st SSL_TOKEN_STORE;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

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

c_fn static inline void PACKET_null_init(PACKET * pkt) {
  pkt->curr = pkt->msgstart = ((void *)0);
  pkt->remaining = 0;
}

c_fn static inline int PACKET_peek_sub_packet(const PACKET * pkt, PACKET * subpkt, size_t len) {
  if (PACKET_remaining(pkt) < len)
    return 0;
  if (!PACKET_buf_init(subpkt, pkt->curr, len))
    return 0;
  subpkt->msgstart = pkt->msgstart;
  return 1;
}

c_fn static inline int PACKET_get_sub_packet(PACKET * pkt, PACKET * subpkt, size_t len) {
  if (!PACKET_peek_sub_packet(pkt, subpkt, len))
    return 0;
  packet_forward(pkt, len);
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

c_fn static inline int PACKET_forward(PACKET * pkt, size_t len) {
  if (PACKET_remaining(pkt) < len)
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

c_fn static inline int WPACKET_init(WPACKET * pkt, BUF_MEM * buf) {
  return WPACKET_init_int(pkt, buf);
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

c_fn static inline int WPACKET_memcpy(WPACKET * pkt, const void * src, size_t len) {
  return WPACKET_memcpy_int(pkt, src, len);
}

c_fn static inline int WPACKET_sub_memcpy__(WPACKET * pkt, const void * src, size_t len, size_t lenbytes) {
  return WPACKET_sub_memcpy___int(pkt, src, len, lenbytes);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
}

c_fn static inline int WPACKET_get_length(WPACKET * pkt, size_t * len) {
  return WPACKET_get_length_int(pkt, len);
}

c_fn static inline unsigned char * WPACKET_get_curr(WPACKET * pkt) {
  return WPACKET_get_curr_int(pkt);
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

c_struct bio_method_st {
  int type;
  char * name;
  int (*bwrite)(BIO *, const char *, size_t, size_t *);
  int (*bwrite_old)(BIO *, const char *, int);
  int (*bread)(BIO *, char *, size_t, size_t *);
  int (*bread_old)(BIO *, char *, int);
  int (*bputs)(BIO *, const char *);
  int (*bgets)(BIO *, char *, int);
  long (*ctrl)(BIO *, int, long, void *);
  int (*create)(BIO *);
  int (*destroy)(BIO *);
  long (*callback_ctrl)(BIO *, int, BIO_info_cb *);
  int (*bsendmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
  int (*brecvmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
};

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

c_struct ossl_echext_st {
  uint16_t type;
  uint16_t len;
  unsigned char * val;
};

c_typedef struct ossl_echext_st OSSL_ECHEXT;

c_fwd struct stack_st_OSSL_ECHEXT;

c_typedef void (*sk_OSSL_ECHEXT_freefunc)(OSSL_ECHEXT *);

c_typedef OSSL_ECHEXT * (*sk_OSSL_ECHEXT_copyfunc)(const OSSL_ECHEXT *);

c_fn static inline void sk_OSSL_ECHEXT_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_ECHEXT_freefunc freefunc = (sk_OSSL_ECHEXT_freefunc)freefunc_arg;
  freefunc((OSSL_ECHEXT *)ptr);
}

c_fn static inline void * sk_OSSL_ECHEXT_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_ECHEXT_copyfunc copyfunc = (sk_OSSL_ECHEXT_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_ECHEXT *)ptr);
}

c_fn static inline int sk_OSSL_ECHEXT_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_ECHEXT *const *, const OSSL_ECHEXT *const *) = (int (*)(const OSSL_ECHEXT *const *, const OSSL_ECHEXT *const *))(cmp);
  const OSSL_ECHEXT *const * at = (const OSSL_ECHEXT *const *)a;
  const OSSL_ECHEXT *const * bt = (const OSSL_ECHEXT *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_ECHEXT * sk_OSSL_ECHEXT_deep_copy(const struct stack_st_OSSL_ECHEXT * sk, sk_OSSL_ECHEXT_copyfunc copyfunc, sk_OSSL_ECHEXT_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_ECHEXT_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_ECHEXT_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_ECHEXT_copyfunc_thunk);
  return (struct stack_st_OSSL_ECHEXT *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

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

c_struct ech_encch_st {
  uint16_t kdf_id;
  uint16_t aead_id;
  uint8_t config_id;
  size_t enc_len;
  unsigned char * enc;
  size_t payload_len;
  unsigned char * payload;
};

c_typedef struct ech_encch_st OSSL_ECH_ENCCH;

c_fwd struct stack_st_OSSL_ECHSTORE_ENTRY;

c_typedef void (*sk_OSSL_ECHSTORE_ENTRY_freefunc)(OSSL_ECHSTORE_ENTRY *);

c_typedef OSSL_ECHSTORE_ENTRY * (*sk_OSSL_ECHSTORE_ENTRY_copyfunc)(const OSSL_ECHSTORE_ENTRY *);

c_fn static inline void sk_OSSL_ECHSTORE_ENTRY_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_ECHSTORE_ENTRY_freefunc freefunc = (sk_OSSL_ECHSTORE_ENTRY_freefunc)freefunc_arg;
  freefunc((OSSL_ECHSTORE_ENTRY *)ptr);
}

c_fn static inline void * sk_OSSL_ECHSTORE_ENTRY_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_ECHSTORE_ENTRY_copyfunc copyfunc = (sk_OSSL_ECHSTORE_ENTRY_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_ECHSTORE_ENTRY *)ptr);
}

c_fn static inline int sk_OSSL_ECHSTORE_ENTRY_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_ECHSTORE_ENTRY *const *, const OSSL_ECHSTORE_ENTRY *const *) = (int (*)(const OSSL_ECHSTORE_ENTRY *const *, const OSSL_ECHSTORE_ENTRY *const *))(cmp);
  const OSSL_ECHSTORE_ENTRY *const * at = (const OSSL_ECHSTORE_ENTRY *const *)a;
  const OSSL_ECHSTORE_ENTRY *const * bt = (const OSSL_ECHSTORE_ENTRY *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_ECHSTORE_ENTRY_num(const struct stack_st_OSSL_ECHSTORE_ENTRY * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ECHSTORE_ENTRY * sk_OSSL_ECHSTORE_ENTRY_value(const struct stack_st_OSSL_ECHSTORE_ENTRY * sk, int idx) {
  return (OSSL_ECHSTORE_ENTRY *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_ECHSTORE_ENTRY * sk_OSSL_ECHSTORE_ENTRY_deep_copy(const struct stack_st_OSSL_ECHSTORE_ENTRY * sk, sk_OSSL_ECHSTORE_ENTRY_copyfunc copyfunc, sk_OSSL_ECHSTORE_ENTRY_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_ECHSTORE_ENTRY_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_ECHSTORE_ENTRY_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_ECHSTORE_ENTRY_copyfunc_thunk);
  return (struct stack_st_OSSL_ECHSTORE_ENTRY *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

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

c_proto OSSL_ECHSTORE * ossl_echstore_dup(const OSSL_ECHSTORE * old);

c_proto void ossl_echstore_entry_free(OSSL_ECHSTORE_ENTRY * ee);

c_proto void ossl_echext_free(OSSL_ECHEXT * e);

c_proto OSSL_ECHEXT * ossl_echext_dup(const OSSL_ECHEXT * src);

c_proto void ossl_ech_pbuf(const char * msg, const unsigned char * buf, const size_t blen);

c_proto int ossl_ech_reset_hs_buffer(SSL_CONNECTION * s, const unsigned char * buf, size_t blen);

c_proto int ossl_ech_2bcompressed(size_t ind);

c_proto int ossl_ech_get_ch_offsets(SSL_CONNECTION * s, PACKET * pkt, size_t * sessid, size_t * exts, size_t * echoffset, uint16_t * echtype, int * inner, size_t * snioffset);

c_proto void ossl_ech_status_print(BIO * out, SSL_CONNECTION * s, int selector);

c_proto int ossl_ech_intbuf_add(SSL_CONNECTION * s, const unsigned char * buf, size_t blen, int hash_existing);

c_proto int ossl_ech_intbuf_fetch(SSL_CONNECTION * s, unsigned char * * buf, size_t * blen);

c_proto int ossl_ech_unstash_keyshares(SSL_CONNECTION * s);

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

c_proto int ssl_cipher_list_to_bytes(SSL_CONNECTION * s, struct stack_st_SSL_CIPHER * sk, WPACKET * pkt);

c_proto int ssl3_init_finished_mac(SSL_CONNECTION * s);

c_proto int ssl3_finish_mac(SSL_CONNECTION * s, const unsigned char * buf, size_t len);

c_proto int tls13_hkdf_expand(SSL_CONNECTION * s, const EVP_MD * md, const unsigned char * secret, const unsigned char * label, size_t labellen, const unsigned char * data, size_t datalen, unsigned char * out, size_t outlen, int fatal);

c_proto int ssl_handshake_hash(SSL_CONNECTION * s, unsigned char * out, size_t outlen, size_t * hashlen);

c_proto const EVP_MD * ssl_handshake_md(SSL_CONNECTION * s);

c_proto int tls_parse_ctos_server_name(SSL_CONNECTION * s, PACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_global static const char OSSL_ECH_ACCEPT_CONFIRM_STRING[24] = "ech accept confirmation";

c_global static const char OSSL_ECH_HRR_CONFIRM_STRING[28] = "hrr ech accept confirmation";

c_fn void ossl_ech_pbuf(const char * msg, const unsigned char * buf, const size_t blen) {
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      if (msg == ((void *)0)) {
        BIO_printf(trc_out, "msg is NULL\x0a");
      } else
        if (buf == ((void *)0) || blen == 0) {
          BIO_printf(trc_out, "%s: buf is %p\x0a", msg, (void *)buf);
          BIO_printf(trc_out, "%s: blen is %zu\x0a", msg, blen);
        } else {
          BIO_printf(trc_out, "%s (%zu)\x0a", msg, blen);
          BIO_dump_indent(trc_out, buf, (int)blen, 4);
        }
    }
  } while (0);
  return;
}

c_fn static void ossl_ech_ptranscript(SSL_CONNECTION * s, const char * msg) {
  size_t hdatalen = 0;
  unsigned char * hdata = ((void *)0);
  unsigned char ddata[64];
  size_t ddatalen;
  if (s == ((void *)0))
    return;
  hdatalen = BIO_ctrl(s->s3.handshake_buffer, 3, 0, (char *)(&hdata));
  ossl_ech_pbuf(msg, hdata, hdatalen);
  if (s->s3.handshake_dgst != ((void *)0)) {
    if (ssl_handshake_hash(s, ddata, (sizeof((ddata))), &ddatalen) == 0) {
      ((void)0);
      ossl_ech_pbuf(msg, ddata, ddatalen);
    }
  }
  ((void)0);
  ossl_ech_pbuf(msg, s->ext.ech.transbuf, s->ext.ech.transbuf_len);
  return;
}

c_fn static OSSL_ECHSTORE_ENTRY * ossl_echstore_entry_dup(const OSSL_ECHSTORE_ENTRY * orig) {
  OSSL_ECHSTORE_ENTRY * ret = ((void *)0);
  if (orig == ((void *)0))
    return ((void *)0);
  ret = CRYPTO_zalloc((sizeof((*ret))), "ssl/ech/ech_internal.c", 82);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->version = orig->version;
  if (orig->public_name != ((void *)0)) {
    ret->public_name = CRYPTO_strdup(orig->public_name, "ssl/ech/ech_internal.c", 87);
    if (ret->public_name == ((void *)0))
      goto err;
  }
  ret->pub_len = orig->pub_len;
  if (orig->pub != ((void *)0)) {
    ret->pub = CRYPTO_memdup((orig->pub), orig->pub_len, "ssl/ech/ech_internal.c", 93);
    if (ret->pub == ((void *)0))
      goto err;
  }
  ret->nsuites = orig->nsuites;
  ret->suites = CRYPTO_memdup((orig->suites), (sizeof(OSSL_HPKE_SUITE)) * ret->nsuites, "ssl/ech/ech_internal.c", 98);
  if (ret->suites == ((void *)0))
    goto err;
  ret->max_name_length = orig->max_name_length;
  ret->config_id = orig->config_id;
  if (orig->exts != ((void *)0)) {
    ret->exts = sk_OSSL_ECHEXT_deep_copy(orig->exts, ossl_echext_dup, ossl_echext_free);
    if (ret->exts == ((void *)0))
      goto err;
  }
  ret->loadtime = orig->loadtime;
  if (orig->keyshare != ((void *)0)) {
    if (!EVP_PKEY_up_ref(orig->keyshare))
      goto err;
    ret->keyshare = orig->keyshare;
  }
  ret->for_retry = orig->for_retry;
  if (orig->encoded != ((void *)0)) {
    ret->encoded_len = orig->encoded_len;
    ret->encoded = CRYPTO_memdup((orig->encoded), ret->encoded_len, "ssl/ech/ech_internal.c", 118);
    if (ret->encoded == ((void *)0))
      goto err;
  }
  return ret;
  err:
  ossl_echstore_entry_free(ret);
  return ((void *)0);
}

c_fn OSSL_ECHSTORE * ossl_echstore_dup(const OSSL_ECHSTORE * old) {
  OSSL_ECHSTORE * cp = ((void *)0);
  if (old == ((void *)0))
    return ((void *)0);
  cp = CRYPTO_zalloc((sizeof((*cp))), "ssl/ech/ech_internal.c", 135);
  if (cp == ((void *)0))
    return ((void *)0);
  cp->libctx = old->libctx;
  if (old->propq != ((void *)0)) {
    cp->propq = CRYPTO_strdup(old->propq, "ssl/ech/ech_internal.c", 140);
    if (cp->propq == ((void *)0))
      goto err;
  }
  if (old->entries != ((void *)0)) {
    cp->entries = sk_OSSL_ECHSTORE_ENTRY_deep_copy(old->entries, ossl_echstore_entry_dup, ossl_echstore_entry_free);
    if (cp->entries == ((void *)0))
      goto err;
  }
  return cp;
  err:
  OSSL_ECHSTORE_free(cp);
  return ((void *)0);
}

c_fn void ossl_ech_ctx_clear(OSSL_ECH_CTX * ce) {
  if (ce == ((void *)0))
    return;
  OSSL_ECHSTORE_free(ce->es);
  CRYPTO_free(ce->alpn_outer, "ssl/ech/ech_internal.c", 162);
  return;
}

c_fn static void ech_free_stashed_key_shares(OSSL_ECH_CONN * ec) {
  size_t i;
  if (ec == ((void *)0))
    return;
  for (i = 0; i != ec->num_ks_pkey; i++) {
    EVP_PKEY_free(ec->ks_pkey[i]);
    ec->ks_pkey[i] = ((void *)0);
  }
  ec->num_ks_pkey = 0;
  return;
}

c_fn void ossl_ech_conn_clear(OSSL_ECH_CONN * ec) {
  if (ec == ((void *)0))
    return;
  OSSL_ECHSTORE_free(ec->es);
  CRYPTO_free(ec->outer_hostname, "ssl/ech/ech_internal.c", 185);
  CRYPTO_free(ec->alpn_outer, "ssl/ech/ech_internal.c", 186);
  CRYPTO_free(ec->former_inner, "ssl/ech/ech_internal.c", 187);
  CRYPTO_free(ec->transbuf, "ssl/ech/ech_internal.c", 188);
  CRYPTO_free(ec->innerch, "ssl/ech/ech_internal.c", 189);
  CRYPTO_free(ec->grease_suite, "ssl/ech/ech_internal.c", 190);
  CRYPTO_free(ec->sent, "ssl/ech/ech_internal.c", 191);
  CRYPTO_free(ec->returned, "ssl/ech/ech_internal.c", 192);
  CRYPTO_free(ec->pub, "ssl/ech/ech_internal.c", 193);
  OSSL_HPKE_CTX_free(ec->hpke_ctx);
  CRYPTO_free(ec->encoded_inner, "ssl/ech/ech_internal.c", 195);
  ech_free_stashed_key_shares(ec);
  return;
}

c_fn int ossl_ech_conn_init(SSL_CONNECTION * s, SSL_CTX * ctx, const SSL_METHOD * method) {
  memset(&s->ext.ech, 0, (sizeof((s->ext.ech))));
  if (ctx->ext.ech.es != ((void *)0) && (s->ext.ech.es = ossl_echstore_dup(ctx->ext.ech.es)) == ((void *)0))
    goto err;
  s->ext.ech.cb = ctx->ext.ech.cb;
  if (ctx->ext.ech.alpn_outer != ((void *)0)) {
    s->ext.ech.alpn_outer = CRYPTO_memdup((ctx->ext.ech.alpn_outer), ctx->ext.ech.alpn_outer_len, "ssl/ech/ech_internal.c", 211);
    if (s->ext.ech.alpn_outer == ((void *)0))
      goto err;
    s->ext.ech.alpn_outer_len = ctx->ext.ech.alpn_outer_len;
  }
  s->ext.ech.attempted_type = 65535;
  s->ext.ech.attempted_cid = -1;
  if (s->ext.ech.es != ((void *)0))
    s->ext.ech.attempted = 1;
  if ((ctx->options & ((uint64_t)1 << (uint64_t)37)) != 0)
    s->options |= ((uint64_t)1 << (uint64_t)37);
  return 1;
  err:
  OSSL_ECHSTORE_free(s->ext.ech.es);
  s->ext.ech.es = ((void *)0);
  CRYPTO_free(s->ext.ech.alpn_outer, "ssl/ech/ech_internal.c", 227);
  s->ext.ech.alpn_outer = ((void *)0);
  s->ext.ech.alpn_outer_len = 0;
  return 0;
}

c_fn int ossl_ech_get_retry_configs(SSL_CONNECTION * s, unsigned char * * rcfgs, size_t * rcfgslen) {
  OSSL_ECHSTORE * es = ((void *)0);
  OSSL_ECHSTORE_ENTRY * ee = ((void *)0);
  int i;
  int num = 0;
  size_t retslen = 0;
  unsigned char * tmp = ((void *)0);
  unsigned char * rets = ((void *)0);
  if (s == ((void *)0) || rcfgs == ((void *)0) || rcfgslen == ((void *)0))
    return 0;
  es = s->ext.ech.es;
  if (es != ((void *)0) && es->entries != ((void *)0))
    num = sk_OSSL_ECHSTORE_ENTRY_num(es->entries);
  for (i = 0; i != num; i++) {
    ee = sk_OSSL_ECHSTORE_ENTRY_value(es->entries, i);
    if (ee != ((void *)0) && ee->for_retry == 1) {
      if (ee->encoded_len > (18446744073709551615UL) - retslen)
        goto err;
      tmp = (unsigned char *)CRYPTO_realloc(rets, retslen + ee->encoded_len, "ssl/ech/ech_internal.c", 259);
      if (tmp == ((void *)0))
        goto err;
      rets = tmp;
      memcpy(rets + retslen, ee->encoded, ee->encoded_len);
      retslen += ee->encoded_len;
    }
  }
  *rcfgs = rets;
  *rcfgslen = retslen;
  return 1;
  err:
  CRYPTO_free(rets, "ssl/ech/ech_internal.c", 271);
  *rcfgs = ((void *)0);
  *rcfgslen = 0;
  return 0;
}

c_fn int ossl_ech_send_grease(SSL_CONNECTION * s, WPACKET * pkt) {
  OSSL_HPKE_SUITE hpke_suite_in = { 32, 1, 1 };
  OSSL_HPKE_SUITE * hpke_suite_in_p = ((void *)0);
  OSSL_HPKE_SUITE hpke_suite = { 32, 1, 1 };
  size_t pp_at_start = 0;
  size_t pp_at_end = 0;
  size_t senderpub_len = 256;
  size_t cipher_len = 0;
  size_t cipher_len_jitter = 0;
  unsigned char cid;
  unsigned char senderpub[256];
  unsigned char cipher[512];
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (!WPACKET_get_total_written(pkt, &pp_at_start)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 304, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (RAND_bytes_ex(sctx->libctx, &cid, 1, 0) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 309, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  cipher_len_jitter = cid % 4;
  cipher_len = 144;
  cipher_len += 32 * cipher_len_jitter;
  if (RAND_bytes_ex(sctx->libctx, &cid, 1, 0) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 317, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  s->ext.ech.attempted_cid = cid;
  hpke_suite_in_p = &hpke_suite;
  if (s->ext.ech.grease_suite != ((void *)0)) {
    if (OSSL_HPKE_str2suite(s->ext.ech.grease_suite, &hpke_suite_in) != 1) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 324, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    hpke_suite_in_p = &hpke_suite_in;
  }
  if (OSSL_HPKE_get_grease_value(hpke_suite_in_p, &hpke_suite, senderpub, &senderpub_len, cipher, cipher_len, sctx->libctx, sctx->propq) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 334, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!WPACKET_put_bytes__((pkt), (s->ext.ech.attempted_type), 2) || !WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_put_bytes__((pkt), (0), 1) || !WPACKET_put_bytes__((pkt), (hpke_suite.kdf_id), 2) || !WPACKET_put_bytes__((pkt), (hpke_suite.aead_id), 2) || !WPACKET_put_bytes__((pkt), (cid), 1) || !WPACKET_sub_memcpy__((pkt), (senderpub), (senderpub_len), 2) || !WPACKET_sub_memcpy__((pkt), (cipher), (cipher_len), 2) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 346, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  CRYPTO_free(s->ext.ech.sent, "ssl/ech/ech_internal.c", 350);
  if (!WPACKET_get_total_written(pkt, &pp_at_end)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 352, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  s->ext.ech.sent_len = pp_at_end - pp_at_start;
  s->ext.ech.sent = CRYPTO_malloc(s->ext.ech.sent_len, "ssl/ech/ech_internal.c", 356);
  if (s->ext.ech.sent == ((void *)0)) {
    s->ext.ech.sent_len = 0;
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 359, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  memcpy(s->ext.ech.sent, WPACKET_get_curr(pkt) - s->ext.ech.sent_len, s->ext.ech.sent_len);
  s->ext.ech.grease = 1;
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "ECH - sending GREASE\x0a");
    }
  } while (0);
  return 1;
}

c_fn int ossl_ech_pick_matching_cfg(SSL_CONNECTION * s, OSSL_ECHSTORE_ENTRY * * ee, OSSL_HPKE_SUITE * suite) {
  int namematch = 0;
  int nameoverride = 0;
  int suitematch = 0;
  int num;
  int cind = 0;
  unsigned int csuite = 0;
  unsigned int tsuite = 0;
  size_t hnlen = 0;
  OSSL_ECHSTORE_ENTRY * lee = ((void *)0);
  OSSL_ECHSTORE_ENTRY * tee = ((void *)0);
  OSSL_ECHSTORE * es = ((void *)0);
  char * hn = ((void *)0);
  if (s == ((void *)0) || s->ext.ech.es == ((void *)0) || ee == ((void *)0) || suite == ((void *)0))
    return 0;
  *ee = ((void *)0);
  es = s->ext.ech.es;
  if (es->entries == ((void *)0))
    return 0;
  num = sk_OSSL_ECHSTORE_ENTRY_num(es->entries);
  hn = s->ext.ech.outer_hostname;
  hnlen = (hn == ((void *)0) ? 0 : (unsigned int)strlen(hn));
  if (hnlen != 0)
    nameoverride = 1;
  if (s->ext.ech.no_outer == 1) {
    hn = ((void *)0);
    hnlen = 0;
    nameoverride = 1;
  }
  for (cind = 0; cind < num && (suitematch == 0 || namematch == 0); cind++) {
    lee = sk_OSSL_ECHSTORE_ENTRY_value(es->entries, cind);
    if (lee == ((void *)0) || lee->version != 65037)
      continue;
    if (nameoverride == 1 && hnlen == 0) {
      namematch = 1;
    } else {
      namematch = 0;
      if (hnlen == 0 || (lee->public_name != ((void *)0) && strlen(lee->public_name) == hnlen && OPENSSL_strncasecmp(hn, (char *)lee->public_name, hnlen) == 0))
        namematch = 1;
    }
    suitematch = 0;
    for (csuite = 0; csuite != lee->nsuites && suitematch == 0; csuite++) {
      if (OSSL_HPKE_suite_check(lee->suites[csuite]) == 1) {
        if (tee == ((void *)0)) {
          tee = lee;
          tsuite = csuite;
        }
        suitematch = 1;
        if (namematch == 1) {
          *suite = lee->suites[csuite];
          *ee = lee;
          break;
        }
      }
    }
  }
  if (tee != ((void *)0) && nameoverride == 1 && (namematch == 0 || suitematch == 0)) {
    *suite = tee->suites[tsuite];
    *ee = tee;
  } else
    if (namematch == 0 || suitematch == 0) {
      return 0;
    }
  if (*ee == ((void *)0) || (*ee)->pub_len == 0 || (*ee)->pub == ((void *)0))
    return 0;
  return 1;
}

c_fn int ossl_ech_encode_inner(SSL_CONNECTION * s, unsigned char * * encoded, size_t * encoded_len) {
  int rv = 0;
  size_t nraws = 0;
  size_t ind = 0;
  size_t innerlen = 0;
  WPACKET inner = { 0 };
  BUF_MEM * inner_mem = ((void *)0);
  RAW_EXTENSION * raws = ((void *)0);
  if (s == ((void *)0))
    return 0;
  if (s->ext.ech.es == ((void *)0) || s->clienthello == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 465, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((inner_mem = BUF_MEM_new()) == ((void *)0) || !WPACKET_init(&inner, inner_mem) || !WPACKET_put_bytes__((&inner), (s->client_version), 2) || !WPACKET_memcpy(&inner, s->ext.ech.client_random, 32) || !WPACKET_sub_memcpy__((&inner), (((void *)0)), (0), 1) || !WPACKET_start_sub_packet_len__((&inner), 2) || !ssl_cipher_list_to_bytes(s, SSL_get_ciphers(&s->ssl), &inner) || !WPACKET_close(&inner) || !WPACKET_start_sub_packet_len__((&inner), 1) || !WPACKET_put_bytes__((&inner), (0), 1) || !WPACKET_close(&inner)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 485, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (!WPACKET_start_sub_packet_len__((&inner), 2)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 490, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  raws = s->clienthello->pre_proc_exts;
  nraws = s->clienthello->pre_proc_exts_len;
  if (raws == ((void *)0) || nraws < TLSEXT_IDX_num_builtins) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 497, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (s->ext.ech.n_outer_only > 0) {
    if (!WPACKET_put_bytes__((&inner), (64768), 2) || !WPACKET_start_sub_packet_len__((&inner), 2) || !WPACKET_start_sub_packet_len__((&inner), 1)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 506, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    for (ind = 0; ind != s->ext.ech.n_outer_only; ind++) {
      if (!WPACKET_put_bytes__((&inner), (s->ext.ech.outer_only[ind]), 2)) {
        (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 512, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
    }
    if (!WPACKET_close(&inner) || !WPACKET_close(&inner)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 518, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  }
  for (ind = 0; ind < TLSEXT_IDX_num_builtins; ind++) {
    if (raws[ind].present == 0 || ossl_ech_2bcompressed((int)ind) == 1)
      continue;
    if (!WPACKET_put_bytes__((&inner), (raws[ind].type), 2) || !WPACKET_sub_memcpy__((&inner), (PACKET_data(&raws[ind].data)), (PACKET_remaining(&raws[ind].data)), 2)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 529, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  }
  if (!WPACKET_close(&inner) || !WPACKET_get_length(&inner, &innerlen)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 535, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  *encoded = (unsigned char *)inner_mem->data;
  inner_mem->data = ((void *)0);
  *encoded_len = innerlen;
  rv = 1;
  err:
  WPACKET_cleanup(&inner);
  BUF_MEM_free(inner_mem);
  return rv;
}

c_fn int ossl_ech_find_confirm(SSL_CONNECTION * s, int hrr, unsigned char * acbuf) {
  unsigned char * acp = ((void *)0);
  if (hrr == 0) {
    acp = s->s3.server_random + 32 - 8;
  } else {
    if (s->ext.ech.hrrsignal_p == ((void *)0))
      return 0;
    acp = s->ext.ech.hrrsignal;
  }
  memcpy(acbuf, acp, 8);
  return 1;
}

c_fn int ossl_ech_reset_hs_buffer(SSL_CONNECTION * s, const unsigned char * buf, size_t blen) {
  ossl_ech_pbuf("RESET transcript to", buf, blen);
  if (s->s3.handshake_buffer != ((void *)0)) {
    if ((int)BIO_ctrl(s->s3.handshake_buffer, 1, 0, ((void *)0)) < 0)
      return 0;
  } else {
    s->s3.handshake_buffer = BIO_new(BIO_s_mem());
    if (s->s3.handshake_buffer == ((void *)0))
      return 0;
    (void)(int)BIO_ctrl(s->s3.handshake_buffer, 9, (1), ((void *)0));
  }
  EVP_MD_CTX_free(s->s3.handshake_dgst);
  s->s3.handshake_dgst = ((void *)0);
  if (buf != ((void *)0) && blen > 0)
    BIO_write(s->s3.handshake_buffer, (void *)buf, (int)blen);
  return 1;
}

c_fn size_t ossl_ech_calc_padding(SSL_CONNECTION * s, OSSL_ECHSTORE_ENTRY * ee, size_t encoded_len) {
  size_t length_of_padding = 0;
  size_t length_with_snipadding = 0;
  size_t innersnipadding = 0;
  size_t length_with_padding = 0;
  size_t mnl = 0;
  size_t isnilen = 0;
  if (s == ((void *)0) || ee == ((void *)0))
    return 0;
  mnl = ee->max_name_length;
  if (mnl != 0) {
    if (s->ext.hostname != ((void *)0)) {
      isnilen = strlen(s->ext.hostname) + 9;
      innersnipadding = (mnl > isnilen) ? (int)(mnl - isnilen) : 0;
    } else {
      innersnipadding = (int)mnl + 9;
    }
  }
  length_with_snipadding = innersnipadding + (int)encoded_len;
  length_of_padding = 31 - ((length_with_snipadding - 1) % 32);
  length_with_padding = (int)encoded_len + length_of_padding + innersnipadding;
  if ((length_with_padding % 32) != 0)
    length_with_padding += 32 - (length_with_padding % 32);
  while (length_with_padding < 128)
    length_with_padding += 32;
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "EAAE: padding: mnl: %zu, lws: %zu lop: %zu, clear_len (len with padding): %zu, orig: %zu\x0a", mnl, length_with_snipadding, length_of_padding, length_with_padding, encoded_len);
    }
  } while (0);
  return length_with_padding;
}

c_fn int ossl_ech_aad_and_encrypt(SSL_CONNECTION * s, WPACKET * pkt) {
  int rv = 0;
  size_t cipherlen = 0;
  size_t aad_len = 0;
  size_t mypub_len = 0;
  size_t clear_len = 0;
  size_t encoded_inner_len = 0;
  unsigned char * clear = ((void *)0);
  unsigned char * aad = ((void *)0);
  unsigned char * mypub = ((void *)0);
  unsigned char * encoded_inner = ((void *)0);
  unsigned char * cipher_loc = ((void *)0);
  if (s == ((void *)0))
    return 0;
  if (s->ext.ech.es == ((void *)0) || s->ext.ech.es->entries == ((void *)0) || pkt == ((void *)0) || s->ssl.ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 698, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  encoded_inner = s->ext.ech.encoded_inner;
  encoded_inner_len = s->ext.ech.encoded_inner_len;
  clear_len = s->ext.ech.clearlen;
  cipherlen = s->ext.ech.cipherlen;
  if (!WPACKET_get_total_written(pkt, &aad_len) || aad_len < 4) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 707, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  aad_len -= 4;
  aad = WPACKET_get_curr(pkt) - aad_len;
  cipher_loc = aad + s->ext.ech.cipher_offset;
  if (!WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 721, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ossl_ech_pbuf("EAAE: aad", aad, aad_len);
  clear = CRYPTO_zalloc(clear_len, "ssl/ech/ech_internal.c", 727);
  if (clear == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 729, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  memcpy(clear, encoded_inner, encoded_inner_len);
  ossl_ech_pbuf("EAAE: padded clear", clear, clear_len);
  CRYPTO_free(s->ext.ech.encoded_inner, "ssl/ech/ech_internal.c", 737);
  s->ext.ech.encoded_inner = ((void *)0);
  rv = OSSL_HPKE_seal(s->ext.ech.hpke_ctx, cipher_loc, &cipherlen, aad, aad_len, clear, clear_len);
  CRYPTO_free(clear, "ssl/ech/ech_internal.c", 741);
  if (rv != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 743, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ossl_ech_pbuf("EAAE: cipher", cipher_loc, cipherlen);
  ossl_ech_pbuf("EAAE: hpke mypub", mypub, mypub_len);
  WPACKET_get_total_written(pkt, &aad_len);
  ossl_ech_pbuf("EAAE pkt aftr", WPACKET_get_curr(pkt) - aad_len, aad_len);
  return 1;
  err:
  return 0;
}

c_fn void ossl_ech_status_print(BIO * out, SSL_CONNECTION * s, int selector) {
  int num = 0;
  int i;
  int has_priv;
  int for_retry;
  size_t j;
  time_t secs = 0;
  char * pn = ((void *)0);
  char * ec = ((void *)0);
  OSSL_ECHSTORE * es = ((void *)0);
  BIO_printf(out, "ech_status_print\x0a");
  BIO_printf(out, "s=%p\x0a", (void *)s);
  BIO_printf(out, "ech_attempted=%d\x0a", s->ext.ech.attempted);
  BIO_printf(out, "ech_attempted_type=0x%4x\x0a", s->ext.ech.attempted_type);
  if (s->ext.ech.attempted_cid == -1)
    BIO_printf(out, "ech_atttempted_cid is unset\x0a");
  else
    BIO_printf(out, "ech_atttempted_cid=0x%02x\x0a", s->ext.ech.attempted_cid);
  BIO_printf(out, "ech_done=%d\x0a", s->ext.ech.done);
  BIO_printf(out, "ech_grease=%d\x0a", s->ext.ech.grease);
  BIO_printf(out, "HRR=%d\x0a", s->hello_retry_request);
  BIO_printf(out, "ech_backend=%d\x0a", s->ext.ech.backend);
  BIO_printf(out, "ech_success=%d\x0a", s->ext.ech.success);
  es = s->ext.ech.es;
  if (es == ((void *)0) || es->entries == ((void *)0)) {
    BIO_printf(out, "ECH cfg=NONE\x0a");
  } else {
    num = sk_OSSL_ECHSTORE_ENTRY_num(es->entries);
    BIO_printf(out, "%d ECHConfig values loaded\x0a", num);
    for (i = 0; i != num; i++) {
      if (selector != -2 && selector != i)
        continue;
      BIO_printf(out, "cfg(%d): ", i);
      if (OSSL_ECHSTORE_get1_info(es, i, &secs, &pn, &ec, &has_priv, &for_retry) != 1) {
        CRYPTO_free(pn, "ssl/ech/ech_internal.c", 803);
        CRYPTO_free(ec, "ssl/ech/ech_internal.c", 804);
        continue;
      }
      BIO_printf(out, "ECH entry: %d public_name: %s age: %lld%s\x0a", i, pn, (long long)secs, has_priv ? " (has private key)" : "");
      BIO_printf(out, "\x09%s\x0a", ec);
      CRYPTO_free(pn, "ssl/ech/ech_internal.c", 810);
      CRYPTO_free(ec, "ssl/ech/ech_internal.c", 811);
    }
  }
  if (s->ext.ech.returned) {
    BIO_printf(out, "ret=");
    for (j = 0; j != s->ext.ech.returned_len; j++) {
      if (j != 0 && j % 16 == 0)
        BIO_printf(out, "\x0a    ");
      BIO_printf(out, "%02x:", (unsigned int)(s->ext.ech.returned[j]));
    }
    BIO_printf(out, "\x0a");
  }
  return;
}

c_fn int ossl_ech_swaperoo(SSL_CONNECTION * s) {
  unsigned char * curr_buf = ((void *)0);
  size_t curr_buflen = 0;
  if (s == ((void *)0))
    return 0;
  ossl_ech_ptranscript(s, "ech_swaperoo, b4");
  if (ossl_ech_unstash_keyshares(s) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 842, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (s->hello_retry_request == SSL_HRR_NONE) {
    BIO * handbuf = s->s3.handshake_buffer;
    PACKET pkt;
    PACKET subpkt;
    unsigned int mt;
    s->s3.handshake_buffer = ((void *)0);
    if (ssl3_init_finished_mac(s) == 0) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 861, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      BIO_free(handbuf);
      return 0;
    }
    if (ssl3_finish_mac(s, s->ext.ech.innerch, s->ext.ech.innerch_len) == 0) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 866, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      BIO_free(handbuf);
      return 0;
    }
    curr_buflen = BIO_ctrl(handbuf, 3, 0, (char *)(&curr_buf));
    if (PACKET_buf_init(&pkt, curr_buf, curr_buflen) && PACKET_get_1(&pkt, &mt) && mt == 1 && PACKET_remaining(&pkt) >= 3) {
      if (!PACKET_get_length_prefixed_3(&pkt, &subpkt)) {
        (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 876, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        BIO_free(handbuf);
        return 0;
      }
      if (PACKET_remaining(&pkt) > 0) {
        if (ssl3_finish_mac(s, PACKET_data(&pkt), PACKET_remaining(&pkt)) == 0) {
          (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 882, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          BIO_free(handbuf);
          return 0;
        }
      }
      BIO_free(handbuf);
    }
  }
  ossl_ech_ptranscript(s, "ech_swaperoo, after");
  s->ext.ech.attempted = 1;
  s->ext.ech.success = 1;
  s->ext.ech.done = 1;
  s->ext.ech.grease = 0;
  if (s->ext.ech.es != ((void *)0) && s->ext.ech.done == 1 && s->hello_retry_request != SSL_HRR_PENDING && s->ext.ech.cb != ((void *)0)) {
    char pstr[8193] = { 0 };
    BIO * biom = BIO_new(BIO_s_mem());
    unsigned int cbrv = 0;
    if (biom == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 907, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    ossl_ech_status_print(biom, s, -2);
    BIO_read(biom, pstr, 8 * 1024);
    cbrv = s->ext.ech.cb(&s->ssl, pstr);
    BIO_free(biom);
    if (cbrv != 1) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 915, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn static int ech_hkdf_extract_wrap(SSL_CONNECTION * s, EVP_MD * md, int for_hrr, unsigned char * hashval, size_t hashlen, unsigned char * hoval) {
  int rv = 0;
  unsigned char notsecret[64];
  unsigned char zeros[64];
  size_t retlen = 0;
  size_t labellen = 0;
  EVP_PKEY_CTX * pctx = ((void *)0);
  const char * label = ((void *)0);
  unsigned char * p = ((void *)0);
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (for_hrr == 1) {
    label = OSSL_ECH_HRR_CONFIRM_STRING;
    labellen = (sizeof((OSSL_ECH_HRR_CONFIRM_STRING))) - 1;
  } else {
    label = OSSL_ECH_ACCEPT_CONFIRM_STRING;
    labellen = (sizeof((OSSL_ECH_ACCEPT_CONFIRM_STRING))) - 1;
  }
  ossl_ech_pbuf("cc: label", (unsigned char *)label, labellen);
  memset(zeros, 0, 64);
  pctx = EVP_PKEY_CTX_new_from_name(sctx->libctx, "HKDF", sctx->propq);
  if (pctx == ((void *)0) || EVP_PKEY_derive_init(pctx) != 1 || EVP_PKEY_CTX_set_hkdf_mode(pctx, 1) != 1 || EVP_PKEY_CTX_set_hkdf_md(pctx, md) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 961, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (s->server)
    p = s->s3.client_random;
  else
    p = s->ext.ech.client_random;
  ossl_ech_pbuf("cc: client_random", p, 32);
  if (EVP_PKEY_CTX_set1_hkdf_key(pctx, p, 32) != 1 || EVP_PKEY_CTX_set1_hkdf_salt(pctx, zeros, (int)hashlen) != 1 || EVP_PKEY_derive(pctx, ((void *)0), &retlen) != 1 || hashlen != retlen || EVP_PKEY_derive(pctx, notsecret, &retlen) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 977, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ossl_ech_pbuf("cc: notsecret", notsecret, hashlen);
  if (hashlen < 8 || !tls13_hkdf_expand(s, md, notsecret, (const unsigned char *)label, labellen, hashval, hashlen, hoval, 8, 1)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 988, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  rv = 1;
  err:
  EVP_PKEY_CTX_free(pctx);
  return rv;
}

c_fn int ossl_ech_calc_confirm(SSL_CONNECTION * s, int for_hrr, unsigned char * acbuf, const size_t shlen) {
  int rv = 0;
  EVP_MD_CTX * ctx = ((void *)0);
  EVP_MD * md = ((void *)0);
  unsigned char * tbuf = ((void *)0);
  unsigned char * conf_loc = ((void *)0);
  unsigned char * fixedshbuf = ((void *)0);
  size_t fixedshbuf_len = 0;
  size_t tlen = 0;
  size_t chend = 0;
  size_t shoffset = 4 + (sizeof(uint16_t)) + 32 - 8;
  unsigned int hashlen = 0;
  unsigned char hashval[64];
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if ((md = (EVP_MD *)ssl_handshake_md(s)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1038, __func__), ossl_statem_fatal)((s), (80), (424), ((void *)0));
    goto end;
  }
  if (ossl_ech_intbuf_fetch(s, &tbuf, &tlen) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1042, __func__), ossl_statem_fatal)((s), (80), (424), ((void *)0));
    goto end;
  }
  chend = tlen - shlen - 4;
  fixedshbuf_len = shlen + 4;
  if (s->server) {
    chend = tlen - shlen;
    fixedshbuf_len = shlen;
  }
  ossl_ech_pbuf("cx: tbuf b4-b4", tbuf, tlen);
  if (for_hrr == 0) {
    conf_loc = tbuf + chend + shoffset;
  } else {
    if (s->server == 0 && s->ext.ech.hrrsignal_p == ((void *)0)) {
      if (RAND_bytes_ex(sctx->libctx, acbuf, 8, 0) <= 0) {
        (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1062, __func__), ossl_statem_fatal)((s), (80), (424), ((void *)0));
        goto end;
      }
      rv = 1;
      goto end;
    }
    conf_loc = tbuf + tlen - 8;
  }
  memset(conf_loc, 0, 8);
  ossl_ech_pbuf("cx: tbuf after", tbuf, tlen);
  if ((ctx = EVP_MD_CTX_new()) == ((void *)0) || EVP_DigestInit_ex(ctx, md, ((void *)0)) <= 0 || EVP_DigestUpdate(ctx, tbuf, tlen) <= 0 || EVP_DigestFinal_ex(ctx, hashval, &hashlen) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1078, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto end;
  }
  EVP_MD_CTX_free(ctx);
  ctx = ((void *)0);
  ossl_ech_pbuf("cx: hashval", hashval, hashlen);
  if (ech_hkdf_extract_wrap(s, md, for_hrr, hashval, hashlen, acbuf) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1088, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto end;
  }
  ossl_ech_pbuf("cx: result", acbuf, 8);
  if (s->server == 0 && for_hrr == 1) {
    memcpy(conf_loc, s->ext.ech.hrrsignal, 8);
  } else {
    memcpy(conf_loc, acbuf, 8);
  }
  if (s->server && s->hello_retry_request == SSL_HRR_NONE)
    ossl_ech_reset_hs_buffer(s, s->ext.ech.innerch, s->ext.ech.innerch_len);
  if (s->server && s->hello_retry_request == SSL_HRR_COMPLETE)
    ossl_ech_reset_hs_buffer(s, tbuf, tlen - fixedshbuf_len);
  rv = 1;
  end:
  CRYPTO_free(fixedshbuf, "ssl/ech/ech_internal.c", 1107);
  EVP_MD_CTX_free(ctx);
  return rv;
}

c_fn int ossl_ech_get_ch_offsets(SSL_CONNECTION * s, PACKET * pkt, size_t * sessid_off, size_t * exts_off, size_t * ech_off, uint16_t * echtype, int * inner, size_t * sni_off) {
  const unsigned char * ch = ((void *)0);
  size_t ch_len = 0;
  size_t exts_len = 0;
  size_t sni_len = 0;
  size_t ech_len = 0;
  if (s == ((void *)0))
    return 0;
  if (pkt == ((void *)0) || sessid_off == ((void *)0) || exts_off == ((void *)0) || ech_off == ((void *)0) || echtype == ((void *)0) || inner == ((void *)0) || sni_off == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1140, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
    return 0;
  }
  if (s->ext.ech.ch_offsets_done == 1) {
    *sessid_off = s->ext.ech.sessid_off;
    *exts_off = s->ext.ech.exts_off;
    *ech_off = s->ext.ech.ech_off;
    *echtype = s->ext.ech.echtype;
    *inner = s->ext.ech.inner;
    *sni_off = s->ext.ech.sni_off;
    return 1;
  }
  *sessid_off = 0;
  *exts_off = 0;
  *ech_off = 0;
  *echtype = 65535;
  *sni_off = 0;
  ch_len = PACKET_remaining(pkt);
  if (PACKET_peek_bytes(pkt, &ch, ch_len) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1161, __func__), ossl_statem_fatal)((s), (80), (110), ((void *)0));
    return 0;
  }
  if (ossl_ech_helper_get_ch_offsets(ch, ch_len, sessid_off, exts_off, &exts_len, ech_off, echtype, &ech_len, sni_off, &sni_len, inner) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1168, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
    return 0;
  }
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "orig CH/ECH type: %4x\x0a", *echtype);
    }
  } while (0);
  ossl_ech_pbuf("orig CH", (unsigned char *)ch, ch_len);
  ossl_ech_pbuf("orig CH exts", (unsigned char *)ch + *exts_off, exts_len);
  ossl_ech_pbuf("orig CH/ECH", (unsigned char *)ch + *ech_off, ech_len);
  ossl_ech_pbuf("orig CH SNI", (unsigned char *)ch + *sni_off, sni_len);
  s->ext.ech.sessid_off = *sessid_off;
  s->ext.ech.exts_off = *exts_off;
  s->ext.ech.ech_off = *ech_off;
  s->ext.ech.echtype = *echtype;
  s->ext.ech.inner = *inner;
  s->ext.ech.sni_off = *sni_off;
  s->ext.ech.ch_offsets_done = 1;
  return 1;
}

c_fn static void ossl_ech_encch_free(OSSL_ECH_ENCCH * tbf) {
  if (tbf == ((void *)0))
    return;
  CRYPTO_free(tbf->enc, "ssl/ech/ech_internal.c", 1196);
  CRYPTO_free(tbf->payload, "ssl/ech/ech_internal.c", 1197);
  return;
}

c_fn static int ech_get_outer_sni(SSL_CONNECTION * s, char * * osni_str, const unsigned char * opd, size_t opl, size_t snioffset) {
  PACKET wrap;
  PACKET osni;
  unsigned int type;
  unsigned int osnilen;
  if (snioffset >= opl || !PACKET_buf_init(&wrap, opd + snioffset, opl - snioffset) || !PACKET_get_net_2(&wrap, &type) || type != 0 || !PACKET_get_net_2(&wrap, &osnilen) || !PACKET_get_sub_packet(&wrap, &osni, osnilen)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1223, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    return 0;
  }
  if (tls_parse_ctos_server_name(s, &osni, 0, ((void *)0), 0) != 1)
    return 0;
  CRYPTO_free(s->ext.ech.outer_hostname, "ssl/ech/ech_internal.c", 1229);
  *osni_str = s->ext.ech.outer_hostname = s->ext.hostname;
  s->ext.hostname = ((void *)0);
  s->servername_done = 0;
  return 1;
}

c_fn static int ech_decode_inbound_ech(SSL_CONNECTION * s, PACKET * pkt, OSSL_ECH_ENCCH * * retext, size_t * payload_offset) {
  unsigned int innerorouter = 255;
  unsigned int pval_tmp;
  OSSL_ECH_ENCCH * extval = ((void *)0);
  const unsigned char * startofech = ((void *)0);
  startofech = PACKET_data(pkt);
  extval = CRYPTO_zalloc((sizeof(OSSL_ECH_ENCCH)), "ssl/ech/ech_internal.c", 1272);
  if (extval == ((void *)0))
    goto err;
  if (!PACKET_get_1(pkt, &innerorouter)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1276, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  if (innerorouter != 0) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1280, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
    goto err;
  }
  if (!PACKET_get_net_2(pkt, &pval_tmp)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1284, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  extval->kdf_id = pval_tmp & 65535;
  if (!PACKET_get_net_2(pkt, &pval_tmp)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1289, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  extval->aead_id = pval_tmp & 65535;
  if (!PACKET_copy_bytes(pkt, &extval->config_id, 1)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1295, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  ossl_ech_pbuf("EARLY config id", &extval->config_id, 1);
  s->ext.ech.attempted_cid = extval->config_id;
  if (!PACKET_get_net_2(pkt, &pval_tmp)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1304, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  if (pval_tmp > 256) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1308, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
    goto err;
  }
  if (pval_tmp > PACKET_remaining(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1312, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  if (pval_tmp == 0 && s->hello_retry_request != SSL_HRR_PENDING) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1316, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
    goto err;
  } else
    if (pval_tmp > 0 && s->hello_retry_request == SSL_HRR_PENDING) {
      unsigned char * tmpenc = ((void *)0);
      if (s->ext.ech.success == 1) {
        (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1328, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
        goto err;
      }
      if (s->ext.ech.pub == ((void *)0) || s->ext.ech.pub_len == 0) {
        (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1332, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
        goto err;
      }
      if (pval_tmp != s->ext.ech.pub_len) {
        (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1336, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
        goto err;
      }
      tmpenc = CRYPTO_malloc(pval_tmp, "ssl/ech/ech_internal.c", 1339);
      if (tmpenc == ((void *)0))
        goto err;
      if (!PACKET_copy_bytes(pkt, tmpenc, pval_tmp)) {
        CRYPTO_free(tmpenc, "ssl/ech/ech_internal.c", 1343);
        (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1344, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
        goto err;
      }
      if (memcmp(tmpenc, s->ext.ech.pub, pval_tmp) != 0) {
        CRYPTO_free(tmpenc, "ssl/ech/ech_internal.c", 1348);
        (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1349, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
        goto err;
      }
      CRYPTO_free(tmpenc, "ssl/ech/ech_internal.c", 1352);
    } else
      if (pval_tmp == 0 && s->hello_retry_request == SSL_HRR_PENDING) {
        if (s->ext.ech.pub == ((void *)0) || s->ext.ech.pub_len == 0) {
          (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1355, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
          goto err;
        }
        extval->enc_len = s->ext.ech.pub_len;
        extval->enc = CRYPTO_malloc(extval->enc_len, "ssl/ech/ech_internal.c", 1359);
        if (extval->enc == ((void *)0))
          goto err;
        memcpy(extval->enc, s->ext.ech.pub, extval->enc_len);
      } else {
        extval->enc_len = pval_tmp;
        extval->enc = CRYPTO_malloc(pval_tmp, "ssl/ech/ech_internal.c", 1365);
        if (extval->enc == ((void *)0))
          goto err;
        if (!PACKET_copy_bytes(pkt, extval->enc, pval_tmp)) {
          (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1369, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
          goto err;
        }
        CRYPTO_free(s->ext.ech.pub, "ssl/ech/ech_internal.c", 1373);
        s->ext.ech.pub_len = extval->enc_len;
        s->ext.ech.pub = CRYPTO_malloc(extval->enc_len, "ssl/ech/ech_internal.c", 1375);
        if (s->ext.ech.pub == ((void *)0))
          goto err;
        memcpy(s->ext.ech.pub, extval->enc, extval->enc_len);
      }
  *payload_offset = PACKET_data(pkt) - startofech;
  if (!PACKET_get_net_2(pkt, &pval_tmp)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1383, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  if (pval_tmp > 1500) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1387, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
    goto err;
  }
  if (pval_tmp == 0 || pval_tmp > PACKET_remaining(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1391, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
    goto err;
  }
  extval->payload_len = pval_tmp;
  extval->payload = CRYPTO_malloc(pval_tmp, "ssl/ech/ech_internal.c", 1395);
  if (extval->payload == ((void *)0))
    goto err;
  if (!PACKET_copy_bytes(pkt, extval->payload, pval_tmp)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1399, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  *retext = extval;
  return 1;
  err:
  if (extval != ((void *)0)) {
    ossl_ech_encch_free(extval);
    CRYPTO_free(extval, "ssl/ech/ech_internal.c", 1407);
    extval = ((void *)0);
  }
  return 0;
}

c_fn static int ech_find_outers(SSL_CONNECTION * s, PACKET * pkt, uint16_t * outers, size_t * n_outers) {
  const unsigned char * pp_tmp;
  unsigned int pi_tmp;
  unsigned int extlens;
  unsigned int etype;
  unsigned int elen;
  unsigned int olen;
  int outers_found = 0;
  size_t i;
  PACKET op;
  PACKET_null_init(&op);
  if (!PACKET_get_net_2(pkt, &pi_tmp) || pi_tmp != 771 || !PACKET_get_bytes(pkt, &pp_tmp, 32) || !PACKET_get_1(pkt, &pi_tmp) || pi_tmp != 0 || !PACKET_get_net_2(pkt, &pi_tmp) || !PACKET_get_bytes(pkt, &pp_tmp, pi_tmp) || !PACKET_get_1(pkt, &pi_tmp) || pi_tmp != 1 || !PACKET_get_1(pkt, &pi_tmp) || pi_tmp != 0 || !PACKET_get_net_2(pkt, &extlens) || extlens == 0) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1447, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  while (PACKET_remaining(pkt) > 0 && outers_found == 0) {
    if (!PACKET_get_net_2(pkt, &etype)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1452, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
      goto err;
    }
    if (etype == 64768) {
      outers_found = 1;
      if (!PACKET_get_length_prefixed_2(pkt, &op)) {
        (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1458, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
        goto err;
      }
    } else {
      if (!PACKET_get_net_2(pkt, &elen) || !PACKET_get_bytes(pkt, &pp_tmp, elen)) {
        (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1464, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
        goto err;
      }
    }
  }
  if (outers_found == 0) {
    *n_outers = 0;
    return 1;
  }
  if (!PACKET_get_1(&op, &olen) || olen % 2 == 1 || olen / 2 > 20) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1482, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
    goto err;
  }
  *n_outers = olen / 2;
  for (i = 0; i != *n_outers; i++) {
    if (!PACKET_get_net_2(&op, &pi_tmp) || pi_tmp == 64768 || pi_tmp == 65037) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1491, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
      goto err;
    }
    outers[i] = (uint16_t)pi_tmp;
  }
  return 1;
  err:
  return 0;
}

c_fn static int ech_copy_ext(SSL_CONNECTION * s, WPACKET * di, uint16_t type2copy, PACKET * exts) {
  unsigned int etype;
  unsigned int elen;
  const unsigned char * eval;
  while (PACKET_remaining(exts) > 0) {
    if (!PACKET_get_net_2(exts, &etype) || !PACKET_get_net_2(exts, &elen) || !PACKET_get_bytes(exts, &eval, elen)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1519, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
      goto err;
    }
    if (etype == type2copy) {
      if (!WPACKET_put_bytes__((di), (etype), 2) || !WPACKET_put_bytes__((di), (elen), 2) || !WPACKET_memcpy(di, eval, elen)) {
        (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1526, __func__), ossl_statem_fatal)((s), (80), (110), ((void *)0));
        goto err;
      }
      return 1;
    }
  }
  (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1533, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
  err:
  return 0;
}

c_fn static int ech_reconstitute_inner(SSL_CONNECTION * s, WPACKET * di, PACKET * ei, const unsigned char * ob, size_t ob_len, uint16_t * outers, size_t n_outers) {
  const unsigned char * pp_tmp;
  const unsigned char * eval;
  const unsigned char * outer_exts;
  unsigned int pi_tmp;
  unsigned int etype;
  unsigned int elen;
  unsigned int outer_extslen;
  PACKET outer;
  PACKET session_id;
  size_t i;
  int outers_done = 0;
  if (PACKET_buf_init(&outer, ob, ob_len) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1559, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (!PACKET_get_net_2(&outer, &pi_tmp) || !PACKET_get_net_2(ei, &pi_tmp) || !WPACKET_put_bytes__((di), (pi_tmp), 2) || pi_tmp != 771 || !PACKET_get_bytes(&outer, &pp_tmp, 32) || !PACKET_get_bytes(ei, &pp_tmp, 32) || !WPACKET_memcpy(di, pp_tmp, 32) || !PACKET_get_1(ei, &pi_tmp) || !PACKET_get_length_prefixed_1(&outer, &session_id) || !WPACKET_start_sub_packet_len__((di), 1) || (PACKET_remaining(&session_id) != 0 && !WPACKET_memcpy(di, PACKET_data(&session_id), PACKET_remaining(&session_id))) || !WPACKET_close(di) || !PACKET_get_net_2(&outer, &pi_tmp) || !PACKET_get_bytes(&outer, &pp_tmp, pi_tmp) || !PACKET_get_net_2(ei, &pi_tmp) || !PACKET_get_bytes(ei, &pp_tmp, pi_tmp) || !WPACKET_put_bytes__((di), (pi_tmp), 2) || !WPACKET_memcpy(di, pp_tmp, pi_tmp) || !PACKET_get_net_2(ei, &pi_tmp) || !PACKET_get_net_2(&outer, &pi_tmp) || !WPACKET_put_bytes__((di), (pi_tmp), 2)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1595, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  if (n_outers == 0) {
    if (PACKET_remaining(ei) == 0)
      return 1;
    if (!PACKET_get_net_2(ei, &pi_tmp) || !PACKET_get_bytes(ei, &pp_tmp, pi_tmp) || !WPACKET_put_bytes__((di), (pi_tmp), 2) || !WPACKET_memcpy(di, pp_tmp, pi_tmp)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1606, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
      goto err;
    }
    WPACKET_close(di);
    return 1;
  }
  if (!PACKET_get_net_2(ei, &pi_tmp) || !PACKET_get_net_2(&outer, &outer_extslen) || !PACKET_get_bytes(&outer, &outer_exts, outer_extslen) || !WPACKET_start_sub_packet_len__((di), 2)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1620, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  while (PACKET_remaining(ei) > 0) {
    if (!PACKET_get_net_2(ei, &etype) || !PACKET_get_net_2(ei, &elen) || !PACKET_get_bytes(ei, &eval, elen)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1627, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
      goto err;
    }
    if (etype == 64768) {
      PACKET exts;
      if (outers_done++) {
        (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1634, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      if (PACKET_buf_init(&exts, outer_exts, outer_extslen) != 1) {
        (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1638, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      for (i = 0; i != n_outers; i++) {
        if (ech_copy_ext(s, di, outers[i], &exts) != 1)
          goto err;
      }
    } else {
      if (!WPACKET_put_bytes__((di), (etype), 2) || !WPACKET_put_bytes__((di), (elen), 2) || !WPACKET_memcpy(di, eval, elen)) {
        (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1650, __func__), ossl_statem_fatal)((s), (80), (110), ((void *)0));
        goto err;
      }
    }
  }
  WPACKET_close(di);
  return 1;
  err:
  WPACKET_cleanup(di);
  return 0;
}

c_fn static int ech_decode_inner(SSL_CONNECTION * s, const unsigned char * ob, size_t ob_len, unsigned char * encoded_inner, size_t encoded_inner_len) {
  int rv = 0;
  PACKET ei;
  BUF_MEM * di_mem = ((void *)0);
  uint16_t outers[20];
  size_t n_outers = 0;
  WPACKET di = { 0 };
  if (encoded_inner == ((void *)0) || ob == ((void *)0) || ob_len == 0) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1695, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((di_mem = BUF_MEM_new()) == ((void *)0) || !BUF_MEM_grow(di_mem, 16384) || !WPACKET_init(&di, di_mem) || !WPACKET_put_bytes__((&di), (1), 1) || !WPACKET_start_sub_packet_len__((&di), 3) || !PACKET_buf_init(&ei, encoded_inner, encoded_inner_len)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1704, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  memset(outers, -1, (sizeof((outers))));
  if (ech_find_outers(s, &ei, outers, &n_outers) != 1)
    goto err;
  if (PACKET_buf_init(&ei, encoded_inner, encoded_inner_len) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1718, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (ech_reconstitute_inner(s, &di, &ei, ob, ob_len, outers, n_outers) != 1)
    goto err;
  WPACKET_close(&di);
  if (!WPACKET_get_length(&di, &s->ext.ech.innerch_len)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1726, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  CRYPTO_free(s->ext.ech.innerch, "ssl/ech/ech_internal.c", 1729);
  s->ext.ech.innerch = (unsigned char *)di_mem->data;
  di_mem->data = ((void *)0);
  rv = 1;
  err:
  WPACKET_cleanup(&di);
  BUF_MEM_free(di_mem);
  return rv;
}

c_fn static unsigned char * hpke_decrypt_encch(SSL_CONNECTION * s, OSSL_ECHSTORE_ENTRY * ee, OSSL_ECH_ENCCH * the_ech, size_t aad_len, unsigned char * aad, int forhrr, size_t * innerlen) {
  size_t cipherlen = 0;
  size_t zind = 0;
  unsigned char * cipher = ((void *)0);
  size_t senderpublen = 0;
  unsigned char * senderpub = ((void *)0);
  size_t clearlen = 0;
  unsigned char * clear = ((void *)0);
  int hpke_mode = 0;
  OSSL_HPKE_SUITE hpke_suite = { 32, 1, 1 };
  unsigned char info[1508];
  size_t info_len = (1500 + 8);
  int rv = 0;
  OSSL_HPKE_CTX * hctx = ((void *)0);
  SSL_CTX * sctx = ((s)->ssl.ctx);
  size_t publen = 0;
  unsigned char * pub = ((void *)0);
  if (ee == ((void *)0) || ee->nsuites == 0)
    return ((void *)0);
  cipherlen = the_ech->payload_len;
  cipher = the_ech->payload;
  senderpublen = the_ech->enc_len;
  senderpub = the_ech->enc;
  hpke_suite.aead_id = the_ech->aead_id;
  hpke_suite.kdf_id = the_ech->kdf_id;
  clearlen = cipherlen;
  clear = CRYPTO_malloc(clearlen, "ssl/ech/ech_internal.c", 1785);
  if (clear == ((void *)0))
    return ((void *)0);
  hpke_suite.kem_id = ee->suites[0].kem_id;
  publen = ee->pub_len;
  pub = ee->pub;
  ossl_ech_pbuf("aad", aad, aad_len);
  ossl_ech_pbuf("my local pub", pub, publen);
  ossl_ech_pbuf("senderpub", senderpub, senderpublen);
  ossl_ech_pbuf("cipher", cipher, cipherlen);
  if (ossl_ech_make_enc_info(ee->encoded, ee->encoded_len, info, &info_len) != 1) {
    CRYPTO_free(clear, "ssl/ech/ech_internal.c", 1801);
    return ((void *)0);
  }
  ossl_ech_pbuf("info", info, info_len);
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "hpke_dec suite: kem: %04x, kdf: %04x, aead: %04x\x0a", hpke_suite.kem_id, hpke_suite.kdf_id, hpke_suite.aead_id);
    }
  } while (0);
  ERR_set_mark();
  hctx = OSSL_HPKE_CTX_new(hpke_mode, hpke_suite, 1, sctx->libctx, sctx->propq);
  if (hctx == ((void *)0))
    goto clearerrs;
  rv = OSSL_HPKE_decap(hctx, senderpub, senderpublen, ee->keyshare, info, info_len);
  if (rv != 1)
    goto clearerrs;
  if (forhrr == 1) {
    rv = OSSL_HPKE_CTX_set_seq(hctx, 1);
    if (rv != 1) {
      ERR_clear_last_mark();
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1836, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto end;
    }
  }
  rv = OSSL_HPKE_open(hctx, clear, &clearlen, aad, aad_len, cipher, cipherlen);
  clearerrs:
  ERR_pop_to_mark();
  end:
  OSSL_HPKE_CTX_free(hctx);
  if (rv != 1) {
    ((void)0);
    CRYPTO_free(clear, "ssl/ech/ech_internal.c", 1849);
    return ((void *)0);
  }
  ossl_ech_pbuf("padded clear", clear, clearlen);
  *innerlen = clearlen;
  if (ee->version == 65037) {
    size_t extsoffset = 0;
    size_t extslen = 0;
    size_t ch_len = 0;
    size_t startofsessid = 0;
    size_t echoffset = 0;
    uint16_t echtype = 65535;
    size_t outersnioffset = 0;
    int innerflag = -1;
    PACKET innerchpkt;
    if (PACKET_buf_init(&innerchpkt, clear, clearlen) != 1) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1870, __func__), ossl_statem_fatal)((s), (80), (110), ((void *)0));
      goto paderr;
    }
    s->ext.ech.ch_offsets_done = 0;
    rv = ossl_ech_get_ch_offsets(s, &innerchpkt, &startofsessid, &extsoffset, &echoffset, &echtype, &innerflag, &outersnioffset);
    if (rv != 1) {
      goto paderr;
    }
    if ((extsoffset + 2) > clearlen) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1884, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
      goto paderr;
    }
    extslen = (unsigned char)(clear[extsoffset]) * 256 + (unsigned char)(clear[extsoffset + 1]);
    ch_len = extsoffset + 2 + extslen;
    if (ch_len > clearlen) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1892, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
      goto paderr;
    }
    if (*innerlen < ch_len) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1898, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
      goto paderr;
    }
    for (zind = ch_len; zind != *innerlen; zind++) {
      if (clear[zind] != 0) {
        (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1903, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
        goto paderr;
      }
    }
    *innerlen = ch_len;
    ossl_ech_pbuf("unpadded clear", clear, *innerlen);
    return clear;
  } else {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1913, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
  }
  paderr:
  CRYPTO_free(clear, "ssl/ech/ech_internal.c", 1916);
  return ((void *)0);
}

c_fn int ossl_ech_early_decrypt(SSL_CONNECTION * s, PACKET * outerpkt, PACKET * newpkt) {
  int num = 0;
  int cfgind = -1;
  int foundcfg = 0;
  int forhrr = 0;
  int innerflag = -1;
  OSSL_ECH_ENCCH * extval = ((void *)0);
  PACKET echpkt;
  const unsigned char * startofech = ((void *)0);
  const unsigned char * opd = ((void *)0);
  size_t echlen = 0;
  size_t clearlen = 0;
  size_t aad_len = 0;
  unsigned char * clear = ((void *)0);
  unsigned char * aad = ((void *)0);
  size_t startofsessid = 0;
  size_t startofexts = 0;
  size_t echoffset = 0;
  size_t opl = 0;
  size_t outersnioffset = 0;
  size_t startofciphertext = 0;
  size_t lenofciphertext = 0;
  uint16_t echtype = 65535;
  char * osni_str = ((void *)0);
  OSSL_ECHSTORE * es = ((void *)0);
  OSSL_ECHSTORE_ENTRY * ee = ((void *)0);
  if (s == ((void *)0))
    return 0;
  if (outerpkt == ((void *)0) || newpkt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1963, __func__), ossl_statem_fatal)((s), (80), (110), ((void *)0));
    return 0;
  }
  if (ossl_ech_get_ch_offsets(s, outerpkt, &startofsessid, &startofexts, &echoffset, &echtype, &innerflag, &outersnioffset) != 1) {
    return 0;
  }
  if (echoffset == 0 || echtype != 65037)
    return 1;
  if (innerflag == 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1977, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
    return 0;
  }
  s->ext.ech.attempted = 1;
  s->ext.ech.attempted_type = echtype;
  if (s->hello_retry_request == SSL_HRR_PENDING)
    forhrr = 1;
  opl = PACKET_remaining(outerpkt);
  opd = PACKET_data(outerpkt);
  s->tmp_session_id_len = opd[startofsessid];
  if (s->tmp_session_id_len > 32 || startofsessid + 1 + s->tmp_session_id_len > opl) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1989, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
    goto err;
  }
  memcpy(s->tmp_session_id, &opd[startofsessid + 1], s->tmp_session_id_len);
  if (outersnioffset > 0) {
    if (ech_get_outer_sni(s, &osni_str, opd, opl, outersnioffset) != 1)
      goto err;
    if (osni_str == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 1998, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
      goto err;
    }
    ((void)0);
  } else {
    ((void)0);
  }
  if (echoffset > opl - 4) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 2006, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  startofech = &opd[echoffset + 4];
  echlen = opd[echoffset + 2] * 256 + opd[echoffset + 3];
  if (echlen > opl - echoffset - 4) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 2012, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  if (PACKET_buf_init(&echpkt, startofech, echlen) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 2016, __func__), ossl_statem_fatal)((s), (80), (110), ((void *)0));
    goto err;
  }
  if (ech_decode_inbound_ech(s, &echpkt, &extval, &startofciphertext) != 1)
    goto err;
  startofciphertext += echoffset + 6;
  lenofciphertext = extval->payload_len;
  aad_len = opl;
  if (aad_len < startofciphertext + lenofciphertext) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 2031, __func__), ossl_statem_fatal)((s), (50), (110), ((void *)0));
    goto err;
  }
  aad = CRYPTO_memdup((opd), aad_len, "ssl/ech/ech_internal.c", 2034);
  if (aad == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 2036, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  memset(aad + startofciphertext, 0, lenofciphertext);
  ossl_ech_pbuf("EARLY aad", aad, aad_len);
  s->ext.ech.grease = -1;
  if (s->ext.ech.es == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 2045, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
    goto err;
  }
  es = s->ext.ech.es;
  num = (es == ((void *)0) || es->entries == ((void *)0) ? 0 : sk_OSSL_ECHSTORE_ENTRY_num(es->entries));
  for (cfgind = 0; cfgind != num && foundcfg == 0; cfgind++) {
    ee = sk_OSSL_ECHSTORE_ENTRY_value(es->entries, cfgind);
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "EARLY: rx'd config id (%x) ==? %d-th configured (%x)\x0a", extval->config_id, cfgind, ee->config_id);
      }
    } while (0);
    if (extval->config_id == ee->config_id) {
      unsigned int suite_id;
      for (suite_id = 0; suite_id != ee->nsuites && foundcfg == 0; suite_id++) {
        if (ee->suites[suite_id].kdf_id == extval->kdf_id && ee->suites[suite_id].aead_id == extval->aead_id) {
          foundcfg = 1;
        }
      }
    }
  }
  if (foundcfg == 1) {
    clear = hpke_decrypt_encch(s, ee, extval, aad_len, aad, forhrr, &clearlen);
    if (clear == ((void *)0))
      s->ext.ech.grease = 1;
  }
  if (clear == ((void *)0) && (s->options & ((uint64_t)1 << (uint64_t)38))) {
    foundcfg = 0;
    for (cfgind = 0; cfgind != num; cfgind++) {
      ee = sk_OSSL_ECHSTORE_ENTRY_value(es->entries, cfgind);
      clear = hpke_decrypt_encch(s, ee, extval, aad_len, aad, forhrr, &clearlen);
      if (clear != ((void *)0)) {
        foundcfg = 1;
        s->ext.ech.grease = 0;
        break;
      }
    }
  }
  CRYPTO_free(aad, "ssl/ech/ech_internal.c", 2092);
  aad = ((void *)0);
  s->ext.ech.done = 1;
  s->ext.ech.grease = 1;
  s->ext.ech.success = 0;
  if (clear != ((void *)0)) {
    s->ext.ech.grease = 0;
    s->ext.ech.success = 1;
  }
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "EARLY: success: %d, assume_grease: %d, foundcfg: %d, cfgind: %d, clearlen: %zd, clear %p\x0a", s->ext.ech.success, s->ext.ech.grease, foundcfg, cfgind, clearlen, (void *)clear);
    }
  } while (0);
  if (foundcfg == 1 && clear != ((void *)0)) {
    ossl_ech_pbuf("local config_id", &ee->config_id, 1);
    ossl_ech_pbuf("remote config_id", &extval->config_id, 1);
    ossl_ech_pbuf("clear", clear, clearlen);
  }
  ossl_ech_encch_free(extval);
  CRYPTO_free(extval, "ssl/ech/ech_internal.c", 2117);
  extval = ((void *)0);
  if (s->ext.ech.grease == 1) {
    CRYPTO_free(clear, "ssl/ech/ech_internal.c", 2120);
    return 1;
  }
  if (ech_decode_inner(s, opd, opl, clear, clearlen) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 2125, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  CRYPTO_free(clear, "ssl/ech/ech_internal.c", 2128);
  clear = ((void *)0);
  ossl_ech_pbuf("Inner CH (decoded)", s->ext.ech.innerch, s->ext.ech.innerch_len);
  if (PACKET_buf_init(newpkt, s->ext.ech.innerch, s->ext.ech.innerch_len) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 2137, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (!PACKET_forward(newpkt, 4)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 2142, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (ossl_ech_intbuf_add(s, s->ext.ech.innerch, s->ext.ech.innerch_len, 0) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_internal.c", 2148, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  return 1;
  err:
  CRYPTO_free(aad, "ssl/ech/ech_internal.c", 2153);
  if (extval != ((void *)0)) {
    ossl_ech_encch_free(extval);
    CRYPTO_free(extval, "ssl/ech/ech_internal.c", 2156);
  }
  CRYPTO_free(clear, "ssl/ech/ech_internal.c", 2158);
  return 0;
}

c_fn int ossl_ech_intbuf_add(SSL_CONNECTION * s, const unsigned char * buf, size_t blen, int hash_existing) {
  EVP_MD_CTX * ctx = ((void *)0);
  EVP_MD * md = ((void *)0);
  unsigned int rv = 0;
  unsigned int hashlen = 0;
  unsigned char hashval[64];
  unsigned char * t1;
  size_t tlen;
  WPACKET tpkt = { 0 };
  BUF_MEM * tpkt_mem = ((void *)0);
  if (s == ((void *)0) || buf == ((void *)0) || blen == 0)
    goto err;
  if (hash_existing == 1) {
    if (s->ext.ech.transbuf == ((void *)0) || (md = (EVP_MD *)ssl_handshake_md(s)) == ((void *)0) || (ctx = EVP_MD_CTX_new()) == ((void *)0) || EVP_DigestInit_ex(ctx, md, ((void *)0)) <= 0 || EVP_DigestUpdate(ctx, s->ext.ech.transbuf, s->ext.ech.transbuf_len) <= 0 || EVP_DigestFinal_ex(ctx, hashval, &hashlen) <= 0 || (tpkt_mem = BUF_MEM_new()) == ((void *)0) || !WPACKET_init(&tpkt, tpkt_mem) || !WPACKET_put_bytes__((&tpkt), (254), 1) || !WPACKET_put_bytes__((&tpkt), (hashlen), 3) || !WPACKET_memcpy(&tpkt, hashval, hashlen) || !WPACKET_get_length(&tpkt, &tlen) || (t1 = CRYPTO_realloc(s->ext.ech.transbuf, tlen + blen, "ssl/ech/ech_internal.c", 2191)) == ((void *)0))
      goto err;
    s->ext.ech.transbuf = t1;
    memcpy(s->ext.ech.transbuf, tpkt_mem->data, tlen);
    memcpy(s->ext.ech.transbuf + tlen, buf, blen);
    s->ext.ech.transbuf_len = tlen + blen;
  } else {
    if ((t1 = CRYPTO_realloc(s->ext.ech.transbuf, s->ext.ech.transbuf_len + blen, "ssl/ech/ech_internal.c", 2200)) == ((void *)0))
      goto err;
    s->ext.ech.transbuf = t1;
    memcpy(s->ext.ech.transbuf + s->ext.ech.transbuf_len, buf, blen);
    s->ext.ech.transbuf_len += blen;
  }
  rv = 1;
  err:
  BUF_MEM_free(tpkt_mem);
  WPACKET_cleanup(&tpkt);
  EVP_MD_CTX_free(ctx);
  return rv;
}

c_fn int ossl_ech_intbuf_fetch(SSL_CONNECTION * s, unsigned char * * buf, size_t * blen) {
  if (s == ((void *)0) || buf == ((void *)0) || blen == ((void *)0) || s->ext.ech.transbuf == ((void *)0))
    return 0;
  *buf = s->ext.ech.transbuf;
  *blen = s->ext.ech.transbuf_len;
  return 1;
}

c_fn int ossl_ech_stash_keyshares(SSL_CONNECTION * s) {
  size_t i;
  ech_free_stashed_key_shares(&s->ext.ech);
  for (i = 0; i != s->s3.tmp.num_ks_pkey; i++) {
    s->ext.ech.ks_pkey[i] = s->s3.tmp.ks_pkey[i];
    if (EVP_PKEY_up_ref(s->ext.ech.ks_pkey[i]) != 1)
      return 0;
    s->ext.ech.ks_group_id[i] = s->s3.tmp.ks_group_id[i];
  }
  s->ext.ech.num_ks_pkey = s->s3.tmp.num_ks_pkey;
  return 1;
}

c_fn int ossl_ech_unstash_keyshares(SSL_CONNECTION * s) {
  size_t i;
  for (i = 0; i != s->s3.tmp.num_ks_pkey; i++) {
    EVP_PKEY_free(s->s3.tmp.ks_pkey[i]);
    s->s3.tmp.ks_pkey[i] = ((void *)0);
  }
  for (i = 0; i != s->ext.ech.num_ks_pkey; i++) {
    s->s3.tmp.ks_pkey[i] = s->ext.ech.ks_pkey[i];
    if (EVP_PKEY_up_ref(s->s3.tmp.ks_pkey[i]) != 1)
      return 0;
    s->s3.tmp.ks_group_id[i] = s->ext.ech.ks_group_id[i];
  }
  s->s3.tmp.num_ks_pkey = s->ext.ech.num_ks_pkey;
  ech_free_stashed_key_shares(&s->ext.ech);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.SslEch.EchInternal
