import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.SslSess

open C99

c_tu_begin sourceTU "ssl/ssl_sess.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_typedef __time_t time_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void * OPENSSL_sk_set(OPENSSL_STACK * st, int i, const void * data);

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto int OPENSSL_sk_reserve(OPENSSL_STACK * st, int n);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto OPENSSL_STACK * OPENSSL_sk_deep_copy(const OPENSSL_STACK * arg0, OPENSSL_sk_copyfunc c, OPENSSL_sk_freefunc f);

c_proto int OPENSSL_sk_insert(OPENSSL_STACK * sk, const void * data, int where);

c_proto void * OPENSSL_sk_delete(OPENSSL_STACK * st, int loc);

c_proto void * OPENSSL_sk_delete_ptr(OPENSSL_STACK * st, const void * p);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_find_ex(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_find_all(const OPENSSL_STACK * st, const void * data, int * pnum);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_unshift(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_shift(OPENSSL_STACK * st);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_proto void OPENSSL_sk_zero(OPENSSL_STACK * st);

c_proto OPENSSL_sk_compfunc OPENSSL_sk_set_cmp_func(OPENSSL_STACK * sk, OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_dup(const OPENSSL_STACK * st);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

c_proto int OPENSSL_sk_is_sorted(const OPENSSL_STACK * st);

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

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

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

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto int CRYPTO_new_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto int CRYPTO_dup_ex_data(int class_index, CRYPTO_EX_DATA * to, const CRYPTO_EX_DATA * from);

c_proto void CRYPTO_free_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto int CRYPTO_set_ex_data(CRYPTO_EX_DATA * ad, int idx, void * val);

c_proto void * CRYPTO_get_ex_data(const CRYPTO_EX_DATA * ad, int idx);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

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

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_typedef_fn int i2d_of_void(const void *, unsigned char * *);

c_proto int EVP_PKEY_up_ref(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_fwd struct lhash_st;

c_typedef struct lhash_st OPENSSL_LHASH;

c_proto void * OPENSSL_LH_insert(OPENSSL_LHASH * lh, void * data);

c_proto void * OPENSSL_LH_delete(OPENSSL_LHASH * lh, const void * data);

c_proto void * OPENSSL_LH_retrieve(OPENSSL_LHASH * lh, const void * data);

c_proto unsigned long OPENSSL_LH_get_down_load(const OPENSSL_LHASH * lh);

c_proto void OPENSSL_LH_set_down_load(OPENSSL_LHASH * lh, unsigned long down_load);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_fwd struct stack_st_SSL_COMP;

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_X509_NAME;

c_fwd struct stack_st_X509;

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_sk_type(struct stack_st_X509 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_X509_EXTENSION;

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_fwd struct stack_st_OCSP_RESPONSE;

c_proto extern void X509_free(X509 * a);

c_proto int X509_up_ref(X509 * x);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

c_proto struct stack_st_X509 * X509_chain_up_ref(struct stack_st_X509 * chain);

c_proto int PEM_bytes_read_bio(unsigned char * * pdata, long * plen, char * * pnm, const char * name, BIO * bp, pem_password_cb * cb, void * u);

c_proto int PEM_ASN1_write_bio(i2d_of_void * i2d, const char * name, BIO * bp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u);

c_proto int PEM_ASN1_write(i2d_of_void * i2d, const char * name, FILE * fp, const void * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * callback, void * u);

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

c_proto void SSL_CTX_flush_sessions_ex(SSL_CTX * ctx, time_t tm);

c_proto time_t SSL_SESSION_get_time_ex(const SSL_SESSION * s);

c_proto time_t SSL_SESSION_set_time_ex(SSL_SESSION * s, time_t t);

c_proto SSL_SESSION * SSL_SESSION_new(void);

c_proto int SSL_SESSION_up_ref(SSL_SESSION * ses);

c_proto void SSL_SESSION_free(SSL_SESSION * ses);

c_proto int i2d_SSL_SESSION(const SSL_SESSION * in, unsigned char * * pp);

c_proto int SSL_CTX_add_session(SSL_CTX * ctx, SSL_SESSION * session);

c_proto int SSL_CTX_remove_session(SSL_CTX * ctx, SSL_SESSION * session);

c_proto SSL_SESSION * d2i_SSL_SESSION(SSL_SESSION * * a, const unsigned char * * pp, long length);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_proto long SSL_CTX_ctrl(SSL_CTX * ctx, int cmd, long larg, void * parg);

c_proto int SSL_set_ssl_method(SSL * s, const SSL_METHOD * method);

c_proto SSL_SESSION * SSL_get_session(const SSL * ssl);

c_typedef int (*ssl_ct_validation_cb)(const CT_POLICY_EVAL_CTX *, const struct stack_st_SCT *, void *);

c_proto int OPENSSL_init_ssl(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings);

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

c_proto void ossl_statem_fatal(SSL_CONNECTION * s, int al, int reason, const char * fmt, ...);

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

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_add_time(uint64_t a, uint64_t b, int * err) {
  uint64_t r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a + b;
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
c_fn static inline time_t ossl_time_to_time_t(OSSL_TIME t) {
  return (time_t)(t.t / ((uint64_t)1000000000));
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_from_time_t(time_t t) {
  OSSL_TIME ot;
  ot.t = t;
  ot.t *= ((uint64_t)1000000000);
  return ot;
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
c_fn static inline OSSL_TIME ossl_time_add(OSSL_TIME a, OSSL_TIME b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_add_time(a.t, b.t, &err);
  return err ? ossl_time_infinite() : r;
}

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

c_pp "__attribute__((unused))"
c_fn static inline SSL_SESSION * lh_SSL_SESSION_insert(struct lhash_st_SSL_SESSION * lh, SSL_SESSION * d) {
  return (SSL_SESSION *)OPENSSL_LH_insert((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline SSL_SESSION * lh_SSL_SESSION_delete(struct lhash_st_SSL_SESSION * lh, const SSL_SESSION * d) {
  return (SSL_SESSION *)OPENSSL_LH_delete((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline SSL_SESSION * lh_SSL_SESSION_retrieve(struct lhash_st_SSL_SESSION * lh, const SSL_SESSION * d) {
  return (SSL_SESSION *)OPENSSL_LH_retrieve((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_SSL_SESSION_get_down_load(struct lhash_st_SSL_SESSION * lh) {
  return OPENSSL_LH_get_down_load((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_SSL_SESSION_set_down_load(struct lhash_st_SSL_SESSION * lh, unsigned long dl) {
  OPENSSL_LH_set_down_load((OPENSSL_LHASH *)lh, dl);
}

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

c_proto int ssl_clear_bad_session(SSL_CONNECTION * s);

c_proto int ssl_has_matching_session_id(const SSL_CONNECTION * sc, const unsigned char * id, unsigned int id_len);

c_proto int ssl_generate_session_id(SSL_CONNECTION * s, SSL_SESSION * ss);

c_proto SSL_SESSION * lookup_sess_in_cache(SSL_CONNECTION * s, const unsigned char * sess_id, size_t sess_id_len);

c_proto SSL_TICKET_STATUS tls_get_ticket_from_client(SSL_CONNECTION * s, CLIENTHELLO_MSG * hello, SSL_SESSION * * ret);

c_proto void ssl_session_calculate_timeout(SSL_SESSION * ss);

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

c_proto int tls_parse_extension(SSL_CONNECTION * s, TLSEXT_INDEX idx, int context, RAW_EXTENSION * exts, X509 * x, size_t chainidx);

c_proto static void SSL_SESSION_list_remove(SSL_CTX * ctx, SSL_SESSION * s);

c_proto static void SSL_SESSION_list_add(SSL_CTX * ctx, SSL_SESSION * s);

c_proto static SSL_SESSION * remove_session_locked(SSL_CTX * ctx, SSL_SESSION * c);

c_fwd struct stack_st_SSL_SESSION;

c_typedef int (*sk_SSL_SESSION_compfunc)(const SSL_SESSION *const *, const SSL_SESSION *const *);

c_typedef void (*sk_SSL_SESSION_freefunc)(SSL_SESSION *);

c_typedef SSL_SESSION * (*sk_SSL_SESSION_copyfunc)(const SSL_SESSION *);

c_fn static inline void sk_SSL_SESSION_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_SSL_SESSION_freefunc freefunc = (sk_SSL_SESSION_freefunc)freefunc_arg;
  freefunc((SSL_SESSION *)ptr);
}

c_fn static inline void * sk_SSL_SESSION_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_SSL_SESSION_copyfunc copyfunc = (sk_SSL_SESSION_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const SSL_SESSION *)ptr);
}

c_fn static inline int sk_SSL_SESSION_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const SSL_SESSION *const *, const SSL_SESSION *const *) = (int (*)(const SSL_SESSION *const *, const SSL_SESSION *const *))(cmp);
  const SSL_SESSION *const * at = (const SSL_SESSION *const *)a;
  const SSL_SESSION *const * bt = (const SSL_SESSION *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_SSL_SESSION_num(const struct stack_st_SSL_SESSION * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline SSL_SESSION * sk_SSL_SESSION_value(const struct stack_st_SSL_SESSION * sk, int idx) {
  return (SSL_SESSION *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_SSL_SESSION * sk_SSL_SESSION_new(sk_SSL_SESSION_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_SSL_SESSION_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_SSL_SESSION_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_SSL_SESSION_copyfunc_thunk);
  return (struct stack_st_SSL_SESSION *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_SSL_SESSION * sk_SSL_SESSION_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_SSL_SESSION_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_SSL_SESSION_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_SSL_SESSION_copyfunc_thunk);
  return (struct stack_st_SSL_SESSION *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_SSL_SESSION * sk_SSL_SESSION_new_reserve(sk_SSL_SESSION_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_SSL_SESSION_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_SSL_SESSION_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_SSL_SESSION_copyfunc_thunk);
  return (struct stack_st_SSL_SESSION *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_SSL_SESSION_reserve(struct stack_st_SSL_SESSION * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_SSL_SESSION_free(struct stack_st_SSL_SESSION * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_SSL_SESSION_zero(struct stack_st_SSL_SESSION * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline SSL_SESSION * sk_SSL_SESSION_delete(struct stack_st_SSL_SESSION * sk, int i) {
  return (SSL_SESSION *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline SSL_SESSION * sk_SSL_SESSION_delete_ptr(struct stack_st_SSL_SESSION * sk, SSL_SESSION * ptr) {
  return (SSL_SESSION *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_SSL_SESSION_push(struct stack_st_SSL_SESSION * sk, SSL_SESSION * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_SSL_SESSION_unshift(struct stack_st_SSL_SESSION * sk, SSL_SESSION * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline SSL_SESSION * sk_SSL_SESSION_pop(struct stack_st_SSL_SESSION * sk) {
  return (SSL_SESSION *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline SSL_SESSION * sk_SSL_SESSION_shift(struct stack_st_SSL_SESSION * sk) {
  return (SSL_SESSION *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_SSL_SESSION_pop_free(struct stack_st_SSL_SESSION * sk, sk_SSL_SESSION_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_SSL_SESSION_freefunc_thunk;
  sk = (struct stack_st_SSL_SESSION *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_SSL_SESSION_insert(struct stack_st_SSL_SESSION * sk, SSL_SESSION * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline SSL_SESSION * sk_SSL_SESSION_set(struct stack_st_SSL_SESSION * sk, int idx, SSL_SESSION * ptr) {
  return (SSL_SESSION *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_SSL_SESSION_find(const struct stack_st_SSL_SESSION * sk, SSL_SESSION * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_SSL_SESSION_find_ex(const struct stack_st_SSL_SESSION * sk, SSL_SESSION * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_SSL_SESSION_find_all(const struct stack_st_SSL_SESSION * sk, SSL_SESSION * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_SSL_SESSION_sort(struct stack_st_SSL_SESSION * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_SSL_SESSION_is_sorted(const struct stack_st_SSL_SESSION * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_SSL_SESSION * sk_SSL_SESSION_dup(const struct stack_st_SSL_SESSION * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_SSL_SESSION_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_SSL_SESSION_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_SSL_SESSION_copyfunc_thunk);
  return (struct stack_st_SSL_SESSION *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_SSL_SESSION * sk_SSL_SESSION_deep_copy(const struct stack_st_SSL_SESSION * sk, sk_SSL_SESSION_copyfunc copyfunc, sk_SSL_SESSION_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_SSL_SESSION_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_SSL_SESSION_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_SSL_SESSION_copyfunc_thunk);
  return (struct stack_st_SSL_SESSION *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_SSL_SESSION_compfunc sk_SSL_SESSION_set_cmp_func(struct stack_st_SSL_SESSION * sk, sk_SSL_SESSION_compfunc compare) {
  return (sk_SSL_SESSION_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_fn static inline int sess_timedout(OSSL_TIME t, SSL_SESSION * ss) {
  return ossl_time_compare(t, ss->calc_timeout) > 0;
}

c_fn static inline int timeoutcmp(SSL_SESSION * a, SSL_SESSION * b) {
  return ossl_time_compare(a->calc_timeout, b->calc_timeout);
}

c_fn void ssl_session_calculate_timeout(SSL_SESSION * ss) {
  ss->calc_timeout = ossl_time_add(ss->time, ss->timeout);
}

c_fn SSL_SESSION * SSL_get_session(const SSL * ssl) {
  const SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (const SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  return sc->session;
}

c_fn SSL_SESSION * SSL_get1_session(SSL * ssl) {
  SSL_SESSION * sess;
  if (!CRYPTO_THREAD_read_lock(ssl->lock))
    return ((void *)0);
  sess = SSL_get_session(ssl);
  if (sess != ((void *)0) && !SSL_SESSION_up_ref(sess))
    sess = ((void *)0);
  CRYPTO_THREAD_unlock(ssl->lock);
  return sess;
}

c_fn int SSL_SESSION_set_ex_data(SSL_SESSION * s, int idx, void * arg) {
  return CRYPTO_set_ex_data(&s->ex_data, idx, arg);
}

c_fn void * SSL_SESSION_get_ex_data(const SSL_SESSION * s, int idx) {
  return CRYPTO_get_ex_data(&s->ex_data, idx);
}

c_fn SSL_SESSION * SSL_SESSION_new(void) {
  SSL_SESSION * ss;
  if (!OPENSSL_init_ssl(2097152L, ((void *)0)))
    return ((void *)0);
  ss = CRYPTO_zalloc((sizeof((*ss))), "ssl/ssl_sess.c", 108);
  if (ss == ((void *)0))
    return ((void *)0);
  ss->ext.max_fragment_len_mode = 255;
  ss->verify_result = 1;
  ss->timeout = ossl_ticks2time((60 * 5 + 4) * ((uint64_t)1000000000));
  ss->time = ossl_time_now();
  ssl_session_calculate_timeout(ss);
  if (!CRYPTO_NEW_REF(&ss->references, 1)) {
    CRYPTO_free(ss, "ssl/ssl_sess.c", 119);
    return ((void *)0);
  }
  if (!CRYPTO_new_ex_data(2, ss, &ss->ex_data)) {
    CRYPTO_FREE_REF(&ss->references);
    CRYPTO_free(ss, "ssl/ssl_sess.c", 125);
    return ((void *)0);
  }
  return ss;
}

c_fn static SSL_SESSION * ssl_session_dup_intern(const SSL_SESSION * src, int ticket) {
  SSL_SESSION * dest;
  dest = CRYPTO_malloc((sizeof((*dest))), "ssl/ssl_sess.c", 139);
  if (dest == ((void *)0))
    return ((void *)0);
  memcpy(dest, src, __builtin_offsetof(SSL_SESSION, prev));
  dest->psk_identity_hint = ((void *)0);
  dest->psk_identity = ((void *)0);
  dest->ext.hostname = ((void *)0);
  dest->ext.tick = ((void *)0);
  dest->ext.alpn_selected = ((void *)0);
  dest->srp_username = ((void *)0);
  dest->peer_chain = ((void *)0);
  dest->peer = ((void *)0);
  dest->peer_rpk = ((void *)0);
  dest->ticket_appdata = ((void *)0);
  memset(&dest->ex_data, 0, (sizeof((dest->ex_data))));
  dest->prev = ((void *)0);
  dest->next = ((void *)0);
  dest->owner = ((void *)0);
  if (!CRYPTO_NEW_REF(&dest->references, 1)) {
    CRYPTO_free(dest, "ssl/ssl_sess.c", 175);
    return ((void *)0);
  }
  if (!CRYPTO_new_ex_data(2, dest, &dest->ex_data)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 180, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (src->peer != ((void *)0)) {
    if (!X509_up_ref(src->peer)) {
      (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 186, __func__), ERR_set_error)((20), ((11 | (2 << 18L))), ((void *)0));
      goto err;
    }
    dest->peer = src->peer;
  }
  if (src->peer_chain != ((void *)0)) {
    dest->peer_chain = X509_chain_up_ref(src->peer_chain);
    if (dest->peer_chain == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 195, __func__), ERR_set_error)((20), ((11 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  if (src->peer_rpk != ((void *)0)) {
    if (!EVP_PKEY_up_ref(src->peer_rpk))
      goto err;
    dest->peer_rpk = src->peer_rpk;
  }
  if (src->psk_identity_hint) {
    dest->psk_identity_hint = CRYPTO_strdup(src->psk_identity_hint, "ssl/ssl_sess.c", 208);
    if (dest->psk_identity_hint == ((void *)0))
      goto err;
  }
  if (src->psk_identity) {
    dest->psk_identity = CRYPTO_strdup(src->psk_identity, "ssl/ssl_sess.c", 213);
    if (dest->psk_identity == ((void *)0))
      goto err;
  }
  if (!CRYPTO_dup_ex_data(2, &dest->ex_data, &src->ex_data)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 221, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (src->ext.hostname) {
    dest->ext.hostname = CRYPTO_strdup(src->ext.hostname, "ssl/ssl_sess.c", 226);
    if (dest->ext.hostname == ((void *)0))
      goto err;
  }
  if (ticket != 0 && src->ext.tick != ((void *)0)) {
    dest->ext.tick = CRYPTO_memdup((src->ext.tick), src->ext.ticklen, "ssl/ssl_sess.c", 232);
    if (dest->ext.tick == ((void *)0))
      goto err;
  } else {
    dest->ext.tick_lifetime_hint = 0;
    dest->ext.ticklen = 0;
  }
  if (src->ext.alpn_selected != ((void *)0)) {
    dest->ext.alpn_selected = CRYPTO_memdup((src->ext.alpn_selected), src->ext.alpn_selected_len, "ssl/ssl_sess.c", 242);
    if (dest->ext.alpn_selected == ((void *)0))
      goto err;
  }
  if (src->srp_username) {
    dest->srp_username = CRYPTO_strdup(src->srp_username, "ssl/ssl_sess.c", 249);
    if (dest->srp_username == ((void *)0))
      goto err;
  }
  if (src->ticket_appdata != ((void *)0)) {
    dest->ticket_appdata = CRYPTO_memdup((src->ticket_appdata), src->ticket_appdata_len, "ssl/ssl_sess.c", 256);
    if (dest->ticket_appdata == ((void *)0))
      goto err;
  }
  return dest;
  err:
  SSL_SESSION_free(dest);
  return ((void *)0);
}

c_fn SSL_SESSION * SSL_SESSION_dup(const SSL_SESSION * src) {
  return ssl_session_dup_intern(src, 1);
}

c_fn SSL_SESSION * ssl_session_dup(const SSL_SESSION * src, int ticket) {
  SSL_SESSION * sess = ssl_session_dup_intern(src, ticket);
  if (sess != ((void *)0)) {
    sess->not_resumable = 0;
    sess->psk_external = 0;
  }
  return sess;
}

c_fn const unsigned char * SSL_SESSION_get_id(const SSL_SESSION * s, unsigned int * len) {
  if (len)
    *len = (unsigned int)s->session_id_length;
  return s->session_id;
}

c_fn const unsigned char * SSL_SESSION_get0_id_context(const SSL_SESSION * s, unsigned int * len) {
  if (len != ((void *)0))
    *len = (unsigned int)s->sid_ctx_length;
  return s->sid_ctx;
}

c_fn unsigned int SSL_SESSION_get_compress_id(const SSL_SESSION * s) {
  return s->compress_meth;
}

c_fn static int def_generate_session_id(SSL * ssl, unsigned char * id, unsigned int * id_len) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  int match;
  unsigned int retry = 0;
  do {
    if (RAND_bytes_ex(((((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0)))))->ssl.ctx)->libctx, id, *id_len, 0) <= 0)
      return 0;
    match = ssl_has_matching_session_id(sc, id, *id_len);
    if (match < 0)
      return 0;
  } while (match > 0 && (++retry < 10));
  if (retry < 10)
    return 1;
  return 0;
}

c_fn int ssl_generate_session_id(SSL_CONNECTION * s, SSL_SESSION * ss) {
  int match;
  unsigned int tmp;
  GEN_SESSION_CB cb = def_generate_session_id;
  SSL * ssl = ((s)->user_ssl);
  switch (s->version) {
  case 769:
  case 770:
  case 771:
  case 772:
  case 256:
  case 65279:
  case 65277:
  case 65276:
    ss->session_id_length = 32;
  break;
  default:
    (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 382, __func__), ossl_statem_fatal)((s), (80), (259), ((void *)0));
  return 0;
  }
  if (s->ext.ticket_expected) {
    ss->session_id_length = 0;
    return 1;
  }
  if (!CRYPTO_THREAD_read_lock(ssl->lock)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 408, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!CRYPTO_THREAD_read_lock(s->session_ctx->lock)) {
    CRYPTO_THREAD_unlock(ssl->lock);
    (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 413, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (s->generate_session_id)
    cb = s->generate_session_id;
  else
    if (s->session_ctx->generate_session_id)
      cb = s->session_ctx->generate_session_id;
  CRYPTO_THREAD_unlock(s->session_ctx->lock);
  CRYPTO_THREAD_unlock(ssl->lock);
  memset(ss->session_id, 0, ss->session_id_length);
  tmp = (int)ss->session_id_length;
  if (!cb(ssl, ss->session_id, &tmp)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 428, __func__), ossl_statem_fatal)((s), (80), (301), ((void *)0));
    return 0;
  }
  if (tmp == 0 || tmp > ss->session_id_length) {
    (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 438, __func__), ossl_statem_fatal)((s), (80), (303), ((void *)0));
    return 0;
  }
  ss->session_id_length = tmp;
  match = ssl_has_matching_session_id(s, ss->session_id, (unsigned int)ss->session_id_length);
  if (match < 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 446, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (match > 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 450, __func__), ossl_statem_fatal)((s), (80), (302), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int ssl_get_new_session(SSL_CONNECTION * s, int session) {
  SSL_SESSION * ss = ((void *)0);
  if ((ss = SSL_SESSION_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 464, __func__), ossl_statem_fatal)((s), (80), ((20 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (ossl_time_is_zero(s->session_ctx->session_timeout))
    ss->timeout = (&(s)->ssl)->method->get_timeout();
  else
    ss->timeout = s->session_ctx->session_timeout;
  ssl_session_calculate_timeout(ss);
  SSL_SESSION_free(s->session);
  s->session = ((void *)0);
  if (session) {
    if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
      ss->session_id_length = 0;
    } else
      if (!ssl_generate_session_id(s, ss)) {
        SSL_SESSION_free(ss);
        return 0;
      }
  } else {
    ss->session_id_length = 0;
  }
  if (s->sid_ctx_length > (sizeof((ss->sid_ctx)))) {
    (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 496, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    SSL_SESSION_free(ss);
    return 0;
  }
  memcpy(ss->sid_ctx, s->sid_ctx, s->sid_ctx_length);
  ss->sid_ctx_length = s->sid_ctx_length;
  s->session = ss;
  ss->ssl_version = s->version;
  ss->verify_result = 0;
  if (s->s3.flags & 512)
    ss->flags |= 1;
  return 1;
}

c_fn SSL_SESSION * lookup_sess_in_cache(SSL_CONNECTION * s, const unsigned char * sess_id, size_t sess_id_len) {
  SSL_SESSION * ret = ((void *)0);
  if ((s->session_ctx->session_cache_mode & 256) == 0) {
    SSL_SESSION data;
    data.ssl_version = s->version;
    if (!__builtin_expect(!!((sess_id_len <= 32) != 0), 1))
      return ((void *)0);
    memcpy(data.session_id, sess_id, sess_id_len);
    data.session_id_length = sess_id_len;
    if (!CRYPTO_THREAD_read_lock(s->session_ctx->lock))
      return ((void *)0);
    ret = lh_SSL_SESSION_retrieve(s->session_ctx->sessions, &data);
    if (ret != ((void *)0)) {
      if (!SSL_SESSION_up_ref(ret)) {
        CRYPTO_THREAD_unlock(s->session_ctx->lock);
        return ((void *)0);
      }
    }
    CRYPTO_THREAD_unlock(s->session_ctx->lock);
    if (ret == ((void *)0))
      ssl_tsan_counter(s->session_ctx, &s->session_ctx->stats.sess_miss);
  }
  if (ret == ((void *)0) && s->session_ctx->get_session_cb != ((void *)0)) {
    int copy = 1;
    ret = s->session_ctx->get_session_cb(((s)->user_ssl), sess_id, (int)sess_id_len, &copy);
    if (ret != ((void *)0)) {
      if (ret->not_resumable) {
        if (!copy)
          SSL_SESSION_free(ret);
        return ((void *)0);
      }
      ssl_tsan_counter(s->session_ctx, &s->session_ctx->stats.sess_cb_hit);
      if (copy && !SSL_SESSION_up_ref(ret))
        return ((void *)0);
      if ((s->session_ctx->session_cache_mode & 512) == 0) {
        (void)SSL_CTX_add_session(s->session_ctx, ret);
      }
    }
  }
  return ret;
}

c_fn int ssl_get_prev_session(SSL_CONNECTION * s, CLIENTHELLO_MSG * hello) {
  SSL_SESSION * ret = ((void *)0);
  int fatal = 0;
  int try_session_cache = 0;
  SSL_TICKET_STATUS r;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    SSL_SESSION_free(s->session);
    s->session = ((void *)0);
    s->ext.ticket_expected = 1;
    if (!tls_parse_extension(s, TLSEXT_IDX_psk_kex_modes, 128, hello->pre_proc_exts, ((void *)0), 0) || !tls_parse_extension(s, TLSEXT_IDX_psk, 128, hello->pre_proc_exts, ((void *)0), 0))
      return -1;
    ret = s->session;
  } else {
    r = tls_get_ticket_from_client(s, hello, &ret);
    switch (r) {
    case 0:
    case 1:
      fatal = 1;
    (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 640, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
    case 2:
    case 3:
      if (hello->session_id_len > 0) {
        try_session_cache = 1;
        ret = lookup_sess_in_cache(s, hello->session_id, hello->session_id_len);
      }
    break;
    case 4:
    case 5:
    case 6:
      break;
    }
  }
  if (ret == ((void *)0))
    goto err;
  if (ret->ssl_version != s->version)
    goto err;
  if (ret->sid_ctx_length != s->sid_ctx_length || memcmp(ret->sid_ctx, s->sid_ctx, ret->sid_ctx_length)) {
    goto err;
  }
  if (!ret->psk_external && (s->verify_mode & 1) && s->sid_ctx_length == 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 693, __func__), ossl_statem_fatal)((s), (80), (277), ((void *)0));
    fatal = 1;
    goto err;
  }
  if (sess_timedout(ossl_time_now(), ret)) {
    ssl_tsan_counter(s->session_ctx, &s->session_ctx->stats.sess_timeout);
    if (try_session_cache) {
      SSL_CTX_remove_session(s->session_ctx, ret);
    }
    goto err;
  }
  if (ret->flags & 1) {
    if (!(s->s3.flags & 512)) {
      (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 711, __func__), ossl_statem_fatal)((s), (40), (104), ((void *)0));
      fatal = 1;
      goto err;
    }
  } else
    if (s->s3.flags & 512) {
      goto err;
    }
  if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    SSL_SESSION_free(s->session);
    s->session = ret;
  }
  if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && hello->session_id_len > 0 && (s->session->session_id_length != hello->session_id_len || memcmp(s->session->session_id, hello->session_id, hello->session_id_len) != 0)) {
    return 0;
  }
  ssl_tsan_counter(s->session_ctx, &s->session_ctx->stats.sess_hit);
  s->verify_result = s->session->verify_result;
  return 1;
  err:
  if (ret != ((void *)0)) {
    SSL_SESSION_free(ret);
    if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)))
      s->session = ((void *)0);
    if (!try_session_cache) {
      s->ext.ticket_expected = 1;
    }
  }
  if (fatal)
    return -1;
  return 0;
}

c_fn int SSL_CTX_add_session(SSL_CTX * ctx, SSL_SESSION * c) {
  int ret = 0;
  SSL_SESSION * s;
  if (!SSL_SESSION_up_ref(c))
    return 0;
  if (!CRYPTO_THREAD_write_lock(ctx->lock)) {
    SSL_SESSION_free(c);
    return 0;
  }
  s = lh_SSL_SESSION_insert(ctx->sessions, c);
  if (s != ((void *)0) && s != c) {
    SSL_SESSION_list_remove(ctx, s);
    SSL_SESSION_free(s);
    s = ((void *)0);
  } else
    if (s == ((void *)0) && lh_SSL_SESSION_retrieve(ctx->sessions, c) == ((void *)0)) {
      s = c;
    }
  if (ctx->session_cache_mode & 1024) {
    c->time = ossl_time_now();
    ssl_session_calculate_timeout(c);
  }
  SSL_SESSION * evicted_head = ((void *)0);
  if (s == ((void *)0)) {
    ret = 1;
    if (SSL_CTX_ctrl(ctx, 43, 0, ((void *)0)) > 0) {
      while (SSL_CTX_ctrl(ctx, 20, 0, ((void *)0)) >= SSL_CTX_ctrl(ctx, 43, 0, ((void *)0))) {
        SSL_SESSION * r = remove_session_locked(ctx, ctx->session_cache_tail);
        if (r == ((void *)0))
          break;
        ssl_tsan_counter(ctx, &ctx->stats.sess_cache_full);
        r->next = evicted_head;
        evicted_head = r;
      }
    }
    SSL_SESSION_list_add(ctx, c);
  }
  if (s != ((void *)0)) {
    SSL_SESSION_free(s);
    ret = 0;
  }
  CRYPTO_THREAD_unlock(ctx->lock);
  while (evicted_head != ((void *)0)) {
    SSL_SESSION * next = evicted_head->next;
    evicted_head->next = ((void *)0);
    if (ctx->remove_session_cb != ((void *)0))
      ctx->remove_session_cb(ctx, evicted_head);
    SSL_SESSION_free(evicted_head);
    evicted_head = next;
  }
  return ret;
}

c_fn int SSL_CTX_remove_session(SSL_CTX * ctx, SSL_SESSION * c) {
  SSL_SESSION * r;
  if (c == ((void *)0) || c->session_id_length == 0)
    return 0;
  if (!CRYPTO_THREAD_write_lock(ctx->lock))
    return 0;
  r = remove_session_locked(ctx, c);
  CRYPTO_THREAD_unlock(ctx->lock);
  if (ctx->remove_session_cb != ((void *)0))
    ctx->remove_session_cb(ctx, c);
  SSL_SESSION_free(r);
  return r != ((void *)0);
}

c_fn static SSL_SESSION * remove_session_locked(SSL_CTX * ctx, SSL_SESSION * c) {
  SSL_SESSION * r = ((void *)0);
  if (c != ((void *)0) && c->session_id_length != 0) {
    r = lh_SSL_SESSION_retrieve(ctx->sessions, c);
    if (r != ((void *)0)) {
      r = lh_SSL_SESSION_delete(ctx->sessions, r);
      SSL_SESSION_list_remove(ctx, r);
    }
    c->not_resumable = 1;
  }
  return r;
}

c_fn void SSL_SESSION_free(SSL_SESSION * ss) {
  int i;
  if (ss == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&ss->references, &i);
  ((void)0);
  ;
  if (i > 0)
    return;
  ;
  CRYPTO_free_ex_data(2, ss, &ss->ex_data);
  OPENSSL_cleanse(ss->master_key, (sizeof((ss->master_key))));
  OPENSSL_cleanse(ss->session_id, (sizeof((ss->session_id))));
  X509_free(ss->peer);
  EVP_PKEY_free(ss->peer_rpk);
  OSSL_STACK_OF_X509_free(ss->peer_chain);
  CRYPTO_free(ss->ext.hostname, "ssl/ssl_sess.c", 946);
  CRYPTO_free(ss->ext.tick, "ssl/ssl_sess.c", 947);
  CRYPTO_free(ss->psk_identity_hint, "ssl/ssl_sess.c", 949);
  CRYPTO_free(ss->psk_identity, "ssl/ssl_sess.c", 950);
  CRYPTO_free(ss->srp_username, "ssl/ssl_sess.c", 953);
  CRYPTO_free(ss->ext.alpn_selected, "ssl/ssl_sess.c", 955);
  CRYPTO_free(ss->ticket_appdata, "ssl/ssl_sess.c", 956);
  CRYPTO_FREE_REF(&ss->references);
  CRYPTO_clear_free(ss, (sizeof((*ss))), "ssl/ssl_sess.c", 958);
}

c_fn int SSL_SESSION_up_ref(SSL_SESSION * ss) {
  int i;
  if (!CRYPTO_UP_REF(&ss->references, &i))
    return 0;
  ((void)0);
  ;
  ;
  return ((i > 1) ? 1 : 0);
}

c_fn int SSL_set_session(SSL * s, SSL_SESSION * session) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (session != ((void *)0) && !SSL_SESSION_up_ref(session))
    return 0;
  ssl_clear_bad_session(sc);
  if (s->defltmeth != s->method) {
    if (!SSL_set_ssl_method(s, s->defltmeth)) {
      SSL_SESSION_free(session);
      return 0;
    }
  }
  if (session != ((void *)0))
    sc->verify_result = session->verify_result;
  SSL_SESSION_free(sc->session);
  sc->session = session;
  return 1;
}

c_fn int SSL_SESSION_set1_id(SSL_SESSION * s, const unsigned char * sid, unsigned int sid_len) {
  if (sid_len > 32) {
    (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 1004, __func__), ERR_set_error)((20), (408), ((void *)0));
    return 0;
  }
  s->session_id_length = sid_len;
  if (sid != s->session_id && sid_len > 0)
    memcpy(s->session_id, sid, sid_len);
  return 1;
}

c_fn long SSL_SESSION_set_timeout(SSL_SESSION * s, long t) {
  OSSL_TIME new_timeout = ossl_ticks2time((t) * ((uint64_t)1000000000));
  if (s == ((void *)0) || t < 0)
    return 0;
  if (s->owner != ((void *)0)) {
    if (!CRYPTO_THREAD_write_lock(s->owner->lock))
      return 0;
    s->timeout = new_timeout;
    ssl_session_calculate_timeout(s);
    SSL_SESSION_list_add(s->owner, s);
    CRYPTO_THREAD_unlock(s->owner->lock);
  } else {
    s->timeout = new_timeout;
    ssl_session_calculate_timeout(s);
  }
  return 1;
}

c_fn long SSL_SESSION_get_timeout(const SSL_SESSION * s) {
  if (s == ((void *)0))
    return 0;
  return (long)ossl_time_to_time_t(s->timeout);
}

c_fn long SSL_SESSION_get_time(const SSL_SESSION * s) {
  return (long)SSL_SESSION_get_time_ex(s);
}

c_fn time_t SSL_SESSION_get_time_ex(const SSL_SESSION * s) {
  if (s == ((void *)0))
    return 0;
  return ossl_time_to_time_t(s->time);
}

c_fn time_t SSL_SESSION_set_time_ex(SSL_SESSION * s, time_t t) {
  OSSL_TIME new_time = ossl_time_from_time_t(t);
  if (s == ((void *)0))
    return 0;
  if (s->owner != ((void *)0)) {
    if (!CRYPTO_THREAD_write_lock(s->owner->lock))
      return 0;
    s->time = new_time;
    ssl_session_calculate_timeout(s);
    SSL_SESSION_list_add(s->owner, s);
    CRYPTO_THREAD_unlock(s->owner->lock);
  } else {
    s->time = new_time;
    ssl_session_calculate_timeout(s);
  }
  return t;
}

c_fn long SSL_SESSION_set_time(SSL_SESSION * s, long t) {
  return (long)SSL_SESSION_set_time_ex(s, (time_t)t);
}

c_fn int SSL_SESSION_get_protocol_version(const SSL_SESSION * s) {
  return s->ssl_version;
}

c_fn int SSL_SESSION_set_protocol_version(SSL_SESSION * s, int version) {
  s->ssl_version = version;
  return 1;
}

c_fn const SSL_CIPHER * SSL_SESSION_get0_cipher(const SSL_SESSION * s) {
  return s->cipher;
}

c_fn int SSL_SESSION_set_cipher(SSL_SESSION * s, const SSL_CIPHER * cipher) {
  s->cipher = cipher;
  return 1;
}

c_fn const char * SSL_SESSION_get0_hostname(const SSL_SESSION * s) {
  return s->ext.hostname;
}

c_fn int SSL_SESSION_set1_hostname(SSL_SESSION * s, const char * hostname) {
  CRYPTO_free(s->ext.hostname, "ssl/ssl_sess.c", 1111);
  if (hostname == ((void *)0)) {
    s->ext.hostname = ((void *)0);
    return 1;
  }
  s->ext.hostname = CRYPTO_strdup(hostname, "ssl/ssl_sess.c", 1116);
  return s->ext.hostname != ((void *)0);
}

c_fn int SSL_SESSION_has_ticket(const SSL_SESSION * s) {
  return (s->ext.ticklen > 0) ? 1 : 0;
}

c_fn unsigned long SSL_SESSION_get_ticket_lifetime_hint(const SSL_SESSION * s) {
  return s->ext.tick_lifetime_hint;
}

c_fn void SSL_SESSION_get0_ticket(const SSL_SESSION * s, const unsigned char * * tick, size_t * len) {
  *len = s->ext.ticklen;
  if (tick != ((void *)0))
    *tick = s->ext.tick;
}

c_fn uint32_t SSL_SESSION_get_max_early_data(const SSL_SESSION * s) {
  return s->ext.max_early_data;
}

c_fn int SSL_SESSION_set_max_early_data(SSL_SESSION * s, uint32_t max_early_data) {
  s->ext.max_early_data = max_early_data;
  return 1;
}

c_fn void SSL_SESSION_get0_alpn_selected(const SSL_SESSION * s, const unsigned char * * alpn, size_t * len) {
  *alpn = s->ext.alpn_selected;
  *len = s->ext.alpn_selected_len;
}

c_fn int SSL_SESSION_set1_alpn_selected(SSL_SESSION * s, const unsigned char * alpn, size_t len) {
  CRYPTO_free(s->ext.alpn_selected, "ssl/ssl_sess.c", 1162);
  if (alpn == ((void *)0) || len == 0) {
    s->ext.alpn_selected = ((void *)0);
    s->ext.alpn_selected_len = 0;
    return 1;
  }
  s->ext.alpn_selected = CRYPTO_memdup((alpn), len, "ssl/ssl_sess.c", 1168);
  if (s->ext.alpn_selected == ((void *)0)) {
    s->ext.alpn_selected_len = 0;
    return 0;
  }
  s->ext.alpn_selected_len = len;
  return 1;
}

c_fn X509 * SSL_SESSION_get0_peer(SSL_SESSION * s) {
  return s->peer;
}

c_fn void ossl_session_set0_peer(SSL_SESSION * sess, struct stack_st_X509 * peer_chain, EVP_PKEY * peer_rpk, long verify_result) {
  X509_free(sess->peer);
  OSSL_STACK_OF_X509_free(sess->peer_chain);
  EVP_PKEY_free(sess->peer_rpk);
  sess->peer = peer_chain == ((void *)0) ? ((void *)0) : ((X509 *)OPENSSL_sk_shift(ossl_check_X509_sk_type(peer_chain)));
  sess->peer_chain = peer_chain;
  sess->peer_rpk = peer_rpk;
  sess->verify_result = verify_result;
}

c_fn EVP_PKEY * SSL_SESSION_get0_peer_rpk(SSL_SESSION * s) {
  return s->peer_rpk;
}

c_fn int SSL_SESSION_set1_id_context(SSL_SESSION * s, const unsigned char * sid_ctx, unsigned int sid_ctx_len) {
  if (sid_ctx_len > 32) {
    (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 1209, __func__), ERR_set_error)((20), (273), ((void *)0));
    return 0;
  }
  s->sid_ctx_length = sid_ctx_len;
  if (sid_ctx != s->sid_ctx)
    memcpy(s->sid_ctx, sid_ctx, sid_ctx_len);
  return 1;
}

c_fn int SSL_SESSION_is_resumable(const SSL_SESSION * s) {
  return !s->not_resumable && (s->session_id_length > 0 || s->ext.ticklen > 0);
}

c_fn long SSL_CTX_set_timeout(SSL_CTX * s, long t) {
  long l;
  if (s == ((void *)0))
    return 0;
  l = (long)(ossl_time2ticks(s->session_timeout) / ((uint64_t)1000000000));
  s->session_timeout = ossl_ticks2time((t) * ((uint64_t)1000000000));
  return l;
}

c_fn long SSL_CTX_get_timeout(const SSL_CTX * s) {
  if (s == ((void *)0))
    return 0;
  return (long)(ossl_time2ticks(s->session_timeout) / ((uint64_t)1000000000));
}

c_fn int SSL_set_session_secret_cb(SSL * s, tls_session_secret_cb_fn tls_session_secret_cb, void * arg) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  sc->ext.session_secret_cb = tls_session_secret_cb;
  sc->ext.session_secret_cb_arg = arg;
  return 1;
}

c_fn int SSL_set_session_ticket_ext_cb(SSL * s, tls_session_ticket_ext_cb_fn cb, void * arg) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  sc->ext.session_ticket_cb = cb;
  sc->ext.session_ticket_cb_arg = arg;
  return 1;
}

c_fn int SSL_set_session_ticket_ext(SSL * s, void * ext_data, int ext_len) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0) || ext_len < 0 || ext_len > 65535)
    return 0;
  CRYPTO_free(sc->ext.session_ticket, "ssl/ssl_sess.c", 1279);
  if (ext_data != ((void *)0)) {
    sc->ext.session_ticket = CRYPTO_malloc((sizeof(TLS_SESSION_TICKET_EXT)) + ext_len, "ssl/ssl_sess.c", 1281);
    if (sc->ext.session_ticket == ((void *)0))
      return 0;
    sc->ext.session_ticket->length = ext_len;
    sc->ext.session_ticket->data = sc->ext.session_ticket + 1;
    memcpy(sc->ext.session_ticket->data, ext_data, ext_len);
  } else {
    sc->ext.session_ticket = CRYPTO_malloc((sizeof(TLS_SESSION_TICKET_EXT)), "ssl/ssl_sess.c", 1288);
    if (sc->ext.session_ticket == ((void *)0))
      return 0;
    sc->ext.session_ticket->data = ((void *)0);
    sc->ext.session_ticket->length = 0;
  }
  return 1;
}

c_fn void SSL_CTX_flush_sessions(SSL_CTX * s, long t) {
  SSL_CTX_flush_sessions_ex(s, (time_t)t);
}

c_fn void SSL_CTX_flush_sessions_ex(SSL_CTX * s, time_t t) {
  struct stack_st_SSL_SESSION * sk;
  SSL_SESSION * current;
  unsigned long i;
  const OSSL_TIME timeout = ossl_time_from_time_t(t);
  if (!CRYPTO_THREAD_write_lock(s->lock))
    return;
  sk = sk_SSL_SESSION_new_null();
  i = lh_SSL_SESSION_get_down_load(s->sessions);
  lh_SSL_SESSION_set_down_load(s->sessions, 0);
  while (s->session_cache_tail != ((void *)0)) {
    current = s->session_cache_tail;
    if (t == 0 || sess_timedout(timeout, current)) {
      lh_SSL_SESSION_delete(s->sessions, current);
      SSL_SESSION_list_remove(s, current);
      current->not_resumable = 1;
      if (sk == ((void *)0) || !sk_SSL_SESSION_push(sk, current))
        SSL_SESSION_free(current);
    } else {
      break;
    }
  }
  lh_SSL_SESSION_set_down_load(s->sessions, i);
  CRYPTO_THREAD_unlock(s->lock);
  while (sk_SSL_SESSION_num(sk) > 0) {
    current = sk_SSL_SESSION_pop(sk);
    if (s->remove_session_cb != ((void *)0))
      s->remove_session_cb(s, current);
    SSL_SESSION_free(current);
  }
  sk_SSL_SESSION_free(sk);
}

c_fn int ssl_clear_bad_session(SSL_CONNECTION * s) {
  if ((s->session != ((void *)0)) && !(s->shutdown & 1) && !(SSL_in_init((&(s)->ssl)) || SSL_in_before((&(s)->ssl)))) {
    SSL_CTX_remove_session(s->session_ctx, s->session);
    return 1;
  } else
    return 0;
}

c_fn static void SSL_SESSION_list_remove(SSL_CTX * ctx, SSL_SESSION * s) {
  if ((s->next == ((void *)0)) || (s->prev == ((void *)0)))
    return;
  if (s->next == (SSL_SESSION *)&(ctx->session_cache_tail)) {
    if (s->prev == (SSL_SESSION *)&(ctx->session_cache_head)) {
      ctx->session_cache_head = ((void *)0);
      ctx->session_cache_tail = ((void *)0);
    } else {
      ctx->session_cache_tail = s->prev;
      s->prev->next = (SSL_SESSION *)&(ctx->session_cache_tail);
    }
  } else {
    if (s->prev == (SSL_SESSION *)&(ctx->session_cache_head)) {
      ctx->session_cache_head = s->next;
      s->next->prev = (SSL_SESSION *)&(ctx->session_cache_head);
    } else {
      s->next->prev = s->prev;
      s->prev->next = s->next;
    }
  }
  s->prev = s->next = ((void *)0);
  s->owner = ((void *)0);
}

c_fn static void SSL_SESSION_list_add(SSL_CTX * ctx, SSL_SESSION * s) {
  SSL_SESSION * next;
  if ((s->next != ((void *)0)) && (s->prev != ((void *)0)))
    SSL_SESSION_list_remove(ctx, s);
  if (ctx->session_cache_head == ((void *)0)) {
    ctx->session_cache_head = s;
    ctx->session_cache_tail = s;
    s->prev = (SSL_SESSION *)&(ctx->session_cache_head);
    s->next = (SSL_SESSION *)&(ctx->session_cache_tail);
  } else {
    if (timeoutcmp(s, ctx->session_cache_head) >= 0) {
      s->next = ctx->session_cache_head;
      s->next->prev = s;
      s->prev = (SSL_SESSION *)&(ctx->session_cache_head);
      ctx->session_cache_head = s;
    } else
      if (timeoutcmp(s, ctx->session_cache_tail) < 0) {
        s->prev = ctx->session_cache_tail;
        s->prev->next = s;
        s->next = (SSL_SESSION *)&(ctx->session_cache_tail);
        ctx->session_cache_tail = s;
      } else {
        next = ctx->session_cache_head->next;
        while (next != (SSL_SESSION *)&(ctx->session_cache_tail)) {
          if (timeoutcmp(s, next) >= 0) {
            s->next = next;
            s->prev = next->prev;
            next->prev->next = s;
            next->prev = s;
            break;
          }
          next = next->next;
        }
      }
  }
  s->owner = ctx;
}

c_fn void SSL_CTX_sess_set_new_cb(SSL_CTX * ctx, int (*cb)(struct ssl_st *, SSL_SESSION *)) {
  ctx->new_session_cb = cb;
}

c_typedef int (*c2lean_fnret_1)(struct ssl_st *, SSL_SESSION *);

c_fn c2lean_fnret_1 SSL_CTX_sess_get_new_cb(SSL_CTX * ctx) {
  return ctx->new_session_cb;
}

c_fn void SSL_CTX_sess_set_remove_cb(SSL_CTX * ctx, void (*cb)(SSL_CTX *, SSL_SESSION *)) {
  ctx->remove_session_cb = cb;
}

c_typedef void (*c2lean_fnret_2)(struct ssl_ctx_st *, SSL_SESSION *);

c_fn c2lean_fnret_2 SSL_CTX_sess_get_remove_cb(SSL_CTX * ctx) {
  return ctx->remove_session_cb;
}

c_fn void SSL_CTX_sess_set_get_cb(SSL_CTX * ctx, SSL_SESSION * (*cb)(SSL *, const unsigned char *, int, int *)) {
  ctx->get_session_cb = cb;
}

c_typedef SSL_SESSION * (*c2lean_fnret_3)(struct ssl_st *, const unsigned char *, int, int *);

c_fn c2lean_fnret_3 SSL_CTX_sess_get_get_cb(SSL_CTX * ctx) {
  return ctx->get_session_cb;
}

c_fn void SSL_CTX_set_info_callback(SSL_CTX * ctx, void (*cb)(const SSL *, int, int)) {
  ctx->info_callback = cb;
}

c_typedef void (*c2lean_fnret_4)(const SSL *, int, int);

c_fn c2lean_fnret_4 SSL_CTX_get_info_callback(SSL_CTX * ctx) {
  return ctx->info_callback;
}

c_fn void SSL_CTX_set_client_cert_cb(SSL_CTX * ctx, int (*cb)(SSL *, X509 * *, EVP_PKEY * *)) {
  ctx->client_cert_cb = cb;
}

c_typedef int (*c2lean_fnret_5)(SSL *, X509 * *, EVP_PKEY * *);

c_fn c2lean_fnret_5 SSL_CTX_get_client_cert_cb(SSL_CTX * ctx) {
  return ctx->client_cert_cb;
}

c_fn void SSL_CTX_set_cookie_generate_cb(SSL_CTX * ctx, int (*cb)(SSL *, unsigned char *, unsigned int *)) {
  ctx->app_gen_cookie_cb = cb;
}

c_fn void SSL_CTX_set_cookie_verify_cb(SSL_CTX * ctx, int (*cb)(SSL *, const unsigned char *, unsigned int)) {
  ctx->app_verify_cookie_cb = cb;
}

c_fn int SSL_SESSION_set1_ticket_appdata(SSL_SESSION * ss, const void * data, size_t len) {
  CRYPTO_free(ss->ticket_appdata, "ssl/ssl_sess.c", 1523);
  ss->ticket_appdata_len = 0;
  if (data == ((void *)0) || len == 0) {
    ss->ticket_appdata = ((void *)0);
    return 1;
  }
  ss->ticket_appdata = CRYPTO_memdup((data), len, "ssl/ssl_sess.c", 1529);
  if (ss->ticket_appdata != ((void *)0)) {
    ss->ticket_appdata_len = len;
    return 1;
  }
  return 0;
}

c_fn int SSL_SESSION_get0_ticket_appdata(SSL_SESSION * ss, void * * data, size_t * len) {
  *data = ss->ticket_appdata;
  *len = ss->ticket_appdata_len;
  return 1;
}

c_fn void SSL_CTX_set_stateless_cookie_generate_cb(SSL_CTX * ctx, int (*cb)(SSL *, unsigned char *, size_t *)) {
  ctx->gen_stateless_cookie_cb = cb;
}

c_fn void SSL_CTX_set_stateless_cookie_verify_cb(SSL_CTX * ctx, int (*cb)(SSL *, const unsigned char *, size_t)) {
  ctx->verify_stateless_cookie_cb = cb;
}

c_fn SSL_SESSION * PEM_read_bio_SSL_SESSION(BIO * bp, SSL_SESSION * * x, pem_password_cb * cb, void * u) {
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  SSL_SESSION * ret = ((void *)0);
  if (!PEM_bytes_read_bio(&data, &len, ((void *)0), "SSL SESSION PARAMETERS", bp, cb, u))
    return ((void *)0);
  p = data;
  ret = d2i_SSL_SESSION(x, &p, len);
  if (ret == ((void *)0))
    (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 1562, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  CRYPTO_free(data, "ssl/ssl_sess.c", 1562);
  return ret;
}

c_fn SSL_SESSION * PEM_read_SSL_SESSION(FILE * fp, SSL_SESSION * * x, pem_password_cb * cb, void * u) {
  BIO * b;
  const unsigned char * p = ((void *)0);
  unsigned char * data = ((void *)0);
  long len;
  SSL_SESSION * ret = ((void *)0);
  if ((b = BIO_new(BIO_s_file())) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 1562, __func__), ERR_set_error)((9), ((7 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 106, 0, (char *)(fp));
  if (PEM_bytes_read_bio(&data, &len, ((void *)0), "SSL SESSION PARAMETERS", b, cb, u)) {
    p = data;
    ret = d2i_SSL_SESSION(x, &p, len);
    if (ret == ((void *)0))
      (ERR_new(), ERR_set_debug("ssl/ssl_sess.c", 1562, __func__), ERR_set_error)((9), ((13 | (2 << 18L))), ((void *)0));
  }
  BIO_free(b);
  CRYPTO_free(data, "ssl/ssl_sess.c", 1562);
  return ret;
}

c_fn int PEM_write_bio_SSL_SESSION(BIO * out, const SSL_SESSION * x) {
  return PEM_ASN1_write_bio((i2d_of_void *)i2d_SSL_SESSION, "SSL SESSION PARAMETERS", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn int PEM_write_SSL_SESSION(FILE * out, const SSL_SESSION * x) {
  return PEM_ASN1_write((i2d_of_void *)i2d_SSL_SESSION, "SSL SESSION PARAMETERS", out, x, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.Ssl.SslSess
