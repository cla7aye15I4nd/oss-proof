import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslStatem.StatemClnt

open C99

c_tu_begin sourceTU "ssl/statem/statem_clnt.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef __time_t time_t;

c_typedef __int32_t int32_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_insert(OPENSSL_STACK * sk, const void * data, int where);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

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

c_fwd struct ossl_param_bld_st;

c_typedef struct ossl_param_bld_st OSSL_PARAM_BLD;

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

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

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

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SSL_COMP_sk_type(const struct stack_st_SSL_COMP * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2bin(const BIGNUM * a, unsigned char * to);

c_proto void BN_free(BIGNUM * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto void OSSL_PARAM_free(OSSL_PARAM * p);

c_proto const char * OBJ_nid2sn(int n);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto int EVP_Digest(const void * data, size_t count, unsigned char * md, unsigned int * size, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestInit(EVP_MD_CTX * ctx, const EVP_MD * type);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_DigestVerify(EVP_MD_CTX * ctx, const unsigned char * sigret, size_t siglen, const unsigned char * tbs, size_t tbslen);

c_proto int EVP_DigestVerifyInit_ex(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const char * mdname, OSSL_LIB_CTX * libctx, const char * props, EVP_PKEY * pkey, const OSSL_PARAM * params);

c_proto int EVP_PKEY_is_a(const EVP_PKEY * pkey, const char * name);

c_proto int EVP_PKEY_get_security_bits(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_get_size(const EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_missing_parameters(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_set1_encoded_public_key(EVP_PKEY * pkey, const unsigned char * pub, size_t publen);

c_proto size_t EVP_PKEY_get1_encoded_public_key(EVP_PKEY * pkey, unsigned char * * ppub);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_name(OSSL_LIB_CTX * libctx, const char * name, const char * propquery);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_CTX_ctrl(EVP_PKEY_CTX * ctx, int keytype, int optype, int cmd, int p1, void * p2);

c_proto int EVP_PKEY_encrypt_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_encrypt(EVP_PKEY_CTX * ctx, unsigned char * out, size_t * outlen, const unsigned char * in, size_t inlen);

c_proto int EVP_PKEY_fromdata_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_fromdata(EVP_PKEY_CTX * ctx, EVP_PKEY * * ppkey, int selection, OSSL_PARAM * param);

c_proto int EVP_PKEY_public_check(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_param_check_quick(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_CTX_set_rsa_padding(EVP_PKEY_CTX * ctx, int pad_mode);

c_proto int EVP_PKEY_CTX_set_rsa_pss_saltlen(EVP_PKEY_CTX * ctx, int saltlen);

c_fwd struct stack_st_X509_NAME;

c_fwd struct stack_st_X509;

c_typedef void (*sk_X509_freefunc)(X509 *);

c_typedef X509 * (*sk_X509_copyfunc)(const X509 *);

c_fn static inline void sk_X509_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_freefunc freefunc = (sk_X509_freefunc)freefunc_arg;
  freefunc((X509 *)ptr);
}

c_fn static inline void * sk_X509_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_copyfunc copyfunc = (sk_X509_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509 *)ptr);
}

c_fn static inline int sk_X509_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509 *const *, const X509 *const *) = (int (*)(const X509 *const *, const X509 *const *))(cmp);
  const X509 *const * at = (const X509 *const *)a;
  const X509 *const * bt = (const X509 *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509 * ossl_check_X509_type(X509 * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_sk_type(struct stack_st_X509 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_freefunc_type(sk_X509_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_fwd struct stack_st_X509_EXTENSION;

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_fwd struct stack_st_OCSP_RESPONSE;

c_typedef void (*sk_OCSP_RESPONSE_freefunc)(OCSP_RESPONSE *);

c_typedef OCSP_RESPONSE * (*sk_OCSP_RESPONSE_copyfunc)(const OCSP_RESPONSE *);

c_fn static inline void sk_OCSP_RESPONSE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OCSP_RESPONSE_freefunc freefunc = (sk_OCSP_RESPONSE_freefunc)freefunc_arg;
  freefunc((OCSP_RESPONSE *)ptr);
}

c_fn static inline void * sk_OCSP_RESPONSE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OCSP_RESPONSE_copyfunc copyfunc = (sk_OCSP_RESPONSE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OCSP_RESPONSE *)ptr);
}

c_fn static inline int sk_OCSP_RESPONSE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OCSP_RESPONSE *const *, const OCSP_RESPONSE *const *) = (int (*)(const OCSP_RESPONSE *const *, const OCSP_RESPONSE *const *))(cmp);
  const OCSP_RESPONSE *const * at = (const OCSP_RESPONSE *const *)a;
  const OCSP_RESPONSE *const * bt = (const OCSP_RESPONSE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OCSP_RESPONSE * sk_OCSP_RESPONSE_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OCSP_RESPONSE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OCSP_RESPONSE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OCSP_RESPONSE_copyfunc_thunk);
  return (struct stack_st_OCSP_RESPONSE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OCSP_RESPONSE_pop_free(struct stack_st_OCSP_RESPONSE * sk, sk_OCSP_RESPONSE_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OCSP_RESPONSE_freefunc_thunk;
  sk = (struct stack_st_OCSP_RESPONSE *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OCSP_RESPONSE_insert(struct stack_st_OCSP_RESPONSE * sk, OCSP_RESPONSE * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_proto extern void X509_free(X509 * a);

c_proto extern X509 * d2i_X509(X509 * * a, const unsigned char * * in, long len);

c_proto X509 * X509_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto int X509_up_ref(X509 * x);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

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

c_pp "__attribute__((unused))"
c_fn static inline const SSL_CIPHER * ossl_check_SSL_CIPHER_type(const SSL_CIPHER * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_SSL_CIPHER_sk_type(struct stack_st_SSL_CIPHER * sk) {
  return (OPENSSL_STACK *)sk;
}

c_typedef enum { TLS_ST_BEFORE, TLS_ST_OK, DTLS_ST_CR_HELLO_VERIFY_REQUEST, TLS_ST_CR_SRVR_HELLO, TLS_ST_CR_CERT, TLS_ST_CR_COMP_CERT, TLS_ST_CR_CERT_STATUS, TLS_ST_CR_KEY_EXCH, TLS_ST_CR_CERT_REQ, TLS_ST_CR_SRVR_DONE, TLS_ST_CR_SESSION_TICKET, TLS_ST_CR_CHANGE, TLS_ST_CR_FINISHED, TLS_ST_CW_CLNT_HELLO, TLS_ST_CW_CERT, TLS_ST_CW_COMP_CERT, TLS_ST_CW_KEY_EXCH, TLS_ST_CW_CERT_VRFY, TLS_ST_CW_CHANGE, TLS_ST_CW_NEXT_PROTO, TLS_ST_CW_FINISHED, TLS_ST_SW_HELLO_REQ, TLS_ST_SR_CLNT_HELLO, DTLS_ST_SW_HELLO_VERIFY_REQUEST, TLS_ST_SW_SRVR_HELLO, TLS_ST_SW_CERT, TLS_ST_SW_COMP_CERT, TLS_ST_SW_KEY_EXCH, TLS_ST_SW_CERT_REQ, TLS_ST_SW_SRVR_DONE, TLS_ST_SR_CERT, TLS_ST_SR_COMP_CERT, TLS_ST_SR_KEY_EXCH, TLS_ST_SR_CERT_VRFY, TLS_ST_SR_NEXT_PROTO, TLS_ST_SR_CHANGE, TLS_ST_SR_FINISHED, TLS_ST_SW_SESSION_TICKET, TLS_ST_SW_CERT_STATUS, TLS_ST_SW_CHANGE, TLS_ST_SW_FINISHED, TLS_ST_SW_ENCRYPTED_EXTENSIONS, TLS_ST_CR_ENCRYPTED_EXTENSIONS, TLS_ST_CR_CERT_VRFY, TLS_ST_SW_CERT_VRFY, TLS_ST_CR_HELLO_REQ, TLS_ST_SW_KEY_UPDATE, TLS_ST_CW_KEY_UPDATE, TLS_ST_SR_KEY_UPDATE, TLS_ST_CR_KEY_UPDATE, TLS_ST_EARLY_DATA, TLS_ST_PENDING_EARLY_DATA_END, TLS_ST_CW_END_OF_EARLY_DATA, TLS_ST_SR_END_OF_EARLY_DATA, TLS_ST_CR_ACK, TLS_ST_CW_ACK, TLS_ST_SR_ACK, TLS_ST_SW_ACK } OSSL_HANDSHAKE_STATE;

c_proto int SSL_use_PrivateKey(SSL * ssl, EVP_PKEY * pkey);

c_proto int SSL_use_certificate(SSL * ssl, X509 * x);

c_proto int SSL_SESSION_is_resumable(const SSL_SESSION * s);

c_proto void SSL_SESSION_free(SSL_SESSION * ses);

c_proto int SSL_CTX_remove_session(SSL_CTX * ctx, SSL_SESSION * session);

c_proto int SSL_set1_dnsname(SSL * s, const char * dnsname);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_proto long SSL_ctrl(SSL * ssl, int cmd, long larg, void * parg);

c_proto struct stack_st_SSL_CIPHER * SSL_get_ciphers(const SSL * s);

c_proto int SSL_renegotiate(SSL * s);

c_proto int SSL_renegotiate_abbreviated(SSL * s);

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

c_fwd struct ssl_connection_st;

c_typedef struct ssl_connection_st SSL_CONNECTION;

c_proto void ossl_statem_fatal(SSL_CONNECTION * s, int al, int reason, const char * fmt, ...);

c_proto int statem_flush(SSL_CONNECTION * s);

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
c_fn static inline int WPACKET_get_length_int(WPACKET * pkt, size_t * len) {
  if (!__builtin_expect(!!((pkt->subs != ((void *)0) && len != ((void *)0)) != 0), 1))
    return 0;
  *len = pkt->written - pkt->subs->pwritten;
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

c_fn static inline int PACKET_get_net_3_len(PACKET * pkt, size_t * data) {
  unsigned long i;
  int ret = PACKET_get_net_3(pkt, &i);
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

c_fn static inline int PACKET_strndup(const PACKET * pkt, char * * data) {
  CRYPTO_free(*data, "include/internal/packet.h", 548);
  *data = CRYPTO_strndup((const char *)pkt->curr, PACKET_remaining(pkt), "include/internal/packet.h", 551);
  return (*data != ((void *)0));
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

c_fn static inline int WPACKET_init(WPACKET * pkt, BUF_MEM * buf) {
  return WPACKET_init_int(pkt, buf);
}

c_fn static inline int WPACKET_close(WPACKET * pkt) {
  return WPACKET_close_int(pkt);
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

c_fn static inline int WPACKET_sub_memcpy__(WPACKET * pkt, const void * src, size_t len, size_t lenbytes) {
  return WPACKET_sub_memcpy___int(pkt, src, len, lenbytes);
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

c_proto OSSL_TIME ossl_time_now(void);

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

c_proto int RECORD_LAYER_processed_read_pending(const RECORD_LAYER * rl);

c_proto int ssl_set_new_record_layer(SSL_CONNECTION * s, int version, int direction, int level, unsigned char * secret, size_t secretlen, unsigned char * snkey, unsigned char * key, size_t keylen, unsigned char * iv, size_t ivlen, unsigned char * mackey, size_t mackeylen, const EVP_CIPHER * snciph, const EVP_CIPHER * ciph, size_t taglen, int mactype, const EVP_MD * md, const SSL_COMP * comp, const EVP_MD * kdfdigest);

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

c_proto int ossl_ech_pick_matching_cfg(SSL_CONNECTION * s, OSSL_ECHSTORE_ENTRY * * ee, OSSL_HPKE_SUITE * suite);

c_proto int ossl_ech_find_confirm(SSL_CONNECTION * s, int hrr, unsigned char * acbuf);

c_proto int ossl_ech_reset_hs_buffer(SSL_CONNECTION * s, const unsigned char * buf, size_t blen);

c_proto int ossl_ech_aad_and_encrypt(SSL_CONNECTION * s, WPACKET * pkt);

c_proto int ossl_ech_swaperoo(SSL_CONNECTION * s);

c_proto int ossl_ech_calc_confirm(SSL_CONNECTION * s, int for_hrr, unsigned char * acbuf, const size_t shlen);

c_proto int ossl_ech_same_key_share(void);

c_proto int ossl_ech_intbuf_add(SSL_CONNECTION * s, const unsigned char * buf, size_t blen, int hash_existing);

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

c_proto X509 * ssl_ctx_find_handshake_cert(SSL_CTX * sctx, const unsigned char * certbytes, size_t cert_len, unsigned char * sha1_hash);

c_proto X509 * ssl_ctx_add_handshake_cert(SSL_CTX * sctx, X509 * cert, unsigned char * sha1_hash);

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

c_typedef struct sigalg_lookup_st SIGALG_LOOKUP;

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

c_proto int dtls_any_sent_messages_are_missing_acknowledge(SSL_CONNECTION * s);

c_proto int dtls1_has_buffered_ready_message(SSL_CONNECTION * s);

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

c_proto int ssl_get_new_session(SSL_CONNECTION * s, int session);

c_proto SSL_SESSION * ssl_session_dup(const SSL_SESSION * src, int ticket);

c_proto void ssl_update_cache(SSL_CONNECTION * s, int mode);

c_proto const SSL_CIPHER * ssl_get_cipher_by_char(SSL_CONNECTION * ssl, const unsigned char * ptr, int all);

c_proto int ssl_verify_cert_chain(SSL_CONNECTION * s, struct stack_st_X509 * sk);

c_proto int ssl_verify_rpk(SSL_CONNECTION * s, EVP_PKEY * rpk);

c_proto int ssl_security(const SSL_CONNECTION * s, int op, int bits, int nid, void * other);

c_proto const SSL_CERT_LOOKUP * ssl_cert_lookup_by_pkey(const EVP_PKEY * pk, size_t * pidx, SSL_CTX * ctx);

c_proto struct stack_st_SSL_CIPHER * ssl_get_ciphers_by_id(SSL_CONNECTION * sc);

c_proto int ssl_x509err2alert(int type);

c_proto int ssl_cipher_list_to_bytes(SSL_CONNECTION * s, struct stack_st_SSL_CIPHER * sk, WPACKET * pkt);

c_proto int ssl_fill_hello_random(SSL_CONNECTION * s, int server, unsigned char * field, size_t len, DOWNGRADE dgrd);

c_proto int ssl_generate_master_secret(SSL_CONNECTION * s, unsigned char * pms, size_t pmslen, int free_pms);

c_proto EVP_PKEY * ssl_generate_pkey(SSL_CONNECTION * s, EVP_PKEY * pm);

c_proto int ssl_derive(SSL_CONNECTION * s, EVP_PKEY * privkey, EVP_PKEY * pubkey, int genmaster);

c_proto int ssl3_init_finished_mac(SSL_CONNECTION * s);

c_proto int ssl3_send_alert(SSL_CONNECTION * s, int level, int desc);

c_proto int ssl3_renegotiate_check(SSL * ssl, int initok);

c_proto int ssl3_finish_mac(SSL_CONNECTION * s, const unsigned char * buf, size_t len);

c_proto unsigned long ssl3_output_cert_chain(SSL_CONNECTION * s, WPACKET * pkt, CERT_PKEY * cpk, int for_comp);

c_proto int ssl3_digest_cached_records(SSL_CONNECTION * s, int keep);

c_proto int tls_setup_handshake(SSL_CONNECTION * s);

c_proto int ssl_allow_compression(SSL_CONNECTION * s);

c_proto int ssl_version_cmp(const SSL_CONNECTION * s, int versiona, int versionb);

c_proto int ssl_version_supported(const SSL_CONNECTION * s, int version, const SSL_METHOD * * meth);

c_proto int ssl_set_client_hello_version(SSL_CONNECTION * s);

c_proto int ssl_choose_client_version(SSL_CONNECTION * s, int version, RAW_EXTENSION * extensions);

c_proto void dtls13_hellos_done(SSL_CONNECTION * s);

c_proto void dtls1_clear_sent_buffer(SSL_CONNECTION * s, int keep_unacked_msgs);

c_proto int tls13_store_handshake_traffic_hash(SSL_CONNECTION * s);

c_proto int tls13_change_cipher_state(SSL_CONNECTION * s, int which);

c_proto int tls13_update_key(SSL_CONNECTION * s, int send);

c_proto int tls13_hkdf_expand(SSL_CONNECTION * s, const EVP_MD * md, const unsigned char * secret, const unsigned char * label, size_t labellen, const unsigned char * data, size_t datalen, unsigned char * out, size_t outlen, int fatal);

c_proto int ssl_check_srvr_ecc_cert_and_alg(X509 * x, SSL_CONNECTION * s);

c_proto SSL_COMP * ssl3_comp_find(struct stack_st_SSL_COMP * sk, int n);

c_proto int tls1_check_group_id(SSL_CONNECTION * s, uint16_t group_id, int check_own_curves);

c_proto EVP_PKEY * ssl_generate_param_group(SSL_CONNECTION * s, uint16_t id);

c_proto int tls1_check_chain(SSL_CONNECTION * s, X509 * x, EVP_PKEY * pk, struct stack_st_X509 * chain, int idx);

c_proto int ssl_validate_ct(SSL_CONNECTION * s);

c_proto int tls_choose_sigalg(SSL_CONNECTION * s, int fatalerrs);

c_proto int tls1_save_sigalgs(SSL_CONNECTION * s, PACKET * pkt, int cert);

c_proto int tls1_process_sigalgs(SSL_CONNECTION * s);

c_proto int tls1_set_peer_legacy_sigalg(SSL_CONNECTION * s, const EVP_PKEY * pkey);

c_proto int tls1_lookup_md(SSL_CTX * ctx, const SIGALG_LOOKUP * lu, const EVP_MD * * pmd);

c_proto int tls12_check_peer_sigalg(SSL_CONNECTION * s, uint16_t arg1, EVP_PKEY * pkey);

c_proto int ssl_cipher_disabled(const SSL_CONNECTION * s, const SSL_CIPHER * c, int op);

c_proto int ssl_handshake_hash(SSL_CONNECTION * s, unsigned char * out, size_t outlen, size_t * hashlen);

c_proto const EVP_MD * ssl_md(SSL_CTX * ctx, int idx);

c_proto const EVP_MD * ssl_handshake_md(SSL_CONNECTION * s);

c_proto int ssl_log_rsa_client_key_exchange(SSL_CONNECTION * s, const uint8_t * encrypted_premaster, size_t encrypted_premaster_len, const uint8_t * premaster, size_t premaster_len);

c_proto int srp_generate_client_master_secret(SSL_CONNECTION * s);

c_proto int srp_verify_server_param(SSL_CONNECTION * s);

c_proto void ssl_evp_md_free(const EVP_MD * md);

c_proto int ssl_srp_calc_a_param_intern(SSL_CONNECTION * s);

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

c_global extern const unsigned char hrrrandom[];

c_typedef enum { MSG_PROCESS_ERROR, MSG_PROCESS_FINISHED_READING, MSG_PROCESS_CONTINUE_PROCESSING, MSG_PROCESS_CONTINUE_READING } MSG_PROCESS_RETURN;

c_typedef CON_FUNC_RETURN (*confunc_f)(SSL_CONNECTION *, WPACKET *);

c_proto int create_synthetic_message_hash(SSL_CONNECTION * s, const unsigned char * hashval, size_t hashlen, const unsigned char * hrr, size_t hrrlen);

c_proto int parse_ca_names(SSL_CONNECTION * s, PACKET * pkt);

c_proto size_t construct_key_exchange_tbs(SSL_CONNECTION * s, unsigned char * * ptbs, const void * param, size_t paramlen);

c_proto int tls_process_initial_server_flight(SSL_CONNECTION * s);

c_proto MSG_PROCESS_RETURN tls_process_change_cipher_spec(SSL_CONNECTION * s, PACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_finished(SSL_CONNECTION * s, PACKET * pkt);

c_proto CON_FUNC_RETURN tls_construct_change_cipher_spec(SSL_CONNECTION * s, WPACKET * pkt);

c_proto CON_FUNC_RETURN dtls_construct_change_cipher_spec(SSL_CONNECTION * s, WPACKET * pkt);

c_proto CON_FUNC_RETURN dtls_construct_ack(SSL_CONNECTION * s, WPACKET * pkt);

c_proto CON_FUNC_RETURN tls_construct_finished(SSL_CONNECTION * s, WPACKET * pkt);

c_proto CON_FUNC_RETURN tls_construct_key_update(SSL_CONNECTION * s, WPACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_key_update(SSL_CONNECTION * s, PACKET * pkt);

c_proto WORK_STATE tls_finish_handshake(SSL_CONNECTION * s, WORK_STATE wst, int clearbufs, int stop);

c_proto CON_FUNC_RETURN tls_construct_client_hello(SSL_CONNECTION * s, WPACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_server_hello(SSL_CONNECTION * s, PACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_certificate_request(SSL_CONNECTION * s, PACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_new_session_ticket(SSL_CONNECTION * s, PACKET * pkt);

c_proto int tls_process_cert_status_body(SSL_CONNECTION * s, size_t chainidx, PACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_cert_status(SSL_CONNECTION * s, PACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_server_done(SSL_CONNECTION * s, PACKET * pkt);

c_proto CON_FUNC_RETURN tls_construct_cert_verify(SSL_CONNECTION * s, WPACKET * pkt);

c_proto WORK_STATE tls_prepare_client_certificate(SSL_CONNECTION * s, WORK_STATE wst);

c_proto CON_FUNC_RETURN tls_construct_client_certificate(SSL_CONNECTION * s, WPACKET * pkt);

c_proto int ssl_do_client_cert_cb(SSL_CONNECTION * s, X509 * * px509, EVP_PKEY * * ppkey);

c_proto CON_FUNC_RETURN tls_construct_client_key_exchange(SSL_CONNECTION * s, WPACKET * pkt);

c_proto int tls_client_key_exchange_post_work(SSL_CONNECTION * s);

c_proto MSG_PROCESS_RETURN tls_process_key_exchange(SSL_CONNECTION * s, PACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_server_rpk(SSL_CONNECTION * sc, PACKET * pkt);

c_proto unsigned long tls_output_rpk(SSL_CONNECTION * sc, WPACKET * pkt, CERT_PKEY * cpk);

c_proto int tls_process_rpk(SSL_CONNECTION * s, PACKET * pkt, EVP_PKEY * * peer_rpk);

c_proto MSG_PROCESS_RETURN tls_process_server_certificate(SSL_CONNECTION * s, PACKET * pkt);

c_proto WORK_STATE tls_post_process_server_certificate(SSL_CONNECTION * s, WORK_STATE wst);

c_proto int ssl3_check_cert_and_algorithm(SSL_CONNECTION * s);

c_proto CON_FUNC_RETURN tls_construct_next_proto(SSL_CONNECTION * s, WPACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_hello_req(SSL_CONNECTION * s, PACKET * pkt);

c_proto MSG_PROCESS_RETURN dtls_process_hello_verify(SSL_CONNECTION * s, PACKET * pkt);

c_proto MSG_PROCESS_RETURN dtls_process_ack(SSL_CONNECTION * s, PACKET * pkt);

c_proto CON_FUNC_RETURN tls_construct_end_of_early_data(SSL_CONNECTION * s, WPACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_client_hello(SSL_CONNECTION * s, PACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_cert_verify(SSL_CONNECTION * s, PACKET * pkt);

c_proto int ossl_gost18_cke_cipher_nid(const SSL_CONNECTION * s);

c_proto int ossl_gost_ukm(const SSL_CONNECTION * s, unsigned char * dgst_buf);

c_enum ext_return_en { EXT_RETURN_FAIL, EXT_RETURN_SENT, EXT_RETURN_NOT_SENT };

c_proto int tls_validate_all_contexts(SSL_CONNECTION * s, unsigned int thisctx, RAW_EXTENSION * exts);

c_proto int tls_validate_no_unknown_extensions(SSL_CONNECTION * s, PACKET * packet, unsigned int context);

c_proto int tls_collect_extensions(SSL_CONNECTION * s, PACKET * packet, unsigned int context, RAW_EXTENSION * * res, size_t * len, int init);

c_proto int tls_parse_extension(SSL_CONNECTION * s, TLSEXT_INDEX idx, int context, RAW_EXTENSION * exts, X509 * x, size_t chainidx);

c_proto int tls_parse_all_extensions(SSL_CONNECTION * s, int context, RAW_EXTENSION * exts, X509 * x, size_t chainidx, int fin);

c_proto int tls_construct_extensions(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls13_save_handshake_digest_for_pha(SSL_CONNECTION * s);

c_proto int tls13_restore_handshake_digest_for_pha(SSL_CONNECTION * s);

c_proto EVP_PKEY * tls_get_peer_pkey(const SSL_CONNECTION * sc);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_global extern const char *const OSSL_PKEY_PARAM_ffc_g;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_p;

c_global extern const char *const OSSL_PKEY_PARAM_pub_key;

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

c_proto int OSSL_PARAM_BLD_push_BN(OSSL_PARAM_BLD * bld, const char * key, const BIGNUM * bn);

c_struct ssl_comp_st {
  int id;
  const char * name;
  COMP_METHOD * method;
};

c_fwd struct stack_st_OCSP_RESPID;

c_proto extern void OCSP_RESPONSE_free(OCSP_RESPONSE * a);

c_proto extern OCSP_RESPONSE * d2i_OCSP_RESPONSE(OCSP_RESPONSE * * a, const unsigned char * * in, long len);

c_proto static MSG_PROCESS_RETURN tls_process_as_hello_retry_request(SSL_CONNECTION * s, RAW_EXTENSION * extensions);

c_proto static MSG_PROCESS_RETURN tls_process_encrypted_extensions(SSL_CONNECTION * s, PACKET * pkt);

c_proto static inline int cert_req_allowed(SSL_CONNECTION * s);

c_proto static int key_exchange_expected(SSL_CONNECTION * s);

c_fn static inline int received_server_cert(SSL_CONNECTION * sc) {
  return sc->session->peer_rpk != ((void *)0) || sc->session->peer != ((void *)0);
}

c_fn static inline int cert_req_allowed(SSL_CONNECTION * s) {
  if ((s->s3.tmp.new_cipher->algorithm_auth & 4U) != 0 || (s->s3.tmp.new_cipher->algorithm_auth & (64U | 16U)) != 0)
    return 0;
  return 1;
}

c_fn static int key_exchange_expected(SSL_CONNECTION * s) {
  long alg_k = s->s3.tmp.new_cipher->algorithm_mkey;
  if (alg_k & (2U | 4U | 256U | 128U | 32U)) {
    return 1;
  }
  return 0;
}

c_fn static int ossl_statem_client13_read_transition(SSL_CONNECTION * s, int mt) {
  OSSL_STATEM * st = &s->statem;
  if (st->hand_state == TLS_ST_CR_ACK) {
    st->hand_state = st->pre_ack_hand_state;
    if (mt == -1)
      return 1;
  }
  switch (st->hand_state) {
  default:
    break;
  case TLS_ST_CW_CLNT_HELLO:
    if (mt == 2) {
      st->hand_state = TLS_ST_CR_SRVR_HELLO;
      return 1;
    }
  break;
  case TLS_ST_CR_SRVR_HELLO:
    if (mt == 8) {
      st->hand_state = TLS_ST_CR_ENCRYPTED_EXTENSIONS;
      return 1;
    }
  break;
  case TLS_ST_CR_ENCRYPTED_EXTENSIONS:
    if (s->hit) {
      if (mt == 20) {
        st->hand_state = TLS_ST_CR_FINISHED;
        return 1;
      }
    } else {
      if (mt == 13) {
        st->hand_state = TLS_ST_CR_CERT_REQ;
        return 1;
      }
      if (mt == 11) {
        st->hand_state = TLS_ST_CR_CERT;
        return 1;
      }
    }
  break;
  case TLS_ST_CR_CERT_REQ:
    if (mt == 11) {
      st->hand_state = TLS_ST_CR_CERT;
      return 1;
    }
  break;
  case TLS_ST_CR_CERT:
  case TLS_ST_CR_COMP_CERT:
    if (mt == 15) {
      st->hand_state = TLS_ST_CR_CERT_VRFY;
      return 1;
    }
  break;
  case TLS_ST_CR_CERT_VRFY:
    if (mt == 20) {
      st->hand_state = TLS_ST_CR_FINISHED;
      return 1;
    }
  break;
  case TLS_ST_CW_KEY_UPDATE:
  case TLS_ST_CW_FINISHED:
  case TLS_ST_OK:
    if (mt == 294) {
      st->pre_ack_hand_state = st->hand_state;
      st->hand_state = TLS_ST_CR_ACK;
      return 1;
    }
  if (mt == 4) {
    st->hand_state = TLS_ST_CR_SESSION_TICKET;
    return 1;
  }
  if (mt == 24 && !(((s)->s3.flags & 8192) != 0)) {
    st->hand_state = TLS_ST_CR_KEY_UPDATE;
    return 1;
  }
  if (mt == 13) {
    if (s->post_handshake_auth == SSL_PHA_EXT_SENT) {
      s->post_handshake_auth = SSL_PHA_REQUESTED;
      if (!tls13_restore_handshake_digest_for_pha(s)) {
        return 0;
      }
      st->hand_state = TLS_ST_CR_CERT_REQ;
      return 1;
    }
  }
  break;
  }
  return 0;
}

c_fn int ossl_statem_client_read_transition(SSL_CONNECTION * s, int mt) {
  OSSL_STATEM * st = &s->statem;
  int ske_expected;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if (!ossl_statem_client13_read_transition(s, mt))
      goto err;
    return 1;
  }
  switch (st->hand_state) {
  default:
    break;
  case TLS_ST_CW_CLNT_HELLO:
    if (mt == 2) {
      st->hand_state = TLS_ST_CR_SRVR_HELLO;
      return 1;
    }
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    if (mt == 3) {
      st->hand_state = DTLS_ST_CR_HELLO_VERIFY_REQUEST;
      return 1;
    }
  }
  break;
  case TLS_ST_EARLY_DATA:
    if (mt == 2) {
      st->hand_state = TLS_ST_CR_SRVR_HELLO;
      return 1;
    }
  break;
  case TLS_ST_CR_SRVR_HELLO:
    if (s->hit) {
      if (s->ext.ticket_expected) {
        if (mt == 4) {
          st->hand_state = TLS_ST_CR_SESSION_TICKET;
          return 1;
        }
      } else
        if (mt == 257) {
          st->hand_state = TLS_ST_CR_CHANGE;
          return 1;
        }
    } else {
      if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && mt == 3) {
        st->hand_state = DTLS_ST_CR_HELLO_VERIFY_REQUEST;
        return 1;
      } else
        if (s->version >= 769 && s->ext.session_secret_cb != ((void *)0) && s->session->ext.tick != ((void *)0) && mt == 257) {
          s->hit = 1;
          st->hand_state = TLS_ST_CR_CHANGE;
          return 1;
        } else
          if (!(s->s3.tmp.new_cipher->algorithm_auth & (4U | 64U | 16U))) {
            if (mt == 11) {
              st->hand_state = TLS_ST_CR_CERT;
              return 1;
            }
          } else {
            ske_expected = key_exchange_expected(s);
            if (ske_expected || ((s->s3.tmp.new_cipher->algorithm_mkey & (8U | 64U | 128U | 256U)) && mt == 12)) {
              if (mt == 12) {
                st->hand_state = TLS_ST_CR_KEY_EXCH;
                return 1;
              }
            } else
              if (mt == 13 && cert_req_allowed(s)) {
                st->hand_state = TLS_ST_CR_CERT_REQ;
                return 1;
              } else
                if (mt == 14) {
                  st->hand_state = TLS_ST_CR_SRVR_DONE;
                  return 1;
                }
          }
    }
  break;
  case TLS_ST_CR_CERT:
  case TLS_ST_CR_COMP_CERT:
    if (s->ext.status_expected && mt == 22) {
      st->hand_state = TLS_ST_CR_CERT_STATUS;
      return 1;
    }
  case TLS_ST_CR_CERT_STATUS:
    ske_expected = key_exchange_expected(s);
  if (ske_expected || ((s->s3.tmp.new_cipher->algorithm_mkey & (8U | 64U | 128U | 256U)) && mt == 12)) {
    if (mt == 12) {
      st->hand_state = TLS_ST_CR_KEY_EXCH;
      return 1;
    }
    goto err;
  }
  case TLS_ST_CR_KEY_EXCH:
    if (mt == 13) {
      if (cert_req_allowed(s)) {
        st->hand_state = TLS_ST_CR_CERT_REQ;
        return 1;
      }
      goto err;
    }
  case TLS_ST_CR_CERT_REQ:
    if (mt == 14) {
      st->hand_state = TLS_ST_CR_SRVR_DONE;
      return 1;
    }
  break;
  case TLS_ST_CW_FINISHED:
    if (s->ext.ticket_expected) {
      if (mt == 4) {
        st->hand_state = TLS_ST_CR_SESSION_TICKET;
        return 1;
      }
    } else
      if (mt == 257) {
        st->hand_state = TLS_ST_CR_CHANGE;
        return 1;
      }
  break;
  case TLS_ST_CR_SESSION_TICKET:
    if (mt == 257) {
      st->hand_state = TLS_ST_CR_CHANGE;
      return 1;
    }
  break;
  case TLS_ST_CR_CHANGE:
    if (mt == 20) {
      st->hand_state = TLS_ST_CR_FINISHED;
      return 1;
    }
  break;
  case TLS_ST_OK:
    if (mt == 0) {
      st->hand_state = TLS_ST_CR_HELLO_REQ;
      return 1;
    }
  break;
  }
  err:
  (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 409, __func__), ossl_statem_fatal)((s), (10), (244), ((void *)0));
  return 0;
}

c_fn static int do_compressed_cert(SSL_CONNECTION * sc) {
  return sc->ext.client_cert_type == 0 && sc->ext.compress_certificate_from_peer[0] != 0;
}

c_fn static WRITE_TRAN ossl_statem_client13_write_transition(SSL_CONNECTION * s) {
  OSSL_STATEM * st = &s->statem;
  if (st->ack_for_retransmit && st->hand_state != TLS_ST_CW_ACK) {
    st->deferred_ack_state = st->hand_state;
    st->hand_state = TLS_ST_CW_ACK;
    return WRITE_TRAN_CONTINUE;
  }
  if (st->deferred_key_update_state != TLS_ST_BEFORE && !s->d1->key_update_write_pending) {
    st->hand_state = st->deferred_key_update_state;
    st->deferred_key_update_state = TLS_ST_BEFORE;
  }
  switch (st->hand_state) {
  default:
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 460, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return WRITE_TRAN_ERROR;
  case TLS_ST_CR_CERT_REQ:
    if (s->post_handshake_auth == SSL_PHA_REQUESTED) {
      if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && s->d1->key_update_write_pending) {
        st->deferred_key_update_state = st->hand_state;
        st->hand_state = TLS_ST_CW_KEY_UPDATE;
        return WRITE_TRAN_FINISHED;
      }
      if (do_compressed_cert(s))
        st->hand_state = TLS_ST_CW_COMP_CERT;
      else
        st->hand_state = TLS_ST_CW_CERT;
      return WRITE_TRAN_CONTINUE;
    }
  if (!__builtin_expect(!!(((s->shutdown & 1) != 0) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 493, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return WRITE_TRAN_ERROR;
  }
  st->hand_state = TLS_ST_OK;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_CR_FINISHED:
    if (s->early_data_state == SSL_EARLY_DATA_WRITE_RETRY || s->early_data_state == SSL_EARLY_DATA_FINISHED_WRITING)
      st->hand_state = TLS_ST_PENDING_EARLY_DATA_END;
    else
      if (((s->options & ((uint64_t)1 << (uint64_t)20)) != 0 && !((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) && s->hello_retry_request == SSL_HRR_NONE)
        st->hand_state = TLS_ST_CW_CHANGE;
      else
        if (s->s3.tmp.cert_req == 0)
          st->hand_state = TLS_ST_CW_FINISHED;
        else
          if (do_compressed_cert(s))
            st->hand_state = TLS_ST_CW_COMP_CERT;
          else
            st->hand_state = TLS_ST_CW_CERT;
  s->ts_msg_read = ossl_time_now();
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_PENDING_EARLY_DATA_END:
    if (s->ext.early_data == 2 && !((((s)->s3.flags & 8192) != 0) || (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071))) {
      st->hand_state = TLS_ST_CW_END_OF_EARLY_DATA;
      return WRITE_TRAN_CONTINUE;
    }
  case TLS_ST_CW_END_OF_EARLY_DATA:
    if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071)) {
      dtls1_clear_sent_buffer(s, 0);
    }
  case TLS_ST_CW_CHANGE:
    if (s->s3.tmp.cert_req == 0)
      st->hand_state = TLS_ST_CW_FINISHED;
    else
      if (do_compressed_cert(s))
        st->hand_state = TLS_ST_CW_COMP_CERT;
      else
        st->hand_state = TLS_ST_CW_CERT;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_CW_COMP_CERT:
  case TLS_ST_CW_CERT:
    st->hand_state = (s->s3.tmp.cert_req == 1) ? TLS_ST_CW_CERT_VRFY : TLS_ST_CW_FINISHED;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_CW_CERT_VRFY:
    st->hand_state = TLS_ST_CW_FINISHED;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_CR_KEY_UPDATE:
  case TLS_ST_CR_SESSION_TICKET:
    if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071)) {
      st->hand_state = TLS_ST_CW_ACK;
      return WRITE_TRAN_CONTINUE;
    }
  case TLS_ST_CW_KEY_UPDATE:
  case TLS_ST_CW_FINISHED:
    if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071))
      return WRITE_TRAN_FINISHED;
    else
      st->hand_state = TLS_ST_OK;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_CR_ACK:
    if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && dtls_any_sent_messages_are_missing_acknowledge(s)) {
      return WRITE_TRAN_FINISHED;
    }
  st->hand_state = TLS_ST_OK;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_CW_ACK:
    if (st->ack_for_retransmit) {
      st->hand_state = st->deferred_ack_state;
      st->ack_for_retransmit = 0;
      return WRITE_TRAN_FINISHED;
    }
  if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && s->d1->key_update_write_pending) {
    st->hand_state = TLS_ST_CW_KEY_UPDATE;
    return WRITE_TRAN_FINISHED;
  }
  st->hand_state = TLS_ST_OK;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_OK:
    if (s->key_update != -1) {
      st->hand_state = TLS_ST_CW_KEY_UPDATE;
      return WRITE_TRAN_CONTINUE;
    }
  return WRITE_TRAN_FINISHED;
  }
}

c_fn WRITE_TRAN ossl_statem_client_write_transition(SSL_CONNECTION * s) {
  OSSL_STATEM * st = &s->statem;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)))
    return ossl_statem_client13_write_transition(s);
  switch (st->hand_state) {
  default:
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 640, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return WRITE_TRAN_ERROR;
  case TLS_ST_OK:
    if (!s->renegotiate) {
      return WRITE_TRAN_FINISHED;
    }
  case TLS_ST_BEFORE:
    st->hand_state = TLS_ST_CW_CLNT_HELLO;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_CW_CLNT_HELLO:
    if (s->early_data_state == SSL_EARLY_DATA_CONNECTING && !(((s)->s3.flags & 8192) != 0)) {
      if (((s->options & ((uint64_t)1 << (uint64_t)20)) != 0 && !((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)))
        st->hand_state = TLS_ST_CW_CHANGE;
      else
        st->hand_state = TLS_ST_EARLY_DATA;
      return WRITE_TRAN_CONTINUE;
    }
  s->ts_msg_write = ossl_time_now();
  return WRITE_TRAN_FINISHED;
  case TLS_ST_CR_SRVR_HELLO:
    if (((s->options & ((uint64_t)1 << (uint64_t)20)) != 0 && !((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) && s->early_data_state != SSL_EARLY_DATA_FINISHED_WRITING)
      st->hand_state = TLS_ST_CW_CHANGE;
    else
      st->hand_state = TLS_ST_CW_CLNT_HELLO;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_EARLY_DATA:
    s->ts_msg_write = ossl_time_now();
  return WRITE_TRAN_FINISHED;
  case DTLS_ST_CR_HELLO_VERIFY_REQUEST:
    st->hand_state = TLS_ST_CW_CLNT_HELLO;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_CR_SRVR_DONE:
    s->ts_msg_read = ossl_time_now();
  if (s->s3.tmp.cert_req)
    st->hand_state = TLS_ST_CW_CERT;
  else
    st->hand_state = TLS_ST_CW_KEY_EXCH;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_CW_CERT:
    st->hand_state = TLS_ST_CW_KEY_EXCH;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_CW_KEY_EXCH:
    if (s->s3.tmp.cert_req == 1) {
      st->hand_state = TLS_ST_CW_CERT_VRFY;
    } else {
      st->hand_state = TLS_ST_CW_CHANGE;
    }
  if (s->s3.flags & 16) {
    st->hand_state = TLS_ST_CW_CHANGE;
  }
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_CW_CERT_VRFY:
    st->hand_state = TLS_ST_CW_CHANGE;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_CW_CHANGE:
    if (s->hello_retry_request == SSL_HRR_PENDING) {
      st->hand_state = TLS_ST_CW_CLNT_HELLO;
    } else
      if (s->early_data_state == SSL_EARLY_DATA_CONNECTING) {
        st->hand_state = TLS_ST_EARLY_DATA;
      } else {
        if (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && s->s3.npn_seen)
          st->hand_state = TLS_ST_CW_NEXT_PROTO;
        else
          st->hand_state = TLS_ST_CW_FINISHED;
      }
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_CW_NEXT_PROTO:
    st->hand_state = TLS_ST_CW_FINISHED;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_CW_FINISHED:
    if (s->hit) {
      st->hand_state = TLS_ST_OK;
      return WRITE_TRAN_CONTINUE;
    } else {
      return WRITE_TRAN_FINISHED;
    }
  case TLS_ST_CR_FINISHED:
    if (s->hit) {
      st->hand_state = TLS_ST_CW_CHANGE;
      return WRITE_TRAN_CONTINUE;
    } else {
      st->hand_state = TLS_ST_OK;
      return WRITE_TRAN_CONTINUE;
    }
  case TLS_ST_CR_HELLO_REQ:
    if (ssl3_renegotiate_check((&(s)->ssl), 1)) {
      if (!tls_setup_handshake(s)) {
        return WRITE_TRAN_ERROR;
      }
      st->hand_state = TLS_ST_CW_CLNT_HELLO;
      return WRITE_TRAN_CONTINUE;
    }
  st->hand_state = TLS_ST_OK;
  return WRITE_TRAN_CONTINUE;
  }
}

c_fn static int ossl_statem_dtls_client13_use_timer(SSL_CONNECTION * s) {
  OSSL_STATEM * st = &s->statem;
  switch (st->hand_state) {
  default:
    break;
  case TLS_ST_CW_ACK:
  case TLS_ST_OK:
    return 0;
  }
  return 1;
}

c_fn int ossl_statem_dtls_client_use_timer(SSL_CONNECTION * s) {
  OSSL_STATEM * st = &s->statem;
  if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071))
    return ossl_statem_dtls_client13_use_timer(s);
  switch (st->hand_state) {
  default:
    break;
  case TLS_ST_CW_CHANGE:
    if (s->hit)
      st->use_timer = 0;
  break;
  }
  return st->use_timer;
}

c_fn WORK_STATE ossl_statem_client_pre_work(SSL_CONNECTION * s, WORK_STATE wst) {
  OSSL_STATEM * st = &s->statem;
  const int versionany = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 131071 : 65536;
  switch (st->hand_state) {
  default:
    break;
  case TLS_ST_CW_CLNT_HELLO:
    s->shutdown = 0;
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && s->hello_retry_request != SSL_HRR_PENDING) {
    if (!ssl3_init_finished_mac(s)) {
      return WORK_ERROR;
    }
  } else
    if (s->ext.early_data == 1) {
      if (!ssl_set_new_record_layer(s, versionany, 1, 0, ((void *)0), 0, ((void *)0), ((void *)0), 0, ((void *)0), 0, ((void *)0), 0, ((void *)0), ((void *)0), 0, 0, ((void *)0), ((void *)0), ((void *)0))) {
        return WORK_ERROR;
      }
    }
  break;
  case TLS_ST_CW_CHANGE:
    if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    }
  break;
  case TLS_ST_PENDING_EARLY_DATA_END:
    if (s->early_data_state == SSL_EARLY_DATA_FINISHED_WRITING || s->early_data_state == SSL_EARLY_DATA_NONE)
      return WORK_FINISHED_CONTINUE;
  case TLS_ST_EARLY_DATA:
    return tls_finish_handshake(s, wst, 0, 1);
  case TLS_ST_OK:
    if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && dtls1_has_buffered_ready_message(s)) {
      if (s->post_handshake_auth == SSL_PHA_REQUESTED)
        s->post_handshake_auth = SSL_PHA_EXT_SENT;
      return WORK_FINISHED_SWAP;
    }
  return tls_finish_handshake(s, wst, 1, 1);
  }
  return WORK_FINISHED_CONTINUE;
}

c_fn WORK_STATE ossl_statem_client_post_work(SSL_CONNECTION * s, WORK_STATE wst) {
  OSSL_STATEM * st = &s->statem;
  SSL * ssl = (&(s)->ssl);
  s->init_num = 0;
  switch (st->hand_state) {
  default:
    break;
  case TLS_ST_CW_CLNT_HELLO:
    if (s->early_data_state == SSL_EARLY_DATA_CONNECTING && s->max_early_data > 0) {
      if (!((s->options & ((uint64_t)1 << (uint64_t)20)) != 0 && !((&(s)->ssl)->method->ssl3_enc->enc_flags & 8))) {
        if (!tls13_change_cipher_state(s, 64 | (16 | 2))) {
          return WORK_ERROR;
        }
      }
    } else
      if (!statem_flush(s)) {
        return WORK_MORE_A;
      }
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    s->first_packet = 1;
  }
  break;
  case TLS_ST_CW_KEY_EXCH:
    if (tls_client_key_exchange_post_work(s) == 0) {
      return WORK_ERROR;
    }
  break;
  case TLS_ST_CW_CHANGE:
    if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) || s->hello_retry_request == SSL_HRR_PENDING)
      break;
  if (s->early_data_state == SSL_EARLY_DATA_CONNECTING && s->max_early_data > 0) {
    if (!tls13_change_cipher_state(s, 64 | (16 | 2)))
      return WORK_ERROR;
    break;
  }
  s->session->cipher = s->s3.tmp.new_cipher;
  if (s->s3.tmp.new_compression == ((void *)0))
    s->session->compress_meth = 0;
  else
    s->session->compress_meth = s->s3.tmp.new_compression->id;
  if (!ssl->method->ssl3_enc->setup_key_block(s)) {
    return WORK_ERROR;
  }
  if (!ssl->method->ssl3_enc->change_cipher_state(s, (16 | 2))) {
    return WORK_ERROR;
  }
  break;
  case TLS_ST_CW_FINISHED:
    if (statem_flush(s) != 1)
      return WORK_MORE_B;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if (!tls13_save_handshake_digest_for_pha(s)) {
      return WORK_ERROR;
    }
    if (s->post_handshake_auth != SSL_PHA_REQUESTED) {
      if (!ssl->method->ssl3_enc->change_cipher_state(s, 256 | (16 | 2))) {
        return WORK_ERROR;
      }
      if ((((s)->s3.flags & 8192) != 0) && !ssl->method->ssl3_enc->change_cipher_state(s, 256 | (16 | 1))) {
        return WORK_ERROR;
      }
    }
  }
  break;
  case TLS_ST_CW_KEY_UPDATE:
    if (statem_flush(s) != 1)
      return WORK_MORE_A;
  if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071)) {
    s->d1->key_update_write_pending = 1;
    s->d1->key_update_acked = 0;
    s->d1->key_update_msg_seq = s->d1->w_msg.msg_seq;
  } else
    if (!tls13_update_key(s, 1)) {
      return WORK_ERROR;
    }
  break;
  case TLS_ST_CW_ACK:
    if (statem_flush(s) != 1)
      return WORK_MORE_A;
  break;
  }
  return WORK_FINISHED_CONTINUE;
}

c_fn int ossl_statem_client_construct_message(SSL_CONNECTION * s, confunc_f * confunc, int * mt) {
  OSSL_STATEM * st = &s->statem;
  switch (st->hand_state) {
  default:
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1116, __func__), ossl_statem_fatal)((s), (80), (236), ((void *)0));
  return 0;
  case TLS_ST_CW_CHANGE:
    if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8))
      *confunc = dtls_construct_change_cipher_spec;
    else
      *confunc = tls_construct_change_cipher_spec;
  *mt = 257;
  break;
  case TLS_ST_CW_CLNT_HELLO:
    *confunc = tls_construct_client_hello;
  *mt = 1;
  break;
  case TLS_ST_CW_END_OF_EARLY_DATA:
    *confunc = tls_construct_end_of_early_data;
  *mt = 5;
  break;
  case TLS_ST_PENDING_EARLY_DATA_END:
    *confunc = ((void *)0);
  *mt = -1;
  break;
  case TLS_ST_CW_CERT:
    *confunc = tls_construct_client_certificate;
  *mt = 11;
  break;
  case TLS_ST_CW_KEY_EXCH:
    *confunc = tls_construct_client_key_exchange;
  *mt = 16;
  break;
  case TLS_ST_CW_CERT_VRFY:
    *confunc = tls_construct_cert_verify;
  *mt = 15;
  break;
  case TLS_ST_CW_NEXT_PROTO:
    *confunc = tls_construct_next_proto;
  *mt = 67;
  break;
  case TLS_ST_CW_FINISHED:
    *confunc = tls_construct_finished;
  *mt = 20;
  break;
  case TLS_ST_CW_KEY_UPDATE:
    *confunc = tls_construct_key_update;
  *mt = 24;
  break;
  case TLS_ST_CW_ACK:
    *confunc = dtls_construct_ack;
  *mt = 294;
  break;
  }
  return 1;
}

c_fn size_t ossl_statem_client_max_message_size(SSL_CONNECTION * s) {
  OSSL_STATEM * st = &s->statem;
  switch (st->hand_state) {
  default:
    return 0;
  case TLS_ST_CR_SRVR_HELLO:
    return 65607;
  case DTLS_ST_CR_HELLO_VERIFY_REQUEST:
    return 258;
  case TLS_ST_CR_COMP_CERT:
  case TLS_ST_CR_CERT:
    return s->max_cert_list;
  case TLS_ST_CR_CERT_VRFY:
    return 65539;
  case TLS_ST_CR_CERT_STATUS:
    return 16384;
  case TLS_ST_CR_KEY_EXCH:
    return 102400;
  case TLS_ST_CR_CERT_REQ:
    return s->max_cert_list;
  case TLS_ST_CR_SRVR_DONE:
    return 0;
  case TLS_ST_CR_CHANGE:
    if (s->version == 256)
      return 3;
  return 1;
  case TLS_ST_CR_SESSION_TICKET:
    return ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) ? 131338 : 65541;
  case TLS_ST_CR_FINISHED:
    return 64;
  case TLS_ST_CR_ENCRYPTED_EXTENSIONS:
    return 20000;
  case TLS_ST_CR_KEY_UPDATE:
    return 1;
  case TLS_ST_CR_ACK:
    return 65538;
  }
}

c_fn MSG_PROCESS_RETURN ossl_statem_client_process_message(SSL_CONNECTION * s, PACKET * pkt) {
  OSSL_STATEM * st = &s->statem;
  switch (st->hand_state) {
  default:
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1266, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return MSG_PROCESS_ERROR;
  case TLS_ST_CR_SRVR_HELLO:
    return tls_process_server_hello(s, pkt);
  case DTLS_ST_CR_HELLO_VERIFY_REQUEST:
    return dtls_process_hello_verify(s, pkt);
  case TLS_ST_CR_CERT:
    return tls_process_server_certificate(s, pkt);
  case TLS_ST_CR_CERT_VRFY:
    return tls_process_cert_verify(s, pkt);
  case TLS_ST_CR_CERT_STATUS:
    return tls_process_cert_status(s, pkt);
  case TLS_ST_CR_KEY_EXCH:
    return tls_process_key_exchange(s, pkt);
  case TLS_ST_CR_CERT_REQ:
    return tls_process_certificate_request(s, pkt);
  case TLS_ST_CR_SRVR_DONE:
    return tls_process_server_done(s, pkt);
  case TLS_ST_CR_CHANGE:
    return tls_process_change_cipher_spec(s, pkt);
  case TLS_ST_CR_SESSION_TICKET:
    return tls_process_new_session_ticket(s, pkt);
  case TLS_ST_CR_FINISHED:
    return tls_process_finished(s, pkt);
  case TLS_ST_CR_HELLO_REQ:
    return tls_process_hello_req(s, pkt);
  case TLS_ST_CR_ENCRYPTED_EXTENSIONS:
    return tls_process_encrypted_extensions(s, pkt);
  case TLS_ST_CR_KEY_UPDATE:
    return tls_process_key_update(s, pkt);
  case TLS_ST_CR_ACK:
    return dtls_process_ack(s, pkt);
  }
}

c_fn WORK_STATE ossl_statem_client_post_process_message(SSL_CONNECTION * s, WORK_STATE wst) {
  OSSL_STATEM * st = &s->statem;
  switch (st->hand_state) {
  default:
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1333, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return WORK_ERROR;
  case TLS_ST_CR_CERT:
  case TLS_ST_CR_COMP_CERT:
    return tls_post_process_server_certificate(s, wst);
  case TLS_ST_CR_CERT_VRFY:
  case TLS_ST_CR_CERT_REQ:
    return tls_prepare_client_certificate(s, wst);
  }
}

c_proto static int tls_construct_client_hello_aux(SSL_CONNECTION * s, WPACKET * pkt);

c_fn CON_FUNC_RETURN tls_construct_client_hello(SSL_CONNECTION * s, WPACKET * pkt) {
  WPACKET inner;
  BUF_MEM * inner_mem = ((void *)0);
  PACKET rpkt;
  SSL_SESSION * sess = ((void *)0);
  SSL_CTX * sctx = ((s)->ssl.ctx);
  size_t sess_id_len = 0;
  size_t innerlen = 0;
  int mt = 1;
  int rv = 0;
  OSSL_HPKE_SUITE suite;
  OSSL_ECHSTORE_ENTRY * ee = ((void *)0);
  int protverr = ssl_set_client_hello_version(s);
  if (protverr != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1402, __func__), ossl_statem_fatal)((s), (80), (protverr), ((void *)0));
    return 0;
  }
  if (s->ext.ech.es == ((void *)0))
    return tls_construct_client_hello_aux(s, pkt);
  if (s->ext.ech.es->entries != ((void *)0)) {
    if (ossl_ech_pick_matching_cfg(s, &ee, &suite) != 1 || ee == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1411, __func__), ossl_statem_fatal)((s), (80), ((268 | (2 << 18L))), ((void *)0));
      return 0;
    }
    if (ee->version != 65037) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1416, __func__), ossl_statem_fatal)((s), (80), ((268 | (2 << 18L))), ((void *)0));
      return 0;
    }
    s->ext.ech.attempted_type = 65037;
    s->ext.ech.attempted_cid = ee->config_id;
    s->ext.ech.attempted = 1;
    if (s->ext.ech.outer_hostname == ((void *)0) && ee->public_name != ((void *)0)) {
      s->ext.ech.outer_hostname = CRYPTO_strdup((char *)ee->public_name, "ssl/statem/statem_clnt.c", 1423);
      if (s->ext.ech.outer_hostname == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1425, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
    }
  }
  if (s->ext.ech.grease == 1 && s->ext.ech.attempted == 1)
    s->ext.ech.grease = 0;
  sess = s->session;
  if (sess == ((void *)0) || !ssl_version_supported(s, sess->ssl_version, ((void *)0)) || !SSL_SESSION_is_resumable(sess)) {
    if (s->hello_retry_request == SSL_HRR_NONE && !ssl_get_new_session(s, 0))
      return 0;
  }
  if (s->new_session || s->session->ssl_version == 772) {
    if (s->version == 772 && (s->options & ((uint64_t)1 << (uint64_t)20)) != 0) {
      sess_id_len = (sizeof((s->tmp_session_id)));
      s->tmp_session_id_len = sess_id_len;
      if (s->hello_retry_request == SSL_HRR_NONE && RAND_bytes_ex(sctx->libctx, s->tmp_session_id, sess_id_len, 0) <= 0) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1454, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
      memcpy(s->session->session_id, s->tmp_session_id, sess_id_len);
      s->session->session_id_length = sess_id_len;
    } else {
      sess_id_len = 0;
    }
  } else {
    ((void)(0));
    sess_id_len = s->session->session_id_length;
    if (s->version == 772) {
      s->tmp_session_id_len = sess_id_len;
      memcpy(s->tmp_session_id, s->session->session_id, sess_id_len);
    }
  }
  if (s->hello_retry_request != SSL_HRR_NONE)
    s->ext.ech.n_outer_only = 0;
  s->ext.ech.ch_depth = 1;
  if ((inner_mem = BUF_MEM_new()) == ((void *)0) || !WPACKET_init(&inner, inner_mem) || !(&(s)->ssl)->method->ssl3_enc->set_handshake_header((s), (&inner), (mt)) || tls_construct_client_hello_aux(s, &inner) != 1 || !WPACKET_close(&inner) || !WPACKET_get_length(&inner, &innerlen)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1483, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  CRYPTO_free(s->ext.ech.innerch, "ssl/statem/statem_clnt.c", 1486);
  s->ext.ech.innerch = (unsigned char *)inner_mem->data;
  inner_mem->data = ((void *)0);
  s->ext.ech.innerch_len = innerlen;
  if (ossl_ech_intbuf_add(s, s->ext.ech.innerch, innerlen, 0) != 1) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1492, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  WPACKET_cleanup(&inner);
  BUF_MEM_free(inner_mem);
  inner_mem = ((void *)0);
  ossl_ech_pbuf("inner CH", s->ext.ech.innerch, s->ext.ech.innerch_len);
  ossl_ech_pbuf("inner, client_random", s->ext.ech.client_random, 32);
  ossl_ech_pbuf("inner, session_id", s->session->session_id, s->session->session_id_length);
  if (!PACKET_buf_init(&rpkt, (unsigned char *)s->ext.ech.innerch + 4, s->ext.ech.innerch_len - 4)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1508, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (!tls_process_client_hello(s, &rpkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1517, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  s->ext.ech.ch_depth = 0;
  if (ossl_ech_same_key_share() == 0) {
    EVP_PKEY_free(s->s3.tmp.pkey);
    s->s3.tmp.pkey = ((void *)0);
  }
  rv = tls_construct_client_hello_aux(s, pkt);
  if (rv != 1) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1534, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ossl_ech_pbuf("outer, client_random", s->s3.client_random, 32);
  ossl_ech_pbuf("outer, session_id", s->session->session_id, s->session->session_id_length);
  if (ossl_ech_aad_and_encrypt(s, pkt) != 1) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1545, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (s->clienthello != ((void *)0) && s->clienthello->pre_proc_exts != ((void *)0)) {
    CRYPTO_free(s->clienthello->pre_proc_exts, "ssl/statem/statem_clnt.c", 1551);
    CRYPTO_free(s->clienthello, "ssl/statem/statem_clnt.c", 1552);
    s->clienthello = ((void *)0);
  }
  return 1;
  err:
  if (inner_mem != ((void *)0)) {
    WPACKET_cleanup(&inner);
    BUF_MEM_free(inner_mem);
  }
  if (s->clienthello != ((void *)0)) {
    CRYPTO_free(s->clienthello->pre_proc_exts, "ssl/statem/statem_clnt.c", 1562);
    CRYPTO_free(s->clienthello, "ssl/statem/statem_clnt.c", 1563);
    s->clienthello = ((void *)0);
  }
  return 0;
}

c_fn static int tls_construct_client_hello_aux(SSL_CONNECTION * s, WPACKET * pkt) {
  unsigned char * p;
  size_t sess_id_len;
  int do_fill_random;
  int protverr;
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  SSL_COMP * comp;
  SSL_SESSION * sess = s->session;
  unsigned char * session_id;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  protverr = ssl_set_client_hello_version(s);
  if (protverr != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1588, __func__), ossl_statem_fatal)((s), (80), (protverr), ((void *)0));
    return CON_FUNC_ERROR;
  }
  if (s->ext.ech.es == ((void *)0))
    if (sess == ((void *)0) || !ssl_version_supported(s, sess->ssl_version, ((void *)0)) || !SSL_SESSION_is_resumable(sess)) {
      if (s->hello_retry_request == SSL_HRR_NONE && !ssl_get_new_session(s, 0)) {
        return CON_FUNC_ERROR;
      }
    }
  if (s->ext.ech.es != ((void *)0) && s->ext.ech.ch_depth == 1)
    p = s->ext.ech.client_random;
  else
    p = s->s3.client_random;
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && s->hello_retry_request == SSL_HRR_NONE) {
    size_t idx;
    do_fill_random = 1;
    for (idx = 0; idx < (sizeof((s->s3.client_random))); idx++) {
      if (p[idx]) {
        do_fill_random = 0;
        break;
      }
    }
  } else {
    do_fill_random = (s->hello_retry_request == SSL_HRR_NONE);
  }
  if (do_fill_random && ssl_fill_hello_random(s, 0, p, (sizeof((s->s3.client_random))), DOWNGRADE_NONE) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1633, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  if (!WPACKET_put_bytes__((pkt), (s->client_version), 2) || !WPACKET_memcpy(pkt, p, 32)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1672, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  session_id = s->session->session_id;
  if (s->ext.ech.es != ((void *)0)) {
    if (s->version != 772) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1682, __func__), ossl_statem_fatal)((s), (70), (259), ((void *)0));
      return CON_FUNC_ERROR;
    }
    if ((s->options & ((uint64_t)1 << (uint64_t)20)) != 0)
      sess_id_len = (sizeof((s->tmp_session_id)));
    else
      sess_id_len = 0;
  } else {
    if (s->new_session || s->session->ssl_version == version1_3) {
      if (s->version == 772 && (s->options & ((uint64_t)1 << (uint64_t)20)) != 0) {
        sess_id_len = (sizeof((s->tmp_session_id)));
        s->tmp_session_id_len = sess_id_len;
        session_id = s->tmp_session_id;
        if (s->hello_retry_request == SSL_HRR_NONE && RAND_bytes_ex(sctx->libctx, s->tmp_session_id, sess_id_len, 0) <= 0) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1701, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          return CON_FUNC_ERROR;
        }
      } else {
        sess_id_len = 0;
      }
    } else {
      ((void)(0));
      sess_id_len = s->session->session_id_length;
      if (s->version == version1_3) {
        s->tmp_session_id_len = sess_id_len;
        memcpy(s->tmp_session_id, s->session->session_id, sess_id_len);
      }
    }
  }
  if (!WPACKET_start_sub_packet_len__((pkt), 1) || (sess_id_len != 0 && !WPACKET_memcpy(pkt, session_id, sess_id_len)) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1722, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    if (s->d1->cookie_len > (sizeof((s->d1->cookie))) || !WPACKET_sub_memcpy__((pkt), (s->d1->cookie), (s->d1->cookie_len), 1)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1731, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return CON_FUNC_ERROR;
    }
  }
  if (!WPACKET_start_sub_packet_len__((pkt), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1738, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  if (!ssl_cipher_list_to_bytes(s, SSL_get_ciphers((&(s)->ssl)), pkt)) {
    return CON_FUNC_ERROR;
  }
  if (!WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1748, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  if (!WPACKET_start_sub_packet_len__((pkt), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1754, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  if (ssl_allow_compression(s) && sctx->comp_methods && ssl_version_cmp(s, s->s3.tmp.max_ver, version1_3) < 0) {
    int i;
    int compnum = OPENSSL_sk_num(ossl_check_const_SSL_COMP_sk_type(sctx->comp_methods));
    for (i = 0; i < compnum; i++) {
      comp = ((SSL_COMP *)OPENSSL_sk_value(ossl_check_const_SSL_COMP_sk_type(sctx->comp_methods), (i)));
      if (!WPACKET_put_bytes__((pkt), (comp->id), 1)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1767, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return CON_FUNC_ERROR;
      }
    }
  }
  if (!WPACKET_put_bytes__((pkt), (0), 1) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1775, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  if (!tls_construct_extensions(s, pkt, 128, ((void *)0), 0)) {
    return CON_FUNC_ERROR;
  }
  return CON_FUNC_SUCCESS;
}

c_fn MSG_PROCESS_RETURN dtls_process_hello_verify(SSL_CONNECTION * s, PACKET * pkt) {
  size_t cookie_len;
  PACKET cookiepkt;
  int min_version;
  SSL * ssl = (&(s)->ssl);
  if (!PACKET_forward(pkt, 2) || !PACKET_get_length_prefixed_1(pkt, &cookiepkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1797, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  cookie_len = PACKET_remaining(&cookiepkt);
  if (cookie_len > (sizeof((s->d1->cookie)))) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1803, __func__), ossl_statem_fatal)((s), (47), (404), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  if (!PACKET_copy_bytes(&cookiepkt, s->d1->cookie, cookie_len)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1808, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  s->d1->cookie_len = cookie_len;
  if (ssl == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1814, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  min_version = SSL_ctrl(ssl, 130, 0, ((void *)0));
  if (min_version != 0 && ssl_version_cmp(s, min_version, 65277) > 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1826, __func__), ossl_statem_fatal)((s), (70), (258), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  s->d1->hello_verify_request = SSL_HVR_RECEIVED;
  return MSG_PROCESS_FINISHED_READING;
}

c_fn static int set_client_ciphersuite(SSL_CONNECTION * s, const unsigned char * cipherchars) {
  struct stack_st_SSL_CIPHER * sk;
  const SSL_CIPHER * c;
  int i;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  c = ssl_get_cipher_by_char(s, cipherchars, 0);
  if (c == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1846, __func__), ossl_statem_fatal)((s), (47), (248), ((void *)0));
    return 0;
  }
  if (ssl_cipher_disabled(s, c, (3 | (1 << 16)))) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1854, __func__), ossl_statem_fatal)((s), (47), (261), ((void *)0));
    return 0;
  }
  sk = ssl_get_ciphers_by_id(s);
  i = OPENSSL_sk_find(ossl_check_SSL_CIPHER_sk_type(sk), ossl_check_SSL_CIPHER_type(c));
  if (i < 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1862, __func__), ossl_statem_fatal)((s), (47), (261), ((void *)0));
    return 0;
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && s->s3.tmp.new_cipher != ((void *)0) && s->s3.tmp.new_cipher->id != c->id) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1869, __func__), ossl_statem_fatal)((s), (47), (261), ((void *)0));
    return 0;
  }
  if (s->session->cipher != ((void *)0))
    s->session->cipher_id = s->session->cipher->id;
  if (s->hit && (s->session->cipher_id != c->id)) {
    if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
      const EVP_MD * md = ssl_md(sctx, c->algorithm2);
      if (!__builtin_expect(!!((s->session->cipher != ((void *)0)) != 0), 1)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1885, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
      if (md == ((void *)0) || md != ssl_md(sctx, s->session->cipher->algorithm2)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1895, __func__), ossl_statem_fatal)((s), (47), (218), ((void *)0));
        return 0;
      }
    } else {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1904, __func__), ossl_statem_fatal)((s), (47), (197), ((void *)0));
      return 0;
    }
  }
  s->s3.tmp.new_cipher = c;
  ;
  return 1;
}

c_fn MSG_PROCESS_RETURN tls_process_server_hello(SSL_CONNECTION * s, PACKET * pkt) {
  PACKET session_id;
  PACKET extpkt;
  size_t session_id_len;
  const unsigned char * cipherchars;
  int hrr = 0;
  unsigned int compression;
  unsigned int sversion;
  unsigned int context;
  RAW_EXTENSION * extensions = ((void *)0);
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  const unsigned int version1_2 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65277 : 771;
  SSL * ssl = (&(s)->ssl);
  SSL * ussl = ((s)->user_ssl);
  SSL_COMP * comp;
  const unsigned char * shbuf = ((void *)0);
  size_t shlen;
  size_t alen;
  unsigned char c_signal[8] = { 0 };
  unsigned char s_signal[8] = { 255 };
  unsigned char * abuf = ((void *)0);
  shlen = PACKET_remaining(pkt);
  if (PACKET_peek_bytes(pkt, &shbuf, shlen) != 1) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1947, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    goto err;
  }
  if (!PACKET_get_net_2(pkt, &sversion)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1953, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    goto err;
  }
  if (s->version == version1_3 && sversion == version1_2 && PACKET_remaining(pkt) >= 32 && memcmp(hrrrandom, PACKET_data(pkt), 32) == 0) {
    if (s->hello_retry_request != SSL_HRR_NONE) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1962, __func__), ossl_statem_fatal)((s), (10), (244), ((void *)0));
      goto err;
    }
    s->hello_retry_request = SSL_HRR_PENDING;
    if (!ssl_set_record_protocol_version(s, s->version)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1968, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    hrr = 1;
    if (!PACKET_forward(pkt, 32)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1973, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      goto err;
    }
  } else {
    if (!PACKET_copy_bytes(pkt, s->s3.server_random, 32)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1978, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      goto err;
    }
  }
  if (!PACKET_get_length_prefixed_1(pkt, &session_id)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1985, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    goto err;
  }
  session_id_len = PACKET_remaining(&session_id);
  if (session_id_len > (sizeof((s->session->session_id))) || session_id_len > 32) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1991, __func__), ossl_statem_fatal)((s), (47), (300), ((void *)0));
    goto err;
  }
  if (!PACKET_get_bytes(pkt, &cipherchars, 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 1996, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    goto err;
  }
  if (!PACKET_get_1(pkt, &compression)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2001, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    goto err;
  }
  if (PACKET_remaining(pkt) == 0 && !hrr) {
    PACKET_null_init(&extpkt);
  } else
    if (!PACKET_as_length_prefixed_2(pkt, &extpkt) || PACKET_remaining(pkt) != 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2010, __func__), ossl_statem_fatal)((s), (50), (271), ((void *)0));
      goto err;
    }
  if (hrr) {
    if (!tls_collect_extensions(s, &extpkt, 2048, &extensions, ((void *)0), 1) || !tls_validate_no_unknown_extensions(s, &extpkt, 2048) || !tls_parse_extension(s, TLSEXT_IDX_ech, 2048, extensions, ((void *)0), 0)) {
      goto err;
    }
  } else {
    if (!tls_collect_extensions(s, &extpkt, 256 | 512, &extensions, ((void *)0), 1)) {
      goto err;
    }
  }
  if (s->ext.ech.es != ((void *)0) && s->ext.ech.done != 1 && s->ext.ech.ch_depth == 0 && s->ext.ech.grease == 0 && s->ext.ech.attempted_type == 65037) {
    if (!set_client_ciphersuite(s, cipherchars)) {
      goto err;
    }
    if (s->ext.ech.attempted == 1) {
      unsigned char prelude[4];
      prelude[0] = 2;
      prelude[1] = (shlen >> 16) & 255;
      prelude[2] = (shlen >> 8) & 255;
      prelude[3] = shlen & 255;
      if (ossl_ech_intbuf_add(s, prelude, (sizeof((prelude))), hrr) != 1 || ossl_ech_intbuf_add(s, shbuf, shlen, 0) != 1) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2061, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
    }
    if (ossl_ech_calc_confirm(s, hrr, c_signal, shlen) != 1) {
      ((void)0);
      goto err;
    }
    if (ossl_ech_find_confirm(s, hrr, s_signal) != 1 || memcmp(s_signal, c_signal, (sizeof((c_signal)))) != 0) {
      ((void)0);
      ossl_ech_pbuf("ECH client accept val:", c_signal, (sizeof((c_signal))));
      ossl_ech_pbuf("ECH server accept val:", s_signal, (sizeof((s_signal))));
      s->ext.ech.success = 0;
    } else {
      do {
        BIO * trc_out = ((void *)0);
        if (0) {
          BIO_printf(trc_out, "ECH accept check ok\x0a");
          BIO_printf(trc_out, "ECH set session hostname to %s\x0a", s->ext.hostname ? s->ext.hostname : "NULL");
        }
      } while (0);
      s->ext.ech.success = 1;
    }
    if (!hrr && s->ext.ech.success == 1) {
      if (ossl_ech_swaperoo(s) != 1 || ossl_ech_intbuf_fetch(s, &abuf, &alen) != 1 || ossl_ech_reset_hs_buffer(s, abuf, alen) != 1) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2093, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
    } else
      if (hrr == 1 && s->ext.ech.success == 1) {
        ((void)0);
      } else
        if (!hrr && s->ext.ech.success == 0 && s->ext.ech.hrrsignal_p != ((void *)0)) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2110, __func__), ossl_statem_fatal)((s), (47), (424), ((void *)0));
          goto err;
        } else {
          ((void)0);
          s->ext.ech.former_inner = s->ext.hostname;
          s->ext.hostname = ((void *)0);
          if (s->ext.ech.outer_hostname != ((void *)0)) {
            s->ext.hostname = CRYPTO_strdup(s->ext.ech.outer_hostname, "ssl/statem/statem_clnt.c", 2118);
            if (s->ext.hostname == ((void *)0)) {
              (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2120, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
              goto err;
            }
            if (SSL_set1_dnsname(ssl, s->ext.ech.outer_hostname) != 1) {
              (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2124, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
              goto err;
            }
          }
        }
  }
  if (!hrr) {
    if (!ssl_choose_client_version(s, sversion, extensions)) {
      goto err;
    }
    ;
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) || hrr) {
    if (compression != 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2145, __func__), ossl_statem_fatal)((s), (47), (341), ((void *)0));
      goto err;
    }
    if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
      if (session_id_len != 0) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2151, __func__), ossl_statem_fatal)((s), (47), (999), ((void *)0));
        goto err;
      }
    } else {
      if (session_id_len != s->tmp_session_id_len || memcmp(PACKET_data(&session_id), s->tmp_session_id, session_id_len) != 0) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2159, __func__), ossl_statem_fatal)((s), (47), (999), ((void *)0));
        goto err;
      }
    }
  }
  if (hrr) {
    int ret;
    if (!set_client_ciphersuite(s, cipherchars)) {
      goto err;
    }
    ret = tls_process_as_hello_retry_request(s, extensions);
    CRYPTO_free(extensions, "ssl/statem/statem_clnt.c", 2174);
    return ret;
  }
  context = ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) ? 512 : 256;
  if (!tls_validate_all_contexts(s, context, extensions)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2186, __func__), ossl_statem_fatal)((s), (47), (110), ((void *)0));
    goto err;
  }
  if ((!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536) && !tls_validate_no_unknown_extensions(s, &extpkt, context))
    goto err;
  s->hit = 0;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if (RECORD_LAYER_processed_read_pending(&s->rlayer)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2203, __func__), ossl_statem_fatal)((s), (10), (182), ((void *)0));
      goto err;
    }
    if (!tls_parse_extension(s, TLSEXT_IDX_psk, 512, extensions, ((void *)0), 0)) {
      goto err;
    }
  } else {
    if (s->version >= 769 && s->ext.session_secret_cb != ((void *)0) && s->session->ext.tick) {
      const SSL_CIPHER * pref_cipher = ((void *)0);
      int master_key_length;
      master_key_length = (sizeof((s->session->master_key)));
      if (s->ext.session_secret_cb(ussl, s->session->master_key, &master_key_length, ((void *)0), &pref_cipher, s->ext.session_secret_cb_arg) && master_key_length > 0) {
        s->session->master_key_length = master_key_length;
        s->session->cipher = pref_cipher ? pref_cipher : ssl_get_cipher_by_char(s, cipherchars, 0);
      } else {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2245, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
    }
    if (session_id_len != 0 && session_id_len == s->session->session_id_length && memcmp(PACKET_data(&session_id), s->session->session_id, session_id_len) == 0)
      s->hit = 1;
  }
  if (s->hit) {
    if (s->sid_ctx_length != s->session->sid_ctx_length || memcmp(s->session->sid_ctx, s->sid_ctx, s->sid_ctx_length)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2263, __func__), ossl_statem_fatal)((s), (47), (272), ((void *)0));
      goto err;
    }
  } else {
    if (s->session->session_id_length > 0) {
      ssl_tsan_counter(s->session_ctx, &s->session_ctx->stats.sess_miss);
      if (!ssl_get_new_session(s, 0)) {
        goto err;
      }
    }
    s->session->ssl_version = s->version;
    if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
      s->session->session_id_length = session_id_len;
      if (session_id_len > 0)
        memcpy(s->session->session_id, PACKET_data(&session_id), session_id_len);
    }
  }
  if (s->version != s->session->ssl_version) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2301, __func__), ossl_statem_fatal)((s), (70), (210), ((void *)0));
    goto err;
  }
  s->s3.tmp.min_ver = s->version;
  s->s3.tmp.max_ver = s->version;
  if (!set_client_ciphersuite(s, cipherchars)) {
    goto err;
  }
  if (s->hit && compression != s->session->compress_meth) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2333, __func__), ossl_statem_fatal)((s), (47), (344), ((void *)0));
    goto err;
  }
  if (compression == 0)
    comp = ((void *)0);
  else
    if (!ssl_allow_compression(s)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2339, __func__), ossl_statem_fatal)((s), (47), (343), ((void *)0));
      goto err;
    } else {
      comp = ssl3_comp_find(((s)->ssl.ctx)->comp_methods, compression);
    }
  if (compression != 0 && comp == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2348, __func__), ossl_statem_fatal)((s), (47), (257), ((void *)0));
    goto err;
  } else {
    s->s3.tmp.new_compression = comp;
  }
  if (!tls_parse_all_extensions(s, context, extensions, ((void *)0), 0, 1)) {
    goto err;
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if (!ssl->method->ssl3_enc->setup_key_block(s) || !tls13_store_handshake_traffic_hash(s)) {
      goto err;
    }
    if ((((s)->s3.flags & 8192) != 0) || (s->early_data_state == SSL_EARLY_DATA_NONE && !((s->options & ((uint64_t)1 << (uint64_t)20)) != 0 && !((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)))) {
      if (!ssl->method->ssl3_enc->change_cipher_state(s, 128 | (16 | 2))) {
        goto err;
      }
    }
    if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071)) {
      dtls13_hellos_done(s);
    } else
      if (!ssl->method->ssl3_enc->change_cipher_state(s, 128 | (16 | 1))) {
        goto err;
      }
  }
  CRYPTO_free(extensions, "ssl/statem/statem_clnt.c", 2436);
  return MSG_PROCESS_CONTINUE_READING;
  err:
  CRYPTO_free(extensions, "ssl/statem/statem_clnt.c", 2439);
  return MSG_PROCESS_ERROR;
}

c_fn static MSG_PROCESS_RETURN tls_process_as_hello_retry_request(SSL_CONNECTION * s, RAW_EXTENSION * extensions) {
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  const int versionany = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 131071 : 65536;
  const size_t msghdrlen = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 12 : 4;
  if (s->early_data_state == SSL_EARLY_DATA_FINISHED_WRITING && !ssl_set_new_record_layer(s, versionany, 1, 0, ((void *)0), 0, ((void *)0), ((void *)0), 0, ((void *)0), 0, ((void *)0), 0, ((void *)0), ((void *)0), 0, 0, ((void *)0), ((void *)0), ((void *)0))) {
    goto err;
  }
  if (!s->rlayer.wrlmethod->set_protocol_version(s->rlayer.wrl, version1_3)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2468, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (!tls_parse_all_extensions(s, 2048, extensions, ((void *)0), 0, 1)) {
    goto err;
  }
  if (s->ext.tls13_cookie_len == 0 && s->s3.tmp.pkey != ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2483, __func__), ossl_statem_fatal)((s), (47), (214), ((void *)0));
    goto err;
  }
  if (!create_synthetic_message_hash(s, ((void *)0), 0, ((void *)0), 0)) {
    goto err;
  }
  if (!ssl3_finish_mac(s, (unsigned char *)s->init_buf->data, s->init_num + msghdrlen)) {
    goto err;
  }
  return MSG_PROCESS_FINISHED_READING;
  err:
  return MSG_PROCESS_ERROR;
}

c_fn MSG_PROCESS_RETURN tls_process_server_rpk(SSL_CONNECTION * sc, PACKET * pkt) {
  EVP_PKEY * peer_rpk = ((void *)0);
  if (!tls_process_rpk(sc, pkt, &peer_rpk)) {
    return MSG_PROCESS_ERROR;
  }
  if (peer_rpk == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2523, __func__), ossl_statem_fatal)((sc), (50), (348), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  EVP_PKEY_free(sc->session->peer_rpk);
  sc->session->peer_rpk = peer_rpk;
  return MSG_PROCESS_CONTINUE_PROCESSING;
}

c_fn static WORK_STATE tls_post_process_server_rpk(SSL_CONNECTION * sc, WORK_STATE wst) {
  size_t certidx;
  const SSL_CERT_LOOKUP * clu;
  int v_ok;
  if (sc->session->peer_rpk == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2542, __func__), ossl_statem_fatal)((sc), (47), (350), ((void *)0));
    return WORK_ERROR;
  }
  if (sc->rwstate == 8)
    sc->rwstate = 1;
  ERR_set_mark();
  v_ok = ssl_verify_rpk(sc, sc->session->peer_rpk);
  if (v_ok <= 0 && sc->verify_mode != 0) {
    ERR_clear_last_mark();
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2554, __func__), ossl_statem_fatal)((sc), (ssl_x509err2alert(sc->verify_result)), (134), ((void *)0));
    return WORK_ERROR;
  }
  ERR_pop_to_mark();
  if (v_ok > 0 && sc->rwstate == 8) {
    return WORK_MORE_A;
  }
  if ((clu = ssl_cert_lookup_by_pkey(sc->session->peer_rpk, &certidx, ((sc)->ssl.ctx))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2565, __func__), ossl_statem_fatal)((sc), (47), (247), ((void *)0));
    return WORK_ERROR;
  }
  if (!((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536))) {
    if ((clu->amask & sc->s3.tmp.new_cipher->algorithm_auth) == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2576, __func__), ossl_statem_fatal)((sc), (47), (351), ((void *)0));
      return WORK_ERROR;
    }
  }
  X509_free(sc->session->peer);
  sc->session->peer = ((void *)0);
  OPENSSL_sk_pop_free(ossl_check_X509_sk_type(sc->session->peer_chain), ossl_check_X509_freefunc_type(X509_free));
  sc->session->peer_chain = ((void *)0);
  sc->session->verify_result = sc->verify_result;
  if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536)) && !ssl_handshake_hash(sc, sc->cert_verify_hash, (sizeof((sc->cert_verify_hash))), &sc->cert_verify_hash_len)) {
    return WORK_ERROR;
  }
  return WORK_FINISHED_CONTINUE;
}

c_fn MSG_PROCESS_RETURN tls_process_server_certificate(SSL_CONNECTION * s, PACKET * pkt) {
  unsigned long cert_list_len;
  unsigned long cert_len;
  X509 * x = ((void *)0);
  const unsigned char * certstart;
  const unsigned char * certbytes;
  size_t chainidx;
  unsigned int context = 0;
  unsigned char sha1_hash[20];
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (s->ext.server_cert_type == 2)
    return tls_process_server_rpk(s, pkt);
  if (s->ext.server_cert_type != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2616, __func__), ossl_statem_fatal)((s), (43), (247), ((void *)0));
    goto err;
  }
  if ((s->session->peer_chain = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2621, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && !PACKET_get_1(pkt, &context)) || context != 0 || !PACKET_get_net_3(pkt, &cert_list_len) || PACKET_remaining(pkt) != cert_list_len || PACKET_remaining(pkt) == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2630, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    goto err;
  }
  for (chainidx = 0; PACKET_remaining(pkt); chainidx++) {
    if (!PACKET_get_net_3(pkt, &cert_len) || !PACKET_get_bytes(pkt, &certbytes, cert_len)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2636, __func__), ossl_statem_fatal)((s), (50), (135), ((void *)0));
      goto err;
    }
    certstart = certbytes;
    x = ssl_ctx_find_handshake_cert(sctx, certstart, cert_len, sha1_hash);
    if (x == ((void *)0)) {
      x = X509_new_ex(sctx->libctx, sctx->propq);
      if (x == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2645, __func__), ossl_statem_fatal)((s), (50), ((13 | (2 << 18L))), ((void *)0));
        goto err;
      }
      if (d2i_X509(&x, (const unsigned char * *)&certbytes, cert_len) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2651, __func__), ossl_statem_fatal)((s), (42), ((13 | (2 << 18L))), ((void *)0));
        goto err;
      }
      if (certbytes != (certstart + cert_len)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2656, __func__), ossl_statem_fatal)((s), (50), (135), ((void *)0));
        goto err;
      }
      x = ssl_ctx_add_handshake_cert(sctx, x, sha1_hash);
    }
    if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
      RAW_EXTENSION * rawexts = ((void *)0);
      PACKET extensions;
      if (!PACKET_get_length_prefixed_2(pkt, &extensions)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2671, __func__), ossl_statem_fatal)((s), (50), (271), ((void *)0));
        goto err;
      }
      if (!tls_collect_extensions(s, &extensions, 4096, &rawexts, ((void *)0), chainidx == 0) || !tls_parse_all_extensions(s, 4096, rawexts, x, chainidx, PACKET_remaining(pkt) == 0)) {
        CRYPTO_free(rawexts, "ssl/statem/statem_clnt.c", 2680);
        goto err;
      }
      CRYPTO_free(rawexts, "ssl/statem/statem_clnt.c", 2684);
    }
    if (!OPENSSL_sk_push(ossl_check_X509_sk_type(s->session->peer_chain), ossl_check_X509_type(x))) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2688, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    x = ((void *)0);
  }
  return MSG_PROCESS_CONTINUE_PROCESSING;
  err:
  X509_free(x);
  OSSL_STACK_OF_X509_free(s->session->peer_chain);
  s->session->peer_chain = ((void *)0);
  return MSG_PROCESS_ERROR;
}

c_fn WORK_STATE tls_post_process_server_certificate(SSL_CONNECTION * s, WORK_STATE wst) {
  X509 * x;
  EVP_PKEY * pkey = ((void *)0);
  const SSL_CERT_LOOKUP * clu;
  size_t certidx;
  int i;
  if (s->ext.server_cert_type == 2)
    return tls_post_process_server_rpk(s, wst);
  if (s->rwstate == 8)
    s->rwstate = 1;
  ERR_set_mark();
  ;
  i = ssl_verify_cert_chain(s, s->session->peer_chain);
  if (i <= 0 && s->verify_mode != 0) {
    ERR_clear_last_mark();
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2744, __func__), ossl_statem_fatal)((s), (ssl_x509err2alert(s->verify_result)), (134), ((void *)0));
    return WORK_ERROR;
  }
  ERR_pop_to_mark();
  if (i > 0 && s->rwstate == 8)
    return WORK_MORE_A;
  x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(s->session->peer_chain), (0)));
  pkey = X509_get0_pubkey(x);
  if (pkey == ((void *)0) || EVP_PKEY_missing_parameters(pkey)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2761, __func__), ossl_statem_fatal)((s), (80), (239), ((void *)0));
    return WORK_ERROR;
  }
  if ((clu = ssl_cert_lookup_by_pkey(pkey, &certidx, ((s)->ssl.ctx))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2768, __func__), ossl_statem_fatal)((s), (47), (247), ((void *)0));
    return WORK_ERROR;
  }
  if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if ((clu->amask & s->s3.tmp.new_cipher->algorithm_auth) == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2778, __func__), ossl_statem_fatal)((s), (47), (383), ((void *)0));
      return WORK_ERROR;
    }
  }
  if (!X509_up_ref(x)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2784, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return WORK_ERROR;
  }
  X509_free(s->session->peer);
  s->session->peer = x;
  s->session->verify_result = s->verify_result;
  EVP_PKEY_free(s->session->peer_rpk);
  s->session->peer_rpk = ((void *)0);
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && !ssl_handshake_hash(s, s->cert_verify_hash, (sizeof((s->cert_verify_hash))), &s->cert_verify_hash_len)) {
    ;
    return WORK_ERROR;
  }
  return WORK_FINISHED_CONTINUE;
}

c_fn static int tls_process_ske_psk_preamble(SSL_CONNECTION * s, PACKET * pkt) {
  PACKET psk_identity_hint;
  if (!PACKET_get_length_prefixed_2(pkt, &psk_identity_hint)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2829, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  if (PACKET_remaining(&psk_identity_hint) > 256) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2840, __func__), ossl_statem_fatal)((s), (40), (146), ((void *)0));
    return 0;
  }
  if (PACKET_remaining(&psk_identity_hint) == 0) {
    CRYPTO_free(s->session->psk_identity_hint, "ssl/statem/statem_clnt.c", 2845);
    s->session->psk_identity_hint = ((void *)0);
  } else
    if (!PACKET_strndup(&psk_identity_hint, &s->session->psk_identity_hint)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2849, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  return 1;
}

c_fn static int tls_process_ske_srp(SSL_CONNECTION * s, PACKET * pkt, EVP_PKEY * * pkey) {
  PACKET prime;
  PACKET generator;
  PACKET salt;
  PACKET server_pub;
  if (!PACKET_get_length_prefixed_2(pkt, &prime) || !PACKET_get_length_prefixed_2(pkt, &generator) || !PACKET_get_length_prefixed_1(pkt, &salt) || !PACKET_get_length_prefixed_2(pkt, &server_pub)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2869, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  if ((s->srp_ctx.N = BN_bin2bn(PACKET_data(&prime), (int)PACKET_remaining(&prime), ((void *)0))) == ((void *)0) || (s->srp_ctx.g = BN_bin2bn(PACKET_data(&generator), (int)PACKET_remaining(&generator), ((void *)0))) == ((void *)0) || (s->srp_ctx.s = BN_bin2bn(PACKET_data(&salt), (int)PACKET_remaining(&salt), ((void *)0))) == ((void *)0) || (s->srp_ctx.B = BN_bin2bn(PACKET_data(&server_pub), (int)PACKET_remaining(&server_pub), ((void *)0))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2885, __func__), ossl_statem_fatal)((s), (80), ((3 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!srp_verify_server_param(s)) {
    return 0;
  }
  if (s->s3.tmp.new_cipher->algorithm_auth & (1U | 2U))
    *pkey = tls_get_peer_pkey(s);
  return 1;
}

c_fn static int tls_process_ske_dhe(SSL_CONNECTION * s, PACKET * pkt, EVP_PKEY * * pkey) {
  PACKET prime;
  PACKET generator;
  PACKET pub_key;
  EVP_PKEY * peer_tmp = ((void *)0);
  BIGNUM * p = ((void *)0);
  BIGNUM * g = ((void *)0);
  BIGNUM * bnpub_key = ((void *)0);
  EVP_PKEY_CTX * pctx = ((void *)0);
  OSSL_PARAM * params = ((void *)0);
  OSSL_PARAM_BLD * tmpl = ((void *)0);
  SSL_CTX * sctx = ((s)->ssl.ctx);
  int ret = 0;
  if (!PACKET_get_length_prefixed_2(pkt, &prime) || !PACKET_get_length_prefixed_2(pkt, &generator) || !PACKET_get_length_prefixed_2(pkt, &pub_key)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2919, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  p = BN_bin2bn(PACKET_data(&prime), (int)PACKET_remaining(&prime), ((void *)0));
  g = BN_bin2bn(PACKET_data(&generator), (int)PACKET_remaining(&generator), ((void *)0));
  bnpub_key = BN_bin2bn(PACKET_data(&pub_key), (int)PACKET_remaining(&pub_key), ((void *)0));
  if (p == ((void *)0) || g == ((void *)0) || bnpub_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2929, __func__), ossl_statem_fatal)((s), (80), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  tmpl = OSSL_PARAM_BLD_new();
  if (tmpl == ((void *)0) || !OSSL_PARAM_BLD_push_BN(tmpl, OSSL_PKEY_PARAM_ffc_p, p) || !OSSL_PARAM_BLD_push_BN(tmpl, OSSL_PKEY_PARAM_ffc_g, g) || !OSSL_PARAM_BLD_push_BN(tmpl, OSSL_PKEY_PARAM_pub_key, bnpub_key) || (params = OSSL_PARAM_BLD_to_param(tmpl)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2940, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  pctx = EVP_PKEY_CTX_new_from_name(sctx->libctx, "DH", sctx->propq);
  if (pctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2946, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_fromdata_init(pctx) <= 0 || EVP_PKEY_fromdata(pctx, &peer_tmp, ((((4 | 128)) | 2) | 1), params) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2951, __func__), ossl_statem_fatal)((s), (80), (102), ((void *)0));
    goto err;
  }
  EVP_PKEY_CTX_free(pctx);
  pctx = EVP_PKEY_CTX_new_from_pkey(sctx->libctx, peer_tmp, sctx->propq);
  if (pctx == ((void *)0) || EVP_PKEY_param_check_quick(pctx) != 1 || EVP_PKEY_public_check(pctx) != 1) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2966, __func__), ossl_statem_fatal)((s), (47), (102), ((void *)0));
    goto err;
  }
  if (!ssl_security(s, (7 | (4 << 16)), EVP_PKEY_get_security_bits(peer_tmp), 0, peer_tmp)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 2973, __func__), ossl_statem_fatal)((s), (40), (394), ((void *)0));
    goto err;
  }
  s->s3.peer_tmp = peer_tmp;
  peer_tmp = ((void *)0);
  if (s->s3.tmp.new_cipher->algorithm_auth & (1U | 2U))
    *pkey = tls_get_peer_pkey(s);
  ret = 1;
  err:
  OSSL_PARAM_BLD_free(tmpl);
  OSSL_PARAM_free(params);
  EVP_PKEY_free(peer_tmp);
  EVP_PKEY_CTX_free(pctx);
  BN_free(p);
  BN_free(g);
  BN_free(bnpub_key);
  return ret;
}

c_fn static int tls_process_ske_ecdhe(SSL_CONNECTION * s, PACKET * pkt, EVP_PKEY * * pkey) {
  PACKET encoded_pt;
  unsigned int curve_type;
  unsigned int curve_id;
  if (!PACKET_get_1(pkt, &curve_type) || !PACKET_get_net_2(pkt, &curve_id)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3013, __func__), ossl_statem_fatal)((s), (50), (160), ((void *)0));
    return 0;
  }
  if (curve_type != 3 || !tls1_check_group_id(s, curve_id, 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3022, __func__), ossl_statem_fatal)((s), (47), (378), ((void *)0));
    return 0;
  }
  if ((s->s3.peer_tmp = ssl_generate_param_group(s, curve_id)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3028, __func__), ossl_statem_fatal)((s), (80), (314), ((void *)0));
    return 0;
  }
  if (!PACKET_get_length_prefixed_1(pkt, &encoded_pt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3033, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  if (EVP_PKEY_set1_encoded_public_key(s->s3.peer_tmp, PACKET_data(&encoded_pt), PACKET_remaining(&encoded_pt)) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3041, __func__), ossl_statem_fatal)((s), (47), (306), ((void *)0));
    return 0;
  }
  if (s->s3.tmp.new_cipher->algorithm_auth & 8U)
    *pkey = tls_get_peer_pkey(s);
  else
    if (s->s3.tmp.new_cipher->algorithm_auth & 1U)
      *pkey = tls_get_peer_pkey(s);
  s->session->kex_group = curve_id;
  return 1;
}

c_fn MSG_PROCESS_RETURN tls_process_key_exchange(SSL_CONNECTION * s, PACKET * pkt) {
  long alg_k;
  EVP_PKEY * pkey = ((void *)0);
  EVP_MD_CTX * md_ctx = ((void *)0);
  EVP_PKEY_CTX * pctx = ((void *)0);
  PACKET save_param_start;
  PACKET signature;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  alg_k = s->s3.tmp.new_cipher->algorithm_mkey;
  save_param_start = *pkt;
  EVP_PKEY_free(s->s3.peer_tmp);
  s->s3.peer_tmp = ((void *)0);
  if (alg_k & (8U | 64U | 128U | 256U)) {
    if (!tls_process_ske_psk_preamble(s, pkt)) {
      goto err;
    }
  }
  if (alg_k & (8U | 64U)) {
  } else
    if (alg_k & 32U) {
      if (!tls_process_ske_srp(s, pkt, &pkey)) {
        goto err;
      }
    } else
      if (alg_k & (2U | 256U)) {
        if (!tls_process_ske_dhe(s, pkt, &pkey)) {
          goto err;
        }
      } else
        if (alg_k & (4U | 128U)) {
          if (!tls_process_ske_ecdhe(s, pkt, &pkey)) {
            goto err;
          }
        } else
          if (alg_k) {
            (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3102, __func__), ossl_statem_fatal)((s), (10), (244), ((void *)0));
            goto err;
          }
  if (pkey != ((void *)0)) {
    PACKET params;
    const EVP_MD * md = ((void *)0);
    unsigned char * tbs;
    size_t tbslen;
    int rv;
    if (!PACKET_get_sub_packet(&save_param_start, &params, PACKET_remaining(&save_param_start) - PACKET_remaining(pkt))) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3120, __func__), ossl_statem_fatal)((s), (50), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 2)) {
      unsigned int sigalg;
      if (!PACKET_get_net_2(pkt, &sigalg)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3128, __func__), ossl_statem_fatal)((s), (50), (160), ((void *)0));
        goto err;
      }
      if (tls12_check_peer_sigalg(s, sigalg, pkey) <= 0) {
        goto err;
      }
    } else
      if (!tls1_set_peer_legacy_sigalg(s, pkey)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3137, __func__), ossl_statem_fatal)((s), (80), (333), ((void *)0));
        goto err;
      }
    if (!tls1_lookup_md(sctx, s->s3.tmp.peer_sigalg, &md)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3143, __func__), ossl_statem_fatal)((s), (80), (297), ((void *)0));
      goto err;
    }
    if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 2))
      ((void)0);
    if (!PACKET_get_length_prefixed_2(pkt, &signature) || PACKET_remaining(pkt) != 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3152, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      goto err;
    }
    md_ctx = EVP_MD_CTX_new();
    if (md_ctx == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3158, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (EVP_DigestVerifyInit_ex(md_ctx, &pctx, md == ((void *)0) ? ((void *)0) : EVP_MD_get0_name(md), sctx->libctx, sctx->propq, pkey, ((void *)0)) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3167, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if ((s->s3.tmp.peer_sigalg != ((void *)0) && s->s3.tmp.peer_sigalg->sig == 912)) {
      if (EVP_PKEY_CTX_set_rsa_padding(pctx, 6) <= 0 || EVP_PKEY_CTX_set_rsa_pss_saltlen(pctx, -1) <= 0) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3175, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
        goto err;
      }
    }
    tbslen = construct_key_exchange_tbs(s, &tbs, PACKET_data(&params), PACKET_remaining(&params));
    if (tbslen == 0) {
      goto err;
    }
    rv = EVP_DigestVerify(md_ctx, PACKET_data(&signature), PACKET_remaining(&signature), tbs, tbslen);
    CRYPTO_free(tbs, "ssl/statem/statem_clnt.c", 3188);
    if (rv <= 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3190, __func__), ossl_statem_fatal)((s), (51), (123), ((void *)0));
      goto err;
    }
    EVP_MD_CTX_free(md_ctx);
    md_ctx = ((void *)0);
  } else {
    if (!(s->s3.tmp.new_cipher->algorithm_auth & (4U | 64U)) && !(alg_k & (8U | 64U | 128U | 256U))) {
      if (ssl3_check_cert_and_algorithm(s)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3201, __func__), ossl_statem_fatal)((s), (50), (390), ((void *)0));
      }
      goto err;
    }
    if (PACKET_remaining(pkt) != 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3208, __func__), ossl_statem_fatal)((s), (50), (153), ((void *)0));
      goto err;
    }
  }
  return MSG_PROCESS_CONTINUE_READING;
  err:
  EVP_MD_CTX_free(md_ctx);
  return MSG_PROCESS_ERROR;
}

c_fn MSG_PROCESS_RETURN tls_process_certificate_request(SSL_CONNECTION * s, PACKET * pkt) {
  if (s->s3.tmp.valid_flags != ((void *)0))
    memset(s->s3.tmp.valid_flags, 0, s->ssl_pkey_num * (sizeof(uint32_t)));
  else
    s->s3.tmp.valid_flags = CRYPTO_calloc(s->ssl_pkey_num, (sizeof(uint32_t)), "ssl/statem/statem_clnt.c", 3226);
  if (s->s3.tmp.valid_flags == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3230, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    PACKET reqctx;
    PACKET extensions;
    RAW_EXTENSION * rawexts = ((void *)0);
    if ((s->shutdown & 1) != 0) {
      s->post_handshake_auth = SSL_PHA_EXT_SENT;
      return MSG_PROCESS_FINISHED_READING;
    }
    CRYPTO_free(s->s3.tmp.ctype, "ssl/statem/statem_clnt.c", 3251);
    s->s3.tmp.ctype = ((void *)0);
    s->s3.tmp.ctype_len = 0;
    CRYPTO_free(s->pha_context, "ssl/statem/statem_clnt.c", 3254);
    s->pha_context = ((void *)0);
    s->pha_context_len = 0;
    if (!PACKET_get_length_prefixed_1(pkt, &reqctx) || !PACKET_memdup(&reqctx, &s->pha_context, &s->pha_context_len)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3259, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      return MSG_PROCESS_ERROR;
    }
    if (!PACKET_get_length_prefixed_2(pkt, &extensions)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3264, __func__), ossl_statem_fatal)((s), (50), (271), ((void *)0));
      return MSG_PROCESS_ERROR;
    }
    if (!tls_collect_extensions(s, &extensions, 16384, &rawexts, ((void *)0), 1) || !tls_parse_all_extensions(s, 16384, rawexts, ((void *)0), 0, 1)) {
      CRYPTO_free(rawexts, "ssl/statem/statem_clnt.c", 3273);
      return MSG_PROCESS_ERROR;
    }
    CRYPTO_free(rawexts, "ssl/statem/statem_clnt.c", 3276);
    if (!tls1_process_sigalgs(s)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3278, __func__), ossl_statem_fatal)((s), (80), (271), ((void *)0));
      return MSG_PROCESS_ERROR;
    }
  } else {
    PACKET ctypes;
    if (!PACKET_get_length_prefixed_1(pkt, &ctypes)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3286, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      return MSG_PROCESS_ERROR;
    }
    if (!PACKET_memdup(&ctypes, &s->s3.tmp.ctype, &s->s3.tmp.ctype_len)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3291, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return MSG_PROCESS_ERROR;
    }
    if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 2)) {
      PACKET sigalgs;
      if (!PACKET_get_length_prefixed_2(pkt, &sigalgs)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3299, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
        return MSG_PROCESS_ERROR;
      }
      if (!tls1_save_sigalgs(s, &sigalgs, 0)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3309, __func__), ossl_statem_fatal)((s), (80), (360), ((void *)0));
        return MSG_PROCESS_ERROR;
      }
      if (!tls1_process_sigalgs(s)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3313, __func__), ossl_statem_fatal)((s), (80), ((20 | (2 << 18L))), ((void *)0));
        return MSG_PROCESS_ERROR;
      }
    }
    if (!parse_ca_names(s, pkt)) {
      return MSG_PROCESS_ERROR;
    }
  }
  if (PACKET_remaining(pkt) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3326, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  s->s3.tmp.cert_req = 1;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && s->post_handshake_auth != SSL_PHA_REQUESTED)
    return MSG_PROCESS_CONTINUE_READING;
  return MSG_PROCESS_CONTINUE_PROCESSING;
}

c_fn MSG_PROCESS_RETURN tls_process_new_session_ticket(SSL_CONNECTION * s, PACKET * pkt) {
  unsigned int ticklen;
  unsigned long ticket_lifetime_hint;
  unsigned long age_add = 0;
  unsigned int sess_len;
  RAW_EXTENSION * exts = ((void *)0);
  PACKET nonce;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  PACKET_null_init(&nonce);
  if (!PACKET_get_net_4(pkt, &ticket_lifetime_hint) || (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && (!PACKET_get_net_4(pkt, &age_add) || !PACKET_get_length_prefixed_1(pkt, &nonce))) || !PACKET_get_net_2(pkt, &ticklen) || (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) ? (ticklen == 0 || PACKET_remaining(pkt) < ticklen) : PACKET_remaining(pkt) != ticklen)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3368, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    goto err;
  }
  if (ticklen == 0)
    return MSG_PROCESS_CONTINUE_READING;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) || s->session->session_id_length > 0) {
    SSL_SESSION * new_sess;
    if ((new_sess = ssl_session_dup(s->session, 0)) == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3396, __func__), ossl_statem_fatal)((s), (80), ((20 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if ((s->session_ctx->session_cache_mode & 1) != 0 && !((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
      SSL_CTX_remove_session(s->session_ctx, s->session);
    }
    SSL_SESSION_free(s->session);
    s->session = new_sess;
  }
  s->session->time = ossl_time_now();
  ssl_session_calculate_timeout(s->session);
  CRYPTO_free(s->session->ext.tick, "ssl/statem/statem_clnt.c", 3417);
  s->session->ext.tick = ((void *)0);
  s->session->ext.ticklen = 0;
  s->session->ext.tick = CRYPTO_malloc(ticklen, "ssl/statem/statem_clnt.c", 3421);
  if (s->session->ext.tick == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3423, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!PACKET_copy_bytes(pkt, s->session->ext.tick, ticklen)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3427, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    goto err;
  }
  s->session->ext.tick_lifetime_hint = ticket_lifetime_hint;
  s->session->ext.tick_age_add = age_add;
  s->session->ext.ticklen = ticklen;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    PACKET extpkt;
    if (ticket_lifetime_hint > 604800) {
      s->session->ext.tick_lifetime_hint = 604800;
    }
    if (!PACKET_as_length_prefixed_2(pkt, &extpkt) || PACKET_remaining(pkt) != 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3448, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      goto err;
    }
    if (!tls_collect_extensions(s, &extpkt, 8192, &exts, ((void *)0), 1) || !tls_parse_all_extensions(s, 8192, exts, ((void *)0), 0, 1)) {
      goto err;
    }
  }
  if (!EVP_Digest(s->session->ext.tick, ticklen, s->session->session_id, &sess_len, sctx->sha256, ((void *)0))) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3480, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  s->session->session_id_length = sess_len;
  s->session->not_resumable = 0;
  CRYPTO_free(s->session->ext.alpn_selected, "ssl/statem/statem_clnt.c", 3493);
  if (s->s3.alpn_selected != ((void *)0)) {
    s->session->ext.alpn_selected = CRYPTO_memdup((s->s3.alpn_selected), s->s3.alpn_selected_len, "ssl/statem/statem_clnt.c", 3496);
    if (s->session->ext.alpn_selected == ((void *)0)) {
      s->session->ext.alpn_selected_len = 0;
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3499, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    s->session->ext.alpn_selected_len = s->s3.alpn_selected_len;
  } else {
    s->session->ext.alpn_selected = ((void *)0);
    s->session->ext.alpn_selected_len = 0;
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    const EVP_MD * md = ssl_handshake_md(s);
    int hashleni = EVP_MD_get_size(md);
    size_t hashlen;
    static const unsigned char nonce_label[10] = {
      114, 101, 115, 117, 109, 112, 116, 105,
      111, 110
    };
    if (!__builtin_expect(!!((hashleni > 0) != 0), 1)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3519, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    hashlen = (size_t)hashleni;
    if (!tls13_hkdf_expand(s, md, s->resumption_master_secret, nonce_label, (sizeof((nonce_label))), PACKET_data(&nonce), PACKET_remaining(&nonce), s->session->master_key, hashlen, 1)) {
      goto err;
    }
    s->session->master_key_length = hashlen;
    CRYPTO_free(exts, "ssl/statem/statem_clnt.c", 3536);
    ssl_update_cache(s, 1);
    return MSG_PROCESS_FINISHED_READING;
  }
  return MSG_PROCESS_CONTINUE_READING;
  err:
  CRYPTO_free(exts, "ssl/statem/statem_clnt.c", 3543);
  return MSG_PROCESS_ERROR;
}

c_fn int tls_process_cert_status_body(SSL_CONNECTION * s, size_t chainidx, PACKET * pkt) {
  unsigned int type;
  size_t resplen;
  unsigned char * respder;
  OCSP_RESPONSE * resp = ((void *)0);
  const unsigned char * p;
  if (!PACKET_get_1(pkt, &type) || type != 1) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3563, __func__), ossl_statem_fatal)((s), (50), (329), ((void *)0));
    return 0;
  }
  CRYPTO_free(s->ext.ocsp.resp, "ssl/statem/statem_clnt.c", 3568);
  s->ext.ocsp.resp = ((void *)0);
  s->ext.ocsp.resp_len = 0;
  if (s->ext.ocsp.resp_ex == ((void *)0))
    s->ext.ocsp.resp_ex = sk_OCSP_RESPONSE_new_null();
  if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && type == 1) {
    sk_OCSP_RESPONSE_pop_free(s->ext.ocsp.resp_ex, OCSP_RESPONSE_free);
    s->ext.ocsp.resp_ex = sk_OCSP_RESPONSE_new_null();
  }
  if (PACKET_remaining(pkt) > 0) {
    if (!PACKET_get_net_3_len(pkt, &resplen) || PACKET_remaining(pkt) != resplen) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3583, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      return 0;
    }
    if (resplen == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3588, __func__), ossl_statem_fatal)((s), (50), (240), ((void *)0));
      return 0;
    }
    if ((respder = CRYPTO_malloc(resplen, "ssl/statem/statem_clnt.c", 3592)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3593, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
      return 0;
    }
    if (!PACKET_copy_bytes(pkt, respder, resplen)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3598, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      CRYPTO_free(respder, "ssl/statem/statem_clnt.c", 3599);
      return 0;
    }
    p = respder;
    resp = d2i_OCSP_RESPONSE(((void *)0), &p, (long)resplen);
    CRYPTO_free(respder, "ssl/statem/statem_clnt.c", 3604);
    if (resp == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3607, __func__), ossl_statem_fatal)((s), (113), (1113), ((void *)0));
      return 0;
    }
    sk_OCSP_RESPONSE_insert(s->ext.ocsp.resp_ex, resp, (int)chainidx);
  }
  return 1;
}

c_fn MSG_PROCESS_RETURN tls_process_cert_status(SSL_CONNECTION * s, PACKET * pkt) {
  if (!tls_process_cert_status_body(s, 0, pkt)) {
    return MSG_PROCESS_ERROR;
  }
  return MSG_PROCESS_CONTINUE_READING;
}

c_fn int tls_process_initial_server_flight(SSL_CONNECTION * s) {
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (!ssl3_check_cert_and_algorithm(s)) {
    return 0;
  }
  if (s->ext.status_type != -1 && sctx->ext.status_cb != ((void *)0)) {
    int ret = sctx->ext.status_cb(((s)->user_ssl), sctx->ext.status_arg);
    if (ret == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3658, __func__), ossl_statem_fatal)((s), (113), (328), ((void *)0));
      return 0;
    }
    if (ret < 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3663, __func__), ossl_statem_fatal)((s), (80), (305), ((void *)0));
      return 0;
    }
  }
  if (s->ct_validation_callback != ((void *)0)) {
    if (!ssl_validate_ct(s) && (s->verify_mode & 1)) {
      return 0;
    }
  }
  if (s->ext.ech.es != ((void *)0) && s->ext.ech.attempted == 1 && s->ext.ech.success != 1 && s->ext.ech.grease != 1) {
    s->ext.ech.retry_configs_ok = 1;
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3684, __func__), ossl_statem_fatal)((s), (121), (424), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn MSG_PROCESS_RETURN tls_process_server_done(SSL_CONNECTION * s, PACKET * pkt) {
  if (PACKET_remaining(pkt) > 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3696, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  if (s->s3.tmp.new_cipher->algorithm_mkey & 32U) {
    if (ssl_srp_calc_a_param_intern(s) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3702, __func__), ossl_statem_fatal)((s), (80), (361), ((void *)0));
      return MSG_PROCESS_ERROR;
    }
  }
  if (!tls_process_initial_server_flight(s)) {
    return MSG_PROCESS_ERROR;
  }
  return MSG_PROCESS_FINISHED_READING;
}

c_fn static int tls_construct_cke_psk_preamble(SSL_CONNECTION * s, WPACKET * pkt) {
  int ret = 0;
  char identity[257];
  size_t identitylen = 0;
  unsigned char psk[512];
  unsigned char * tmppsk = ((void *)0);
  char * tmpidentity = ((void *)0);
  size_t psklen = 0;
  if (s->psk_client_callback == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3733, __func__), ossl_statem_fatal)((s), (80), (224), ((void *)0));
    goto err;
  }
  memset(identity, 0, (sizeof((identity))));
  psklen = s->psk_client_callback(((s)->user_ssl), s->session->psk_identity_hint, identity, (sizeof((identity))) - 1, psk, (sizeof((psk))));
  if (psklen > 512) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3745, __func__), ossl_statem_fatal)((s), (40), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    psklen = 512;
    goto err;
  } else
    if (psklen == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3749, __func__), ossl_statem_fatal)((s), (40), (223), ((void *)0));
      goto err;
    }
  identitylen = strlen(identity);
  if (identitylen > 256) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3755, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  tmppsk = CRYPTO_memdup((psk), psklen, "ssl/statem/statem_clnt.c", 3759);
  tmpidentity = CRYPTO_strdup(identity, "ssl/statem/statem_clnt.c", 3760);
  if (tmppsk == ((void *)0) || tmpidentity == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3762, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  CRYPTO_free(s->s3.tmp.psk, "ssl/statem/statem_clnt.c", 3766);
  s->s3.tmp.psk = tmppsk;
  s->s3.tmp.psklen = psklen;
  tmppsk = ((void *)0);
  CRYPTO_free(s->session->psk_identity, "ssl/statem/statem_clnt.c", 3770);
  s->session->psk_identity = tmpidentity;
  tmpidentity = ((void *)0);
  if (!WPACKET_sub_memcpy__((pkt), (identity), (identitylen), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3775, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ret = 1;
  err:
  OPENSSL_cleanse(psk, psklen);
  OPENSSL_cleanse(identity, (sizeof((identity))));
  CRYPTO_clear_free(tmppsk, psklen, "ssl/statem/statem_clnt.c", 3784);
  CRYPTO_clear_free(tmpidentity, identitylen, "ssl/statem/statem_clnt.c", 3785);
  return ret;
}

c_fn static int tls_construct_cke_rsa(SSL_CONNECTION * s, WPACKET * pkt) {
  unsigned char * encdata = ((void *)0);
  EVP_PKEY * pkey = ((void *)0);
  EVP_PKEY_CTX * pctx = ((void *)0);
  size_t enclen;
  unsigned char * pms = ((void *)0);
  size_t pmslen = 0;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (!received_server_cert(s)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3808, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((pkey = tls_get_peer_pkey(s)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3813, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!EVP_PKEY_is_a(pkey, "RSA")) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3818, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  pmslen = 48;
  pms = CRYPTO_malloc(pmslen, "ssl/statem/statem_clnt.c", 3823);
  if (pms == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3825, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  pms[0] = s->client_version >> 8;
  pms[1] = s->client_version & 255;
  if (RAND_bytes_ex(sctx->libctx, pms + 2, pmslen - 2, 0) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3832, __func__), ossl_statem_fatal)((s), (80), ((36 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!WPACKET_start_sub_packet_len__((pkt), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3838, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  pctx = EVP_PKEY_CTX_new_from_pkey(sctx->libctx, pkey, sctx->propq);
  if (pctx == ((void *)0) || EVP_PKEY_encrypt_init(pctx) <= 0 || EVP_PKEY_encrypt(pctx, ((void *)0), &enclen, pms, pmslen) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3845, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!WPACKET_allocate_bytes(pkt, enclen, &encdata) || EVP_PKEY_encrypt(pctx, encdata, &enclen, pms, pmslen) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3850, __func__), ossl_statem_fatal)((s), (80), (119), ((void *)0));
    goto err;
  }
  EVP_PKEY_CTX_free(pctx);
  pctx = ((void *)0);
  if (!WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3858, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (!ssl_log_rsa_client_key_exchange(s, encdata, enclen, pms, pmslen)) {
    goto err;
  }
  s->s3.tmp.pms = pms;
  s->s3.tmp.pmslen = pmslen;
  return 1;
  err:
  CRYPTO_clear_free(pms, pmslen, "ssl/statem/statem_clnt.c", 3873);
  EVP_PKEY_CTX_free(pctx);
  return 0;
}

c_fn static int tls_construct_cke_dhe(SSL_CONNECTION * s, WPACKET * pkt) {
  EVP_PKEY * ckey = ((void *)0);
  EVP_PKEY * skey = ((void *)0);
  unsigned char * keybytes = ((void *)0);
  int prime_len;
  unsigned char * encoded_pub = ((void *)0);
  size_t encoded_pub_len;
  size_t pad_len;
  int ret = 0;
  skey = s->s3.peer_tmp;
  if (skey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3890, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ckey = ssl_generate_pkey(s, skey);
  if (ckey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3896, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (ssl_derive(s, ckey, skey, 0) == 0) {
    goto err;
  }
  encoded_pub_len = EVP_PKEY_get1_encoded_public_key(ckey, &encoded_pub);
  if (encoded_pub_len == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3910, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    EVP_PKEY_free(ckey);
    return EXT_RETURN_FAIL;
  }
  prime_len = EVP_PKEY_get_size(ckey);
  pad_len = prime_len - encoded_pub_len;
  if (pad_len > 0) {
    if (!WPACKET_sub_allocate_bytes__((pkt), (pad_len), (&keybytes), 2)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3924, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    memset(keybytes, 0, pad_len);
  }
  if (!WPACKET_sub_memcpy__((pkt), (encoded_pub), (encoded_pub_len), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3931, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ret = 1;
  err:
  CRYPTO_free(encoded_pub, "ssl/statem/statem_clnt.c", 3937);
  EVP_PKEY_free(ckey);
  return ret;
}

c_fn static int tls_construct_cke_ecdhe(SSL_CONNECTION * s, WPACKET * pkt) {
  unsigned char * encodedPoint = ((void *)0);
  size_t encoded_pt_len = 0;
  EVP_PKEY * ckey = ((void *)0);
  EVP_PKEY * skey = ((void *)0);
  int ret = 0;
  skey = s->s3.peer_tmp;
  if (skey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3951, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ckey = ssl_generate_pkey(s, skey);
  if (ckey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3957, __func__), ossl_statem_fatal)((s), (80), ((20 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (ssl_derive(s, ckey, skey, 0) == 0) {
    goto err;
  }
  encoded_pt_len = EVP_PKEY_get1_encoded_public_key(ckey, &encodedPoint);
  if (encoded_pt_len == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3970, __func__), ossl_statem_fatal)((s), (80), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!WPACKET_sub_memcpy__((pkt), (encodedPoint), (encoded_pt_len), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 3975, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ret = 1;
  err:
  CRYPTO_free(encodedPoint, "ssl/statem/statem_clnt.c", 3981);
  EVP_PKEY_free(ckey);
  return ret;
}

c_fn static int tls_construct_cke_gost(SSL_CONNECTION * s, WPACKET * pkt) {
  EVP_PKEY_CTX * pkey_ctx = ((void *)0);
  EVP_PKEY * pkey = ((void *)0);
  size_t msglen;
  unsigned int md_len;
  unsigned char shared_ukm[32];
  unsigned char tmp[256];
  EVP_MD_CTX * ukm_hash = ((void *)0);
  EVP_MD * ukm_md = ((void *)0);
  int dgst_nid = 809;
  unsigned char * pms = ((void *)0);
  size_t pmslen = 0;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if ((s->s3.tmp.new_cipher->algorithm_auth & 128U) != 0)
    dgst_nid = 982;
  if ((pkey = tls_get_peer_pkey(s)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4010, __func__), ossl_statem_fatal)((s), (40), (330), ((void *)0));
    return 0;
  }
  pkey_ctx = EVP_PKEY_CTX_new_from_pkey(sctx->libctx, pkey, sctx->propq);
  if (pkey_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4018, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    return 0;
  }
  pmslen = 32;
  pms = CRYPTO_malloc(pmslen, "ssl/statem/statem_clnt.c", 4029);
  if (pms == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4031, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_encrypt_init(pkey_ctx) <= 0 || RAND_bytes_ex(sctx->libctx, pms, pmslen, 0) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4039, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ;
  ukm_hash = EVP_MD_CTX_new();
  ukm_md = EVP_MD_fetch(sctx->libctx, OBJ_nid2sn(dgst_nid), sctx->propq);
  if (ukm_hash == ((void *)0) || ukm_md == ((void *)0) || EVP_DigestInit_ex(ukm_hash, ukm_md, ((void *)0)) <= 0 || EVP_DigestUpdate(ukm_hash, s->s3.client_random, 32) <= 0 || EVP_DigestUpdate(ukm_hash, s->s3.server_random, 32) <= 0 || EVP_DigestFinal_ex(ukm_hash, shared_ukm, &md_len) <= 0) {
    EVP_MD_free(ukm_md);
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4059, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  EVP_MD_free(ukm_md);
  ukm_md = ((void *)0);
  EVP_MD_CTX_free(ukm_hash);
  ukm_hash = ((void *)0);
  if (EVP_PKEY_CTX_ctrl(pkey_ctx, -1, (1 << 9), 8, 8, shared_ukm) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4069, __func__), ossl_statem_fatal)((s), (80), (274), ((void *)0));
    goto err;
  }
  msglen = 255;
  if (EVP_PKEY_encrypt(pkey_ctx, tmp, &msglen, pms, pmslen) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4078, __func__), ossl_statem_fatal)((s), (80), (274), ((void *)0));
    goto err;
  }
  if (!WPACKET_put_bytes__((pkt), (16 | 32), 1) || (msglen >= 128 && !WPACKET_put_bytes__((pkt), (129), 1)) || !WPACKET_sub_memcpy__((pkt), (tmp), (msglen), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4085, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  EVP_PKEY_CTX_free(pkey_ctx);
  s->s3.tmp.pms = pms;
  s->s3.tmp.pmslen = pmslen;
  return 1;
  err:
  EVP_PKEY_CTX_free(pkey_ctx);
  CRYPTO_clear_free(pms, pmslen, "ssl/statem/statem_clnt.c", 4096);
  EVP_MD_CTX_free(ukm_hash);
  return 0;
}

c_fn int ossl_gost18_cke_cipher_nid(const SSL_CONNECTION * s) {
  if ((s->s3.tmp.new_cipher->algorithm_enc & (1U << 20)) != 0)
    return 1188;
  else
    if ((s->s3.tmp.new_cipher->algorithm_enc & (1U << 21)) != 0)
      return 1013;
  return 0;
}

c_fn int ossl_gost_ukm(const SSL_CONNECTION * s, unsigned char * dgst_buf) {
  EVP_MD_CTX * hash = ((void *)0);
  unsigned int md_len;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  const EVP_MD * md = EVP_MD_fetch(sctx->libctx, "md_gost12_256", sctx->propq);
  if (md == ((void *)0))
    return 0;
  if ((hash = EVP_MD_CTX_new()) == ((void *)0) || EVP_DigestInit(hash, md) <= 0 || EVP_DigestUpdate(hash, s->s3.client_random, 32) <= 0 || EVP_DigestUpdate(hash, s->s3.server_random, 32) <= 0 || EVP_DigestFinal_ex(hash, dgst_buf, &md_len) <= 0) {
    EVP_MD_CTX_free(hash);
    ssl_evp_md_free(md);
    return 0;
  }
  EVP_MD_CTX_free(hash);
  ssl_evp_md_free(md);
  return 1;
}

c_fn static int tls_construct_cke_gost18(SSL_CONNECTION * s, WPACKET * pkt) {
  unsigned char rnd_dgst[32];
  unsigned char * encdata = ((void *)0);
  EVP_PKEY_CTX * pkey_ctx = ((void *)0);
  EVP_PKEY * pkey;
  unsigned char * pms = ((void *)0);
  size_t pmslen = 0;
  size_t msglen;
  int cipher_nid = ossl_gost18_cke_cipher_nid(s);
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (cipher_nid == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4157, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ossl_gost_ukm(s, rnd_dgst) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4162, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  pmslen = 32;
  pms = CRYPTO_malloc(pmslen, "ssl/statem/statem_clnt.c", 4168);
  if (pms == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4170, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (RAND_bytes_ex(sctx->libctx, pms, pmslen, 0) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4175, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if ((pkey = tls_get_peer_pkey(s)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4182, __func__), ossl_statem_fatal)((s), (40), (330), ((void *)0));
    goto err;
  }
  pkey_ctx = EVP_PKEY_CTX_new_from_pkey(sctx->libctx, pkey, sctx->propq);
  if (pkey_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4190, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_encrypt_init(pkey_ctx) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4195, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ;
  if (EVP_PKEY_CTX_ctrl(pkey_ctx, -1, (1 << 9), 8, 32, rnd_dgst) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4203, __func__), ossl_statem_fatal)((s), (80), (274), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_CTX_ctrl(pkey_ctx, -1, (1 << 9), 12, cipher_nid, ((void *)0)) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4210, __func__), ossl_statem_fatal)((s), (80), (274), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_encrypt(pkey_ctx, ((void *)0), &msglen, pms, pmslen) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4215, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!WPACKET_allocate_bytes(pkt, msglen, &encdata) || EVP_PKEY_encrypt(pkey_ctx, encdata, &msglen, pms, pmslen) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4221, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  EVP_PKEY_CTX_free(pkey_ctx);
  pkey_ctx = ((void *)0);
  s->s3.tmp.pms = pms;
  s->s3.tmp.pmslen = pmslen;
  return 1;
  err:
  EVP_PKEY_CTX_free(pkey_ctx);
  CRYPTO_clear_free(pms, pmslen, "ssl/statem/statem_clnt.c", 4233);
  return 0;
}

c_fn static int tls_construct_cke_srp(SSL_CONNECTION * s, WPACKET * pkt) {
  unsigned char * abytes = ((void *)0);
  if (s->srp_ctx.A == ((void *)0) || !WPACKET_sub_allocate_bytes__((pkt), (((BN_num_bits(s->srp_ctx.A) + 7) / 8)), (&abytes), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4249, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  BN_bn2bin(s->srp_ctx.A, abytes);
  CRYPTO_free(s->session->srp_username, "ssl/statem/statem_clnt.c", 4254);
  s->session->srp_username = CRYPTO_strdup(s->srp_ctx.login, "ssl/statem/statem_clnt.c", 4255);
  if (s->session->srp_username == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4257, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn CON_FUNC_RETURN tls_construct_client_key_exchange(SSL_CONNECTION * s, WPACKET * pkt) {
  unsigned long alg_k;
  alg_k = s->s3.tmp.new_cipher->algorithm_mkey;
  if ((alg_k & (8U | 64U | 128U | 256U)) && !tls_construct_cke_psk_preamble(s, pkt))
    goto err;
  if (alg_k & (1U | 64U)) {
    if (!tls_construct_cke_rsa(s, pkt))
      goto err;
  } else
    if (alg_k & (2U | 256U)) {
      if (!tls_construct_cke_dhe(s, pkt))
        goto err;
    } else
      if (alg_k & (4U | 128U)) {
        if (!tls_construct_cke_ecdhe(s, pkt))
          goto err;
      } else
        if (alg_k & 16U) {
          if (!tls_construct_cke_gost(s, pkt))
            goto err;
        } else
          if (alg_k & 512U) {
            if (!tls_construct_cke_gost18(s, pkt))
              goto err;
          } else
            if (alg_k & 32U) {
              if (!tls_construct_cke_srp(s, pkt))
                goto err;
            } else
              if (!(alg_k & 8U)) {
                (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4302, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
                goto err;
              }
  return CON_FUNC_SUCCESS;
  err:
  CRYPTO_clear_free(s->s3.tmp.pms, s->s3.tmp.pmslen, "ssl/statem/statem_clnt.c", 4308);
  s->s3.tmp.pms = ((void *)0);
  s->s3.tmp.pmslen = 0;
  CRYPTO_clear_free(s->s3.tmp.psk, s->s3.tmp.psklen, "ssl/statem/statem_clnt.c", 4312);
  s->s3.tmp.psk = ((void *)0);
  s->s3.tmp.psklen = 0;
  return CON_FUNC_ERROR;
}

c_fn int tls_client_key_exchange_post_work(SSL_CONNECTION * s) {
  unsigned char * pms = ((void *)0);
  size_t pmslen = 0;
  pms = s->s3.tmp.pms;
  pmslen = s->s3.tmp.pmslen;
  if (s->s3.tmp.new_cipher->algorithm_mkey & 32U) {
    if (!srp_generate_client_master_secret(s)) {
      goto err;
    }
    return 1;
  }
  if (pms == ((void *)0) && !(s->s3.tmp.new_cipher->algorithm_mkey & 8U)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4339, __func__), ossl_statem_fatal)((s), (80), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ssl_generate_master_secret(s, pms, pmslen, 1)) {
    pms = ((void *)0);
    pmslen = 0;
    goto err;
  }
  pms = ((void *)0);
  pmslen = 0;
  return 1;
  err:
  CRYPTO_clear_free(pms, pmslen, "ssl/statem/statem_clnt.c", 4391);
  s->s3.tmp.pms = ((void *)0);
  s->s3.tmp.pmslen = 0;
  return 0;
}

c_fn static int ssl3_check_client_certificate(SSL_CONNECTION * s) {
  if (!tls_choose_sigalg(s, 0) || s->s3.tmp.sigalg == ((void *)0))
    return 0;
  if (s->cert->cert_flags & (196608 | 1U) && !tls1_check_chain(s, ((void *)0), ((void *)0), ((void *)0), -2))
    return 0;
  return 1;
}

c_fn WORK_STATE tls_prepare_client_certificate(SSL_CONNECTION * s, WORK_STATE wst) {
  X509 * x509 = ((void *)0);
  EVP_PKEY * pkey = ((void *)0);
  int i;
  SSL * ssl = (&(s)->ssl);
  if (wst == WORK_MORE_A) {
    if (s->cert->cert_cb) {
      i = s->cert->cert_cb(ssl, s->cert->cert_cb_arg);
      if (i < 0) {
        s->rwstate = 4;
        return WORK_MORE_A;
      }
      if (i == 0) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4432, __func__), ossl_statem_fatal)((s), (80), (234), ((void *)0));
        return WORK_ERROR;
      }
      s->rwstate = 1;
    }
    if (ssl3_check_client_certificate(s)) {
      if (s->post_handshake_auth == SSL_PHA_REQUESTED) {
        return WORK_FINISHED_STOP;
      }
      return WORK_FINISHED_CONTINUE;
    }
    wst = WORK_MORE_B;
  }
  if (wst == WORK_MORE_B) {
    i = ssl_do_client_cert_cb(s, &x509, &pkey);
    if (i < 0) {
      s->rwstate = 4;
      return WORK_MORE_B;
    }
    s->rwstate = 1;
    if ((i == 1) && (pkey != ((void *)0)) && (x509 != ((void *)0))) {
      if (!SSL_use_certificate(ssl, x509) || !SSL_use_PrivateKey(ssl, pkey))
        i = 0;
    } else
      if (i == 1) {
        i = 0;
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4466, __func__), ERR_set_error)((20), (106), ((void *)0));
      }
    X509_free(x509);
    EVP_PKEY_free(pkey);
    if (i && !ssl3_check_client_certificate(s))
      i = 0;
    if (i == 0) {
      s->s3.tmp.cert_req = 2;
      s->ext.compress_certificate_from_peer[0] = 0;
      if (!ssl3_digest_cached_records(s, 0))
        return WORK_ERROR;
    }
    if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) || (s->options & ((uint64_t)1 << (uint64_t)32)) != 0)
      s->ext.compress_certificate_from_peer[0] = 0;
    if (s->post_handshake_auth == SSL_PHA_REQUESTED)
      return WORK_FINISHED_STOP;
    return WORK_FINISHED_CONTINUE;
  }
  (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4491, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return WORK_ERROR;
}

c_fn CON_FUNC_RETURN tls_construct_client_certificate(SSL_CONNECTION * s, WPACKET * pkt) {
  CERT_PKEY * cpk = ((void *)0);
  SSL * ssl = (&(s)->ssl);
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if (s->pha_context == ((void *)0)) {
      if (!WPACKET_put_bytes__((pkt), (0), 1)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4505, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return CON_FUNC_ERROR;
      }
    } else
      if (!WPACKET_sub_memcpy__((pkt), (s->pha_context), (s->pha_context_len), 1)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4509, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return CON_FUNC_ERROR;
      }
  }
  if (s->s3.tmp.cert_req != 2)
    cpk = s->cert->key;
  switch (s->ext.client_cert_type) {
  case 2:
    if (!tls_output_rpk(s, pkt, cpk)) {
      return CON_FUNC_ERROR;
    }
  break;
  case 0:
    if (!ssl3_output_cert_chain(s, pkt, cpk, 0)) {
      return CON_FUNC_ERROR;
    }
  break;
  default:
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4529, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return CON_FUNC_ERROR;
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && !(((s)->s3.flags & 8192) != 0) && ((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0) && (s->early_data_state != SSL_EARLY_DATA_NONE || ((s->options & ((uint64_t)1 << (uint64_t)20)) != 0 && !((&(s)->ssl)->method->ssl3_enc->enc_flags & 8))) && (!ssl->method->ssl3_enc->change_cipher_state(s, 128 | (16 | 2)))) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4549, __func__), ossl_statem_fatal)((s), (-1), (109), ((void *)0));
    return CON_FUNC_ERROR;
  }
  return CON_FUNC_SUCCESS;
}

c_fn int ssl3_check_cert_and_algorithm(SSL_CONNECTION * s) {
  const SSL_CERT_LOOKUP * clu;
  size_t idx;
  long alg_k;
  long alg_a;
  EVP_PKEY * pkey;
  alg_k = s->s3.tmp.new_cipher->algorithm_mkey;
  alg_a = s->s3.tmp.new_cipher->algorithm_auth;
  if (!(alg_a & (1U | 2U | 8U | 32U | 128U)))
    return 1;
  pkey = tls_get_peer_pkey(s);
  clu = ssl_cert_lookup_by_pkey(pkey, &idx, ((s)->ssl.ctx));
  if (clu == ((void *)0) || (alg_a & clu->amask) == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4678, __func__), ossl_statem_fatal)((s), (40), (221), ((void *)0));
    return 0;
  }
  if (alg_k & (1U | 64U) && idx != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4684, __func__), ossl_statem_fatal)((s), (40), (169), ((void *)0));
    return 0;
  }
  if ((alg_k & 2U) && (s->s3.peer_tmp == ((void *)0))) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4689, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (s->session->peer_rpk != ((void *)0))
    return 1;
  if (clu->amask & 8U) {
    if (ssl_check_srvr_ecc_cert_and_alg(s->session->peer, s))
      return 1;
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4700, __func__), ossl_statem_fatal)((s), (40), (304), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn CON_FUNC_RETURN tls_construct_next_proto(SSL_CONNECTION * s, WPACKET * pkt) {
  size_t len;
  size_t padding_len;
  unsigned char * padding = ((void *)0);
  len = s->ext.npn_len;
  padding_len = 32 - ((len + 2) % 32);
  if (!WPACKET_sub_memcpy__((pkt), (s->ext.npn), (len), 1) || !WPACKET_sub_allocate_bytes__((pkt), (padding_len), (&padding), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4718, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  memset(padding, 0, padding_len);
  return CON_FUNC_SUCCESS;
}

c_fn MSG_PROCESS_RETURN tls_process_hello_req(SSL_CONNECTION * s, PACKET * pkt) {
  SSL * ssl = (&(s)->ssl);
  if (PACKET_remaining(pkt) > 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4734, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  if ((s->options & ((uint64_t)1 << (uint64_t)30))) {
    ssl3_send_alert(s, 1, 100);
    return MSG_PROCESS_FINISHED_READING;
  }
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8))
    SSL_renegotiate(ssl);
  else
    SSL_renegotiate_abbreviated(ssl);
  return MSG_PROCESS_FINISHED_READING;
}

c_fn static MSG_PROCESS_RETURN tls_process_encrypted_extensions(SSL_CONNECTION * s, PACKET * pkt) {
  PACKET extensions;
  RAW_EXTENSION * rawexts = ((void *)0);
  if (!PACKET_as_length_prefixed_2(pkt, &extensions) || PACKET_remaining(pkt) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4766, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    goto err;
  }
  if (!tls_collect_extensions(s, &extensions, 1024, &rawexts, ((void *)0), 1) || !tls_parse_all_extensions(s, 1024, rawexts, ((void *)0), 0, 1)) {
    goto err;
  }
  CRYPTO_free(rawexts, "ssl/statem/statem_clnt.c", 4779);
  return MSG_PROCESS_CONTINUE_READING;
  err:
  CRYPTO_free(rawexts, "ssl/statem/statem_clnt.c", 4783);
  return MSG_PROCESS_ERROR;
}

c_fn int ssl_do_client_cert_cb(SSL_CONNECTION * s, X509 * * px509, EVP_PKEY * * ppkey) {
  int i = 0;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (sctx->client_cert_cb)
    i = sctx->client_cert_cb(((s)->user_ssl), px509, ppkey);
  return i;
}

c_fn CON_FUNC_RETURN tls_construct_end_of_early_data(SSL_CONNECTION * s, WPACKET * pkt) {
  if (s->early_data_state != SSL_EARLY_DATA_WRITE_RETRY && s->early_data_state != SSL_EARLY_DATA_FINISHED_WRITING) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_clnt.c", 4801, __func__), ossl_statem_fatal)((s), (80), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  s->early_data_state = SSL_EARLY_DATA_FINISHED_WRITING;
  return CON_FUNC_SUCCESS;
}

c_tu_end sourceTU

end OpenSSL.SslStatem.StatemClnt
