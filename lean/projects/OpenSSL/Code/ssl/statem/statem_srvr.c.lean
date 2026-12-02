import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslStatem.StatemSrvr

open C99

c_tu_begin sourceTU "ssl/statem/statem_srvr.c"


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

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto OPENSSL_STACK * OPENSSL_sk_dup(const OPENSSL_STACK * st);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_PRINTABLESTRING;

c_typedef struct asn1_string_st ASN1_T61STRING;

c_typedef struct asn1_string_st ASN1_IA5STRING;

c_typedef struct asn1_string_st ASN1_GENERALSTRING;

c_typedef struct asn1_string_st ASN1_UNIVERSALSTRING;

c_typedef struct asn1_string_st ASN1_BMPSTRING;

c_typedef struct asn1_string_st ASN1_UTCTIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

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

c_proto const BIO_METHOD * BIO_s_mem(void);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SSL_COMP_sk_type(const struct stack_st_SSL_COMP * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2bin(const BIGNUM * a, unsigned char * to);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_struct asn1_type_st {
  int type;
  union {
    char * ptr;
    ASN1_BOOLEAN boolean;
    ASN1_STRING * asn1_string;
    ASN1_OBJECT * object;
    ASN1_INTEGER * integer;
    ASN1_ENUMERATED * enumerated;
    ASN1_BIT_STRING * bit_string;
    ASN1_OCTET_STRING * octet_string;
    ASN1_PRINTABLESTRING * printablestring;
    ASN1_T61STRING * t61string;
    ASN1_IA5STRING * ia5string;
    ASN1_GENERALSTRING * generalstring;
    ASN1_BMPSTRING * bmpstring;
    ASN1_UNIVERSALSTRING * universalstring;
    ASN1_UTCTIME * utctime;
    ASN1_GENERALIZEDTIME * generalizedtime;
    ASN1_VISIBLESTRING * visiblestring;
    ASN1_UTF8STRING * utf8string;
    ASN1_STRING * set;
    ASN1_STRING * sequence;
    ASN1_VALUE * asn1_value;
  } value;
};

c_proto extern const ASN1_ITEM * ASN1_ANY_it(void);

c_proto int ASN1_TYPE_get(const ASN1_TYPE * a);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto int ASN1_INTEGER_cmp(const ASN1_INTEGER * x, const ASN1_INTEGER * y);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto int ASN1_OCTET_STRING_cmp(const ASN1_OCTET_STRING * a, const ASN1_OCTET_STRING * b);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_clear_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto OSSL_PARAM OSSL_PARAM_construct_uint(const char * key, unsigned int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto int EVP_CIPHER_get_iv_length(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_CTX_get_iv_length(const EVP_CIPHER_CTX * ctx);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_EncryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_EncryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_EncryptFinal(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl);

c_proto int EVP_DigestSign(EVP_MD_CTX * ctx, unsigned char * sigret, size_t * siglen, const unsigned char * tbs, size_t tbslen);

c_proto int EVP_DigestSignInit_ex(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const char * mdname, OSSL_LIB_CTX * libctx, const char * props, EVP_PKEY * pkey, const OSSL_PARAM * params);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int EVP_PKEY_get_security_bits(const EVP_PKEY * pkey);

c_proto EVP_PKEY * EVP_PKEY_new(void);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_copy_parameters(EVP_PKEY * to, const EVP_PKEY * from);

c_proto int EVP_PKEY_set1_encoded_public_key(EVP_PKEY * pkey, const unsigned char * pub, size_t publen);

c_proto size_t EVP_PKEY_get1_encoded_public_key(EVP_PKEY * pkey, unsigned char * * ppub);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_CTX_set_params(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params);

c_proto int EVP_PKEY_CTX_ctrl(EVP_PKEY_CTX * ctx, int keytype, int optype, int cmd, int p1, void * p2);

c_proto int EVP_PKEY_decrypt_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_decrypt(EVP_PKEY_CTX * ctx, unsigned char * out, size_t * outlen, const unsigned char * in, size_t inlen);

c_proto int EVP_PKEY_derive_set_peer(EVP_PKEY_CTX * ctx, EVP_PKEY * peer);

c_proto int EVP_PKEY_get_bn_param(const EVP_PKEY * pkey, const char * key_name, BIGNUM * * bn);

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

c_fwd struct stack_st_X509_EXTENSION;

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_fwd struct stack_st_OCSP_RESPONSE;

c_pp "__attribute__((unused))"
c_fn static inline int sk_OCSP_RESPONSE_num(const struct stack_st_OCSP_RESPONSE * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OCSP_RESPONSE * sk_OCSP_RESPONSE_value(const struct stack_st_OCSP_RESPONSE * sk, int idx) {
  return (OCSP_RESPONSE *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_proto void X509_VERIFY_PARAM_move_peername(X509_VERIFY_PARAM * arg0, X509_VERIFY_PARAM * arg1);

c_proto int X509_self_signed(const X509 * cert, int verify_signature);

c_proto int X509_NAME_digest(const X509_NAME * data, const EVP_MD * type, unsigned char * md, unsigned int * len);

c_proto extern void X509_free(X509 * a);

c_proto extern X509 * d2i_X509(X509 * * a, const unsigned char * * in, long len);

c_proto X509 * X509_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto const ASN1_INTEGER * X509_get0_serialNumber(const X509 * x);

c_proto const X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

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

c_typedef void (*sk_SSL_CIPHER_freefunc)(SSL_CIPHER *);

c_typedef SSL_CIPHER * (*sk_SSL_CIPHER_copyfunc)(const SSL_CIPHER *);

c_fn static inline void sk_SSL_CIPHER_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_SSL_CIPHER_freefunc freefunc = (sk_SSL_CIPHER_freefunc)freefunc_arg;
  freefunc((SSL_CIPHER *)ptr);
}

c_fn static inline void * sk_SSL_CIPHER_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_SSL_CIPHER_copyfunc copyfunc = (sk_SSL_CIPHER_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const SSL_CIPHER *)ptr);
}

c_fn static inline int sk_SSL_CIPHER_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const SSL_CIPHER *const *, const SSL_CIPHER *const *) = (int (*)(const SSL_CIPHER *const *, const SSL_CIPHER *const *))(cmp);
  const SSL_CIPHER *const * at = (const SSL_CIPHER *const *)a;
  const SSL_CIPHER *const * bt = (const SSL_CIPHER *const *)b;
  return realcmp(at, bt);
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

c_proto const char * SSL_CIPHER_get_name(const SSL_CIPHER * c);

c_proto uint32_t SSL_CIPHER_get_id(const SSL_CIPHER * c);

c_proto void SSL_SESSION_free(SSL_SESSION * ses);

c_proto int i2d_SSL_SESSION(const SSL_SESSION * in, unsigned char * * pp);

c_proto SSL_SESSION * d2i_SSL_SESSION_ex(SSL_SESSION * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_proto long SSL_ctrl(SSL * ssl, int cmd, long larg, void * parg);

c_proto int SSL_get_error(const SSL * s, int ret_code);

c_proto struct stack_st_SSL_CIPHER * SSL_get_ciphers(const SSL * s);

c_proto X509 * SSL_get_certificate(const SSL * ssl);

c_proto int SSL_client_version(const SSL * s);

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
c_fn static inline int WPACKET_sub_reserve_bytes___int(WPACKET * pkt, size_t len, unsigned char * * allocbytes, size_t lenbytes) {
  if (pkt->endfirst && lenbytes > 0)
    return 0;
  if (!WPACKET_reserve_bytes_int(pkt, lenbytes + len, allocbytes))
    return 0;
  if (*allocbytes != ((void *)0))
    *allocbytes += lenbytes;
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

c_fn static inline void PACKET_null_init(PACKET * pkt) {
  pkt->curr = pkt->msgstart = ((void *)0);
  pkt->remaining = 0;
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

c_fn static inline int PACKET_copy_all(const PACKET * pkt, unsigned char * dest, size_t dest_len, size_t * len) {
  if (PACKET_remaining(pkt) > dest_len) {
    *len = 0;
    return 0;
  }
  *len = pkt->remaining;
  memcpy(dest, pkt->curr, pkt->remaining);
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

c_fn static inline int WPACKET_init_static_len(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  return WPACKET_init_static_len_int(pkt, buf, len, lenbytes);
}

c_fn static inline int WPACKET_set_flags(WPACKET * pkt, unsigned int flags) {
  return WPACKET_set_flags_int(pkt, flags);
}

c_fn static inline int WPACKET_close(WPACKET * pkt) {
  return WPACKET_close_int(pkt);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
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

c_fn static inline int WPACKET_reserve_bytes(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  return WPACKET_reserve_bytes_int(pkt, len, allocbytes);
}

c_fn static inline int WPACKET_sub_reserve_bytes__(WPACKET * pkt, size_t len, unsigned char * * allocbytes, size_t lenbytes) {
  return WPACKET_sub_reserve_bytes___int(pkt, len, allocbytes, lenbytes);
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
c_fn static inline int ossl_time_compare(OSSL_TIME a, OSSL_TIME b) {
  if (a.t > b.t)
    return 1;
  if (a.t < b.t)
    return -1;
  return 0;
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

c_proto int RECORD_LAYER_processed_read_pending(const RECORD_LAYER * rl);

c_fwd struct quic_tls_st;

c_typedef struct quic_tls_st QUIC_TLS;

c_fwd struct crypto_mutex_st;

c_typedef struct crypto_mutex_st CRYPTO_MUTEX;

c_fwd struct crypto_condvar_st;

c_typedef struct crypto_condvar_st CRYPTO_CONDVAR;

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

c_fwd struct dgram_conn_lookup_st;

c_typedef struct dgram_conn_lookup_st DGRAM_CONN_LOOKUP;

c_fwd struct dgram_conn_lookup_methods_st;

c_typedef struct dgram_conn_lookup_methods_st DGRAM_CONN_LOOKUP_METHODS;

c_typedef void (*ossl_dgram_conn_lookup_iter_fn)(SSL *, const BIO_ADDR *, void *);

c_struct dgram_conn_lookup_methods_st {
  SSL * (*lookup)(DGRAM_CONN_LOOKUP *, const DGRAM_URXE *);
  int (*register_conn)(DGRAM_CONN_LOOKUP *, const DGRAM_URXE *, SSL *);
  int (*register_conn_addr)(DGRAM_CONN_LOOKUP *, const BIO_ADDR *, SSL *);
  int (*unregister_conn)(DGRAM_CONN_LOOKUP *, const BIO_ADDR *);
  void (*foreach)(DGRAM_CONN_LOOKUP *, ossl_dgram_conn_lookup_iter_fn, void *);
  void (*free)(DGRAM_CONN_LOOKUP *);
  size_t (*num_items)(const DGRAM_CONN_LOOKUP *);
};

c_struct dgram_conn_lookup_st {
  const DGRAM_CONN_LOOKUP_METHODS * methods;
  void * impl_data;
};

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

c_proto void ossl_ech_pbuf(const char * msg, const unsigned char * buf, const size_t blen);

c_proto int ossl_ech_reset_hs_buffer(SSL_CONNECTION * s, const unsigned char * buf, size_t blen);

c_proto int ossl_ech_calc_confirm(SSL_CONNECTION * s, int for_hrr, unsigned char * acbuf, const size_t shlen);

c_proto int ossl_ech_get_ch_offsets(SSL_CONNECTION * s, PACKET * pkt, size_t * sessid, size_t * exts, size_t * echoffset, uint16_t * echtype, int * inner, size_t * snioffset);

c_proto int ossl_ech_early_decrypt(SSL_CONNECTION * s, PACKET * outerpkt, PACKET * newpkt);

c_proto void ossl_ech_status_print(BIO * out, SSL_CONNECTION * s, int selector);

c_proto int ossl_ech_intbuf_add(SSL_CONNECTION * s, const unsigned char * buf, size_t blen, int hash_existing);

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

c_struct ssl_hmac_st {
  EVP_MAC_CTX * ctx;
  HMAC_CTX * old_ctx;
};

c_typedef struct ssl_hmac_st SSL_HMAC;

c_proto SSL_HMAC * ssl_hmac_construct(const SSL_CTX * ctx, SSL_HMAC * hctx);

c_proto void ssl_hmac_destruct(SSL_HMAC * ctx);

c_proto HMAC_CTX * ssl_hmac_get0_HMAC_CTX(SSL_HMAC * ctx);

c_proto EVP_MAC_CTX * ssl_hmac_get0_EVP_MAC_CTX(SSL_HMAC * ctx);

c_proto int ssl_hmac_init(SSL_HMAC * ctx, void * key, size_t len, char * md);

c_proto int ssl_hmac_update(SSL_HMAC * ctx, const unsigned char * data, size_t len);

c_proto int ssl_hmac_final(SSL_HMAC * ctx, unsigned char * md, size_t * len, size_t max_size);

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

c_proto int dtls_has_unacked_key_update(SSL_CONNECTION * s);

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

c_fwd struct stack_st_SSL;

c_struct dtls_listener_st {
  struct ssl_st ssl;
  CRYPTO_MUTEX * mutex;
  DGRAM_DEMUX * demux;
  BIO * net_rbio;
  BIO * net_wbio;
  struct stack_st_SSL * incoming_connections;
  DGRAM_CONN_LOOKUP * pending_conns;
  DGRAM_CONN_LOOKUP * established_conns;
  _Atomic(int) listening;
  int fatal;
  unsigned int require_hvr_cookie : 1;
  unsigned int require_hrr_cookie : 1;
  unsigned int have_notifier : 1;
  int signalled_notifier;
  uint64_t notify_generation;
  unsigned int pending_input;
  OSSL_TIME (*now_cb)(void *);
  void * now_cb_arg;
  OSSL_TIME pending_timeout;
  size_t max_pending_conns;
  size_t max_dgram_size;
  CRYPTO_CONDVAR * notifier_cv;
  RIO_NOTIFIER notifier;
  size_t cur_blocking_waiters;
  unsigned int req_blocking_mode : 2;
};

c_typedef struct dtls_listener_st DTLS_LISTENER;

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

c_typedef struct cert_st CERT;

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

c_proto int ssl_get_new_session(SSL_CONNECTION * s, int session);

c_proto int ssl_get_prev_session(SSL_CONNECTION * s, CLIENTHELLO_MSG * hello);

c_proto SSL_SESSION * ssl_session_dup(const SSL_SESSION * src, int ticket);

c_proto void ossl_session_set0_peer(SSL_SESSION * sess, struct stack_st_X509 * peer_chain, EVP_PKEY * peer_rpk, long verify_result);

c_proto int ssl_cache_cipherlist(SSL_CONNECTION * s, PACKET * cipher_suites);

c_proto int ossl_bytes_to_cipher_list(SSL_CONNECTION * s, PACKET * cipher_suites, struct stack_st_SSL_CIPHER * * skp, struct stack_st_SSL_CIPHER * * scsvs, int fatal);

c_proto void ssl_update_cache(SSL_CONNECTION * s, int mode);

c_proto int ssl_verify_cert_chain(SSL_CONNECTION * s, struct stack_st_X509 * sk);

c_proto int ssl_verify_rpk(SSL_CONNECTION * s, EVP_PKEY * rpk);

c_proto int ssl_security(const SSL_CONNECTION * s, int op, int bits, int nid, void * other);

c_proto int ssl_x509err2alert(int type);

c_proto int ssl_fill_hello_random(SSL_CONNECTION * s, int server, unsigned char * field, size_t len, DOWNGRADE dgrd);

c_proto int ssl_generate_master_secret(SSL_CONNECTION * s, unsigned char * pms, size_t pmslen, int free_pms);

c_proto EVP_PKEY * ssl_generate_pkey(SSL_CONNECTION * s, EVP_PKEY * pm);

c_proto int ssl_derive(SSL_CONNECTION * s, EVP_PKEY * privkey, EVP_PKEY * pubkey, int genmaster);

c_proto EVP_PKEY * ssl_dh_to_pkey(DH * dh);

c_proto int ssl3_init_finished_mac(SSL_CONNECTION * s);

c_proto int ssl3_send_alert(SSL_CONNECTION * s, int level, int desc);

c_proto int ssl3_get_req_cert_type(SSL_CONNECTION * s, WPACKET * pkt);

c_proto unsigned long ssl3_output_cert_chain(SSL_CONNECTION * s, WPACKET * pkt, CERT_PKEY * cpk, int for_comp);

c_proto const SSL_CIPHER * ssl3_choose_cipher(SSL_CONNECTION * s, struct stack_st_SSL_CIPHER * clnt, struct stack_st_SSL_CIPHER * srvr);

c_proto int ssl3_digest_cached_records(SSL_CONNECTION * s, int keep);

c_proto int tls_setup_handshake(SSL_CONNECTION * s);

c_proto int ssl_allow_compression(SSL_CONNECTION * s);

c_proto int ssl_version_cmp(const SSL_CONNECTION * s, int versiona, int versionb);

c_proto int ssl_check_version_downgrade(SSL_CONNECTION * s);

c_proto int ssl_choose_server_version(SSL_CONNECTION * s, CLIENTHELLO_MSG * hello, DOWNGRADE * dgrd);

c_proto int ssl_get_min_max_version(const SSL_CONNECTION * s, int * min_version, int * max_version, int * real_max);

c_proto void dtls13_hellos_done(SSL_CONNECTION * s);

c_proto void dtls1_clear_sent_buffer(SSL_CONNECTION * s, int keep_unacked_msgs);

c_proto int dtls_raw_hello_verify_request(WPACKET * pkt, unsigned char * cookie, size_t cookie_len);

c_proto int ossl_dtls_listener_gen_cookie_cb(SSL * ssl, unsigned char * cookie, unsigned int * cookie_len);

c_proto int ossl_dtls_listener_verify_cookie_cb(SSL * ssl, const unsigned char * cookie, unsigned int cookie_len);

c_proto int tls13_store_handshake_traffic_hash(SSL_CONNECTION * s);

c_proto int tls13_store_server_finished_hash(SSL_CONNECTION * s);

c_proto int tls13_update_key(SSL_CONNECTION * s, int send);

c_proto int tls13_hkdf_expand(SSL_CONNECTION * s, const EVP_MD * md, const unsigned char * secret, const unsigned char * label, size_t labellen, const unsigned char * data, size_t datalen, unsigned char * out, size_t outlen, int fatal);

c_proto uint16_t tls1_shared_group(SSL_CONNECTION * s, int nmatch, int groups);

c_proto EVP_PKEY * ssl_generate_pkey_group(SSL_CONNECTION * s, uint16_t id);

c_proto int tls1_set_server_sigalgs(SSL_CONNECTION * s);

c_proto EVP_PKEY * ssl_get_auto_dh(SSL_CONNECTION * s);

c_proto int tls_choose_sigalg(SSL_CONNECTION * s, int fatalerrs);

c_proto int tls12_copy_sigalgs(SSL_CONNECTION * s, WPACKET * pkt, const uint16_t * psig, size_t psiglen);

c_proto int tls1_lookup_md(SSL_CTX * ctx, const SIGALG_LOOKUP * lu, const EVP_MD * * pmd);

c_proto size_t tls12_get_psigalgs(SSL_CONNECTION * s, int sent, const uint16_t * * psigs);

c_proto int ssl_handshake_hash(SSL_CONNECTION * s, unsigned char * out, size_t outlen, size_t * hashlen);

c_proto const EVP_MD * ssl_handshake_md(SSL_CONNECTION * s);

c_proto int srp_generate_server_master_secret(SSL_CONNECTION * s);

c_proto int send_certificate_request(SSL_CONNECTION * s);

c_proto OCSP_RESPONSE * ossl_get_ocsp_response(SSL_CONNECTION * s, int chainidx);

c_proto int ssl_srp_server_param_with_username_intern(SSL_CONNECTION * s, int * ad);

c_proto void ssl_session_calculate_timeout(SSL_SESSION * ss);

c_global extern const unsigned char hrrrandom[];

c_typedef enum { MSG_PROCESS_ERROR, MSG_PROCESS_FINISHED_READING, MSG_PROCESS_CONTINUE_PROCESSING, MSG_PROCESS_CONTINUE_READING } MSG_PROCESS_RETURN;

c_typedef CON_FUNC_RETURN (*confunc_f)(SSL_CONNECTION *, WPACKET *);

c_proto int create_synthetic_message_hash(SSL_CONNECTION * s, const unsigned char * hashval, size_t hashlen, const unsigned char * hrr, size_t hrrlen);

c_proto const struct stack_st_X509_NAME * get_ca_names(SSL_CONNECTION * s);

c_proto int construct_ca_names(SSL_CONNECTION * s, const struct stack_st_X509_NAME * ca_sk, WPACKET * pkt);

c_proto size_t construct_key_exchange_tbs(SSL_CONNECTION * s, unsigned char * * ptbs, const void * param, size_t paramlen);

c_proto int dtls13_server_waiting_for_client_flight(OSSL_HANDSHAKE_STATE state);

c_proto MSG_PROCESS_RETURN tls_process_change_cipher_spec(SSL_CONNECTION * s, PACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_finished(SSL_CONNECTION * s, PACKET * pkt);

c_proto CON_FUNC_RETURN tls_construct_change_cipher_spec(SSL_CONNECTION * s, WPACKET * pkt);

c_proto CON_FUNC_RETURN dtls_construct_change_cipher_spec(SSL_CONNECTION * s, WPACKET * pkt);

c_proto CON_FUNC_RETURN dtls_construct_ack(SSL_CONNECTION * s, WPACKET * pkt);

c_proto CON_FUNC_RETURN tls_construct_finished(SSL_CONNECTION * s, WPACKET * pkt);

c_proto CON_FUNC_RETURN tls_construct_key_update(SSL_CONNECTION * s, WPACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_key_update(SSL_CONNECTION * s, PACKET * pkt);

c_proto WORK_STATE tls_finish_handshake(SSL_CONNECTION * s, WORK_STATE wst, int clearbufs, int stop);

c_proto CON_FUNC_RETURN tls_construct_cert_verify(SSL_CONNECTION * s, WPACKET * pkt);

c_proto int tls_construct_cert_status_body(SSL_CONNECTION * s, OCSP_RESPONSE * resp, WPACKET * pkt);

c_proto CON_FUNC_RETURN tls_construct_cert_status(SSL_CONNECTION * s, WPACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_client_rpk(SSL_CONNECTION * sc, PACKET * pkt);

c_proto unsigned long tls_output_rpk(SSL_CONNECTION * sc, WPACKET * pkt, CERT_PKEY * cpk);

c_proto int tls_process_rpk(SSL_CONNECTION * s, PACKET * pkt, EVP_PKEY * * peer_rpk);

c_proto MSG_PROCESS_RETURN dtls_process_ack(SSL_CONNECTION * s, PACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_client_hello(SSL_CONNECTION * s, PACKET * pkt);

c_proto WORK_STATE tls_post_process_client_hello(SSL_CONNECTION * s, WORK_STATE wst);

c_proto CON_FUNC_RETURN tls_construct_server_hello(SSL_CONNECTION * s, WPACKET * pkt);

c_proto CON_FUNC_RETURN dtls_construct_hello_verify_request(SSL_CONNECTION * s, WPACKET * pkt);

c_proto CON_FUNC_RETURN tls_construct_server_certificate(SSL_CONNECTION * s, WPACKET * pkt);

c_proto CON_FUNC_RETURN tls_construct_server_key_exchange(SSL_CONNECTION * s, WPACKET * pkt);

c_proto CON_FUNC_RETURN tls_construct_certificate_request(SSL_CONNECTION * s, WPACKET * pkt);

c_proto CON_FUNC_RETURN tls_construct_server_done(SSL_CONNECTION * s, WPACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_client_certificate(SSL_CONNECTION * s, PACKET * pkt);

c_proto WORK_STATE tls_post_process_client_certificate(SSL_CONNECTION * s, WORK_STATE wst);

c_proto MSG_PROCESS_RETURN tls_process_client_key_exchange(SSL_CONNECTION * s, PACKET * pkt);

c_proto WORK_STATE tls_post_process_client_key_exchange(SSL_CONNECTION * s, WORK_STATE wst);

c_proto MSG_PROCESS_RETURN tls_process_cert_verify(SSL_CONNECTION * s, PACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_next_proto(SSL_CONNECTION * s, PACKET * pkt);

c_proto CON_FUNC_RETURN tls_construct_new_session_ticket(SSL_CONNECTION * s, WPACKET * pkt);

c_proto MSG_PROCESS_RETURN tls_process_end_of_early_data(SSL_CONNECTION * s, PACKET * pkt);

c_proto int ossl_gost18_cke_cipher_nid(const SSL_CONNECTION * s);

c_proto int ossl_gost_ukm(const SSL_CONNECTION * s, unsigned char * dgst_buf);

c_proto int tls_collect_extensions(SSL_CONNECTION * s, PACKET * packet, unsigned int context, RAW_EXTENSION * * res, size_t * len, int init);

c_proto int tls_parse_extension(SSL_CONNECTION * s, TLSEXT_INDEX idx, int context, RAW_EXTENSION * exts, X509 * x, size_t chainidx);

c_proto int tls_parse_all_extensions(SSL_CONNECTION * s, int context, RAW_EXTENSION * exts, X509 * x, size_t chainidx, int fin);

c_proto int tls_construct_extensions(SSL_CONNECTION * s, WPACKET * pkt, unsigned int context, X509 * x, size_t chainidx);

c_proto int tls_handle_alpn(SSL_CONNECTION * s);

c_proto int tls13_restore_handshake_digest_for_pha(SSL_CONNECTION * s);

c_proto EVP_PKEY * tls_get_peer_pkey(const SSL_CONNECTION * sc);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_global extern const char *const OSSL_ASYM_CIPHER_PARAM_tls_client_version;

c_global extern const char *const OSSL_ASYM_CIPHER_PARAM_tls_negotiated_version;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_g;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_p;

c_global extern const char *const OSSL_PKEY_PARAM_pub_key;

c_struct ASN1_TEMPLATE_st {
  unsigned long flags;
  long tag;
  unsigned long offset;
  const char * field_name;
  ASN1_ITEM_EXP * item;
};

c_struct ASN1_ITEM_st {
  char itype;
  long utype;
  const ASN1_TEMPLATE * templates;
  long tcount;
  const void * funcs;
  long size;
  const char * sname;
};

c_struct ssl_comp_st {
  int id;
  const char * name;
  COMP_METHOD * method;
};

c_fwd struct ocsp_cert_id_st;

c_typedef struct ocsp_cert_id_st OCSP_CERTID;

c_fwd struct stack_st_OCSP_RESPID;

c_fwd struct ocsp_single_response_st;

c_typedef struct ocsp_single_response_st OCSP_SINGLERESP;

c_fwd struct ocsp_basic_response_st;

c_typedef struct ocsp_basic_response_st OCSP_BASICRESP;

c_proto int OCSP_response_status(OCSP_RESPONSE * resp);

c_proto OCSP_BASICRESP * OCSP_response_get1_basic(OCSP_RESPONSE * resp);

c_proto int OCSP_resp_count(OCSP_BASICRESP * bs);

c_proto OCSP_SINGLERESP * OCSP_resp_get0(OCSP_BASICRESP * bs, int idx);

c_proto int OCSP_id_get0_info(ASN1_OCTET_STRING * * piNameHash, ASN1_OBJECT * * pmd, ASN1_OCTET_STRING * * pikeyHash, ASN1_INTEGER * * pserial, OCSP_CERTID * cid);

c_proto const OCSP_CERTID * OCSP_SINGLERESP_get0_id(const OCSP_SINGLERESP * x);

c_proto extern void OCSP_BASICRESP_free(OCSP_BASICRESP * a);

c_proto extern int i2d_OCSP_RESPONSE(const OCSP_RESPONSE * a, unsigned char * * out);

c_typedef struct {
  ASN1_TYPE * kxBlob;
  ASN1_TYPE * opaqueBlob;
} GOST_KX_MESSAGE;

c_proto extern GOST_KX_MESSAGE * GOST_KX_MESSAGE_new(void);

c_proto extern void GOST_KX_MESSAGE_free(GOST_KX_MESSAGE * a);

c_proto extern GOST_KX_MESSAGE * d2i_GOST_KX_MESSAGE(GOST_KX_MESSAGE * * a, const unsigned char * * in, long len);

c_proto extern int i2d_GOST_KX_MESSAGE(const GOST_KX_MESSAGE * a, unsigned char * * out);

c_proto extern const ASN1_ITEM * GOST_KX_MESSAGE_it(void);

c_global static const ASN1_TEMPLATE GOST_KX_MESSAGE_seq_tt[2] = { { (0), (0), __builtin_offsetof(GOST_KX_MESSAGE, kxBlob), "kxBlob", (ASN1_ANY_it) }, { ((1)), (0), __builtin_offsetof(GOST_KX_MESSAGE, opaqueBlob), "opaqueBlob", (ASN1_ANY_it) } };

c_fn const ASN1_ITEM * GOST_KX_MESSAGE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, GOST_KX_MESSAGE_seq_tt, (sizeof((GOST_KX_MESSAGE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(GOST_KX_MESSAGE)), "GOST_KX_MESSAGE" };
  return &local_it;
}

c_fn GOST_KX_MESSAGE * d2i_GOST_KX_MESSAGE(GOST_KX_MESSAGE * * a, const unsigned char * * in, long len) {
  return (GOST_KX_MESSAGE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (GOST_KX_MESSAGE_it()));
}

c_fn int i2d_GOST_KX_MESSAGE(const GOST_KX_MESSAGE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (GOST_KX_MESSAGE_it()));
}

c_fn GOST_KX_MESSAGE * GOST_KX_MESSAGE_new(void) {
  return (GOST_KX_MESSAGE *)ASN1_item_new((GOST_KX_MESSAGE_it()));
}

c_fn void GOST_KX_MESSAGE_free(GOST_KX_MESSAGE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (GOST_KX_MESSAGE_it()));
}

c_proto static CON_FUNC_RETURN tls_construct_encrypted_extensions(SSL_CONNECTION * s, WPACKET * pkt);

c_fn static inline int received_client_cert(const SSL_CONNECTION * sc) {
  return sc->session->peer_rpk != ((void *)0) || sc->session->peer != ((void *)0);
}

c_fn static int ossl_statem_server13_read_transition(SSL_CONNECTION * s, int mt) {
  OSSL_STATEM * st = &s->statem;
  if (st->hand_state == TLS_ST_SR_ACK) {
    st->hand_state = st->pre_ack_hand_state;
    if (mt == -1)
      return 1;
  }
  if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && mt == 294 && s->hello_retry_request != SSL_HRR_PENDING && dtls13_server_waiting_for_client_flight(st->hand_state)) {
    st->pre_ack_hand_state = st->hand_state;
    st->hand_state = TLS_ST_SR_ACK;
    return 1;
  }
  switch (st->hand_state) {
  default:
    break;
  case TLS_ST_EARLY_DATA:
    if (s->hello_retry_request == SSL_HRR_PENDING) {
      if (mt == 1) {
        st->hand_state = TLS_ST_SR_CLNT_HELLO;
        return 1;
      }
      break;
    } else
      if (s->ext.early_data == 2 && !((((s)->s3.flags & 8192) != 0) || (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071))) {
        if (mt == 5) {
          st->hand_state = TLS_ST_SR_END_OF_EARLY_DATA;
          return 1;
        }
        break;
      } else
        if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && s->ext.early_data == 2) {
          s->early_data_state = SSL_EARLY_DATA_FINISHED_READING;
        }
  case TLS_ST_SR_END_OF_EARLY_DATA:
  case TLS_ST_SW_FINISHED:
    if (s->s3.tmp.cert_request) {
      if (mt == 11) {
        st->hand_state = TLS_ST_SR_CERT;
        return 1;
      }
    } else {
      if (mt == 20) {
        st->hand_state = TLS_ST_SR_FINISHED;
        return 1;
      }
    }
  break;
  case TLS_ST_SR_COMP_CERT:
  case TLS_ST_SR_CERT:
    if (mt == 294) {
      st->pre_ack_hand_state = st->hand_state;
      st->hand_state = TLS_ST_SR_ACK;
      return 1;
    }
  if (st->no_cert_verify || !received_client_cert(s)) {
    if (mt == 20) {
      st->hand_state = TLS_ST_SR_FINISHED;
      return 1;
    }
  } else {
    if (mt == 15) {
      st->hand_state = TLS_ST_SR_CERT_VRFY;
      return 1;
    }
  }
  break;
  case TLS_ST_SR_CERT_VRFY:
    if (mt == 294) {
      st->pre_ack_hand_state = st->hand_state;
      st->hand_state = TLS_ST_SR_ACK;
      return 1;
    }
  if (mt == 20) {
    st->hand_state = TLS_ST_SR_FINISHED;
    return 1;
  }
  break;
  case TLS_ST_SW_KEY_UPDATE:
  case TLS_ST_SW_SESSION_TICKET:
    if (mt == 294) {
      st->pre_ack_hand_state = st->hand_state;
      st->hand_state = TLS_ST_SR_ACK;
      return 1;
    }
  if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && st->hand_state == TLS_ST_SW_KEY_UPDATE) {
    if (s->post_handshake_auth == SSL_PHA_REQUESTED) {
      if (mt == 11) {
        st->hand_state = TLS_ST_SR_CERT;
        return 1;
      }
    }
    if (mt == 24) {
      st->hand_state = TLS_ST_SR_KEY_UPDATE;
      return 1;
    }
  }
  break;
  case TLS_ST_OK:
    if (s->early_data_state == SSL_EARLY_DATA_READING)
      break;
  if (s->post_handshake_auth == SSL_PHA_REQUESTED) {
    if (mt == 11) {
      st->hand_state = TLS_ST_SR_CERT;
      return 1;
    }
  }
  if (mt == 24 && !(((s)->s3.flags & 8192) != 0)) {
    st->hand_state = TLS_ST_SR_KEY_UPDATE;
    return 1;
  }
  if (mt == 294) {
    st->pre_ack_hand_state = st->hand_state;
    st->hand_state = TLS_ST_SR_ACK;
    return 1;
  }
  break;
  }
  return 0;
}

c_fn int ossl_statem_server_read_transition(SSL_CONNECTION * s, int mt) {
  OSSL_STATEM * st = &s->statem;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if (!ossl_statem_server13_read_transition(s, mt))
      goto err;
    return 1;
  }
  switch (st->hand_state) {
  default:
    break;
  case TLS_ST_BEFORE:
  case TLS_ST_OK:
  case DTLS_ST_SW_HELLO_VERIFY_REQUEST:
    if (mt == 1) {
      st->hand_state = TLS_ST_SR_CLNT_HELLO;
      return 1;
    }
  break;
  case TLS_ST_SW_SRVR_DONE:
    if (mt == 16) {
      if (!s->s3.tmp.cert_request) {
        st->hand_state = TLS_ST_SR_KEY_EXCH;
        return 1;
      }
    } else
      if (s->s3.tmp.cert_request) {
        if (mt == 11) {
          st->hand_state = TLS_ST_SR_CERT;
          return 1;
        }
      }
  break;
  case TLS_ST_SR_CERT:
    if (mt == 16) {
      st->hand_state = TLS_ST_SR_KEY_EXCH;
      return 1;
    }
  break;
  case TLS_ST_SR_KEY_EXCH:
    if (!received_client_cert(s) || st->no_cert_verify) {
      if (mt == 257) {
        st->hand_state = TLS_ST_SR_CHANGE;
        return 1;
      }
    } else {
      if (mt == 15) {
        st->hand_state = TLS_ST_SR_CERT_VRFY;
        return 1;
      }
    }
  break;
  case TLS_ST_SR_CERT_VRFY:
    if (mt == 257) {
      st->hand_state = TLS_ST_SR_CHANGE;
      return 1;
    }
  break;
  case TLS_ST_SR_CHANGE:
    if (s->s3.npn_seen) {
      if (mt == 67) {
        st->hand_state = TLS_ST_SR_NEXT_PROTO;
        return 1;
      }
    } else {
      if (mt == 20) {
        st->hand_state = TLS_ST_SR_FINISHED;
        return 1;
      }
    }
  break;
  case TLS_ST_SR_NEXT_PROTO:
    if (mt == 20) {
      st->hand_state = TLS_ST_SR_FINISHED;
      return 1;
    }
  break;
  case TLS_ST_SW_FINISHED:
    if (mt == 257) {
      st->hand_state = TLS_ST_SR_CHANGE;
      return 1;
    }
  break;
  }
  err:
  (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 408, __func__), ossl_statem_fatal)((s), (10), (244), ((void *)0));
  return 0;
}

c_fn static int send_server_key_exchange(SSL_CONNECTION * s) {
  unsigned long alg_k = s->s3.tmp.new_cipher->algorithm_mkey;
  if (alg_k & (2U | 4U) || ((alg_k & (8U | 64U)) && s->cert->psk_identity_hint) || (alg_k & ((8U | 64U | 128U | 256U) & (256U | 128U))) || (alg_k & 32U)) {
    return 1;
  }
  return 0;
}

c_fn static int get_compressed_certificate_alg(SSL_CONNECTION * sc) {
  return 0;
}

c_fn int send_certificate_request(SSL_CONNECTION * s) {
  if (s->verify_mode & 1 && (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) || !(s->verify_mode & 8) || s->post_handshake_auth == SSL_PHA_REQUEST_PENDING) && (s->certreqs_sent < 1 || !(s->verify_mode & 4)) && (!(s->s3.tmp.new_cipher->algorithm_auth & 4U) || (s->verify_mode & 2)) && !(s->s3.tmp.new_cipher->algorithm_auth & 64U) && !(s->s3.tmp.new_cipher->algorithm_auth & 16U)) {
    return 1;
  }
  return 0;
}

c_fn OCSP_RESPONSE * ossl_get_ocsp_response(SSL_CONNECTION * s, int chainidx) {
  OCSP_RESPONSE * resp = ((void *)0);
  int i = 0;
  int num = 0;
  unsigned int len;
  X509 * x = ((void *)0);
  struct stack_st_X509 * chain_certs = ((void *)0);
  SSL * ssl = (&(s)->ssl);
  OCSP_BASICRESP * bs = ((void *)0);
  OCSP_SINGLERESP * sr = ((void *)0);
  OCSP_CERTID * cid = ((void *)0);
  OCSP_CERTID * sr_cert_id = ((void *)0);
  ASN1_OBJECT * cert_id_md_oid;
  char cert_id_md_txt[50];
  EVP_MD * cert_id_md;
  ASN1_INTEGER * respSerial;
  ASN1_OCTET_STRING * respIssuerNameHash = ((void *)0);
  ASN1_OCTET_STRING * certIssuerNameHash = ((void *)0);
  const X509_NAME * certIssuerName;
  unsigned char md[64];
  const ASN1_INTEGER * certSerial;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  SSL_ctrl(ssl, 115, 0, &chain_certs);
  if (chainidx == 0)
    x = SSL_get_certificate(ssl);
  else
    x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain_certs), (chainidx - 1)));
  if (x == ((void *)0))
    return ((void *)0);
  if (X509_self_signed(x, 0))
    return ((void *)0);
  if ((resp = sk_OCSP_RESPONSE_value(s->ext.ocsp.resp_ex, chainidx)) != ((void *)0)) {
    if (OCSP_response_status(resp) == 0) {
      ERR_set_mark();
      bs = OCSP_response_get1_basic(resp);
      if (bs != ((void *)0) && (sr = OCSP_resp_get0(bs, 0)) != ((void *)0)) {
        cid = (OCSP_CERTID *)OCSP_SINGLERESP_get0_id(sr);
        OCSP_id_get0_info(&respIssuerNameHash, &cert_id_md_oid, ((void *)0), &respSerial, cid);
        if (cert_id_md_oid != ((void *)0)) {
          OBJ_obj2txt(cert_id_md_txt, (sizeof((cert_id_md_txt))), cert_id_md_oid, 0);
          cert_id_md = EVP_MD_fetch(sctx->libctx, cert_id_md_txt, sctx->propq);
        } else {
          cert_id_md = EVP_MD_fetch(sctx->libctx, "SHA1", sctx->propq);
        }
        if (cert_id_md == ((void *)0)) {
          OCSP_BASICRESP_free(bs);
          ERR_clear_last_mark();
          return ((void *)0);
        }
        certSerial = X509_get0_serialNumber(x);
        certIssuerName = X509_get_issuer_name(x);
        certIssuerNameHash = ASN1_OCTET_STRING_new();
        if (!X509_NAME_digest(certIssuerName, cert_id_md, md, &len) || !(ASN1_OCTET_STRING_set(certIssuerNameHash, md, len))) {
          ASN1_OCTET_STRING_free(certIssuerNameHash);
          OCSP_BASICRESP_free(bs);
          EVP_MD_free(cert_id_md);
          ERR_clear_last_mark();
          return ((void *)0);
        }
        num = OCSP_resp_count(bs);
        for (i = 0; i < num; i++) {
          sr = OCSP_resp_get0(bs, i);
          sr_cert_id = (OCSP_CERTID *)OCSP_SINGLERESP_get0_id(sr);
          OCSP_id_get0_info(&respIssuerNameHash, ((void *)0), ((void *)0), &respSerial, sr_cert_id);
          if (!ASN1_INTEGER_cmp(certSerial, respSerial) && !ASN1_OCTET_STRING_cmp(certIssuerNameHash, respIssuerNameHash))
            break;
        }
        ASN1_OCTET_STRING_free(certIssuerNameHash);
        OCSP_BASICRESP_free(bs);
        EVP_MD_free(cert_id_md);
        if (i == num)
          resp = ((void *)0);
      } else {
        OCSP_BASICRESP_free(bs);
      }
      ERR_pop_to_mark();
    }
  }
  return resp;
}

c_fn static int do_compressed_cert(SSL_CONNECTION * sc) {
  return sc->ext.server_cert_type == 0 && get_compressed_certificate_alg(sc) != 0;
}

c_fn static WRITE_TRAN ossl_statem_server13_write_transition(SSL_CONNECTION * s) {
  OSSL_HANDSHAKE_STATE next_state;
  OSSL_STATEM * st = &s->statem;
  if (st->ack_for_retransmit && st->hand_state != TLS_ST_SW_ACK) {
    st->deferred_ack_state = st->hand_state;
    st->hand_state = TLS_ST_SW_ACK;
    return WRITE_TRAN_CONTINUE;
  }
  if (st->deferred_key_update_state != TLS_ST_BEFORE && (st->deferred_key_update_state == TLS_ST_SW_SESSION_TICKET ? !s->d1->key_update_write_pending : !dtls_has_unacked_key_update(s))) {
    st->deferred_ack_state = st->deferred_key_update_state;
    st->deferred_key_update_state = TLS_ST_BEFORE;
    st->hand_state = TLS_ST_SW_ACK;
    return WRITE_TRAN_CONTINUE;
  }
  switch (st->hand_state) {
  default:
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 730, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return WRITE_TRAN_ERROR;
  case TLS_ST_OK:
    if (s->key_update != -1) {
      st->hand_state = TLS_ST_SW_KEY_UPDATE;
      if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && s->d1->key_update_write_pending)
        return WRITE_TRAN_FINISHED;
      return WRITE_TRAN_CONTINUE;
    }
  if (s->post_handshake_auth == SSL_PHA_REQUEST_PENDING) {
    st->hand_state = TLS_ST_SW_CERT_REQ;
    return WRITE_TRAN_CONTINUE;
  }
  if (s->ext.extra_tickets_expected > 0) {
    st->hand_state = TLS_ST_SW_SESSION_TICKET;
    return WRITE_TRAN_CONTINUE;
  }
  return WRITE_TRAN_FINISHED;
  case TLS_ST_SR_CLNT_HELLO:
    st->hand_state = TLS_ST_SW_SRVR_HELLO;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_SW_SRVR_HELLO:
    if (((s->options & ((uint64_t)1 << (uint64_t)20)) != 0 && !((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) && s->hello_retry_request != SSL_HRR_COMPLETE)
      st->hand_state = TLS_ST_SW_CHANGE;
    else
      if (s->hello_retry_request == SSL_HRR_PENDING)
        st->hand_state = TLS_ST_EARLY_DATA;
      else
        st->hand_state = TLS_ST_SW_ENCRYPTED_EXTENSIONS;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_SW_CHANGE:
    if (s->hello_retry_request == SSL_HRR_PENDING)
      st->hand_state = TLS_ST_EARLY_DATA;
    else
      st->hand_state = TLS_ST_SW_ENCRYPTED_EXTENSIONS;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_SW_ENCRYPTED_EXTENSIONS:
    if (s->hit)
      st->hand_state = TLS_ST_SW_FINISHED;
    else
      if (send_certificate_request(s))
        st->hand_state = TLS_ST_SW_CERT_REQ;
      else
        if (do_compressed_cert(s))
          st->hand_state = TLS_ST_SW_COMP_CERT;
        else
          st->hand_state = TLS_ST_SW_CERT;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_SW_CERT_REQ:
    if (s->post_handshake_auth == SSL_PHA_REQUEST_PENDING) {
      s->post_handshake_auth = SSL_PHA_REQUESTED;
      st->hand_state = TLS_ST_OK;
    } else
      if (do_compressed_cert(s)) {
        st->hand_state = TLS_ST_SW_COMP_CERT;
      } else {
        st->hand_state = TLS_ST_SW_CERT;
      }
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_SW_COMP_CERT:
  case TLS_ST_SW_CERT:
    st->hand_state = TLS_ST_SW_CERT_VRFY;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_SW_CERT_VRFY:
    st->hand_state = TLS_ST_SW_FINISHED;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_SW_FINISHED:
    st->hand_state = TLS_ST_EARLY_DATA;
  s->ts_msg_write = ossl_time_now();
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_EARLY_DATA:
    return WRITE_TRAN_FINISHED;
  case TLS_ST_SR_FINISHED:
    s->ts_msg_read = ossl_time_now();
  if (s->post_handshake_auth == SSL_PHA_REQUESTED) {
    s->post_handshake_auth = SSL_PHA_EXT_RECEIVED;
  } else
    if (!s->ext.ticket_expected) {
      if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071)) {
        st->deferred_ack_state = TLS_ST_OK;
        if (dtls_has_unacked_key_update(s)) {
          st->deferred_key_update_state = TLS_ST_OK;
          st->hand_state = TLS_ST_SW_KEY_UPDATE;
          return WRITE_TRAN_FINISHED;
        }
        st->hand_state = TLS_ST_SW_ACK;
      } else {
        st->hand_state = TLS_ST_OK;
      }
      return WRITE_TRAN_CONTINUE;
    }
  if (s->num_tickets <= s->sent_tickets || ((s->options & ((uint64_t)1 << (uint64_t)14)) != 0 && (((s)->ssl.ctx)->session_cache_mode & 2) == 0) || s->ext.psk_kex_mode == 0 || ((s->verify_mode & 1) != 0 && s->sid_ctx_length == 0))
    next_state = TLS_ST_OK;
  else
    next_state = TLS_ST_SW_SESSION_TICKET;
  if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071)) {
    st->deferred_ack_state = next_state;
    if (next_state == TLS_ST_SW_SESSION_TICKET ? s->d1->key_update_write_pending != 0 : dtls_has_unacked_key_update(s)) {
      st->deferred_key_update_state = next_state;
      st->hand_state = TLS_ST_SW_KEY_UPDATE;
      return WRITE_TRAN_FINISHED;
    }
    st->hand_state = TLS_ST_SW_ACK;
  } else {
    st->hand_state = next_state;
  }
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_SR_KEY_UPDATE:
    if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071)) {
      st->deferred_ack_state = s->d1->key_update_write_pending ? TLS_ST_SW_KEY_UPDATE : TLS_ST_OK;
      st->hand_state = TLS_ST_SW_ACK;
      return WRITE_TRAN_CONTINUE;
    }
  case TLS_ST_SW_KEY_UPDATE:
    if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && s->d1->key_update_write_pending)
      return WRITE_TRAN_FINISHED;
  st->hand_state = TLS_ST_OK;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_SW_SESSION_TICKET:
    if ((((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0) || s->ext.extra_tickets_expected <= 0) && (s->hit || s->num_tickets <= s->sent_tickets)) {
      st->hand_state = TLS_ST_OK;
    }
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_SR_ACK:
    if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && dtls_any_sent_messages_are_missing_acknowledge(s)) {
      return WRITE_TRAN_FINISHED;
    }
  st->hand_state = TLS_ST_OK;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_SW_ACK:
    st->hand_state = st->deferred_ack_state;
  if (st->ack_for_retransmit) {
    st->ack_for_retransmit = 0;
    return WRITE_TRAN_FINISHED;
  }
  if (st->hand_state == TLS_ST_SW_KEY_UPDATE) {
    return WRITE_TRAN_FINISHED;
  }
  return WRITE_TRAN_CONTINUE;
  }
}

c_fn WRITE_TRAN ossl_statem_server_write_transition(SSL_CONNECTION * s) {
  OSSL_STATEM * st = &s->statem;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)))
    return ossl_statem_server13_write_transition(s);
  switch (st->hand_state) {
  default:
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 1051, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return WRITE_TRAN_ERROR;
  case TLS_ST_OK:
    if (st->request_state == TLS_ST_SW_HELLO_REQ) {
      st->hand_state = TLS_ST_SW_HELLO_REQ;
      st->request_state = TLS_ST_BEFORE;
      return WRITE_TRAN_CONTINUE;
    }
  if (!tls_setup_handshake(s)) {
    return WRITE_TRAN_ERROR;
  }
  case TLS_ST_BEFORE:
    return WRITE_TRAN_FINISHED;
  case TLS_ST_SW_HELLO_REQ:
    st->hand_state = TLS_ST_OK;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_SR_CLNT_HELLO:
    if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && !(((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && !s->d1->cookie_verified && (SSL_get_options((&(s)->ssl)) & ((uint64_t)1 << (uint64_t)13))) {
      st->hand_state = DTLS_ST_SW_HELLO_VERIFY_REQUEST;
    } else
      if (s->renegotiate == 0 && !((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0)) {
        st->hand_state = TLS_ST_OK;
        return WRITE_TRAN_CONTINUE;
      } else {
        st->hand_state = TLS_ST_SW_SRVR_HELLO;
      }
  return WRITE_TRAN_CONTINUE;
  case DTLS_ST_SW_HELLO_VERIFY_REQUEST:
    return WRITE_TRAN_FINISHED;
  case TLS_ST_SW_SRVR_HELLO:
    if (s->hit) {
      if (s->ext.ticket_expected)
        st->hand_state = TLS_ST_SW_SESSION_TICKET;
      else
        st->hand_state = TLS_ST_SW_CHANGE;
    } else {
      if (!(s->s3.tmp.new_cipher->algorithm_auth & (4U | 64U | 16U))) {
        st->hand_state = TLS_ST_SW_CERT;
      } else
        if (send_server_key_exchange(s)) {
          st->hand_state = TLS_ST_SW_KEY_EXCH;
        } else
          if (send_certificate_request(s)) {
            st->hand_state = TLS_ST_SW_CERT_REQ;
          } else {
            st->hand_state = TLS_ST_SW_SRVR_DONE;
          }
    }
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_SW_CERT:
    if (s->ext.status_expected) {
      st->hand_state = TLS_ST_SW_CERT_STATUS;
      return WRITE_TRAN_CONTINUE;
    }
  case TLS_ST_SW_CERT_STATUS:
    if (send_server_key_exchange(s)) {
      st->hand_state = TLS_ST_SW_KEY_EXCH;
      return WRITE_TRAN_CONTINUE;
    }
  case TLS_ST_SW_KEY_EXCH:
    if (send_certificate_request(s)) {
      st->hand_state = TLS_ST_SW_CERT_REQ;
      return WRITE_TRAN_CONTINUE;
    }
  case TLS_ST_SW_CERT_REQ:
    st->hand_state = TLS_ST_SW_SRVR_DONE;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_SW_SRVR_DONE:
    s->ts_msg_write = ossl_time_now();
  return WRITE_TRAN_FINISHED;
  case TLS_ST_SR_FINISHED:
    s->ts_msg_read = ossl_time_now();
  if (s->hit) {
    st->hand_state = TLS_ST_OK;
    return WRITE_TRAN_CONTINUE;
  } else
    if (s->ext.ticket_expected) {
      st->hand_state = TLS_ST_SW_SESSION_TICKET;
    } else {
      st->hand_state = TLS_ST_SW_CHANGE;
    }
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_SW_SESSION_TICKET:
    st->hand_state = TLS_ST_SW_CHANGE;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_SW_CHANGE:
    st->hand_state = TLS_ST_SW_FINISHED;
  return WRITE_TRAN_CONTINUE;
  case TLS_ST_SW_FINISHED:
    if (s->hit) {
      return WRITE_TRAN_FINISHED;
    }
  st->hand_state = TLS_ST_OK;
  return WRITE_TRAN_CONTINUE;
  }
}

c_fn static int ossl_statem_dtls_server13_use_timer(SSL_CONNECTION * s) {
  OSSL_STATEM * st = &s->statem;
  switch (st->hand_state) {
  default:
    break;
  case TLS_ST_SW_ACK:
  case TLS_ST_OK:
    return 0;
  }
  return 1;
}

c_fn int ossl_statem_dtls_server_use_timer(SSL_CONNECTION * s) {
  OSSL_STATEM * st = &s->statem;
  if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071))
    return ossl_statem_dtls_server13_use_timer(s);
  switch (st->hand_state) {
  default:
    break;
  case TLS_ST_SW_SESSION_TICKET:
    st->use_timer = 0;
  break;
  case TLS_ST_SW_CHANGE:
    st->use_timer = 0;
  break;
  case DTLS_ST_SW_HELLO_VERIFY_REQUEST:
    st->use_timer = 0;
  break;
  case TLS_ST_SW_SRVR_HELLO:
    st->use_timer = 1;
  break;
  }
  return st->use_timer;
}

c_fn WORK_STATE ossl_statem_server_pre_work(SSL_CONNECTION * s, WORK_STATE wst) {
  OSSL_STATEM * st = &s->statem;
  SSL * ssl = (&(s)->ssl);
  switch (st->hand_state) {
  default:
    break;
  case TLS_ST_SW_HELLO_REQ:
  case DTLS_ST_SW_HELLO_VERIFY_REQUEST:
    s->shutdown = 0;
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8))
    dtls1_clear_sent_buffer(s, 0);
  break;
  case TLS_ST_SW_SRVR_DONE:
    return WORK_FINISHED_CONTINUE;
  case TLS_ST_SW_SESSION_TICKET:
    if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && s->sent_tickets == 0 && s->ext.extra_tickets_expected == 0) {
      return tls_finish_handshake(s, wst, 0, 0);
    }
  break;
  case TLS_ST_SW_CHANGE:
    if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)))
      break;
  if (s->session->cipher == ((void *)0)) {
    s->session->cipher = s->s3.tmp.new_cipher;
  } else
    if (s->session->cipher != s->s3.tmp.new_cipher) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 1288, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return WORK_ERROR;
    }
  if (!ssl->method->ssl3_enc->setup_key_block(s)) {
    return WORK_ERROR;
  }
  return WORK_FINISHED_CONTINUE;
  case TLS_ST_EARLY_DATA:
    if (s->early_data_state != SSL_EARLY_DATA_ACCEPTING && (s->s3.flags & 2048) == 0)
      return WORK_FINISHED_CONTINUE;
  if ((((s)->s3.flags & 8192) != 0) && s->ext.early_data == 2 && s->early_data_state != SSL_EARLY_DATA_FINISHED_READING) {
    s->early_data_state = SSL_EARLY_DATA_FINISHED_READING;
    if (!ssl->method->ssl3_enc->change_cipher_state(s, 128 | (32 | 1))) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 1310, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return WORK_ERROR;
    }
    return WORK_FINISHED_SWAP;
  }
  case TLS_ST_OK:
    if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) && dtls1_has_buffered_ready_message(s))
      return WORK_FINISHED_SWAP;
  return tls_finish_handshake(s, wst, 1, 1);
  }
  return WORK_FINISHED_CONTINUE;
}

c_fn static inline int conn_is_closed(void) {
  switch ((*__errno_location())) {
  case 32:
    return 1;
  case 104:
    return 1;
  default:
    return 0;
  }
}

c_fn WORK_STATE ossl_statem_server_post_work(SSL_CONNECTION * s, WORK_STATE wst) {
  OSSL_STATEM * st = &s->statem;
  SSL * ssl = (&(s)->ssl);
  s->init_num = 0;
  switch (st->hand_state) {
  default:
    break;
  case TLS_ST_SW_HELLO_REQ:
    if (statem_flush(s) != 1)
      return WORK_MORE_A;
  if (!ssl3_init_finished_mac(s)) {
    return WORK_ERROR;
  }
  break;
  case DTLS_ST_SW_HELLO_VERIFY_REQUEST:
    if (statem_flush(s) != 1)
      return WORK_MORE_A;
  if (s->version != 256 && !ssl3_init_finished_mac(s)) {
    return WORK_ERROR;
  }
  s->first_packet = 1;
  break;
  case TLS_ST_SW_SRVR_HELLO:
    if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && s->hello_retry_request == SSL_HRR_PENDING) {
      if (!((s->options & ((uint64_t)1 << (uint64_t)20)) != 0 && !((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) && statem_flush(s) != 1)
        return WORK_MORE_A;
      break;
    }
  if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) || (((s->options & ((uint64_t)1 << (uint64_t)20)) != 0 && !((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) && s->hello_retry_request != SSL_HRR_COMPLETE))
    break;
  case TLS_ST_SW_CHANGE:
    if (s->hello_retry_request == SSL_HRR_PENDING) {
      if (!statem_flush(s))
        return WORK_MORE_A;
      break;
    }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if (!ssl->method->ssl3_enc->setup_key_block(s) || !tls13_store_handshake_traffic_hash(s) || !ssl->method->ssl3_enc->change_cipher_state(s, 128 | (32 | 2))) {
      return WORK_ERROR;
    }
    if ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071)) {
      dtls13_hellos_done(s);
    } else
      if (s->ext.early_data != 2 && !ssl->method->ssl3_enc->change_cipher_state(s, 128 | (32 | 1))) {
        return WORK_ERROR;
      }
    if (s->rlayer.rrlmethod->set_plain_alerts != ((void *)0))
      s->rlayer.rrlmethod->set_plain_alerts(s->rlayer.rrl, 1);
    break;
  }
  if (!ssl->method->ssl3_enc->change_cipher_state(s, (32 | 2))) {
    return WORK_ERROR;
  }
  break;
  case TLS_ST_SW_SRVR_DONE:
    if (statem_flush(s) != 1)
      return WORK_MORE_A;
  break;
  case TLS_ST_SW_FINISHED:
    if (statem_flush(s) != 1)
      return WORK_MORE_A;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    size_t dummy;
    if (!ssl->method->ssl3_enc->generate_master_secret(s, s->master_secret, s->handshake_secret, 0, &dummy) || !tls13_store_server_finished_hash(s) || !ssl->method->ssl3_enc->change_cipher_state(s, 256 | (32 | 2)))
      return WORK_ERROR;
  }
  break;
  case TLS_ST_SW_CERT_REQ:
    if (s->post_handshake_auth == SSL_PHA_REQUEST_PENDING) {
      if (statem_flush(s) != 1)
        return WORK_MORE_A;
    } else {
      if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) || (s->options & ((uint64_t)1 << (uint64_t)32)) != 0)
        s->ext.compress_certificate_from_peer[0] = 0;
    }
  break;
  case TLS_ST_SW_ENCRYPTED_EXTENSIONS:
    if (!s->hit && !send_certificate_request(s)) {
      if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) || (s->options & ((uint64_t)1 << (uint64_t)32)) != 0)
        s->ext.compress_certificate_from_peer[0] = 0;
    }
  break;
  case TLS_ST_SW_KEY_UPDATE:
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
  case TLS_ST_SW_SESSION_TICKET:
    (*__errno_location()) = 0;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && statem_flush(s) != 1) {
    if (SSL_get_error(ssl, 0) == 5 && conn_is_closed()) {
      s->rwstate = 1;
      break;
    }
    return WORK_MORE_A;
  }
  ERR_clear_last_mark();
  break;
  case TLS_ST_SW_ACK:
    if (statem_flush(s) != 1)
      return WORK_MORE_A;
  break;
  }
  return WORK_FINISHED_CONTINUE;
}

c_fn int ossl_statem_server_construct_message(SSL_CONNECTION * s, confunc_f * confunc, int * mt) {
  OSSL_STATEM * st = &s->statem;
  switch (st->hand_state) {
  default:
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 1611, __func__), ossl_statem_fatal)((s), (80), (236), ((void *)0));
  return 0;
  case TLS_ST_SW_CHANGE:
    if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8))
      *confunc = dtls_construct_change_cipher_spec;
    else
      *confunc = tls_construct_change_cipher_spec;
  *mt = 257;
  break;
  case DTLS_ST_SW_HELLO_VERIFY_REQUEST:
    *confunc = dtls_construct_hello_verify_request;
  *mt = 3;
  break;
  case TLS_ST_SW_HELLO_REQ:
    *confunc = ((void *)0);
  *mt = 0;
  break;
  case TLS_ST_SW_SRVR_HELLO:
    *confunc = tls_construct_server_hello;
  *mt = 2;
  break;
  case TLS_ST_SW_CERT:
    *confunc = tls_construct_server_certificate;
  *mt = 11;
  break;
  case TLS_ST_SW_CERT_VRFY:
    *confunc = tls_construct_cert_verify;
  *mt = 15;
  break;
  case TLS_ST_SW_KEY_EXCH:
    *confunc = tls_construct_server_key_exchange;
  *mt = 12;
  break;
  case TLS_ST_SW_CERT_REQ:
    *confunc = tls_construct_certificate_request;
  *mt = 13;
  break;
  case TLS_ST_SW_SRVR_DONE:
    *confunc = tls_construct_server_done;
  *mt = 14;
  break;
  case TLS_ST_SW_SESSION_TICKET:
    *confunc = tls_construct_new_session_ticket;
  *mt = 4;
  break;
  case TLS_ST_SW_CERT_STATUS:
    *confunc = tls_construct_cert_status;
  *mt = 22;
  break;
  case TLS_ST_SW_FINISHED:
    *confunc = tls_construct_finished;
  *mt = 20;
  break;
  case TLS_ST_EARLY_DATA:
    *confunc = ((void *)0);
  *mt = -1;
  break;
  case TLS_ST_SW_ENCRYPTED_EXTENSIONS:
    *confunc = tls_construct_encrypted_extensions;
  *mt = 8;
  break;
  case TLS_ST_SW_KEY_UPDATE:
    *confunc = tls_construct_key_update;
  *mt = 24;
  break;
  case TLS_ST_SW_ACK:
    *confunc = dtls_construct_ack;
  *mt = 294;
  break;
  }
  return 1;
}

c_fn size_t ossl_statem_server_max_message_size(SSL_CONNECTION * s) {
  OSSL_STATEM * st = &s->statem;
  switch (st->hand_state) {
  default:
    return 0;
  case TLS_ST_SR_CLNT_HELLO:
    return 131396;
  case TLS_ST_SR_END_OF_EARLY_DATA:
    return 0;
  case TLS_ST_SR_COMP_CERT:
  case TLS_ST_SR_CERT:
    return s->max_cert_list;
  case TLS_ST_SR_KEY_EXCH:
    return 2048;
  case TLS_ST_SR_CERT_VRFY:
    return 65539;
  case TLS_ST_SR_NEXT_PROTO:
    return 514;
  case TLS_ST_SR_CHANGE:
    return 1;
  case TLS_ST_SR_FINISHED:
    return 64;
  case TLS_ST_SR_KEY_UPDATE:
    return 1;
  case TLS_ST_SR_ACK:
    return 65538;
  }
}

c_fn MSG_PROCESS_RETURN ossl_statem_server_process_message(SSL_CONNECTION * s, PACKET * pkt) {
  OSSL_STATEM * st = &s->statem;
  switch (st->hand_state) {
  default:
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 1788, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return MSG_PROCESS_ERROR;
  case TLS_ST_SR_CLNT_HELLO:
    return tls_process_client_hello(s, pkt);
  case TLS_ST_SR_END_OF_EARLY_DATA:
    return tls_process_end_of_early_data(s, pkt);
  case TLS_ST_SR_CERT:
    return tls_process_client_certificate(s, pkt);
  case TLS_ST_SR_KEY_EXCH:
    return tls_process_client_key_exchange(s, pkt);
  case TLS_ST_SR_CERT_VRFY:
    return tls_process_cert_verify(s, pkt);
  case TLS_ST_SR_NEXT_PROTO:
    return tls_process_next_proto(s, pkt);
  case TLS_ST_SR_CHANGE:
    return tls_process_change_cipher_spec(s, pkt);
  case TLS_ST_SR_FINISHED:
    return tls_process_finished(s, pkt);
  case TLS_ST_SR_KEY_UPDATE:
    return tls_process_key_update(s, pkt);
  case TLS_ST_SR_ACK:
    return dtls_process_ack(s, pkt);
  }
}

c_fn WORK_STATE ossl_statem_server_post_process_message(SSL_CONNECTION * s, WORK_STATE wst) {
  OSSL_STATEM * st = &s->statem;
  switch (st->hand_state) {
  default:
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 1842, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return WORK_ERROR;
  case TLS_ST_SR_CLNT_HELLO:
    return tls_post_process_client_hello(s, wst);
  case TLS_ST_SR_CERT:
    return tls_post_process_client_certificate(s, wst);
  case TLS_ST_SR_KEY_EXCH:
    return tls_post_process_client_key_exchange(s, wst);
  }
}

c_fn static int ssl_check_srp_ext_ClientHello(SSL_CONNECTION * s) {
  int ret;
  int al = 112;
  if ((s->s3.tmp.new_cipher->algorithm_mkey & 32U) && (s->srp_ctx.TLS_ext_srp_username_callback != ((void *)0))) {
    if (s->srp_ctx.login == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 1873, __func__), ossl_statem_fatal)((s), (115), (223), ((void *)0));
      return -1;
    } else {
      ret = ssl_srp_server_param_with_username_intern(s, &al);
      if (ret < 0)
        return 0;
      if (ret == 2) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 1883, __func__), ossl_statem_fatal)((s), (al), (al == 115 ? 223 : 226), ((void *)0));
        return -1;
      }
    }
  }
  return 1;
}

c_fn int dtls_raw_hello_verify_request(WPACKET * pkt, unsigned char * cookie, size_t cookie_len) {
  if (!WPACKET_put_bytes__((pkt), (65279), 2) || !WPACKET_sub_memcpy__((pkt), (cookie), (cookie_len), 1))
    return 0;
  return 1;
}

c_fn CON_FUNC_RETURN dtls_construct_hello_verify_request(SSL_CONNECTION * s, WPACKET * pkt) {
  unsigned int cookie_leni = 0;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  SSL * ussl = ((s)->user_ssl);
  int cb_ret = 0;
  DTLS_LISTENER * dl = (DTLS_LISTENER *)s->d1->listener;
  if (dl != ((void *)0) && dl->require_hvr_cookie && sctx->app_gen_cookie_cb == ((void *)0)) {
    cb_ret = ossl_dtls_listener_gen_cookie_cb(ussl, s->d1->cookie, &cookie_leni);
  } else
    if (sctx->app_gen_cookie_cb != ((void *)0)) {
      cb_ret = sctx->app_gen_cookie_cb(ussl, s->d1->cookie, &cookie_leni);
    }
  if (cb_ret == 0 || cookie_leni > (sizeof((s->d1->cookie)))) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 1923, __func__), ossl_statem_fatal)((s), (-1), (400), ((void *)0));
    return CON_FUNC_ERROR;
  }
  s->d1->cookie_len = cookie_leni;
  if (!dtls_raw_hello_verify_request(pkt, s->d1->cookie, s->d1->cookie_len)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 1930, __func__), ossl_statem_fatal)((s), (-1), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  s->d1->hello_verify_request = SSL_HVR_SENT;
  return CON_FUNC_SUCCESS;
}

c_fn static void ssl_check_for_safari(SSL_CONNECTION * s, const CLIENTHELLO_MSG * hello) {
  static const unsigned char kSafariExtensionsBlock[34] = {
    0, 10, 0, 8, 0, 6, 0, 23,
    0, 24, 0, 25, 0, 11, 0, 2,
    1, 0, 0, 13, 0, 12, 0, 10,
    5, 1, 4, 1, 2, 1, 4, 3,
    2, 3
  };
  static const size_t kSafariCommonExtensionsLength = 18;
  unsigned int type;
  PACKET sni;
  PACKET tmppkt;
  size_t ext_len;
  tmppkt = hello->extensions;
  if (!PACKET_forward(&tmppkt, 2) || !PACKET_get_net_2(&tmppkt, &type) || !PACKET_get_length_prefixed_2(&tmppkt, &sni)) {
    return;
  }
  if (type != 0)
    return;
  ext_len = ((SSL_client_version((&(s)->ssl)) >> 8) == 3 ? SSL_client_version((&(s)->ssl)) : 0) >= 771 ? (sizeof((kSafariExtensionsBlock))) : kSafariCommonExtensionsLength;
  s->s3.is_probably_safari = PACKET_equal(&tmppkt, kSafariExtensionsBlock, ext_len);
}

c_fn MSG_PROCESS_RETURN tls_process_client_hello(SSL_CONNECTION * s, PACKET * pkt) {
  PACKET session_id;
  PACKET compression;
  PACKET extensions;
  PACKET cookie;
  CLIENTHELLO_MSG * clienthello = ((void *)0);
  if (s->server && PACKET_remaining(pkt) != 0) {
    int rv = 0;
    int innerflag = -1;
    size_t startofsessid = 0;
    size_t startofexts = 0;
    size_t echoffset = 0;
    size_t outersnioffset = 0;
    uint16_t echtype = 65535;
    const unsigned char * pbuf = ((void *)0);
    s->ext.ech.ch_offsets_done = 0;
    rv = ossl_ech_get_ch_offsets(s, pkt, &startofsessid, &startofexts, &echoffset, &echtype, &innerflag, &outersnioffset);
    if (rv != 1) {
      goto err;
    }
    if (innerflag == 1) {
      WPACKET inner;
      ((void)0);
      s->ext.ech.backend = 1;
      s->ext.ech.attempted_type = 65037;
      CRYPTO_free(s->ext.ech.innerch, "ssl/statem/statem_srvr.c", 2069);
      s->ext.ech.innerch = ((void *)0);
      s->ext.ech.innerch_len = PACKET_remaining(pkt);
      if (PACKET_peek_bytes(pkt, &pbuf, s->ext.ech.innerch_len) != 1) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2073, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      s->ext.ech.innerch_len += 4;
      s->ext.ech.innerch = CRYPTO_malloc(s->ext.ech.innerch_len, "ssl/statem/statem_srvr.c", 2077);
      if (s->ext.ech.innerch == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2079, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      if (!WPACKET_init_static_len(&inner, s->ext.ech.innerch, s->ext.ech.innerch_len, 0)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2084, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      if (!WPACKET_put_bytes__((&inner), (1), 1) || !WPACKET_put_bytes__((&inner), (s->ext.ech.innerch_len - 4), 3) || !WPACKET_memcpy(&inner, pbuf, s->ext.ech.innerch_len - 4) || !WPACKET_finish(&inner)) {
        WPACKET_cleanup(&inner);
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2092, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      if (ossl_ech_intbuf_add(s, s->ext.ech.innerch, s->ext.ech.innerch_len, 0) != 1) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2098, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
    } else
      if (s->ext.ech.es != ((void *)0)) {
        PACKET newpkt;
        int secondtime = s->ext.ech.success;
        if (secondtime == 1 && echoffset == 0) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2111, __func__), ossl_statem_fatal)((s), (109), (1109), ((void *)0));
          goto err;
        }
        if (ossl_ech_early_decrypt(s, pkt, &newpkt) != 1) {
          goto err;
        }
        if (s->ext.ech.success == 1) {
          if (PACKET_remaining(&newpkt) > PACKET_remaining(pkt)) {
            (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2125, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
            goto err;
          }
          *pkt = newpkt;
        } else
          if (secondtime == 1 && s->ext.ech.success == 0) {
            (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2131, __func__), ossl_statem_fatal)((s), (51), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
            goto err;
          }
      }
  }
  if (s->renegotiate == 0 && !((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0)) {
    if (!__builtin_expect(!!((!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) != 0), 1)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2141, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (!((s->options & ((uint64_t)1 << (uint64_t)30)) == 0 && (s->options & ((uint64_t)1 << (uint64_t)8)) != 0) || (!s->s3.send_connection_binding && (s->options & ((uint64_t)1 << (uint64_t)18)) == 0)) {
      ssl3_send_alert(s, 1, 100);
      return MSG_PROCESS_FINISHED_READING;
    }
    s->renegotiate = 1;
    s->new_session = 1;
  }
  clienthello = CRYPTO_zalloc((sizeof((*clienthello))), "ssl/statem/statem_srvr.c", 2156);
  if (clienthello == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2158, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  PACKET_null_init(&cookie);
  if (!PACKET_get_net_2(pkt, &clienthello->legacy_version)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2168, __func__), ossl_statem_fatal)((s), (50), (160), ((void *)0));
    goto err;
  }
  if (!PACKET_copy_bytes(pkt, clienthello->random, 32) || !PACKET_get_length_prefixed_1(pkt, &session_id) || !PACKET_copy_all(&session_id, clienthello->session_id, 32, &clienthello->session_id_len)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2177, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    goto err;
  }
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    int minversion;
    int maxversion;
    if (!PACKET_get_length_prefixed_1(pkt, &cookie)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2185, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      goto err;
    }
    if (!PACKET_copy_all(&cookie, clienthello->dtls_cookie, (sizeof((clienthello->dtls_cookie))), &clienthello->dtls_cookie_len)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2191, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if ((SSL_get_options((&(s)->ssl)) & ((uint64_t)1 << (uint64_t)13)) && clienthello->dtls_cookie_len == 0 && __builtin_expect(!!((ssl_get_min_max_version(s, &minversion, &maxversion, ((void *)0)) == 0) != 0), 1) && ssl_version_cmp(s, maxversion, 65276) < 0) {
      CRYPTO_free(clienthello, "ssl/statem/statem_srvr.c", 2209);
      return MSG_PROCESS_FINISHED_READING;
    }
  }
  if (!PACKET_get_length_prefixed_2(pkt, &clienthello->ciphersuites)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2215, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    goto err;
  }
  if (!PACKET_get_length_prefixed_1(pkt, &compression)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2220, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    goto err;
  }
  if (PACKET_remaining(pkt) == 0) {
    PACKET_null_init(&clienthello->extensions);
  } else {
    if (!PACKET_get_length_prefixed_2(pkt, &clienthello->extensions) || PACKET_remaining(pkt) != 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2230, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      goto err;
    }
  }
  if (!PACKET_copy_all(&compression, clienthello->compressions, 255, &clienthello->compressions_len)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2238, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  extensions = clienthello->extensions;
  if (!tls_collect_extensions(s, &extensions, 128, &clienthello->pre_proc_exts, &clienthello->pre_proc_exts_len, 1)) {
    goto err;
  }
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    int minversion;
    int maxversion;
    if ((SSL_get_options((&(s)->ssl)) & ((uint64_t)1 << (uint64_t)13)) && clienthello->dtls_cookie_len == 0 && __builtin_expect(!!((ssl_get_min_max_version(s, &minversion, &maxversion, ((void *)0)) == 0) != 0), 1) && ssl_version_cmp(s, maxversion, 65276) < 0 && !clienthello->pre_proc_exts[TLSEXT_IDX_supported_versions].present) {
      CRYPTO_free(clienthello->pre_proc_exts, "ssl/statem/statem_srvr.c", 2270);
      CRYPTO_free(clienthello, "ssl/statem/statem_srvr.c", 2271);
      return MSG_PROCESS_FINISHED_READING;
    }
  }
  s->clienthello = clienthello;
  return MSG_PROCESS_CONTINUE_PROCESSING;
  err:
  if (clienthello != ((void *)0))
    CRYPTO_free(clienthello->pre_proc_exts, "ssl/statem/statem_srvr.c", 2282);
  CRYPTO_free(clienthello, "ssl/statem/statem_srvr.c", 2283);
  s->clienthello = ((void *)0);
  CRYPTO_free(s->ext.ech.innerch, "ssl/statem/statem_srvr.c", 2286);
  s->ext.ech.innerch = ((void *)0);
  s->ext.ech.innerch_len = 0;
  return MSG_PROCESS_ERROR;
}

c_fn static int tls_early_post_process_client_hello(SSL_CONNECTION * s) {
  unsigned int j;
  int i;
  int al = 80;
  int protverr;
  unsigned long id;
  SSL_COMP * comp = ((void *)0);
  const SSL_CIPHER * c;
  struct stack_st_SSL_CIPHER * ciphers = ((void *)0);
  struct stack_st_SSL_CIPHER * scsvs = ((void *)0);
  CLIENTHELLO_MSG * clienthello = s->clienthello;
  DOWNGRADE dgrd = DOWNGRADE_NONE;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  SSL * ssl = (&(s)->ssl);
  SSL * ussl = ((s)->user_ssl);
  unsigned char * snonce = s->s3.server_random;
  if (sctx->client_hello_cb != ((void *)0)) {
    switch (sctx->client_hello_cb(ussl, &al, sctx->client_hello_cb_arg)) {
    case 1:
      break;
    case (-1):
      s->rwstate = 7;
    return -1;
    case 0:
    default:
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2325, __func__), ossl_statem_fatal)((s), (al), (234), ((void *)0));
    goto err;
    }
  }
  if (clienthello->pre_proc_exts_len != TLSEXT_IDX_num_builtins || s->cert->custext.meths_count != 0) {
    PACKET extensions = clienthello->extensions;
    void (*debug_cb)(SSL *, int, int, const unsigned char *, int, void *) = s->ext.debug_cb;
    int ret;
    CRYPTO_free(clienthello->pre_proc_exts, "ssl/statem/statem_srvr.c", 2344);
    clienthello->pre_proc_exts = ((void *)0);
    clienthello->pre_proc_exts_len = 0;
    s->ext.debug_cb = ((void *)0);
    ret = tls_collect_extensions(s, &extensions, 128, &clienthello->pre_proc_exts, &clienthello->pre_proc_exts_len, 0);
    s->ext.debug_cb = debug_cb;
    if (!ret) {
      goto err;
    }
  }
  memcpy(s->s3.client_random, clienthello->random, 32);
  protverr = ssl_choose_server_version(s, clienthello, &dgrd);
  if (protverr && s->ext.ech.success == 1) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2370, __func__), ossl_statem_fatal)((s), (47), (protverr), ((void *)0));
  }
  if (protverr) {
    if (((s)->s3.tmp.finish_md_len == 0 || (s)->s3.tmp.peer_finish_md_len == 0)) {
      s->version = s->client_version = clienthello->legacy_version;
    }
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2378, __func__), ossl_statem_fatal)((s), (70), (protverr), ((void *)0));
    goto err;
  }
  ;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && RECORD_LAYER_processed_read_pending(&s->rlayer)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2387, __func__), ossl_statem_fatal)((s), (10), (182), ((void *)0));
    goto err;
  }
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    if ((SSL_get_options(ssl) & ((uint64_t)1 << (uint64_t)13)) && clienthello->dtls_cookie_len != 0) {
      int verify_ret = 0;
      DTLS_LISTENER * dl = (DTLS_LISTENER *)s->d1->listener;
      if (dl != ((void *)0) && dl->require_hvr_cookie && sctx->app_verify_cookie_cb == ((void *)0)) {
        verify_ret = ossl_dtls_listener_verify_cookie_cb(ussl, clienthello->dtls_cookie, (unsigned int)clienthello->dtls_cookie_len);
      } else
        if (sctx->app_verify_cookie_cb != ((void *)0)) {
          verify_ret = sctx->app_verify_cookie_cb(ussl, clienthello->dtls_cookie, (unsigned int)clienthello->dtls_cookie_len);
        } else
          if (s->d1->cookie_len == clienthello->dtls_cookie_len && memcmp(clienthello->dtls_cookie, s->d1->cookie, s->d1->cookie_len) == 0) {
            verify_ret = 1;
          }
      if (verify_ret == 0) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2415, __func__), ossl_statem_fatal)((s), (40), (308), ((void *)0));
        goto err;
      }
      s->d1->cookie_verified = 1;
    }
  }
  s->hit = 0;
  if (!ssl_cache_cipherlist(s, &clienthello->ciphersuites) || !ossl_bytes_to_cipher_list(s, &clienthello->ciphersuites, &ciphers, &scsvs, 1)) {
    goto err;
  }
  s->s3.send_connection_binding = 0;
  if (scsvs != ((void *)0)) {
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(scsvs)); i++) {
      c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(scsvs), (i)));
      if (SSL_CIPHER_get_id(c) == 50331903) {
        if (s->renegotiate) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2439, __func__), ossl_statem_fatal)((s), (40), (345), ((void *)0));
          goto err;
        }
        s->s3.send_connection_binding = 1;
      } else
        if (SSL_CIPHER_get_id(c) == 50353664 && !ssl_check_version_downgrade(s)) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2452, __func__), ossl_statem_fatal)((s), (86), (373), ((void *)0));
          goto err;
        }
    }
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    const SSL_CIPHER * cipher = ssl3_choose_cipher(s, ciphers, SSL_get_ciphers(ssl));
    if (cipher == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2463, __func__), ossl_statem_fatal)((s), (40), (193), ((void *)0));
      goto err;
    }
    if (s->hello_retry_request == SSL_HRR_PENDING && (s->s3.tmp.new_cipher == ((void *)0) || s->s3.tmp.new_cipher->id != cipher->id)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2473, __func__), ossl_statem_fatal)((s), (47), (186), ((void *)0));
      goto err;
    }
    s->s3.tmp.new_cipher = cipher;
    ;
  }
  if (!tls_parse_extension(s, TLSEXT_IDX_extended_master_secret, 128, clienthello->pre_proc_exts, ((void *)0), 0)) {
    goto err;
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    memcpy(s->tmp_session_id, s->clienthello->session_id, s->clienthello->session_id_len);
    s->tmp_session_id_len = s->clienthello->session_id_len;
    if (!tls_parse_extension(s, TLSEXT_IDX_cookie, 128, clienthello->pre_proc_exts, ((void *)0), 0)) {
      goto err;
    }
  }
  if (ssl_fill_hello_random(s, 1, snonce, 32, dgrd) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2518, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (s->new_session && (s->options & ((uint64_t)1 << (uint64_t)16))) {
    if (!ssl_get_new_session(s, 1)) {
      goto err;
    }
  } else {
    i = ssl_get_prev_session(s, clienthello);
    if (i == 1) {
      s->hit = 1;
    } else
      if (i == -1) {
        goto err;
      } else {
        if (!ssl_get_new_session(s, 1)) {
          goto err;
        }
      }
  }
  if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && s->hit) {
    j = 0;
    id = s->session->cipher->id;
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "client sent %d ciphers\x0a", OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(ciphers)));
      }
      for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(ciphers)); i++) {
        c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(ciphers), (i)));
        if (trc_out != ((void *)0))
          BIO_printf(trc_out, "client [%2d of %2d]:%s\x0a", i, OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(ciphers)), SSL_CIPHER_get_name(c));
        if (c->id == id) {
          j = 1;
          break;
        }
      }
      if (j == 0) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2589, __func__), ossl_statem_fatal)((s), (47), (215), ((void *)0));
        ((void)0);
        goto err;
      }
    } while (0);
  }
  if (clienthello->compressions_len == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2598, __func__), ossl_statem_fatal)((s), (50), (187), ((void *)0));
    goto err;
  }
  if (memchr(clienthello->compressions, 0, clienthello->compressions_len) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2606, __func__), ossl_statem_fatal)((s), (47), (342), ((void *)0));
    goto err;
  }
  if (s->options & ((uint64_t)1 << (uint64_t)6))
    ssl_check_for_safari(s, clienthello);
  if (!tls_parse_all_extensions(s, 128, clienthello->pre_proc_exts, ((void *)0), 0, 1)) {
    goto err;
  }
  if (!s->hit && !tls1_set_server_sigalgs(s)) {
    goto err;
  }
  if (((s->ext.ech.es != ((void *)0) && s->ext.ech.success == 1) || s->ext.ech.es == ((void *)0)) && !s->hit && s->version >= 769 && !((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && !((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && s->ext.session_secret_cb != ((void *)0)) {
    const SSL_CIPHER * pref_cipher = ((void *)0);
    int master_key_length;
    master_key_length = (sizeof((s->session->master_key)));
    if (s->ext.session_secret_cb(ussl, s->session->master_key, &master_key_length, ciphers, &pref_cipher, s->ext.session_secret_cb_arg) && master_key_length > 0) {
      s->session->master_key_length = master_key_length;
      s->hit = 1;
      s->peer_ciphers = ciphers;
      s->session->verify_result = 0;
      if (clienthello->session_id_len > 0) {
        memcpy(s->session->session_id, clienthello->session_id, clienthello->session_id_len);
        s->session->session_id_length = clienthello->session_id_len;
      }
      ciphers = ((void *)0);
      if (pref_cipher == ((void *)0))
        pref_cipher = ssl3_choose_cipher(s, s->peer_ciphers, SSL_get_ciphers(ssl));
      if (pref_cipher == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2681, __func__), ossl_statem_fatal)((s), (40), (193), ((void *)0));
        goto err;
      }
      s->session->cipher = pref_cipher;
      OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(s->cipher_list));
      s->cipher_list = ((struct stack_st_SSL_CIPHER *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_dup(ossl_check_const_SSL_CIPHER_sk_type(s->peer_ciphers)), sk_SSL_CIPHER_cmpfunc_thunk), sk_SSL_CIPHER_copyfunc_thunk), sk_SSL_CIPHER_freefunc_thunk));
      OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(s->cipher_list_by_id));
      s->cipher_list_by_id = ((struct stack_st_SSL_CIPHER *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_dup(ossl_check_const_SSL_CIPHER_sk_type(s->peer_ciphers)), sk_SSL_CIPHER_cmpfunc_thunk), sk_SSL_CIPHER_copyfunc_thunk), sk_SSL_CIPHER_freefunc_thunk));
    }
  }
  s->s3.tmp.new_compression = ((void *)0);
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if (clienthello->compressions_len != 1) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2707, __func__), ossl_statem_fatal)((s), (47), (341), ((void *)0));
      goto err;
    }
  } else
    if (s->session->compress_meth != 0) {
      int m;
      int comp_id = s->session->compress_meth;
      unsigned int k;
      if (!ssl_allow_compression(s)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2720, __func__), ossl_statem_fatal)((s), (40), (340), ((void *)0));
        goto err;
      }
      for (m = 0; m < OPENSSL_sk_num(ossl_check_const_SSL_COMP_sk_type(sctx->comp_methods)); m++) {
        comp = ((SSL_COMP *)OPENSSL_sk_value(ossl_check_const_SSL_COMP_sk_type(sctx->comp_methods), (m)));
        if (comp_id == comp->id) {
          s->s3.tmp.new_compression = comp;
          break;
        }
      }
      if (s->s3.tmp.new_compression == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2733, __func__), ossl_statem_fatal)((s), (40), (341), ((void *)0));
        goto err;
      }
      for (k = 0; k < clienthello->compressions_len; k++) {
        if (clienthello->compressions[k] == comp_id)
          break;
      }
      if (k >= clienthello->compressions_len) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2743, __func__), ossl_statem_fatal)((s), (47), (342), ((void *)0));
        goto err;
      }
    } else
      if (s->hit) {
        comp = ((void *)0);
      } else
        if (ssl_allow_compression(s) && sctx->comp_methods) {
          int m;
          int nn;
          int v;
          int done = 0;
          unsigned int o;
          nn = OPENSSL_sk_num(ossl_check_const_SSL_COMP_sk_type(sctx->comp_methods));
          for (m = 0; m < nn; m++) {
            comp = ((SSL_COMP *)OPENSSL_sk_value(ossl_check_const_SSL_COMP_sk_type(sctx->comp_methods), (m)));
            v = comp->id;
            for (o = 0; o < clienthello->compressions_len; o++) {
              if (v == clienthello->compressions[o]) {
                done = 1;
                break;
              }
            }
            if (done)
              break;
          }
          if (done)
            s->s3.tmp.new_compression = comp;
          else
            comp = ((void *)0);
        }
  if (!s->hit || ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(s->peer_ciphers));
    s->peer_ciphers = ciphers;
    if (ciphers == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2790, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    ciphers = ((void *)0);
  }
  if (!s->hit) {
    s->session->compress_meth = (comp == ((void *)0)) ? 0 : comp->id;
  }
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(ciphers));
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(scsvs));
  CRYPTO_free(clienthello->pre_proc_exts, "ssl/statem/statem_srvr.c", 2806);
  CRYPTO_free(s->clienthello, "ssl/statem/statem_srvr.c", 2807);
  s->clienthello = ((void *)0);
  return 1;
  err:
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(ciphers));
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(scsvs));
  if (clienthello != ((void *)0))
    CRYPTO_free(clienthello->pre_proc_exts, "ssl/statem/statem_srvr.c", 2814);
  CRYPTO_free(s->clienthello, "ssl/statem/statem_srvr.c", 2815);
  s->clienthello = ((void *)0);
  return 0;
}

c_fn static int tls_handle_status_request(SSL_CONNECTION * s) {
  SSL_CTX * sctx = ((s)->ssl.ctx);
  s->ext.status_expected = 0;
  if (s->ext.status_type != -1 && sctx != ((void *)0) && sctx->ext.status_cb != ((void *)0)) {
    int ret;
    if (s->s3.tmp.cert != ((void *)0)) {
      s->cert->key = s->s3.tmp.cert;
      ret = sctx->ext.status_cb(((s)->user_ssl), sctx->ext.status_arg);
      switch (ret) {
      case 3:
        s->ext.status_expected = 0;
      break;
      case 0:
        if (s->ext.ocsp.resp_ex != ((void *)0) && sk_OCSP_RESPONSE_num(s->ext.ocsp.resp_ex) > 0)
          s->ext.status_expected = 1;
      break;
      case 2:
      default:
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2866, __func__), ossl_statem_fatal)((s), (80), (226), ((void *)0));
      return 0;
      }
    }
  }
  return 1;
}

c_fn int tls_handle_alpn(SSL_CONNECTION * s) {
  const unsigned char * selected = ((void *)0);
  unsigned char selected_len = 0;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (sctx->ext.alpn_select_cb != ((void *)0) && s->s3.alpn_proposed != ((void *)0)) {
    int r = sctx->ext.alpn_select_cb(((s)->user_ssl), &selected, &selected_len, s->s3.alpn_proposed, (unsigned int)s->s3.alpn_proposed_len, sctx->ext.alpn_select_cb_arg);
    if (r == 0) {
      CRYPTO_free(s->s3.alpn_selected, "ssl/statem/statem_srvr.c", 2893);
      s->s3.alpn_selected = CRYPTO_memdup((selected), selected_len, "ssl/statem/statem_srvr.c", 2894);
      if (s->s3.alpn_selected == ((void *)0)) {
        s->s3.alpn_selected_len = 0;
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2897, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
      s->s3.alpn_selected_len = selected_len;
      s->s3.npn_seen = 0;
      if (s->session->ext.alpn_selected == ((void *)0) || selected_len != s->session->ext.alpn_selected_len || memcmp(selected, s->session->ext.alpn_selected, selected_len) != 0) {
        s->ext.early_data_ok = 0;
        if (!s->hit) {
          if (!__builtin_expect(!!((s->session->ext.alpn_selected == ((void *)0)) != 0), 1)) {
            (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2923, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
            return 0;
          }
          s->session->ext.alpn_selected = CRYPTO_memdup((selected), selected_len, "ssl/statem/statem_srvr.c", 2927);
          if (s->session->ext.alpn_selected == ((void *)0)) {
            (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2930, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
            return 0;
          }
          s->session->ext.alpn_selected_len = selected_len;
        }
      }
      return 1;
    } else
      if (r != 3) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2940, __func__), ossl_statem_fatal)((s), (120), (235), ((void *)0));
        return 0;
      }
  }
  if (s->session->ext.alpn_selected != ((void *)0)) {
    s->ext.early_data_ok = 0;
  }
  return 1;
}

c_fn WORK_STATE tls_post_process_client_hello(SSL_CONNECTION * s, WORK_STATE wst) {
  const SSL_CIPHER * cipher;
  SSL * ssl = (&(s)->ssl);
  SSL * ussl = ((s)->user_ssl);
  if (wst == WORK_MORE_A) {
    int rv = tls_early_post_process_client_hello(s);
    if (rv == 0) {
      goto err;
    }
    if (rv < 0)
      return WORK_MORE_A;
    wst = WORK_MORE_B;
  }
  if (wst == WORK_MORE_B) {
    if (!s->hit || ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
      if (!s->hit && s->cert->cert_cb != ((void *)0)) {
        int rv = s->cert->cert_cb(ussl, s->cert->cert_cb_arg);
        if (rv == 0) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2982, __func__), ossl_statem_fatal)((s), (80), (377), ((void *)0));
          goto err;
        }
        if (rv < 0) {
          s->rwstate = 4;
          return WORK_MORE_B;
        }
        s->rwstate = 1;
      }
      if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
        cipher = ssl3_choose_cipher(s, s->peer_ciphers, SSL_get_ciphers(ssl));
        if (cipher == ((void *)0)) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 2999, __func__), ossl_statem_fatal)((s), (40), (193), ((void *)0));
          goto err;
        }
        s->s3.tmp.new_cipher = cipher;
        ;
      }
      if (!s->hit) {
        if (!tls_choose_sigalg(s, 1)) {
          goto err;
        }
        if (s->not_resumable_session_cb != ((void *)0))
          s->session->not_resumable = s->not_resumable_session_cb(ussl, ((s->s3.tmp.new_cipher->algorithm_mkey & (2U | 4U)) != 0));
        if (s->session->not_resumable)
          s->ext.ticket_expected = 0;
      }
    } else {
      s->s3.tmp.new_cipher = s->session->cipher;
      ;
    }
    if (!tls_handle_status_request(s)) {
      goto err;
    }
    if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && !tls_handle_alpn(s)) {
      goto err;
    }
    wst = WORK_MORE_C;
  }
  if (wst == WORK_MORE_C) {
    int ret;
    if ((ret = ssl_check_srp_ext_ClientHello(s)) == 0) {
      s->rwstate = 4;
      return WORK_MORE_C;
    }
    if (ret < 0) {
      goto err;
    }
  }
  return WORK_FINISHED_STOP;
  err:
  return WORK_ERROR;
}

c_fn CON_FUNC_RETURN tls_construct_server_hello(SSL_CONNECTION * s, WPACKET * pkt) {
  int compm;
  size_t sl;
  size_t len;
  int version;
  unsigned char * session_id;
  int usetls13 = (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && s->hello_retry_request == SSL_HRR_PENDING);
  int usedtls13 = (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && s->hello_retry_request == SSL_HRR_PENDING);
  version = usetls13 ? 771 : (usedtls13 ? 65277 : s->version);
  if (!WPACKET_put_bytes__((pkt), (version), 2) || !WPACKET_memcpy(pkt, s->hello_retry_request == SSL_HRR_PENDING ? hrrrandom : s->s3.server_random, 32)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3095, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  if (!(((s)->ssl.ctx)->session_cache_mode & 2) && !s->hit)
    s->session->session_id_length = 0;
  if (usetls13) {
    sl = s->tmp_session_id_len;
    session_id = s->tmp_session_id;
  } else
    if (usedtls13) {
      sl = 0;
      session_id = ((void *)0);
    } else {
      sl = s->session->session_id_length;
      session_id = s->session->session_id;
    }
  if (sl > (sizeof((s->session->session_id)))) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3134, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  if (usetls13 || usedtls13 || s->s3.tmp.new_compression == ((void *)0))
    compm = 0;
  else
    compm = s->s3.tmp.new_compression->id;
  if (!WPACKET_sub_memcpy__((pkt), (session_id), (sl), 1) || !(&(s)->ssl)->method->put_cipher_by_char(s->s3.tmp.new_cipher, pkt, &len) || !WPACKET_put_bytes__((pkt), (compm), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3152, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  if (!tls_construct_extensions(s, pkt, s->hello_retry_request == SSL_HRR_PENDING ? 2048 : (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) ? 512 : 256), ((void *)0), 0)) {
    return CON_FUNC_ERROR;
  }
  if (s->hello_retry_request == SSL_HRR_PENDING) {
    SSL_SESSION_free(s->session);
    s->session = ((void *)0);
    s->hit = 0;
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "Checking success (%d)/innerCH (%p)\x0a", s->ext.ech.success, (void *)s->ext.ech.innerch);
      }
    } while (0);
    if ((s->ext.ech.backend == 1 || s->ext.ech.success == 1) && s->ext.ech.innerch != ((void *)0)) {
      unsigned char hashval[64];
      unsigned int hashlen;
      EVP_MD_CTX * ctx = EVP_MD_CTX_new();
      const EVP_MD * md = ((void *)0);
      ((void)0);
      ossl_ech_pbuf("innerch", s->ext.ech.innerch, s->ext.ech.innerch_len);
      if (ctx == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3203, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return CON_FUNC_ERROR;
      }
      md = ssl_handshake_md(s);
      if (md == ((void *)0)) {
        EVP_MD_CTX_free(ctx);
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3209, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return CON_FUNC_ERROR;
      }
      if (EVP_DigestInit_ex(ctx, md, ((void *)0)) <= 0 || EVP_DigestUpdate(ctx, s->ext.ech.innerch, s->ext.ech.innerch_len) <= 0 || EVP_DigestFinal_ex(ctx, hashval, &hashlen) <= 0) {
        EVP_MD_CTX_free(ctx);
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3218, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return CON_FUNC_ERROR;
      }
      ossl_ech_pbuf("digested CH", hashval, hashlen);
      EVP_MD_CTX_free(ctx);
      if (ossl_ech_reset_hs_buffer(s, ((void *)0), 0) != 1) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3226, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return CON_FUNC_ERROR;
      }
      if (!create_synthetic_message_hash(s, hashval, hashlen, ((void *)0), 0)) {
        return CON_FUNC_ERROR;
      }
    } else {
      if (!create_synthetic_message_hash(s, ((void *)0), 0, ((void *)0), 0))
        return CON_FUNC_ERROR;
    }
  } else
    if (!(s->verify_mode & 1) && !ssl3_digest_cached_records(s, 0)) {
      ;
      return CON_FUNC_ERROR;
    }
  if (s->ext.ech.attempted_type == 65037 && (s->ext.ech.backend == 1 || (s->ext.ech.es != ((void *)0) && s->ext.ech.success == 1))) {
    unsigned char acbuf[8];
    unsigned char * shbuf = ((void *)0);
    size_t shlen = 0;
    size_t shoffset = 0;
    int hrr = 0;
    if (s->hello_retry_request == SSL_HRR_PENDING)
      hrr = 1;
    memset(acbuf, 0, 8);
    if (WPACKET_get_total_written(pkt, &shlen) != 1) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3266, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return CON_FUNC_ERROR;
    }
    shbuf = WPACKET_get_curr(pkt) - shlen;
    shbuf[1] = ((shlen - 4)) >> 16 & 255;
    shbuf[2] = ((shlen - 4)) >> 8 & 255;
    shbuf[3] = (shlen - 4) & 255;
    if (ossl_ech_intbuf_add(s, shbuf, shlen, hrr) != 1) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3275, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return CON_FUNC_ERROR;
    }
    if (ossl_ech_calc_confirm(s, hrr, acbuf, shlen) != 1) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3279, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return CON_FUNC_ERROR;
    }
    memcpy(s->s3.server_random + 32 - 8, acbuf, 8);
    if (hrr == 0) {
      shoffset = 4 + 2 + 32 - 8;
      memcpy(shbuf + shoffset, acbuf, 8);
    } else {
      memcpy(WPACKET_get_curr(pkt) - 8, acbuf, 8);
    }
  }
  if (s->ext.ech.attempted == 1 && s->ext.ech.cb != ((void *)0) && s->hello_retry_request != SSL_HRR_PENDING) {
    char pstr[8193];
    BIO * biom = BIO_new(BIO_s_mem());
    unsigned int cbrv = 0;
    if (biom == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3306, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return CON_FUNC_ERROR;
    }
    memset(pstr, 0, 8 * 1024 + 1);
    ossl_ech_status_print(biom, s, -2);
    BIO_read(biom, pstr, 8 * 1024);
    cbrv = s->ext.ech.cb(&s->ssl, pstr);
    BIO_free(biom);
    if (cbrv != 1) {
      ((void)0);
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3316, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return CON_FUNC_ERROR;
    }
  }
  return CON_FUNC_SUCCESS;
}

c_fn CON_FUNC_RETURN tls_construct_server_done(SSL_CONNECTION * s, WPACKET * pkt) {
  if (s->s3.tmp.cert_request == 0) {
    if (!ssl3_digest_cached_records(s, 0)) {
      return CON_FUNC_ERROR;
    }
  }
  return CON_FUNC_SUCCESS;
}

c_fn CON_FUNC_RETURN tls_construct_server_key_exchange(SSL_CONNECTION * s, WPACKET * pkt) {
  EVP_PKEY * pkdh = ((void *)0);
  unsigned char * encodedPoint = ((void *)0);
  size_t encodedlen = 0;
  int group_id = 0;
  const SIGALG_LOOKUP * lu = s->s3.tmp.sigalg;
  int i;
  unsigned long type;
  BIGNUM * r[4];
  EVP_MD_CTX * md_ctx = EVP_MD_CTX_new();
  EVP_PKEY_CTX * pctx = ((void *)0);
  size_t paramlen;
  size_t paramoffset;
  int freer = 0;
  CON_FUNC_RETURN ret = CON_FUNC_ERROR;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (!WPACKET_get_total_written(pkt, &paramoffset)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3354, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (md_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3359, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  type = s->s3.tmp.new_cipher->algorithm_mkey;
  r[0] = r[1] = r[2] = r[3] = ((void *)0);
  if (type & (8U | 64U)) {
  } else
    if (type & (2U | 256U)) {
      CERT * cert = s->cert;
      EVP_PKEY * pkdhp = ((void *)0);
      group_id = tls1_shared_group(s, -2, 0);
      if (group_id != 0) {
        s->session->kex_group = group_id;
        s->s3.tmp.pkey = ssl_generate_pkey_group(s, group_id);
        if (s->s3.tmp.pkey == ((void *)0)) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3384, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          goto err;
        }
      } else {
        if (s->cert->dh_tmp_auto) {
          pkdh = ssl_get_auto_dh(s);
          if (pkdh == ((void *)0)) {
            (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3392, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
            goto err;
          }
          pkdhp = pkdh;
        } else {
          pkdhp = cert->dh_tmp;
        }
        if ((pkdhp == ((void *)0)) && (s->cert->dh_tmp_cb != ((void *)0))) {
          pkdh = ssl_dh_to_pkey(s->cert->dh_tmp_cb(((s)->user_ssl), 0, 1024));
          if (pkdh == ((void *)0)) {
            (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3404, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
            goto err;
          }
          pkdhp = pkdh;
        }
        if (pkdhp == ((void *)0)) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3411, __func__), ossl_statem_fatal)((s), (80), (171), ((void *)0));
          goto err;
        }
        if (!ssl_security(s, (7 | (4 << 16)), EVP_PKEY_get_security_bits(pkdhp), 0, pkdhp)) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3416, __func__), ossl_statem_fatal)((s), (40), (394), ((void *)0));
          goto err;
        }
        if (s->s3.tmp.pkey != ((void *)0)) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3420, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          goto err;
        }
        s->s3.tmp.pkey = ssl_generate_pkey(s, pkdhp);
        if (s->s3.tmp.pkey == ((void *)0)) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3426, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          goto err;
        }
        EVP_PKEY_free(pkdh);
        pkdh = ((void *)0);
      }
      freer = 1;
      if (!EVP_PKEY_get_bn_param(s->s3.tmp.pkey, OSSL_PKEY_PARAM_ffc_p, &r[0]) || !EVP_PKEY_get_bn_param(s->s3.tmp.pkey, OSSL_PKEY_PARAM_ffc_g, &r[1]) || !EVP_PKEY_get_bn_param(s->s3.tmp.pkey, OSSL_PKEY_PARAM_pub_key, &r[2])) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3442, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
    } else
      if (type & (4U | 128U)) {
        if (s->s3.tmp.pkey != ((void *)0)) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3448, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          goto err;
        }
        group_id = tls1_shared_group(s, -2, 1);
        if (group_id == 0) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3457, __func__), ossl_statem_fatal)((s), (40), (315), ((void *)0));
          goto err;
        }
        s->session->kex_group = group_id;
        s->s3.tmp.pkey = ssl_generate_pkey_group(s, group_id);
        if (s->s3.tmp.pkey == ((void *)0)) {
          goto err;
        }
        encodedlen = EVP_PKEY_get1_encoded_public_key(s->s3.tmp.pkey, &encodedPoint);
        if (encodedlen == 0) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3473, __func__), ossl_statem_fatal)((s), (80), ((16 | (2 << 18L))), ((void *)0));
          goto err;
        }
        r[0] = ((void *)0);
        r[1] = ((void *)0);
        r[2] = ((void *)0);
        r[3] = ((void *)0);
      } else
        if (type & 32U) {
          if ((s->srp_ctx.N == ((void *)0)) || (s->srp_ctx.g == ((void *)0)) || (s->srp_ctx.s == ((void *)0)) || (s->srp_ctx.B == ((void *)0))) {
            (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3489, __func__), ossl_statem_fatal)((s), (80), (358), ((void *)0));
            goto err;
          }
          r[0] = s->srp_ctx.N;
          r[1] = s->srp_ctx.g;
          r[2] = s->srp_ctx.s;
          r[3] = s->srp_ctx.B;
        } else {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3499, __func__), ossl_statem_fatal)((s), (80), (250), ((void *)0));
          goto err;
        }
  if (((s->s3.tmp.new_cipher->algorithm_auth & (4U | 64U)) != 0) || ((s->s3.tmp.new_cipher->algorithm_mkey & (8U | 64U | 128U | 256U))) != 0) {
    lu = ((void *)0);
  } else
    if (lu == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3507, __func__), ossl_statem_fatal)((s), (50), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  if (type & (8U | 64U | 128U | 256U)) {
    size_t len = (s->cert->psk_identity_hint == ((void *)0)) ? 0 : strlen(s->cert->psk_identity_hint);
    if (len > 256 || !WPACKET_sub_memcpy__((pkt), (s->cert->psk_identity_hint), (len), 2)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3524, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  }
  for (i = 0; i < 4 && r[i] != ((void *)0); i++) {
    unsigned char * binval;
    int res;
    if ((i == 2) && (type & 32U)) {
      res = WPACKET_start_sub_packet_len__((pkt), 1);
    } else
      res = WPACKET_start_sub_packet_len__((pkt), 2);
    if (!res) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3542, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if ((i == 2) && (type & (2U | 256U))) {
      size_t len = ((BN_num_bits(r[0]) + 7) / 8) - ((BN_num_bits(r[2]) + 7) / 8);
      if (len > 0) {
        if (!WPACKET_allocate_bytes(pkt, len, &binval)) {
          (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3556, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          goto err;
        }
        memset(binval, 0, len);
      }
    }
    if (!WPACKET_allocate_bytes(pkt, ((BN_num_bits(r[i]) + 7) / 8), &binval) || !WPACKET_close(pkt)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3565, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    BN_bn2bin(r[i], binval);
  }
  if (type & (4U | 128U)) {
    if (!WPACKET_put_bytes__((pkt), (3), 1) || !WPACKET_put_bytes__((pkt), (group_id), 2) || !WPACKET_sub_memcpy__((pkt), (encodedPoint), (encodedlen), 1)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3582, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    CRYPTO_free(encodedPoint, "ssl/statem/statem_srvr.c", 3585);
    encodedPoint = ((void *)0);
  }
  if (lu != ((void *)0)) {
    EVP_PKEY * pkey = s->s3.tmp.cert->privatekey;
    const EVP_MD * md;
    unsigned char * sigbytes1;
    unsigned char * sigbytes2;
    unsigned char * tbs;
    size_t siglen = 0;
    size_t tbslen;
    if (pkey == ((void *)0) || !tls1_lookup_md(sctx, lu, &md)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3598, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (!WPACKET_get_length(pkt, &paramlen)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3603, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 2) && !WPACKET_put_bytes__((pkt), (lu->sigalg), 2)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3608, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (EVP_DigestSignInit_ex(md_ctx, &pctx, md == ((void *)0) ? ((void *)0) : EVP_MD_get0_name(md), sctx->libctx, sctx->propq, pkey, ((void *)0)) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3617, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (lu->sig == 912) {
      if (EVP_PKEY_CTX_set_rsa_padding(pctx, 6) <= 0 || EVP_PKEY_CTX_set_rsa_pss_saltlen(pctx, -1) <= 0) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3623, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
        goto err;
      }
    }
    tbslen = construct_key_exchange_tbs(s, &tbs, s->init_buf->data + paramoffset, paramlen);
    if (tbslen == 0) {
      goto err;
    }
    if (EVP_DigestSign(md_ctx, ((void *)0), &siglen, tbs, tbslen) <= 0 || !WPACKET_sub_reserve_bytes__((pkt), (siglen), (&sigbytes1), 2) || EVP_DigestSign(md_ctx, sigbytes1, &siglen, tbs, tbslen) <= 0 || !WPACKET_sub_allocate_bytes__((pkt), (siglen), (&sigbytes2), 2) || sigbytes1 != sigbytes2) {
      CRYPTO_free(tbs, "ssl/statem/statem_srvr.c", 3640);
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3641, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    CRYPTO_free(tbs, "ssl/statem/statem_srvr.c", 3644);
  }
  ret = CON_FUNC_SUCCESS;
  err:
  EVP_PKEY_free(pkdh);
  CRYPTO_free(encodedPoint, "ssl/statem/statem_srvr.c", 3650);
  EVP_MD_CTX_free(md_ctx);
  if (freer) {
    BN_free(r[0]);
    BN_free(r[1]);
    BN_free(r[2]);
    BN_free(r[3]);
  }
  return ret;
}

c_fn CON_FUNC_RETURN tls_construct_certificate_request(SSL_CONNECTION * s, WPACKET * pkt) {
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if (s->post_handshake_auth == SSL_PHA_REQUEST_PENDING) {
      CRYPTO_free(s->pha_context, "ssl/statem/statem_srvr.c", 3667);
      s->pha_context_len = 32;
      if ((s->pha_context = CRYPTO_malloc(s->pha_context_len, "ssl/statem/statem_srvr.c", 3669)) == ((void *)0)) {
        s->pha_context_len = 0;
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3671, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return CON_FUNC_ERROR;
      }
      if (RAND_bytes_ex(((s)->ssl.ctx)->libctx, s->pha_context, s->pha_context_len, 0) <= 0 || !WPACKET_sub_memcpy__((pkt), (s->pha_context), (s->pha_context_len), 1)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3679, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return CON_FUNC_ERROR;
      }
      if (!tls13_restore_handshake_digest_for_pha(s)) {
        return CON_FUNC_ERROR;
      }
    } else {
      if (!WPACKET_put_bytes__((pkt), (0), 1)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3689, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return CON_FUNC_ERROR;
      }
    }
    if (!tls_construct_extensions(s, pkt, 16384, ((void *)0), 0)) {
      return CON_FUNC_ERROR;
    }
    goto done;
  }
  if (!WPACKET_start_sub_packet_len__((pkt), 1) || !ssl3_get_req_cert_type(s, pkt) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3706, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 2)) {
    const uint16_t * psigs;
    size_t nl = tls12_get_psigalgs(s, 1, &psigs);
    if (!WPACKET_start_sub_packet_len__((pkt), 2) || !WPACKET_set_flags(pkt, 1) || !tls12_copy_sigalgs(s, pkt, psigs, nl) || !WPACKET_close(pkt)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3718, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return CON_FUNC_ERROR;
    }
  }
  if (!construct_ca_names(s, get_ca_names(s), pkt)) {
    return CON_FUNC_ERROR;
  }
  done:
  s->certreqs_sent++;
  s->s3.tmp.cert_request = 1;
  return CON_FUNC_SUCCESS;
}

c_fn static int tls_process_cke_psk_preamble(SSL_CONNECTION * s, PACKET * pkt) {
  unsigned char psk[512];
  size_t psklen;
  PACKET psk_identity;
  if (!PACKET_get_length_prefixed_2(pkt, &psk_identity)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3742, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return 0;
  }
  if (PACKET_remaining(&psk_identity) > 256) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3746, __func__), ossl_statem_fatal)((s), (50), (146), ((void *)0));
    return 0;
  }
  if (s->psk_server_callback == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3750, __func__), ossl_statem_fatal)((s), (80), (225), ((void *)0));
    return 0;
  }
  if (!PACKET_strndup(&psk_identity, &s->session->psk_identity)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3755, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  psklen = s->psk_server_callback(((s)->user_ssl), s->session->psk_identity, psk, (sizeof((psk))));
  if (psklen > 512) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3764, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  } else
    if (psklen == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3770, __func__), ossl_statem_fatal)((s), (115), (223), ((void *)0));
      return 0;
    }
  CRYPTO_free(s->s3.tmp.psk, "ssl/statem/statem_srvr.c", 3774);
  s->s3.tmp.psk = CRYPTO_memdup((psk), psklen, "ssl/statem/statem_srvr.c", 3775);
  OPENSSL_cleanse(psk, psklen);
  if (s->s3.tmp.psk == ((void *)0)) {
    s->s3.tmp.psklen = 0;
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3780, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  s->s3.tmp.psklen = psklen;
  return 1;
}

c_fn static int tls_process_cke_rsa(SSL_CONNECTION * s, PACKET * pkt) {
  size_t outlen;
  PACKET enc_premaster;
  EVP_PKEY * rsa = ((void *)0);
  unsigned char * rsa_decrypt = ((void *)0);
  int ret = 0;
  EVP_PKEY_CTX * ctx = ((void *)0);
  OSSL_PARAM params[3];
  OSSL_PARAM * p = params;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  rsa = s->cert->pkeys[0].privatekey;
  if (rsa == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3807, __func__), ossl_statem_fatal)((s), (80), (168), ((void *)0));
    return 0;
  }
  if (s->version == 256) {
    enc_premaster = *pkt;
  } else {
    if (!PACKET_get_length_prefixed_2(pkt, &enc_premaster) || PACKET_remaining(pkt) != 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3817, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      return 0;
    }
  }
  outlen = 48;
  rsa_decrypt = CRYPTO_malloc(outlen, "ssl/statem/statem_srvr.c", 3823);
  if (rsa_decrypt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3825, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ctx = EVP_PKEY_CTX_new_from_pkey(sctx->libctx, rsa, sctx->propq);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3831, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_decrypt_init(ctx) <= 0 || EVP_PKEY_CTX_set_rsa_padding(ctx, 7) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3848, __func__), ossl_statem_fatal)((s), (51), (147), ((void *)0));
    goto err;
  }
  *p++ = OSSL_PARAM_construct_uint(OSSL_ASYM_CIPHER_PARAM_tls_client_version, (unsigned int *)&s->client_version);
  if ((s->options & ((uint64_t)1 << (uint64_t)23)) != 0)
    *p++ = OSSL_PARAM_construct_uint(OSSL_ASYM_CIPHER_PARAM_tls_negotiated_version, (unsigned int *)&s->version);
  *p++ = OSSL_PARAM_construct_end();
  if (!EVP_PKEY_CTX_set_params(ctx, params) || EVP_PKEY_decrypt(ctx, rsa_decrypt, &outlen, PACKET_data(&enc_premaster), PACKET_remaining(&enc_premaster)) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3865, __func__), ossl_statem_fatal)((s), (51), (147), ((void *)0));
    goto err;
  }
  if (outlen != 48) {
    OPENSSL_cleanse(rsa_decrypt, 48);
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3875, __func__), ossl_statem_fatal)((s), (51), (147), ((void *)0));
    goto err;
  }
  if (!ssl_generate_master_secret(s, rsa_decrypt, outlen, 0)) {
    goto err;
  }
  ret = 1;
  err:
  CRYPTO_free(rsa_decrypt, "ssl/statem/statem_srvr.c", 3887);
  EVP_PKEY_CTX_free(ctx);
  return ret;
}

c_fn static int tls_process_cke_dhe(SSL_CONNECTION * s, PACKET * pkt) {
  EVP_PKEY * skey = ((void *)0);
  unsigned int i;
  const unsigned char * data;
  EVP_PKEY * ckey = ((void *)0);
  int ret = 0;
  if (!PACKET_get_net_2(pkt, &i) || PACKET_remaining(pkt) != i) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3901, __func__), ossl_statem_fatal)((s), (50), (148), ((void *)0));
    goto err;
  }
  skey = s->s3.tmp.pkey;
  if (skey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3906, __func__), ossl_statem_fatal)((s), (80), (171), ((void *)0));
    goto err;
  }
  if (PACKET_remaining(pkt) == 0L) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3911, __func__), ossl_statem_fatal)((s), (50), (171), ((void *)0));
    goto err;
  }
  if (!PACKET_get_bytes(pkt, &data, i)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3916, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ckey = EVP_PKEY_new();
  if (ckey == ((void *)0) || EVP_PKEY_copy_parameters(ckey, skey) == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3921, __func__), ossl_statem_fatal)((s), (80), (296), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_set1_encoded_public_key(ckey, data, i) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3926, __func__), ossl_statem_fatal)((s), (47), (108), ((void *)0));
    goto err;
  }
  if (ssl_derive(s, skey, ckey, 1) == 0) {
    goto err;
  }
  ret = 1;
  EVP_PKEY_free(s->s3.tmp.pkey);
  s->s3.tmp.pkey = ((void *)0);
  err:
  EVP_PKEY_free(ckey);
  return ret;
}

c_fn static int tls_process_cke_ecdhe(SSL_CONNECTION * s, PACKET * pkt) {
  EVP_PKEY * skey = s->s3.tmp.pkey;
  EVP_PKEY * ckey = ((void *)0);
  int ret = 0;
  if (PACKET_remaining(pkt) == 0L) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3951, __func__), ossl_statem_fatal)((s), (40), (311), ((void *)0));
    goto err;
  } else {
    unsigned int i;
    const unsigned char * data;
    if (!PACKET_get_1(pkt, &i) || i == 0 || !PACKET_get_bytes(pkt, &data, i) || PACKET_remaining(pkt) != 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3968, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      goto err;
    }
    if (skey == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3972, __func__), ossl_statem_fatal)((s), (80), (311), ((void *)0));
      goto err;
    }
    ckey = EVP_PKEY_new();
    if (ckey == ((void *)0) || EVP_PKEY_copy_parameters(ckey, skey) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3978, __func__), ossl_statem_fatal)((s), (80), (296), ((void *)0));
      goto err;
    }
    if (EVP_PKEY_set1_encoded_public_key(ckey, data, i) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 3983, __func__), ossl_statem_fatal)((s), (47), (108), ((void *)0));
      goto err;
    }
  }
  if (ssl_derive(s, skey, ckey, 1) == 0) {
    goto err;
  }
  ret = 1;
  EVP_PKEY_free(s->s3.tmp.pkey);
  s->s3.tmp.pkey = ((void *)0);
  err:
  EVP_PKEY_free(ckey);
  return ret;
}

c_fn static int tls_process_cke_srp(SSL_CONNECTION * s, PACKET * pkt) {
  unsigned int i;
  const unsigned char * data;
  if (!PACKET_get_net_2(pkt, &i) || !PACKET_get_bytes(pkt, &data, i)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4010, __func__), ossl_statem_fatal)((s), (50), (347), ((void *)0));
    return 0;
  }
  if ((s->srp_ctx.A = BN_bin2bn(data, i, ((void *)0))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4014, __func__), ossl_statem_fatal)((s), (80), ((3 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (BN_ucmp(s->srp_ctx.A, s->srp_ctx.N) >= 0 || BN_is_zero(s->srp_ctx.A)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4018, __func__), ossl_statem_fatal)((s), (47), (371), ((void *)0));
    return 0;
  }
  CRYPTO_free(s->session->srp_username, "ssl/statem/statem_srvr.c", 4021);
  s->session->srp_username = CRYPTO_strdup(s->srp_ctx.login, "ssl/statem/statem_srvr.c", 4022);
  if (s->session->srp_username == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4024, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!srp_generate_server_master_secret(s)) {
    return 0;
  }
  return 1;
}

c_fn static int tls_process_cke_gost(SSL_CONNECTION * s, PACKET * pkt) {
  EVP_PKEY_CTX * pkey_ctx;
  EVP_PKEY * client_pub_pkey = ((void *)0);
  EVP_PKEY * pk = ((void *)0);
  unsigned char premaster_secret[32];
  const unsigned char * start;
  size_t outlen = (sizeof((premaster_secret)));
  size_t inlen;
  unsigned long alg_a;
  GOST_KX_MESSAGE * pKX = ((void *)0);
  const unsigned char * ptr;
  int ret = 0;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  alg_a = s->s3.tmp.new_cipher->algorithm_auth;
  if (alg_a & 128U) {
    pk = s->cert->pkeys[6].privatekey;
    if (pk == ((void *)0)) {
      pk = s->cert->pkeys[5].privatekey;
    }
    if (pk == ((void *)0)) {
      pk = s->cert->pkeys[4].privatekey;
    }
  } else
    if (alg_a & 32U) {
      pk = s->cert->pkeys[4].privatekey;
    }
  pkey_ctx = EVP_PKEY_CTX_new_from_pkey(sctx->libctx, pk, sctx->propq);
  if (pkey_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4075, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (EVP_PKEY_decrypt_init(pkey_ctx) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4079, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  client_pub_pkey = tls_get_peer_pkey(s);
  if (client_pub_pkey) {
    if (EVP_PKEY_derive_set_peer(pkey_ctx, client_pub_pkey) <= 0)
      ERR_clear_error();
  }
  ptr = PACKET_data(pkt);
  pKX = d2i_GOST_KX_MESSAGE(((void *)0), &ptr, (long)PACKET_remaining(pkt));
  if (pKX == ((void *)0) || pKX->kxBlob == ((void *)0) || ASN1_TYPE_get(pKX->kxBlob) != 16) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4101, __func__), ossl_statem_fatal)((s), (50), (147), ((void *)0));
    goto err;
  }
  if (!PACKET_forward(pkt, ptr - PACKET_data(pkt))) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4106, __func__), ossl_statem_fatal)((s), (80), (147), ((void *)0));
    goto err;
  }
  if (PACKET_remaining(pkt) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4111, __func__), ossl_statem_fatal)((s), (80), (147), ((void *)0));
    goto err;
  }
  inlen = ASN1_STRING_get_length(pKX->kxBlob->value.sequence);
  if (inlen > 2147483647)
    goto err;
  start = ASN1_STRING_get0_data(pKX->kxBlob->value.sequence);
  if (EVP_PKEY_decrypt(pkey_ctx, premaster_secret, &outlen, start, inlen) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4124, __func__), ossl_statem_fatal)((s), (50), (147), ((void *)0));
    goto err;
  }
  if (!ssl_generate_master_secret(s, premaster_secret, outlen, 0)) {
    goto err;
  }
  if (EVP_PKEY_CTX_ctrl(pkey_ctx, -1, -1, 2, 2, ((void *)0)) > 0)
    s->statem.no_cert_verify = 1;
  ret = 1;
  err:
  EVP_PKEY_CTX_free(pkey_ctx);
  GOST_KX_MESSAGE_free(pKX);
  return ret;
}

c_fn static int tls_process_cke_gost18(SSL_CONNECTION * s, PACKET * pkt) {
  unsigned char rnd_dgst[32];
  EVP_PKEY_CTX * pkey_ctx = ((void *)0);
  EVP_PKEY * pk = ((void *)0);
  unsigned char premaster_secret[32];
  const unsigned char * start = ((void *)0);
  size_t outlen = (sizeof((premaster_secret)));
  size_t inlen = 0;
  int ret = 0;
  int cipher_nid = ossl_gost18_cke_cipher_nid(s);
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (cipher_nid == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4164, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ossl_gost_ukm(s, rnd_dgst) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4169, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  pk = s->cert->pkeys[6].privatekey != ((void *)0) ? s->cert->pkeys[6].privatekey : s->cert->pkeys[5].privatekey;
  if (pk == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4176, __func__), ossl_statem_fatal)((s), (80), (236), ((void *)0));
    goto err;
  }
  pkey_ctx = EVP_PKEY_CTX_new_from_pkey(sctx->libctx, pk, sctx->propq);
  if (pkey_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4182, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_decrypt_init(pkey_ctx) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4186, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_CTX_ctrl(pkey_ctx, -1, (1 << 10), 8, 32, rnd_dgst) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4193, __func__), ossl_statem_fatal)((s), (80), (274), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_CTX_ctrl(pkey_ctx, -1, (1 << 10), 12, cipher_nid, ((void *)0)) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4200, __func__), ossl_statem_fatal)((s), (80), (274), ((void *)0));
    goto err;
  }
  inlen = PACKET_remaining(pkt);
  start = PACKET_data(pkt);
  if (EVP_PKEY_decrypt(pkey_ctx, premaster_secret, &outlen, start, inlen) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4207, __func__), ossl_statem_fatal)((s), (50), (147), ((void *)0));
    goto err;
  }
  if (!ssl_generate_master_secret(s, premaster_secret, outlen, 0)) {
    goto err;
  }
  ret = 1;
  err:
  EVP_PKEY_CTX_free(pkey_ctx);
  return ret;
}

c_fn MSG_PROCESS_RETURN tls_process_client_key_exchange(SSL_CONNECTION * s, PACKET * pkt) {
  unsigned long alg_k;
  alg_k = s->s3.tmp.new_cipher->algorithm_mkey;
  if ((alg_k & (8U | 64U | 128U | 256U)) && !tls_process_cke_psk_preamble(s, pkt)) {
    goto err;
  }
  if (alg_k & 8U) {
    if (PACKET_remaining(pkt) != 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4243, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
      goto err;
    }
    if (!ssl_generate_master_secret(s, ((void *)0), 0, 0)) {
      goto err;
    }
  } else
    if (alg_k & (1U | 64U)) {
      if (!tls_process_cke_rsa(s, pkt)) {
        goto err;
      }
    } else
      if (alg_k & (2U | 256U)) {
        if (!tls_process_cke_dhe(s, pkt)) {
          goto err;
        }
      } else
        if (alg_k & (4U | 128U)) {
          if (!tls_process_cke_ecdhe(s, pkt)) {
            goto err;
          }
        } else
          if (alg_k & 32U) {
            if (!tls_process_cke_srp(s, pkt)) {
              goto err;
            }
          } else
            if (alg_k & 16U) {
              if (!tls_process_cke_gost(s, pkt)) {
                goto err;
              }
            } else
              if (alg_k & 512U) {
                if (!tls_process_cke_gost18(s, pkt)) {
                  goto err;
                }
              } else {
                (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4282, __func__), ossl_statem_fatal)((s), (80), (249), ((void *)0));
                goto err;
              }
  return MSG_PROCESS_CONTINUE_PROCESSING;
  err:
  CRYPTO_clear_free(s->s3.tmp.psk, s->s3.tmp.psklen, "ssl/statem/statem_srvr.c", 4289);
  s->s3.tmp.psk = ((void *)0);
  s->s3.tmp.psklen = 0;
  return MSG_PROCESS_ERROR;
}

c_fn WORK_STATE tls_post_process_client_key_exchange(SSL_CONNECTION * s, WORK_STATE wst) {
  if (s->statem.no_cert_verify || !received_client_cert(s)) {
    if (!ssl3_digest_cached_records(s, 0)) {
      return WORK_ERROR;
    }
    return WORK_FINISHED_CONTINUE;
  } else {
    if (!s->s3.handshake_buffer) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4350, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return WORK_ERROR;
    }
    if (!ssl3_digest_cached_records(s, 1)) {
      return WORK_ERROR;
    }
  }
  return WORK_FINISHED_CONTINUE;
}

c_fn static void tls_clear_pending_client_identity(SSL_CONNECTION * sc) {
  OSSL_STACK_OF_X509_free(sc->s3.tmp.pending_peer_chain);
  sc->s3.tmp.pending_peer_chain = ((void *)0);
  EVP_PKEY_free(sc->s3.tmp.pending_peer_rpk);
  sc->s3.tmp.pending_peer_rpk = ((void *)0);
}

c_fn static void tls_clear_client_verification_state(SSL_CONNECTION * sc, long verify_result) {
  OSSL_STACK_OF_X509_free(sc->verified_chain);
  sc->verified_chain = ((void *)0);
  X509_VERIFY_PARAM_move_peername(sc->param, ((void *)0));
  sc->dane.mdpth = -1;
  sc->dane.pdpth = -1;
  X509_free(sc->dane.mcert);
  sc->dane.mcert = ((void *)0);
  sc->dane.mtlsa = ((void *)0);
  sc->verify_result = verify_result;
}

c_fn MSG_PROCESS_RETURN tls_process_client_rpk(SSL_CONNECTION * sc, PACKET * pkt) {
  EVP_PKEY * peer_rpk = ((void *)0);
  if (!tls_process_rpk(sc, pkt, &peer_rpk)) {
    return MSG_PROCESS_ERROR;
  }
  tls_clear_pending_client_identity(sc);
  sc->s3.tmp.pending_peer_rpk = peer_rpk;
  if (peer_rpk != ((void *)0))
    tls_clear_client_verification_state(sc, 1);
  return MSG_PROCESS_CONTINUE_PROCESSING;
}

c_fn static WORK_STATE tls_post_process_client_rpk(SSL_CONNECTION * sc, WORK_STATE wst) {
  EVP_PKEY * peer_rpk = sc->s3.tmp.pending_peer_rpk;
  SSL_SESSION * new_sess = ((void *)0);
  (void)wst;
  if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536)))
    sc->statem.no_cert_verify = peer_rpk == ((void *)0);
  if (peer_rpk == ((void *)0)) {
    if ((sc->verify_mode & 2) && (sc->verify_mode & 1)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4426, __func__), ossl_statem_fatal)((sc), (116), (199), ((void *)0));
      goto err;
    }
  } else {
    int v_ok;
    if (sc->rwstate == 8)
      sc->rwstate = 1;
    v_ok = ssl_verify_rpk(sc, peer_rpk);
    if (v_ok > 0 && sc->rwstate == 8) {
      return WORK_MORE_A;
    }
    if (v_ok <= 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4441, __func__), ossl_statem_fatal)((sc), (ssl_x509err2alert(sc->verify_result)), (134), ((void *)0));
      goto err;
    }
  }
  if (sc->post_handshake_auth == SSL_PHA_REQUESTED) {
    if ((new_sess = ssl_session_dup(sc->session, 0)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4455, __func__), ossl_statem_fatal)((sc), (80), ((256 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    SSL_SESSION_free(sc->session);
    sc->session = new_sess;
  }
  if (peer_rpk != ((void *)0) || sc->post_handshake_auth != SSL_PHA_REQUESTED) {
    if (peer_rpk == ((void *)0))
      tls_clear_client_verification_state(sc, 0);
    ossl_session_set0_peer(sc->session, ((void *)0), peer_rpk, sc->verify_result);
    sc->s3.tmp.pending_peer_rpk = ((void *)0);
  }
  if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536))) {
    if (!ssl3_digest_cached_records(sc, 1)) {
      goto err;
    }
    if (!ssl_handshake_hash(sc, sc->cert_verify_hash, (sizeof((sc->cert_verify_hash))), &sc->cert_verify_hash_len)) {
      goto err;
    }
    sc->sent_tickets = 0;
  }
  return WORK_FINISHED_CONTINUE;
  err:
  tls_clear_pending_client_identity(sc);
  return WORK_ERROR;
}

c_fn MSG_PROCESS_RETURN tls_process_client_certificate(SSL_CONNECTION * s, PACKET * pkt) {
  MSG_PROCESS_RETURN ret = MSG_PROCESS_ERROR;
  X509 * x = ((void *)0);
  unsigned long l;
  const unsigned char * certstart;
  const unsigned char * certbytes;
  struct stack_st_X509 * sk = ((void *)0);
  PACKET spkt;
  PACKET context;
  size_t chainidx;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (s->rlayer.rrlmethod->set_plain_alerts != ((void *)0))
    s->rlayer.rrlmethod->set_plain_alerts(s->rlayer.rrl, 0);
  if (s->ext.client_cert_type == 2)
    return tls_process_client_rpk(s, pkt);
  if (s->ext.client_cert_type != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4523, __func__), ossl_statem_fatal)((s), (43), (247), ((void *)0));
    goto err;
  }
  if ((sk = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4528, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && (!PACKET_get_length_prefixed_1(pkt, &context) || (s->pha_context == ((void *)0) && PACKET_remaining(&context) != 0) || (s->pha_context != ((void *)0) && !PACKET_equal(&context, s->pha_context, s->pha_context_len)))) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4538, __func__), ossl_statem_fatal)((s), (50), (282), ((void *)0));
    goto err;
  }
  if (!PACKET_get_length_prefixed_3(pkt, &spkt) || PACKET_remaining(pkt) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4544, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    goto err;
  }
  for (chainidx = 0; PACKET_remaining(&spkt) > 0; chainidx++) {
    if (!PACKET_get_net_3(&spkt, &l) || !PACKET_get_bytes(&spkt, &certbytes, l)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4551, __func__), ossl_statem_fatal)((s), (50), (135), ((void *)0));
      goto err;
    }
    certstart = certbytes;
    x = X509_new_ex(sctx->libctx, sctx->propq);
    if (x == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4558, __func__), ossl_statem_fatal)((s), (50), ((11 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (d2i_X509(&x, (const unsigned char * *)&certbytes, l) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4562, __func__), ossl_statem_fatal)((s), (50), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (certbytes != (certstart + l)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4567, __func__), ossl_statem_fatal)((s), (50), (135), ((void *)0));
      goto err;
    }
    if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
      RAW_EXTENSION * rawexts = ((void *)0);
      PACKET extensions;
      if (!PACKET_get_length_prefixed_2(&spkt, &extensions)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4576, __func__), ossl_statem_fatal)((s), (50), (271), ((void *)0));
        goto err;
      }
      if (!tls_collect_extensions(s, &extensions, 4096, &rawexts, ((void *)0), chainidx == 0) || !tls_parse_all_extensions(s, 4096, rawexts, x, chainidx, PACKET_remaining(&spkt) == 0)) {
        CRYPTO_free(rawexts, "ssl/statem/statem_srvr.c", 4585);
        goto err;
      }
      CRYPTO_free(rawexts, "ssl/statem/statem_srvr.c", 4588);
    }
    if (!OPENSSL_sk_push(ossl_check_X509_sk_type(sk), ossl_check_X509_type(x))) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4592, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    x = ((void *)0);
  }
  tls_clear_pending_client_identity(s);
  s->s3.tmp.pending_peer_chain = sk;
  if (OPENSSL_sk_num(ossl_check_const_X509_sk_type(sk)) > 0)
    tls_clear_client_verification_state(s, 1);
  return MSG_PROCESS_CONTINUE_PROCESSING;
  err:
  X509_free(x);
  OSSL_STACK_OF_X509_free(sk);
  return ret;
}

c_fn WORK_STATE tls_post_process_client_certificate(SSL_CONNECTION * s, WORK_STATE wst) {
  struct stack_st_X509 * sk;
  SSL_SESSION * new_sess = ((void *)0);
  EVP_PKEY * pkey;
  int has_cert;
  int i;
  if (s->ext.client_cert_type == 2)
    return tls_post_process_client_rpk(s, wst);
  sk = s->s3.tmp.pending_peer_chain;
  (void)wst;
  has_cert = sk != ((void *)0) && OPENSSL_sk_num(ossl_check_const_X509_sk_type(sk)) > 0;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)))
    s->statem.no_cert_verify = !has_cert;
  if (!has_cert) {
    if ((s->verify_mode & 1) && (s->verify_mode & 2)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4644, __func__), ossl_statem_fatal)((s), (116), (199), ((void *)0));
      goto err;
    }
    if (s->s3.handshake_buffer && !ssl3_digest_cached_records(s, 0)) {
      goto err;
    }
  } else {
    if (s->rwstate == 8)
      s->rwstate = 1;
    ;
    i = ssl_verify_cert_chain(s, sk);
    if (i > 0 && s->rwstate == 8) {
      return WORK_MORE_A;
    }
    if (i <= 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4671, __func__), ossl_statem_fatal)((s), (ssl_x509err2alert(s->verify_result)), (134), ((void *)0));
      goto err;
    }
    pkey = X509_get0_pubkey(((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(sk), (0))));
    if (pkey == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4677, __func__), ossl_statem_fatal)((s), (40), (247), ((void *)0));
      goto err;
    }
  }
  if (s->post_handshake_auth == SSL_PHA_REQUESTED) {
    if ((new_sess = ssl_session_dup(s->session, 0)) == 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4691, __func__), ossl_statem_fatal)((s), (80), ((20 | (2 << 18L))), ((void *)0));
      goto err;
    }
    SSL_SESSION_free(s->session);
    s->session = new_sess;
  }
  if (!has_cert) {
    tls_clear_pending_client_identity(s);
    sk = ((void *)0);
    if (s->post_handshake_auth != SSL_PHA_REQUESTED)
      tls_clear_client_verification_state(s, 0);
  }
  if (has_cert || s->post_handshake_auth != SSL_PHA_REQUESTED) {
    ossl_session_set0_peer(s->session, sk, ((void *)0), s->verify_result);
    s->s3.tmp.pending_peer_chain = ((void *)0);
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && !ssl3_digest_cached_records(s, 1)) {
    goto err;
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if (!ssl_handshake_hash(s, s->cert_verify_hash, (sizeof((s->cert_verify_hash))), &s->cert_verify_hash_len)) {
      goto err;
    }
    s->sent_tickets = 0;
  }
  return WORK_FINISHED_CONTINUE;
  err:
  tls_clear_pending_client_identity(s);
  return WORK_ERROR;
}

c_fn CON_FUNC_RETURN tls_construct_server_certificate(SSL_CONNECTION * s, WPACKET * pkt) {
  CERT_PKEY * cpk = s->s3.tmp.cert;
  if (cpk == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4759, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && !WPACKET_put_bytes__((pkt), (0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4768, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return CON_FUNC_ERROR;
  }
  switch (s->ext.server_cert_type) {
  case 2:
    if (!tls_output_rpk(s, pkt, cpk)) {
      return 0;
    }
  break;
  case 0:
    if (!ssl3_output_cert_chain(s, pkt, cpk, 0)) {
      return 0;
    }
  break;
  default:
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4785, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return 0;
  }
  return CON_FUNC_SUCCESS;
}

c_fn static int create_ticket_prequel(SSL_CONNECTION * s, WPACKET * pkt, uint32_t age_add, unsigned char * tick_nonce) {
  uint32_t timeout = (uint32_t)(ossl_time2ticks(s->session->timeout) / ((uint64_t)1000000000));
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if (ossl_time_compare(s->session->timeout, ossl_ticks2time(((7 * 24 * 60 * 60)) * ((uint64_t)1000000000))) > 0)
      timeout = (7 * 24 * 60 * 60);
  } else
    if (s->hit)
      timeout = 0;
  if (!WPACKET_put_bytes__((pkt), (timeout), 4)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4843, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if (!WPACKET_put_bytes__((pkt), (age_add), 4) || !WPACKET_sub_memcpy__((pkt), (tick_nonce), (8), 1)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4850, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  }
  if (!WPACKET_start_sub_packet_len__((pkt), 2)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4857, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static CON_FUNC_RETURN construct_stateless_ticket(SSL_CONNECTION * s, WPACKET * pkt, uint32_t age_add, unsigned char * tick_nonce) {
  unsigned char * senc = ((void *)0);
  EVP_CIPHER_CTX * ctx = ((void *)0);
  SSL_HMAC hctx;
  SSL_HMAC * constructed_hctx = ((void *)0);
  unsigned char * p;
  unsigned char * encdata1;
  unsigned char * encdata2;
  unsigned char * macdata1;
  unsigned char * macdata2;
  const unsigned char * const_p;
  int len;
  int slen_full;
  int slen;
  int lenfinal;
  SSL_SESSION * sess;
  size_t hlen;
  SSL_CTX * tctx = s->session_ctx;
  unsigned char iv[16];
  unsigned char key_name[16];
  int iv_len;
  CON_FUNC_RETURN ok = CON_FUNC_ERROR;
  size_t macoffset;
  size_t macendoffset;
  SSL * ssl = ((s)->user_ssl);
  SSL_CTX * sctx = ((s)->ssl.ctx);
  slen_full = i2d_SSL_SESSION(s->session, ((void *)0));
  if (slen_full == 0 || slen_full > 65280) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4893, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  senc = CRYPTO_malloc(slen_full, "ssl/statem/statem_srvr.c", 4896);
  if (senc == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4898, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ctx = EVP_CIPHER_CTX_new();
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4904, __func__), ossl_statem_fatal)((s), (80), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((constructed_hctx = ssl_hmac_construct(tctx, &hctx)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4908, __func__), ossl_statem_fatal)((s), (80), ((20 | (2 << 18L))), ((void *)0));
    goto err;
  }
  p = senc;
  if (!i2d_SSL_SESSION(s->session, &p)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4914, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  const_p = senc;
  sess = d2i_SSL_SESSION_ex(((void *)0), &const_p, slen_full, sctx->libctx, sctx->propq);
  if (sess == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4925, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  slen = i2d_SSL_SESSION(sess, ((void *)0));
  if (slen == 0 || slen > slen_full) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4932, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    SSL_SESSION_free(sess);
    goto err;
  }
  p = senc;
  if (!i2d_SSL_SESSION(sess, &p)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4938, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    SSL_SESSION_free(sess);
    goto err;
  }
  SSL_SESSION_free(sess);
  if (tctx->ext.ticket_key_evp_cb != ((void *)0) || tctx->ext.ticket_key_cb != ((void *)0)) {
    int ret = 0;
    if (tctx->ext.ticket_key_evp_cb != ((void *)0))
      ret = tctx->ext.ticket_key_evp_cb(ssl, key_name, iv, ctx, ssl_hmac_get0_EVP_MAC_CTX(&hctx), 1);
    else
      if (tctx->ext.ticket_key_cb != ((void *)0))
        ret = tctx->ext.ticket_key_cb(ssl, key_name, iv, ctx, ssl_hmac_get0_HMAC_CTX(&hctx), 1);
    if (ret == 0) {
      if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
        ok = CON_FUNC_DONT_SEND;
        goto err;
      }
      if (!WPACKET_put_bytes__((pkt), (0), 4) || !WPACKET_put_bytes__((pkt), (0), 2)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4980, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      CRYPTO_free(senc, "ssl/statem/statem_srvr.c", 4983);
      EVP_CIPHER_CTX_free(ctx);
      ssl_hmac_destruct(constructed_hctx);
      return CON_FUNC_SUCCESS;
    }
    if (ret < 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4989, __func__), ossl_statem_fatal)((s), (80), (234), ((void *)0));
      goto err;
    }
    iv_len = EVP_CIPHER_CTX_get_iv_length(ctx);
    if (iv_len < 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 4994, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  } else {
    iv_len = EVP_CIPHER_get_iv_length(sctx->tktenc);
    if (iv_len < 0 || RAND_bytes_ex(sctx->libctx, iv, iv_len, 0) <= 0 || !EVP_EncryptInit_ex(ctx, sctx->tktenc, ((void *)0), tctx->ext.secure->tick_aes_key, iv) || !ssl_hmac_init(&hctx, tctx->ext.secure->tick_hmac_key, (sizeof((tctx->ext.secure->tick_hmac_key))), "SHA256")) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 5006, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    memcpy(key_name, tctx->ext.tick_key_name, (sizeof((tctx->ext.tick_key_name))));
  }
  if (!create_ticket_prequel(s, pkt, age_add, tick_nonce)) {
    goto err;
  }
  if (!WPACKET_get_total_written(pkt, &macoffset) || !WPACKET_memcpy(pkt, key_name, (sizeof((key_name)))) || !WPACKET_memcpy(pkt, iv, iv_len) || !WPACKET_reserve_bytes(pkt, slen + 32, &encdata1) || !EVP_EncryptUpdate(ctx, encdata1, &len, senc, slen) || !WPACKET_allocate_bytes(pkt, len, &encdata2) || encdata1 != encdata2 || !EVP_EncryptFinal(ctx, encdata1 + len, &lenfinal) || !WPACKET_allocate_bytes(pkt, lenfinal, &encdata2) || encdata1 + len != encdata2 || len + lenfinal > slen + 32 || !WPACKET_get_total_written(pkt, &macendoffset) || !ssl_hmac_update(&hctx, (unsigned char *)s->init_buf->data + macoffset, macendoffset - macoffset) || !WPACKET_reserve_bytes(pkt, 64, &macdata1) || !ssl_hmac_final(&hctx, macdata1, &hlen, 64) || hlen > 64 || !WPACKET_allocate_bytes(pkt, hlen, &macdata2) || macdata1 != macdata2) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 5042, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (!WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 5048, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ok = CON_FUNC_SUCCESS;
  err:
  CRYPTO_free(senc, "ssl/statem/statem_srvr.c", 5054);
  EVP_CIPHER_CTX_free(ctx);
  ssl_hmac_destruct(constructed_hctx);
  return ok;
}

c_fn static int construct_stateful_ticket(SSL_CONNECTION * s, WPACKET * pkt, uint32_t age_add, unsigned char * tick_nonce) {
  if (!create_ticket_prequel(s, pkt, age_add, tick_nonce)) {
    return 0;
  }
  if (!WPACKET_memcpy(pkt, s->session->session_id, s->session->session_id_length) || !WPACKET_close(pkt)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 5072, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static void tls_update_ticket_counts(SSL_CONNECTION * s) {
  s->sent_tickets++;
  s->next_ticket_nonce++;
  if (s->ext.extra_tickets_expected > 0)
    s->ext.extra_tickets_expected.-;
}

c_union c2lean_anon_1 {
  unsigned char age_add_c[4];
  uint32_t age_add;
};

c_fn CON_FUNC_RETURN tls_construct_new_session_ticket(SSL_CONNECTION * s, WPACKET * pkt) {
  SSL_CTX * tctx = s->session_ctx;
  unsigned char tick_nonce[8];
  union c2lean_anon_1 age_add_u;
  CON_FUNC_RETURN ret = CON_FUNC_ERROR;
  age_add_u.age_add = 0;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    size_t i;
    size_t hashlen;
    uint64_t nonce;
    static const unsigned char nonce_label[10] = {
      114, 101, 115, 117, 109, 112, 116, 105,
      111, 110
    };
    const EVP_MD * md = ssl_handshake_md(s);
    int hashleni = EVP_MD_get_size(md);
    if (!__builtin_expect(!!((hashleni > 0) != 0), 1)) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 5116, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    hashlen = (size_t)hashleni;
    if (s->sent_tickets != 0 || s->hit) {
      SSL_SESSION * new_sess = ssl_session_dup(s->session, 0);
      if (new_sess == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 5130, __func__), ossl_statem_fatal)((s), (80), ((20 | (2 << 18L))), ((void *)0));
        goto err;
      }
      SSL_SESSION_free(s->session);
      s->session = new_sess;
    }
    if (!ssl_generate_session_id(s, s->session)) {
      goto err;
    }
    if (RAND_bytes_ex(((s)->ssl.ctx)->libctx, age_add_u.age_add_c, (sizeof((age_add_u))), 0) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 5145, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    s->session->ext.tick_age_add = age_add_u.age_add;
    nonce = s->next_ticket_nonce;
    for (i = 8; i > 0; i.-) {
      tick_nonce[i - 1] = (unsigned char)(nonce & 255);
      nonce >>= 8;
    }
    if (!tls13_hkdf_expand(s, md, s->resumption_master_secret, nonce_label, (sizeof((nonce_label))), tick_nonce, 8, s->session->master_key, hashlen, 1)) {
      goto err;
    }
    s->session->master_key_length = hashlen;
    s->session->time = ossl_time_now();
    ssl_session_calculate_timeout(s->session);
    if (s->s3.alpn_selected != ((void *)0)) {
      CRYPTO_free(s->session->ext.alpn_selected, "ssl/statem/statem_srvr.c", 5171);
      s->session->ext.alpn_selected = CRYPTO_memdup((s->s3.alpn_selected), s->s3.alpn_selected_len, "ssl/statem/statem_srvr.c", 5172);
      if (s->session->ext.alpn_selected == ((void *)0)) {
        s->session->ext.alpn_selected_len = 0;
        (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 5175, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
        goto err;
      }
      s->session->ext.alpn_selected_len = s->s3.alpn_selected_len;
    } else {
      CRYPTO_free(s->session->ext.alpn_selected, "ssl/statem/statem_srvr.c", 5187);
      s->session->ext.alpn_selected = ((void *)0);
      s->session->ext.alpn_selected_len = 0;
    }
    s->session->ext.max_early_data = s->max_early_data;
  }
  if (tctx->generate_ticket_cb != ((void *)0) && tctx->generate_ticket_cb(((s)->user_ssl), tctx->ticket_cb_data) == 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 5195, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && ((s->options & ((uint64_t)1 << (uint64_t)14)) != 0 || (s->max_early_data > 0 && (s->options & ((uint64_t)1 << (uint64_t)24)) == 0))) {
    if (!construct_stateful_ticket(s, pkt, age_add_u.age_add, tick_nonce)) {
      goto err;
    }
  } else {
    CON_FUNC_RETURN tmpret;
    tmpret = construct_stateless_ticket(s, pkt, age_add_u.age_add, tick_nonce);
    if (tmpret != CON_FUNC_SUCCESS) {
      if (tmpret == CON_FUNC_DONT_SEND) {
        ret = CON_FUNC_DONT_SEND;
        tls_update_ticket_counts(s);
      }
      goto err;
    }
  }
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if (!tls_construct_extensions(s, pkt, 8192, ((void *)0), 0)) {
      goto err;
    }
    tls_update_ticket_counts(s);
    ssl_update_cache(s, 2);
  }
  ret = CON_FUNC_SUCCESS;
  err:
  return ret;
}

c_fn int tls_construct_cert_status_body(SSL_CONNECTION * s, OCSP_RESPONSE * resp, WPACKET * pkt) {
  unsigned char * respder = ((void *)0);
  int resplen = 0;
  if (!WPACKET_put_bytes__((pkt), (s->ext.status_type), 1)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 5254, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  resplen = i2d_OCSP_RESPONSE(resp, &respder);
  if (!WPACKET_sub_memcpy__((pkt), (respder), (resplen), 3)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 5263, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    CRYPTO_free(respder, "ssl/statem/statem_srvr.c", 5264);
    return 0;
  }
  CRYPTO_free(respder, "ssl/statem/statem_srvr.c", 5268);
  return 1;
}

c_fn CON_FUNC_RETURN tls_construct_cert_status(SSL_CONNECTION * s, WPACKET * pkt) {
  OCSP_RESPONSE * resp;
  resp = ossl_get_ocsp_response(s, 0);
  if (resp == ((void *)0))
    return CON_FUNC_DONT_SEND;
  if (!tls_construct_cert_status_body(s, resp, pkt)) {
    return CON_FUNC_ERROR;
  }
  return CON_FUNC_SUCCESS;
}

c_fn MSG_PROCESS_RETURN tls_process_next_proto(SSL_CONNECTION * s, PACKET * pkt) {
  PACKET next_proto;
  PACKET padding;
  size_t next_proto_len;
  if (!PACKET_get_length_prefixed_1(pkt, &next_proto) || !PACKET_get_length_prefixed_1(pkt, &padding) || PACKET_remaining(pkt) > 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 5309, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  if (!PACKET_memdup(&next_proto, &s->ext.npn, &next_proto_len)) {
    s->ext.npn_len = 0;
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 5315, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  s->ext.npn_len = (unsigned char)next_proto_len;
  return MSG_PROCESS_CONTINUE_READING;
}

c_fn static CON_FUNC_RETURN tls_construct_encrypted_extensions(SSL_CONNECTION * s, WPACKET * pkt) {
  if (!tls_construct_extensions(s, pkt, 1024, ((void *)0), 0)) {
    return CON_FUNC_ERROR;
  }
  return CON_FUNC_SUCCESS;
}

c_fn MSG_PROCESS_RETURN tls_process_end_of_early_data(SSL_CONNECTION * s, PACKET * pkt) {
  if (PACKET_remaining(pkt) != 0) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 5340, __func__), ossl_statem_fatal)((s), (50), (159), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  if (s->early_data_state != SSL_EARLY_DATA_READING && s->early_data_state != SSL_EARLY_DATA_READ_RETRY) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 5346, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  if (RECORD_LAYER_processed_read_pending(&s->rlayer)) {
    (ERR_new(), ERR_set_debug("ssl/statem/statem_srvr.c", 5355, __func__), ossl_statem_fatal)((s), (10), (182), ((void *)0));
    return MSG_PROCESS_ERROR;
  }
  s->early_data_state = SSL_EARLY_DATA_FINISHED_READING;
  if (!(&(s)->ssl)->method->ssl3_enc->change_cipher_state(s, 128 | (32 | 1))) {
    return MSG_PROCESS_ERROR;
  }
  return MSG_PROCESS_CONTINUE_READING;
}

c_tu_end sourceTU

end OpenSSL.SslStatem.StatemSrvr
