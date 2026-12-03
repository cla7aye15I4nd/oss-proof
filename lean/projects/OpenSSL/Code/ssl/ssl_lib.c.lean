import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.SslLib

open C99

c_tu_begin sourceTU "ssl/ssl_lib.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef long __ssize_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_typedef __off_t off_t;

c_typedef __ssize_t ssize_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_typedef ssize_t ossl_ssize_t;

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_insert(OPENSSL_STACK * sk, const void * data, int where);

c_proto void * OPENSSL_sk_delete(OPENSSL_STACK * st, int loc);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_proto OPENSSL_STACK * OPENSSL_sk_dup(const OPENSSL_STACK * st);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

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

c_fwd struct x509_lookup_st;

c_typedef struct x509_lookup_st X509_LOOKUP;

c_fwd struct x509_lookup_method_st;

c_typedef struct x509_lookup_method_st X509_LOOKUP_METHOD;

c_fwd struct X509_VERIFY_PARAM_st;

c_typedef struct X509_VERIFY_PARAM_st X509_VERIFY_PARAM;

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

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

c_fwd struct ocsp_responder_id_st;

c_typedef struct ocsp_responder_id_st OCSP_RESPID;

c_fwd struct sct_st;

c_typedef struct sct_st SCT;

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

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_proto size_t OPENSSL_strnlen(const char * str, size_t maxlen);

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

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void * CRYPTO_realloc_array(void * addr, size_t num, size_t size, const char * file, int line);

c_pp "void * CRYPTO_secure_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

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

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto void BUF_MEM_free(BUF_MEM * a);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto int BIO_test_flags(const BIO * b, int flags);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int BIO_method_type(const BIO * b);

c_typedef_fn int BIO_info_cb(BIO *, int, int);

c_struct bio_msg_st {
  void * data;
  size_t data_len;
  BIO_ADDR * peer;
  BIO_ADDR * local;
  uint64_t flags;
};

c_typedef struct bio_msg_st BIO_MSG;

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

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto int BIO_up_ref(BIO * a);

c_proto int BIO_get_rpoll_descriptor(BIO * b, BIO_POLL_DESCRIPTOR * desc);

c_proto int BIO_get_wpoll_descriptor(BIO * b, BIO_POLL_DESCRIPTOR * desc);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto long BIO_int_ctrl(BIO * bp, int cmd, long larg, int iarg);

c_proto BIO * BIO_push(BIO * b, BIO * append);

c_proto BIO * BIO_pop(BIO * b);

c_proto void BIO_free_all(BIO * a);

c_proto BIO * BIO_find_type(BIO * b, int bio_type);

c_proto BIO * BIO_next(BIO * b);

c_proto int BIO_get_retry_reason(BIO * bio);

c_proto const BIO_METHOD * BIO_s_socket(void);

c_proto const BIO_METHOD * BIO_f_buffer(void);

c_proto const BIO_METHOD * BIO_s_datagram(void);

c_proto int BIO_ADDR_copy(BIO_ADDR * dst, const BIO_ADDR * src);

c_proto void BIO_ADDR_clear(BIO_ADDR * ap);

c_proto int BIO_ADDR_family(const BIO_ADDR * ap);

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_typedef int (*OPENSSL_LH_COMPFUNC)(const void *, const void *);

c_typedef int (*OPENSSL_LH_COMPFUNCTHUNK)(const void *, const void *, OPENSSL_LH_COMPFUNC);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNC)(const void *);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNCTHUNK)(const void *, OPENSSL_LH_HASHFUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNC)(void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNC_THUNK)(void *, OPENSSL_LH_DOALL_FUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG)(void *, void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG_THUNK)(void *, void *, OPENSSL_LH_DOALL_FUNCARG);

c_fwd struct lhash_st;

c_typedef struct lhash_st OPENSSL_LHASH;

c_proto OPENSSL_LHASH * OPENSSL_LH_new(OPENSSL_LH_HASHFUNC h, OPENSSL_LH_COMPFUNC c);

c_proto OPENSSL_LHASH * OPENSSL_LH_set_thunks(OPENSSL_LHASH * lh, OPENSSL_LH_HASHFUNCTHUNK hw, OPENSSL_LH_COMPFUNCTHUNK cw, OPENSSL_LH_DOALL_FUNC_THUNK daw, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw);

c_proto void OPENSSL_LH_free(OPENSSL_LHASH * lh);

c_proto void * OPENSSL_LH_retrieve(OPENSSL_LHASH * lh, const void * data);

c_proto unsigned long OPENSSL_LH_num_items(const OPENSSL_LHASH * lh);

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_LIB(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return 2;
  return (errcode >> 23L) & 255;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_peek_error(void);

c_proto void ERR_clear_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_uint32(const char * key, uint32_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_uint64(const char * key, uint64_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto const char * OBJ_nid2sn(int n);

c_proto const void * OBJ_bsearch_(const void * key, const void * base, int num, int size, int (*cmp)(const void *, const void *));

c_proto const OSSL_PROVIDER * EVP_MD_get0_provider(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto int EVP_MD_CTX_get_size_ex(const EVP_MD_CTX * ctx);

c_proto const OSSL_PROVIDER * EVP_CIPHER_get0_provider(const EVP_CIPHER * cipher);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_CIPHER_up_ref(EVP_CIPHER * cipher);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_MD_CTX_copy_ex(EVP_MD_CTX * out, const EVP_MD_CTX * in);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto int EVP_Digest(const void * data, size_t count, unsigned char * md, unsigned int * size, const EVP_MD * type, ENGINE * impl);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_MD_up_ref(EVP_MD * md);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_CIPHER_get_params(EVP_CIPHER * cipher, OSSL_PARAM * params);

c_proto const EVP_MD * EVP_get_digestbyname(const char * name);

c_proto EVP_MAC * EVP_MAC_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto void EVP_MAC_free(EVP_MAC * mac);

c_proto int EVP_PKEY_get_security_bits(const EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_fwd struct stack_st_X509_NAME;

c_typedef void (*sk_X509_NAME_freefunc)(X509_NAME *);

c_typedef X509_NAME * (*sk_X509_NAME_copyfunc)(const X509_NAME *);

c_fn static inline void sk_X509_NAME_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_NAME_freefunc freefunc = (sk_X509_NAME_freefunc)freefunc_arg;
  freefunc((X509_NAME *)ptr);
}

c_fn static inline void * sk_X509_NAME_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_NAME_copyfunc copyfunc = (sk_X509_NAME_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_NAME *)ptr);
}

c_fn static inline int sk_X509_NAME_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_NAME *const *, const X509_NAME *const *) = (int (*)(const X509_NAME *const *, const X509_NAME *const *))(cmp);
  const X509_NAME *const * at = (const X509_NAME *const *)a;
  const X509_NAME *const * bt = (const X509_NAME *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_NAME * ossl_check_X509_NAME_type(X509_NAME * ptr) {
  return ptr;
}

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

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef void (*sk_X509_EXTENSION_freefunc)(X509_EXTENSION *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_EXTENSION_sk_type(struct stack_st_X509_EXTENSION * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_EXTENSION_freefunc_type(sk_X509_EXTENSION_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_fwd struct stack_st_OCSP_RESPONSE;

c_typedef void (*sk_OCSP_RESPONSE_freefunc)(OCSP_RESPONSE *);

c_fn static inline void sk_OCSP_RESPONSE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OCSP_RESPONSE_freefunc freefunc = (sk_OCSP_RESPONSE_freefunc)freefunc_arg;
  freefunc((OCSP_RESPONSE *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OCSP_RESPONSE_num(const struct stack_st_OCSP_RESPONSE * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OCSP_RESPONSE * sk_OCSP_RESPONSE_value(const struct stack_st_OCSP_RESPONSE * sk, int idx) {
  return (OCSP_RESPONSE *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OCSP_RESPONSE_pop_free(struct stack_st_OCSP_RESPONSE * sk, sk_OCSP_RESPONSE_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OCSP_RESPONSE_freefunc_thunk;
  sk = (struct stack_st_OCSP_RESPONSE *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_proto X509_STORE * X509_STORE_new(void);

c_proto void X509_STORE_free(X509_STORE * xs);

c_proto int X509_STORE_up_ref(X509_STORE * xs);

c_proto X509_LOOKUP * X509_STORE_add_lookup(X509_STORE * xs, X509_LOOKUP_METHOD * m);

c_proto X509_LOOKUP_METHOD * X509_LOOKUP_hash_dir(void);

c_proto X509_LOOKUP_METHOD * X509_LOOKUP_file(void);

c_proto X509_LOOKUP_METHOD * X509_LOOKUP_store(void);

c_proto int X509_LOOKUP_ctrl(X509_LOOKUP * ctx, int cmd, const char * argc, long argl, char * * ret);

c_proto int X509_LOOKUP_ctrl_ex(X509_LOOKUP * ctx, int cmd, const char * argc, long argl, char * * ret, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int X509_STORE_load_path(X509_STORE * xs, const char * path);

c_proto int X509_STORE_load_file_ex(X509_STORE * xs, const char * file, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int X509_STORE_load_store_ex(X509_STORE * xs, const char * store, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int X509_STORE_set_default_paths_ex(X509_STORE * xs, OSSL_LIB_CTX * libctx, const char * propq);

c_proto X509_VERIFY_PARAM * X509_VERIFY_PARAM_new(void);

c_proto void X509_VERIFY_PARAM_free(X509_VERIFY_PARAM * param);

c_proto int X509_VERIFY_PARAM_inherit(X509_VERIFY_PARAM * to, const X509_VERIFY_PARAM * from);

c_proto int X509_VERIFY_PARAM_set1(X509_VERIFY_PARAM * to, const X509_VERIFY_PARAM * from);

c_proto int X509_VERIFY_PARAM_set_purpose(X509_VERIFY_PARAM * param, int purpose);

c_proto int X509_VERIFY_PARAM_set_trust(X509_VERIFY_PARAM * param, int trust);

c_proto void X509_VERIFY_PARAM_set_depth(X509_VERIFY_PARAM * param, int depth);

c_proto int X509_VERIFY_PARAM_set1_host(X509_VERIFY_PARAM * param, const char * name, size_t namelen);

c_proto int X509_VERIFY_PARAM_add1_host(X509_VERIFY_PARAM * param, const char * name, size_t namelen);

c_proto void X509_VERIFY_PARAM_set_hostflags(X509_VERIFY_PARAM * param, unsigned int flags);

c_proto char * X509_VERIFY_PARAM_get0_peername(const X509_VERIFY_PARAM * param);

c_proto void X509_VERIFY_PARAM_move_peername(X509_VERIFY_PARAM * arg0, X509_VERIFY_PARAM * arg1);

c_proto char * X509_VERIFY_PARAM_get1_ip_asc(X509_VERIFY_PARAM * param);

c_proto int X509_VERIFY_PARAM_set1_ip(X509_VERIFY_PARAM * param, const uint8_t * ip, size_t iplen);

c_proto int X509_VERIFY_PARAM_set1_ip_asc(X509_VERIFY_PARAM * param, const char * ipasc);

c_proto int X509_VERIFY_PARAM_add1_ip_asc(X509_VERIFY_PARAM * param, const char * ipasc);

c_proto int X509_VERIFY_PARAM_get_depth(const X509_VERIFY_PARAM * param);

c_proto extern X509_NAME * X509_NAME_dup(const X509_NAME * a);

c_proto extern EVP_PKEY * d2i_PUBKEY(EVP_PKEY * * a, const unsigned char * * in, long len);

c_proto extern int i2d_PUBKEY(const EVP_PKEY * a, unsigned char * * out);

c_proto extern void X509_EXTENSION_free(X509_EXTENSION * a);

c_proto extern void X509_NAME_free(X509_NAME * a);

c_proto extern void X509_free(X509 * a);

c_proto extern X509 * d2i_X509(X509 * * a, const unsigned char * * in, long len);

c_proto int X509_up_ref(X509 * x);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_proto int X509_check_private_key(const X509 * cert, const EVP_PKEY * pkey);

c_proto void OSSL_STACK_OF_X509_free(struct stack_st_X509 * certs);

c_proto void * X509_get_ext_d2i(const X509 * x, int nid, int * crit, int * idx);

c_fwd struct async_job_st;

c_typedef struct async_job_st ASYNC_JOB;

c_fwd struct async_wait_ctx_st;

c_typedef struct async_wait_ctx_st ASYNC_WAIT_CTX;

c_typedef int (*ASYNC_callback_fn)(void *);

c_proto ASYNC_WAIT_CTX * ASYNC_WAIT_CTX_new(void);

c_proto void ASYNC_WAIT_CTX_free(ASYNC_WAIT_CTX * ctx);

c_proto int ASYNC_WAIT_CTX_get_all_fds(ASYNC_WAIT_CTX * ctx, int * fd, size_t * numfds);

c_proto int ASYNC_WAIT_CTX_set_callback(ASYNC_WAIT_CTX * ctx, ASYNC_callback_fn callback, void * callback_arg);

c_proto int ASYNC_WAIT_CTX_get_status(ASYNC_WAIT_CTX * ctx);

c_proto int ASYNC_WAIT_CTX_get_changed_fds(ASYNC_WAIT_CTX * ctx, int * addfd, size_t * numaddfds, int * delfd, size_t * numdelfds);

c_proto int ASYNC_start_job(ASYNC_JOB * * job, ASYNC_WAIT_CTX * ctx, int * ret, int (*func)(void *), void * args, size_t size);

c_proto ASYNC_JOB * ASYNC_get_current_job(void);

c_fwd struct stack_st_SCT;

c_typedef void (*sk_SCT_freefunc)(SCT *);

c_typedef SCT * (*sk_SCT_copyfunc)(const SCT *);

c_fn static inline void sk_SCT_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_SCT_freefunc freefunc = (sk_SCT_freefunc)freefunc_arg;
  freefunc((SCT *)ptr);
}

c_fn static inline void * sk_SCT_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_SCT_copyfunc copyfunc = (sk_SCT_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const SCT *)ptr);
}

c_fn static inline int sk_SCT_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const SCT *const *, const SCT *const *) = (int (*)(const SCT *const *, const SCT *const *))(cmp);
  const SCT *const * at = (const SCT *const *)a;
  const SCT *const * bt = (const SCT *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline SCT * ossl_check_SCT_type(SCT * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SCT_sk_type(const struct stack_st_SCT * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_SCT_sk_type(struct stack_st_SCT * sk) {
  return (OPENSSL_STACK *)sk;
}

c_typedef enum { SCT_SOURCE_UNKNOWN, SCT_SOURCE_TLS_EXTENSION, SCT_SOURCE_X509V3_EXTENSION, SCT_SOURCE_OCSP_STAPLED_RESPONSE } sct_source_t;

c_typedef enum { SCT_VALIDATION_STATUS_NOT_SET, SCT_VALIDATION_STATUS_UNKNOWN_LOG, SCT_VALIDATION_STATUS_VALID, SCT_VALIDATION_STATUS_INVALID, SCT_VALIDATION_STATUS_UNVERIFIED, SCT_VALIDATION_STATUS_UNKNOWN_VERSION } sct_validation_status_t;

c_proto CT_POLICY_EVAL_CTX * CT_POLICY_EVAL_CTX_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto void CT_POLICY_EVAL_CTX_free(CT_POLICY_EVAL_CTX * ctx);

c_proto int CT_POLICY_EVAL_CTX_set1_cert(CT_POLICY_EVAL_CTX * ctx, X509 * cert);

c_proto int CT_POLICY_EVAL_CTX_set1_issuer(CT_POLICY_EVAL_CTX * ctx, X509 * issuer);

c_proto void CT_POLICY_EVAL_CTX_set_shared_CTLOG_STORE(CT_POLICY_EVAL_CTX * ctx, CTLOG_STORE * log_store);

c_proto void CT_POLICY_EVAL_CTX_set_time(CT_POLICY_EVAL_CTX * ctx, uint64_t time_in_ms);

c_proto void SCT_free(SCT * sct);

c_proto void SCT_LIST_free(struct stack_st_SCT * a);

c_proto int SCT_set_source(SCT * sct, sct_source_t source);

c_proto sct_validation_status_t SCT_get_validation_status(const SCT * sct);

c_proto int SCT_LIST_validate(const struct stack_st_SCT * scts, CT_POLICY_EVAL_CTX * ctx);

c_proto struct stack_st_SCT * o2i_SCT_LIST(struct stack_st_SCT * * a, const unsigned char * * pp, size_t len);

c_proto CTLOG_STORE * CTLOG_STORE_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto void CTLOG_STORE_free(CTLOG_STORE * store);

c_proto int CTLOG_STORE_load_file(CTLOG_STORE * store, const char * file);

c_proto int CTLOG_STORE_load_default_file(CTLOG_STORE * store);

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

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_SRTP_PROTECTION_PROFILE_sk_type(struct stack_st_SRTP_PROTECTION_PROFILE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_typedef int (*tls_session_ticket_ext_cb_fn)(SSL *, const unsigned char *, int, void *);

c_typedef int (*tls_session_secret_cb_fn)(SSL *, void *, int *, struct stack_st_SSL_CIPHER *, const SSL_CIPHER * *, void *);

c_typedef int (*SSL_custom_ext_add_cb_ex)(SSL *, unsigned int, unsigned int, const unsigned char * *, size_t *, X509 *, size_t, int *, void *);

c_typedef void (*SSL_custom_ext_free_cb_ex)(SSL *, unsigned int, unsigned int, const unsigned char *, void *);

c_typedef int (*SSL_custom_ext_parse_cb_ex)(SSL *, unsigned int, unsigned int, const unsigned char *, size_t, X509 *, size_t, int *, void *);

c_typedef int (*SSL_verify_cb)(int, X509_STORE_CTX *);

c_typedef int (*SSL_async_callback_fn)(SSL *, void *);

c_typedef int (*GEN_SESSION_CB)(SSL *, unsigned char *, unsigned int *);

c_typedef int (*SSL_CTX_npn_advertised_cb_func)(SSL *, const unsigned char * *, unsigned int *, void *);

c_typedef int (*SSL_CTX_npn_select_cb_func)(SSL *, unsigned char * *, unsigned char *, const unsigned char *, unsigned int, void *);

c_typedef int (*SSL_CTX_alpn_select_cb_func)(SSL *, const unsigned char * *, unsigned char *, const unsigned char *, unsigned int, void *);

c_typedef unsigned int (*SSL_psk_client_cb_func)(SSL *, const char *, char *, unsigned int, unsigned char *, unsigned int);

c_typedef unsigned int (*SSL_psk_server_cb_func)(SSL *, const char *, unsigned char *, unsigned int);

c_typedef int (*SSL_psk_find_session_cb_func)(SSL *, const unsigned char *, size_t, SSL_SESSION * *);

c_typedef int (*SSL_psk_use_session_cb_func)(SSL *, const EVP_MD *, const unsigned char * *, size_t *, SSL_SESSION * *);

c_proto int SSL_CTX_has_client_custom_ext(const SSL_CTX * ctx, unsigned int ext_type);

c_typedef void (*SSL_CTX_keylog_cb_func)(const SSL *, const char *);

c_proto const char * SSL_get_servername(const SSL * s, int type);

c_struct tls_session_ticket_ext_st {
  unsigned short length;
  void * data;
};

c_proto const SSL_METHOD * OSSL_QUIC_client_method(void);

c_proto const SSL_METHOD * OSSL_QUIC_client_thread_method(void);

c_proto const SSL_METHOD * OSSL_QUIC_server_method(void);

c_proto const SSL_METHOD * OSSL_QUIC_method(void);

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

c_proto int SSL_in_init(const SSL * s);

c_proto int SSL_in_before(const SSL * s);

c_proto int SSL_is_init_finished(const SSL * s);

c_proto SSL_CTX * SSL_CTX_new_ex(OSSL_LIB_CTX * libctx, const char * propq, const SSL_METHOD * meth);

c_proto int SSL_CTX_up_ref(SSL_CTX * ctx);

c_proto void SSL_CTX_free(SSL_CTX * arg0);

c_proto void SSL_CTX_set_cert_store(SSL_CTX * arg0, X509_STORE * arg1);

c_proto int SSL_want(const SSL * s);

c_proto int SSL_clear(SSL * s);

c_proto void SSL_CTX_flush_sessions_ex(SSL_CTX * ctx, time_t tm);

c_proto int SSL_get_rfd(const SSL * s);

c_proto int SSL_get_read_ahead(const SSL * s);

c_proto void SSL_set0_rbio(SSL * s, BIO * rbio);

c_proto void SSL_set0_wbio(SSL * s, BIO * wbio);

c_proto void SSL_set_bio(SSL * s, BIO * rbio, BIO * wbio);

c_proto BIO * SSL_get_rbio(const SSL * s);

c_proto BIO * SSL_get_wbio(const SSL * s);

c_proto int SSL_CTX_set_ciphersuites(SSL_CTX * ctx, const char * str);

c_proto void SSL_set_read_ahead(SSL * s, int yes);

c_proto int SSL_get_verify_mode(const SSL * s);

c_proto int SSL_get_verify_depth(const SSL * s);

c_proto SSL_verify_cb SSL_get_verify_callback(const SSL * s);

c_proto void SSL_set_verify(SSL * s, int mode, SSL_verify_cb callback);

c_proto void SSL_set_verify_depth(SSL * s, int depth);

c_proto time_t SSL_SESSION_get_time_ex(const SSL_SESSION * s);

c_proto int SSL_SESSION_up_ref(SSL_SESSION * ses);

c_proto void SSL_SESSION_free(SSL_SESSION * ses);

c_proto int SSL_set_session(SSL * to, SSL_SESSION * session);

c_proto int SSL_CTX_add_session(SSL_CTX * ctx, SSL_SESSION * session);

c_proto X509 * SSL_get0_peer_certificate(const SSL * s);

c_proto SSL * SSL_new(SSL_CTX * ctx);

c_proto int SSL_is_dtls(const SSL * s);

c_proto int SSL_CTX_is_server(const SSL_CTX * c);

c_proto int SSL_set_session_id_context(SSL * ssl, const unsigned char * sid_ctx, unsigned int sid_ctx_len);

c_proto int SSL_dane_tlsa_add(SSL * s, uint8_t usage, uint8_t selector, uint8_t mtype, const unsigned char * data, size_t dlen);

c_proto SSL_DANE * SSL_get0_dane(SSL * ssl);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_proto void SSL_free(SSL * ssl);

c_proto int SSL_accept(SSL * ssl);

c_proto int SSL_connect(SSL * ssl);

c_proto int SSL_read_ex(SSL * ssl, void * buf, size_t num, size_t * readbytes);

c_proto int SSL_write_ex(SSL * s, const void * buf, size_t num, size_t * written);

c_proto long SSL_ctrl(SSL * ssl, int cmd, long larg, void * parg);

c_proto long SSL_callback_ctrl(SSL * arg0, int arg1, void (*arg2)(void));

c_proto long SSL_CTX_callback_ctrl(SSL_CTX * arg0, int arg1, void (*arg2)(void));

c_proto int SSL_write_ex2(SSL * s, const void * buf, size_t num, uint64_t flags, size_t * written);

c_proto struct stack_st_SSL_CIPHER * SSL_get_ciphers(const SSL * s);

c_proto int SSL_do_handshake(SSL * s);

c_proto int SSL_shutdown(SSL * s);

c_proto int SSL_set_ssl_method(SSL * s, const SSL_METHOD * method);

c_proto void SSL_set_connect_state(SSL * s);

c_proto void SSL_set_accept_state(SSL * s);

c_proto int SSL_version(const SSL * ssl);

c_proto int SSL_CTX_load_verify_file(SSL_CTX * ctx, const char * CAfile);

c_proto int SSL_CTX_load_verify_dir(SSL_CTX * ctx, const char * CApath);

c_proto SSL_SESSION * SSL_get_session(const SSL * ssl);

c_proto SSL_CTX * SSL_get_SSL_CTX(const SSL * ssl);

c_proto void SSL_set_info_callback(SSL * ssl, void (*cb)(const SSL *, int, int));

c_typedef void (*c2lean_fnret_1)(const SSL *, int, int);

c_proto c2lean_fnret_1 SSL_get_info_callback(const SSL * ssl);

c_proto int SSL_get_ex_data_X509_STORE_CTX_idx(void);

c_proto struct stack_st_SSL_COMP * SSL_COMP_get_compression_methods(void);

c_proto int SSL_CTX_set_block_padding_ex(SSL_CTX * ctx, size_t app_block_size, size_t hs_block_size);

c_proto int SSL_set_block_padding_ex(SSL * ssl, size_t app_block_size, size_t hs_block_size);

c_proto SSL * SSL_get0_connection(SSL * s);

c_proto SSL * SSL_get0_listener(SSL * s);

c_proto SSL * SSL_get0_domain(SSL * s);

c_struct ssl_shutdown_ex_args_st {
  uint64_t quic_error_code;
  const char * quic_reason;
};

c_typedef struct ssl_shutdown_ex_args_st SSL_SHUTDOWN_EX_ARGS;

c_struct ssl_stream_reset_args_st {
  uint64_t quic_error_code;
};

c_typedef struct ssl_stream_reset_args_st SSL_STREAM_RESET_ARGS;

c_struct ssl_conn_close_info_st {
  uint64_t error_code;
  uint64_t frame_type;
  const char * reason;
  size_t reason_len;
  uint32_t flags;
};

c_typedef struct ssl_conn_close_info_st SSL_CONN_CLOSE_INFO;

c_typedef int (*ssl_ct_validation_cb)(const CT_POLICY_EVAL_CTX *, const struct stack_st_SCT *, void *);

c_proto int SSL_set_ct_validation_callback(SSL * s, ssl_ct_validation_cb callback, void * arg);

c_proto int SSL_CTX_set_ct_validation_callback(SSL_CTX * ctx, ssl_ct_validation_cb callback, void * arg);

c_enum { SSL_CT_VALIDATION_PERMISSIVE = 0, SSL_CT_VALIDATION_STRICT };

c_proto const struct stack_st_SCT * SSL_get0_peer_scts(SSL * s);

c_proto int OPENSSL_init_ssl(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings);

c_typedef int SSL_TICKET_STATUS;

c_typedef int SSL_TICKET_RETURN;

c_typedef int (*SSL_CTX_generate_session_ticket_fn)(SSL *, void *);

c_typedef SSL_TICKET_RETURN (*SSL_CTX_decrypt_session_ticket_fn)(SSL *, SSL_SESSION *, const unsigned char *, size_t, SSL_TICKET_STATUS, void *);

c_typedef unsigned int (*DTLS_timer_cb)(SSL *, unsigned int);

c_typedef int (*SSL_allow_early_data_cb_fn)(SSL *, void *);

c_proto const char * OSSL_default_cipher_list(void);

c_proto const char * OSSL_default_ciphersuites(void);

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

c_proto void ossl_statem_clear(SSL_CONNECTION * s);

c_proto void ossl_statem_send_fatal(SSL_CONNECTION * s, int al);

c_proto void ossl_statem_fatal(SSL_CONNECTION * s, int al, int reason, const char * fmt, ...);

c_proto int ossl_statem_in_error(const SSL_CONNECTION * s);

c_proto void ossl_statem_set_in_init(SSL_CONNECTION * s, int init);

c_proto int ossl_statem_get_in_handshake(SSL_CONNECTION * s);

c_proto int ossl_statem_check_finish_init(SSL_CONNECTION * s, int send);

c_proto int statem_flush(SSL_CONNECTION * s);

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

c_typedef int (*sk_danetls_record_compfunc)(const danetls_record *const *, const danetls_record *const *);

c_typedef void (*sk_danetls_record_freefunc)(danetls_record *);

c_typedef danetls_record * (*sk_danetls_record_copyfunc)(const danetls_record *);

c_fn static inline void sk_danetls_record_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_danetls_record_freefunc freefunc = (sk_danetls_record_freefunc)freefunc_arg;
  freefunc((danetls_record *)ptr);
}

c_fn static inline void * sk_danetls_record_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_danetls_record_copyfunc copyfunc = (sk_danetls_record_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const danetls_record *)ptr);
}

c_fn static inline int sk_danetls_record_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const danetls_record *const *, const danetls_record *const *) = (int (*)(const danetls_record *const *, const danetls_record *const *))(cmp);
  const danetls_record *const * at = (const danetls_record *const *)a;
  const danetls_record *const * bt = (const danetls_record *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_danetls_record_num(const struct stack_st_danetls_record * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline danetls_record * sk_danetls_record_value(const struct stack_st_danetls_record * sk, int idx) {
  return (danetls_record *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_danetls_record * sk_danetls_record_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_danetls_record_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_danetls_record_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_danetls_record_copyfunc_thunk);
  return (struct stack_st_danetls_record *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_danetls_record * sk_danetls_record_new_reserve(sk_danetls_record_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_danetls_record_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_danetls_record_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_danetls_record_copyfunc_thunk);
  return (struct stack_st_danetls_record *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_danetls_record_pop_free(struct stack_st_danetls_record * sk, sk_danetls_record_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_danetls_record_freefunc_thunk;
  sk = (struct stack_st_danetls_record *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_danetls_record_insert(struct stack_st_danetls_record * sk, danetls_record * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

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

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_zero(void) {
  return ossl_ticks2time(0);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_subtract(OSSL_TIME a, OSSL_TIME b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_sub_time(a.t, b.t, &err);
  return err ? ossl_time_zero() : r;
}

c_typedef void (*ossl_msg_cb)(int, int, int, const void *, size_t, SSL *, void *);

c_proto int ossl_ssl_get_error(const SSL * s, int i, int check_err);

c_fwd struct ssl_token_store_st;

c_typedef struct ssl_token_store_st SSL_TOKEN_STORE;

c_fwd struct quic_port_st;

c_typedef struct quic_port_st QUIC_PORT;

c_fwd struct quic_engine_st;

c_typedef struct quic_engine_st QUIC_ENGINE;

c_fwd struct quic_obj_st;

c_typedef struct quic_obj_st QUIC_OBJ;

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

c_proto void RECORD_LAYER_init(RECORD_LAYER * rl, SSL_CONNECTION * s);

c_proto int RECORD_LAYER_clear(RECORD_LAYER * rl);

c_proto int RECORD_LAYER_reset(RECORD_LAYER * rl);

c_proto int RECORD_LAYER_read_pending(const RECORD_LAYER * rl);

c_proto int RECORD_LAYER_processed_read_pending(const RECORD_LAYER * rl);

c_proto int RECORD_LAYER_write_pending(const RECORD_LAYER * rl);

c_proto int DTLS_RECORD_LAYER_buffered_app_data_pending(const RECORD_LAYER * rl);

c_proto int ossl_tls_handle_rlayer_return(SSL_CONNECTION * s, int writing, int ret, char * file, int line);

c_fwd struct quic_tls_st;

c_typedef struct quic_tls_st QUIC_TLS;

c_proto void ossl_quic_tls_clear(QUIC_TLS * qtls);

c_fwd struct crypto_mutex_st;

c_typedef struct crypto_mutex_st CRYPTO_MUTEX;

c_fwd struct crypto_condvar_st;

c_typedef struct crypto_condvar_st CRYPTO_CONDVAR;

c_proto void ossl_crypto_mutex_lock(CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_mutex_unlock(CRYPTO_MUTEX * mutex);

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

c_proto void ossl_dtls_rx_free(DTLS_RX * rx);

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

c_proto void ossl_ech_ctx_clear(OSSL_ECH_CTX * ce);

c_proto int ossl_ech_conn_init(SSL_CONNECTION * s, SSL_CTX * ctx, const SSL_METHOD * method);

c_proto void ossl_ech_conn_clear(OSSL_ECH_CONN * ec);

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

c_fn static unsigned long lh_SSL_SESSION_hfn_thunk(const void * data, OPENSSL_LH_HASHFUNC hfn) {
  unsigned long (*hfn_conv)(const SSL_SESSION *) = (unsigned long (*)(const SSL_SESSION *))hfn;
  return hfn_conv((const SSL_SESSION *)data);
}

c_fn static int lh_SSL_SESSION_cfn_thunk(const void * da, const void * db, OPENSSL_LH_COMPFUNC cfn) {
  int (*cfn_conv)(const SSL_SESSION *, const SSL_SESSION *) = (int (*)(const SSL_SESSION *, const SSL_SESSION *))cfn;
  return cfn_conv((const SSL_SESSION *)da, (const SSL_SESSION *)db);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_SSL_SESSION_free(struct lhash_st_SSL_SESSION * lh) {
  OPENSSL_LH_free((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline SSL_SESSION * lh_SSL_SESSION_retrieve(struct lhash_st_SSL_SESSION * lh, const SSL_SESSION * d) {
  return (SSL_SESSION *)OPENSSL_LH_retrieve((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_SSL_SESSION_num_items(struct lhash_st_SSL_SESSION * lh) {
  return OPENSSL_LH_num_items((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_SSL_SESSION_doall_thunk(void * node, OPENSSL_LH_DOALL_FUNC doall) {
  void (*doall_conv)(SSL_SESSION *) = (void (*)(SSL_SESSION *))doall;
  doall_conv((SSL_SESSION *)node);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_SSL_SESSION_doall_arg_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG doall) {
  void (*doall_conv)(SSL_SESSION *, void *) = (void (*)(SSL_SESSION *, void *))doall;
  doall_conv((SSL_SESSION *)node, arg);
}

c_pp "__attribute__((unused))"
c_fn static inline struct lhash_st_SSL_SESSION * lh_SSL_SESSION_new(unsigned long (*hfn)(const SSL_SESSION *), int (*cfn)(const SSL_SESSION *, const SSL_SESSION *)) {
  return (struct lhash_st_SSL_SESSION *)OPENSSL_LH_set_thunks(OPENSSL_LH_new((OPENSSL_LH_HASHFUNC)hfn, (OPENSSL_LH_COMPFUNC)cfn), lh_SSL_SESSION_hfn_thunk, lh_SSL_SESSION_cfn_thunk, lh_SSL_SESSION_doall_thunk, lh_SSL_SESSION_doall_arg_thunk);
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

c_struct x509_hs_cache_entry_st {
  unsigned char sha1_hash[20];
  X509 * cert;
};

c_typedef struct x509_hs_cache_entry_st X509_HS_CACHE_ENT;

c_fwd struct stack_st_X509_HS_CACHE_ENT;

c_typedef int (*sk_X509_HS_CACHE_ENT_compfunc)(const X509_HS_CACHE_ENT *const *, const X509_HS_CACHE_ENT *const *);

c_typedef void (*sk_X509_HS_CACHE_ENT_freefunc)(X509_HS_CACHE_ENT *);

c_typedef X509_HS_CACHE_ENT * (*sk_X509_HS_CACHE_ENT_copyfunc)(const X509_HS_CACHE_ENT *);

c_fn static inline void sk_X509_HS_CACHE_ENT_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_HS_CACHE_ENT_freefunc freefunc = (sk_X509_HS_CACHE_ENT_freefunc)freefunc_arg;
  freefunc((X509_HS_CACHE_ENT *)ptr);
}

c_fn static inline void * sk_X509_HS_CACHE_ENT_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_HS_CACHE_ENT_copyfunc copyfunc = (sk_X509_HS_CACHE_ENT_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_HS_CACHE_ENT *)ptr);
}

c_fn static inline int sk_X509_HS_CACHE_ENT_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_HS_CACHE_ENT *const *, const X509_HS_CACHE_ENT *const *) = (int (*)(const X509_HS_CACHE_ENT *const *, const X509_HS_CACHE_ENT *const *))(cmp);
  const X509_HS_CACHE_ENT *const * at = (const X509_HS_CACHE_ENT *const *)a;
  const X509_HS_CACHE_ENT *const * bt = (const X509_HS_CACHE_ENT *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_X509_HS_CACHE_ENT_num(const struct stack_st_X509_HS_CACHE_ENT * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_HS_CACHE_ENT * sk_X509_HS_CACHE_ENT_value(const struct stack_st_X509_HS_CACHE_ENT * sk, int idx) {
  return (X509_HS_CACHE_ENT *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_X509_HS_CACHE_ENT * sk_X509_HS_CACHE_ENT_new(sk_X509_HS_CACHE_ENT_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_X509_HS_CACHE_ENT_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_X509_HS_CACHE_ENT_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_X509_HS_CACHE_ENT_copyfunc_thunk);
  return (struct stack_st_X509_HS_CACHE_ENT *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_HS_CACHE_ENT * sk_X509_HS_CACHE_ENT_delete(struct stack_st_X509_HS_CACHE_ENT * sk, int i) {
  return (X509_HS_CACHE_ENT *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_X509_HS_CACHE_ENT_push(struct stack_st_X509_HS_CACHE_ENT * sk, X509_HS_CACHE_ENT * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_X509_HS_CACHE_ENT_pop_free(struct stack_st_X509_HS_CACHE_ENT * sk, sk_X509_HS_CACHE_ENT_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_X509_HS_CACHE_ENT_freefunc_thunk;
  sk = (struct stack_st_X509_HS_CACHE_ENT *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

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

c_enum { DTLS_BLOCKING_MODE_INHERIT, DTLS_BLOCKING_MODE_NONBLOCKING, DTLS_BLOCKING_MODE_BLOCKING };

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

c_typedef struct ssl3_enc_method SSL3_ENC_METHOD;

c_proto const char * ssl_protocol_to_string(int version);

c_fn static inline int ssl_has_cert_type(const SSL_CONNECTION * sc, unsigned char ct) {
  unsigned char * ptr;
  size_t len;
  if (sc->server) {
    ptr = sc->server_cert_type;
    len = sc->server_cert_type_len;
  } else {
    ptr = sc->client_cert_type;
    len = sc->client_cert_type_len;
  }
  if (ptr == ((void *)0))
    return 0;
  return memchr(ptr, ct, len) != ((void *)0);
}

c_fn static inline int ssl_has_cert(const SSL_CONNECTION * s, int idx) {
  if (idx < 0 || idx >= (int)s->ssl_pkey_num)
    return 0;
  if (ssl_has_cert_type(s, 2))
    return s->cert->pkeys[idx].privatekey != ((void *)0);
  return s->cert->pkeys[idx].x509 != ((void *)0) && s->cert->pkeys[idx].privatekey != ((void *)0);
}

c_proto int ossl_ssl_init(SSL * ssl, SSL_CTX * ctx, const SSL_METHOD * method, int type);

c_proto SSL * ossl_ssl_connection_new_int(SSL_CTX * ctx, SSL * user_ssl, const SSL_METHOD * method);

c_proto int ossl_ssl_copy_session_id(SSL * t, const SSL * f);

c_proto int ssl_read_internal(SSL * s, void * buf, size_t num, size_t * readbytes);

c_proto int ssl_write_internal(SSL * s, const void * buf, size_t num, uint64_t flags, size_t * written);

c_proto int ssl_clear_bad_session(SSL_CONNECTION * s);

c_proto CERT * ssl_cert_new(size_t ssl_pkey_num);

c_proto CERT * ssl_cert_dup(CERT * cert);

c_proto void ssl_cert_clear_certs(CERT * c);

c_proto void ssl_cert_free(CERT * c);

c_proto int ssl_has_matching_session_id(const SSL_CONNECTION * sc, const unsigned char * id, unsigned int id_len);

c_proto int ssl_cipher_id_cmp(const SSL_CIPHER * a, const SSL_CIPHER * b);

c_proto struct stack_st_SSL_CIPHER * ssl_create_cipher_list(SSL_CTX * ctx, struct stack_st_SSL_CIPHER * tls13_ciphersuites, struct stack_st_SSL_CIPHER * * cipher_list, struct stack_st_SSL_CIPHER * * cipher_list_by_id, const char * rule_str, CERT * c);

c_proto int ossl_bytes_to_cipher_list(SSL_CONNECTION * s, PACKET * cipher_suites, struct stack_st_SSL_CIPHER * * skp, struct stack_st_SSL_CIPHER * * scsvs, int fatal);

c_proto const SSL_CIPHER * ssl_get_cipher_by_char(SSL_CONNECTION * ssl, const unsigned char * ptr, int all);

c_proto void ssl_cert_set_cert_cb(CERT * c, int (*cb)(SSL *, void *), void * arg);

c_proto int ssl_security(const SSL_CONNECTION * s, int op, int bits, int nid, void * other);

c_proto int ssl_ctx_security(const SSL_CTX * ctx, int op, int bits, int nid, void * other);

c_proto int ssl_undefined_function(SSL * s);

c_proto int ssl_load_ciphers(SSL_CTX * ctx);

c_proto uint16_t ossl_grease_value(SSL_CONNECTION * s, int index);

c_proto int ssl_setup_sigalgs(SSL_CTX * ctx);

c_proto int ssl_load_groups(SSL_CTX * ctx);

c_proto int ssl_load_sigalgs(SSL_CTX * ctx);

c_proto int ssl_set_version_bound(int method_version, int version, int * bound);

c_proto void dtls1_stop_timer(SSL_CONNECTION * s);

c_proto void dtls1_clear_current_wrl_from_sent_buffer(SSL_CONNECTION * s);

c_proto SSL * ossl_dtls_new_listener(SSL_CTX * ctx, uint64_t flags);

c_proto SSL * ossl_dtls_get0_listener(const SSL * ssl);

c_proto int ossl_dtls_listen(SSL * ssl);

c_proto SSL * ossl_dtls_accept_connection(SSL * ssl, uint64_t flags);

c_proto void ossl_dtls_listener_set0_net_rbio(SSL * s, BIO * bio);

c_proto void ossl_dtls_listener_set0_net_wbio(SSL * s, BIO * bio);

c_proto BIO * ossl_dtls_listener_get_net_rbio(const SSL * s);

c_proto BIO * ossl_dtls_listener_get_net_wbio(const SSL * s);

c_proto void ossl_dtls_listener_unregister_established_conn(SSL * s, const BIO_ADDR * peer_addr);

c_proto size_t ossl_dtls_get_accept_connection_queue_len(SSL * ssl);

c_proto int ossl_dtls_get_value_uint(SSL * s, uint32_t class_, uint32_t id, uint64_t * value);

c_proto int ossl_dtls_set_value_uint(SSL * s, uint32_t class_, uint32_t id, uint64_t value);

c_proto int ossl_dtls_set_blocking_mode(SSL * s, int blocking);

c_proto int ossl_dtls_get_blocking_mode(const SSL * s);

c_proto int ssl_free_wbio_buffer(SSL_CONNECTION * s);

c_proto int tls13_export_keying_material_early(SSL_CONNECTION * s, unsigned char * out, size_t olen, const char * label, size_t llen, const unsigned char * context, size_t contextlen);

c_proto int tls13_alert_code(int code);

c_proto uint16_t tls1_shared_group(SSL_CONNECTION * s, int nmatch, int groups);

c_proto int tls1_set_groups_list(SSL_CTX * ctx, uint16_t * * grpext, size_t * grpextlen, uint16_t * * ksext, size_t * ksextlen, size_t * * tplext, size_t * tplextlen, const char * str);

c_proto int tls1_set_sigalgs_list(SSL_CTX * ctx, CERT * c, const char * str, int client);

c_proto int ssl_set_client_disabled(SSL_CONNECTION * s);

c_proto int ssl_cipher_disabled(const SSL_CONNECTION * s, const SSL_CIPHER * c, int op);

c_proto int ossl_adjust_domain_flags(uint64_t domain_flags, uint64_t * p_domain_flags);

c_proto int send_certificate_request(SSL_CONNECTION * s);

c_proto int custom_exts_copy_conn(custom_ext_methods * dst, const custom_ext_methods * src);

c_proto int custom_exts_copy_flags(custom_ext_methods * dst, const custom_ext_methods * src);

c_proto int ssl_ctx_system_config(SSL_CTX * ctx);

c_proto void ssl_evp_cipher_free(const EVP_CIPHER * cipher);

c_proto void ssl_evp_md_free(const EVP_MD * md);

c_proto int ssl_ctx_srp_ctx_free_intern(SSL_CTX * ctx);

c_proto int ssl_ctx_srp_ctx_init_intern(SSL_CTX * ctx);

c_pp "__attribute__((unused))"
c_fn static inline int ssl_tsan_lock(const SSL_CTX * ctx) {
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void ssl_tsan_unlock(const SSL_CTX * ctx) {
}

c_proto long ossl_ctrl_internal(SSL * s, int cmd, long larg, void * parg, int no_quic);

c_proto int X509_check_purpose(const X509 * x, int id, int ca);

c_proto uint32_t X509_get_key_usage(const X509 * x);

c_proto ASN1_OCTET_STRING * a2i_IPADDRESS(const char * ipasc);

c_proto int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_fwd struct stack_st_OCSP_RESPID;

c_typedef void (*sk_OCSP_RESPID_freefunc)(OCSP_RESPID *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OCSP_RESPID_sk_type(struct stack_st_OCSP_RESPID * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_OCSP_RESPID_freefunc_type(sk_OCSP_RESPID_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_fwd struct ocsp_single_response_st;

c_typedef struct ocsp_single_response_st OCSP_SINGLERESP;

c_fwd struct ocsp_basic_response_st;

c_typedef struct ocsp_basic_response_st OCSP_BASICRESP;

c_proto OCSP_BASICRESP * OCSP_response_get1_basic(OCSP_RESPONSE * resp);

c_proto int OCSP_resp_count(OCSP_BASICRESP * bs);

c_proto OCSP_SINGLERESP * OCSP_resp_get0(OCSP_BASICRESP * bs, int idx);

c_proto void * OCSP_SINGLERESP_get1_ext_d2i(OCSP_SINGLERESP * x, int nid, int * crit, int * idx);

c_proto extern void OCSP_BASICRESP_free(OCSP_BASICRESP * a);

c_proto extern void OCSP_RESPID_free(OCSP_RESPID * a);

c_proto extern void OCSP_RESPONSE_free(OCSP_RESPONSE * a);

c_proto void EVP_KDF_free(EVP_KDF * kdf);

c_proto EVP_KDF * EVP_KDF_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_global extern const char *const OSSL_CIPHER_PARAM_decrypt_only;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_mode;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_options;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_read_ahead;

c_fn static inline size_t to_hex(char * buf, uint8_t n, const char * hexdig) {
  *buf++ = hexdig[(n >> 4) & 15];
  *buf = hexdig[n & 15];
  return 2;
}

c_fn static inline size_t ossl_to_lowerhex(char * buf, uint8_t n) {
  static const char hexdig[17] = "0123456789abcdef";
  return to_hex(buf, n, hexdig);
}

c_proto struct ssl_connection_st * ossl_quic_obj_get0_handshake_layer(QUIC_OBJ * obj);

c_proto SSL * ossl_quic_new_listener(SSL_CTX * ctx, uint64_t flags);

c_proto SSL * ossl_quic_new_listener_from(SSL * ssl, uint64_t flags);

c_proto SSL * ossl_quic_new_from_listener(SSL * ssl, uint64_t flags);

c_proto SSL * ossl_quic_new_domain(SSL_CTX * ctx, uint64_t flags);

c_proto SSL_TOKEN_STORE * ossl_quic_new_token_store(void);

c_proto void ossl_quic_free_token_store(SSL_TOKEN_STORE * hdl);

c_proto int ossl_quic_write_flags(SSL * s, const void * buf, size_t len, uint64_t flags, size_t * written);

c_proto int ossl_quic_key_update(SSL * s, int update_type);

c_proto int ossl_quic_get_key_update_type(const SSL * s);

c_proto int ossl_quic_do_handshake(SSL * s);

c_proto int ossl_quic_set_connect_state(SSL * s, int raiseerrs);

c_proto int ossl_quic_set_accept_state(SSL * s, int raiseerrs);

c_proto int ossl_quic_has_pending(const SSL * s);

c_proto int ossl_quic_handle_events(SSL * s);

c_proto int ossl_quic_get_event_timeout(SSL * s, struct timeval * tv, int * is_infinite);

c_proto int ossl_quic_get_rpoll_descriptor(SSL * s, BIO_POLL_DESCRIPTOR * d);

c_proto int ossl_quic_get_wpoll_descriptor(SSL * s, BIO_POLL_DESCRIPTOR * d);

c_proto int ossl_quic_get_net_read_desired(SSL * s);

c_proto int ossl_quic_get_net_write_desired(SSL * s);

c_proto int ossl_quic_get_error(const SSL * s, int i);

c_proto int ossl_quic_want(const SSL * s);

c_proto int ossl_quic_conn_get_blocking_mode(const SSL * s);

c_proto int ossl_quic_conn_set_blocking_mode(SSL * s, int blocking);

c_proto int ossl_quic_conn_shutdown(SSL * s, uint64_t flags, const SSL_SHUTDOWN_EX_ARGS * args, size_t args_len);

c_proto int ossl_quic_conn_stream_conclude(SSL * s);

c_proto void ossl_quic_conn_set0_net_rbio(SSL * s, BIO * net_wbio);

c_proto void ossl_quic_conn_set0_net_wbio(SSL * s, BIO * net_wbio);

c_proto BIO * ossl_quic_conn_get_net_rbio(const SSL * s);

c_proto BIO * ossl_quic_conn_get_net_wbio(const SSL * s);

c_proto int ossl_quic_conn_set_initial_peer_addr(SSL * s, const BIO_ADDR * peer_addr);

c_proto SSL * ossl_quic_conn_stream_new(SSL * s, uint64_t flags);

c_proto SSL * ossl_quic_get0_connection(SSL * s);

c_proto SSL * ossl_quic_get0_listener(SSL * s);

c_proto SSL * ossl_quic_get0_domain(SSL * s);

c_proto int ossl_quic_get_domain_flags(const SSL * s, uint64_t * domain_flags);

c_proto int ossl_quic_get_stream_type(SSL * s);

c_proto uint64_t ossl_quic_get_stream_id(SSL * s);

c_proto int ossl_quic_is_stream_local(SSL * s);

c_proto int ossl_quic_set_default_stream_mode(SSL * s, uint32_t mode);

c_proto int ossl_quic_set_incoming_stream_policy(SSL * s, int policy, uint64_t aec);

c_proto SSL * ossl_quic_accept_stream(SSL * s, uint64_t flags);

c_proto size_t ossl_quic_get_accept_stream_queue_len(SSL * s);

c_proto int ossl_quic_get_value_uint(SSL * s, uint32_t class_, uint32_t id, uint64_t * value);

c_proto int ossl_quic_set_value_uint(SSL * s, uint32_t class_, uint32_t id, uint64_t value);

c_proto SSL * ossl_quic_accept_connection(SSL * ssl, uint64_t flags);

c_proto size_t ossl_quic_get_accept_connection_queue_len(SSL * ssl);

c_proto int ossl_quic_listen(SSL * ssl);

c_proto int ossl_quic_get_peer_addr(SSL * ssl, BIO_ADDR * peer_addr);

c_proto int ossl_quic_peeloff_conn(SSL * listener, SSL * new_conn);

c_proto int ossl_quic_stream_reset(SSL * ssl, const SSL_STREAM_RESET_ARGS * args, size_t args_len);

c_proto int ossl_quic_get_stream_read_state(SSL * ssl);

c_proto int ossl_quic_get_stream_write_state(SSL * ssl);

c_proto int ossl_quic_get_stream_read_error_code(SSL * ssl, uint64_t * app_error_code);

c_proto int ossl_quic_get_stream_write_error_code(SSL * ssl, uint64_t * app_error_code);

c_proto int ossl_quic_get_conn_close_info(SSL * ssl, SSL_CONN_CLOSE_INFO * info, size_t info_len);

c_proto uint64_t ossl_quic_set_options(SSL * s, uint64_t opts);

c_proto uint64_t ossl_quic_clear_options(SSL * s, uint64_t opts);

c_proto uint64_t ossl_quic_get_options(const SSL * s);

c_proto int ossl_quic_get_shutdown(const SSL * s);

c_struct quic_obj_st {
  struct ssl_st ssl;
  QUIC_OBJ * parent_obj;
  QUIC_OBJ * cached_event_leader;
  QUIC_OBJ * cached_port_leader;
  QUIC_ENGINE * engine;
  QUIC_PORT * port;
  uint64_t domain_flags;
  unsigned int init_done : 1;
  unsigned int is_event_leader : 1;
  unsigned int is_port_leader : 1;
  unsigned int req_blocking_mode : 2;
  unsigned int event_handling_mode : 2;
};

c_fn static int ssl_undefined_function_3(SSL_CONNECTION * sc, unsigned char * r, unsigned char * s, size_t t, size_t * u) {
  return ssl_undefined_function((&(sc)->ssl));
}

c_fn static int ssl_undefined_function_4(SSL_CONNECTION * sc, int r) {
  return ssl_undefined_function((&(sc)->ssl));
}

c_fn static size_t ssl_undefined_function_5(SSL_CONNECTION * sc, const char * r, size_t s, unsigned char * t) {
  return ssl_undefined_function((&(sc)->ssl));
}

c_fn static int ssl_undefined_function_6(int r) {
  return ssl_undefined_function(((void *)0));
}

c_fn static int ssl_undefined_function_7(SSL_CONNECTION * sc, unsigned char * r, size_t s, const char * t, size_t u, const unsigned char * v, size_t w, int x) {
  return ssl_undefined_function((&(sc)->ssl));
}

c_fn static int ssl_undefined_function_8(SSL_CONNECTION * sc) {
  return ssl_undefined_function((&(sc)->ssl));
}

c_global const SSL3_ENC_METHOD ssl3_undef_enc_method = {
  ssl_undefined_function_8, ssl_undefined_function_3, ssl_undefined_function_4, ssl_undefined_function_5, ((void *)0), 0, ((void *)0), 0,
  ssl_undefined_function_6, ssl_undefined_function_7
};

c_enum { READFUNC, WRITEFUNC, OTHERFUNC };

c_struct ssl_async_args {
  SSL * s;
  void * buf;
  size_t num;
  unsigned int type;
  union {
    int (*func_read)(SSL *, void *, size_t, size_t *);
    int (*func_write)(SSL *, const void *, size_t, size_t *);
    int (*func_other)(SSL *);
  } f;
};

c_struct c2lean_anon_1 {
  uint8_t mtype;
  uint8_t ord;
  int nid;
};

c_global static const struct c2lean_anon_1 dane_mds[3] = { { 0, 0, 0 }, { 1, 1, 672 }, { 2, 2, 674 } };

c_fn static int dane_ctx_enable(struct dane_ctx_st * dctx) {
  const EVP_MD * * mdevp;
  uint8_t * mdord;
  uint8_t mdmax = 2;
  int n = ((int)mdmax) + 1;
  size_t i;
  if (dctx->mdevp != ((void *)0))
    return 1;
  mdevp = CRYPTO_calloc(n, (sizeof((*mdevp))), "ssl/ssl_lib.c", 125);
  mdord = CRYPTO_calloc(n, (sizeof((*mdord))), "ssl/ssl_lib.c", 126);
  if (mdord == ((void *)0) || mdevp == ((void *)0)) {
    CRYPTO_free(mdord, "ssl/ssl_lib.c", 129);
    CRYPTO_free(mdevp, "ssl/ssl_lib.c", 130);
    return 0;
  }
  for (i = 0; i < ((sizeof((dane_mds))) / (sizeof(((dane_mds)[0])))); ++i) {
    const EVP_MD * md;
    if (dane_mds[i].nid == 0 || (md = EVP_get_digestbyname(OBJ_nid2sn(dane_mds[i].nid))) == ((void *)0))
      continue;
    mdevp[dane_mds[i].mtype] = md;
    mdord[dane_mds[i].mtype] = dane_mds[i].ord;
  }
  dctx->mdevp = mdevp;
  dctx->mdord = mdord;
  dctx->mdmax = mdmax;
  return 1;
}

c_fn static void dane_ctx_final(struct dane_ctx_st * dctx) {
  CRYPTO_free(dctx->mdevp, "ssl/ssl_lib.c", 153);
  dctx->mdevp = ((void *)0);
  CRYPTO_free(dctx->mdord, "ssl/ssl_lib.c", 156);
  dctx->mdord = ((void *)0);
  dctx->mdmax = 0;
}

c_fn static void tlsa_free(danetls_record * t) {
  if (t == ((void *)0))
    return;
  CRYPTO_free(t->data, "ssl/ssl_lib.c", 165);
  EVP_PKEY_free(t->spki);
  CRYPTO_free(t, "ssl/ssl_lib.c", 167);
}

c_fn static void dane_final(SSL_DANE * dane) {
  sk_danetls_record_pop_free(dane->trecs, tlsa_free);
  dane->trecs = ((void *)0);
  OSSL_STACK_OF_X509_free(dane->certs);
  dane->certs = ((void *)0);
  X509_free(dane->mcert);
  dane->mcert = ((void *)0);
  dane->mtlsa = ((void *)0);
  dane->mdpth = -1;
  dane->pdpth = -1;
}

c_fn static int ssl_dane_dup(SSL_CONNECTION * to, SSL_CONNECTION * from) {
  int num;
  int i;
  if (!((&from->dane) != ((void *)0) && sk_danetls_record_num((&from->dane)->trecs) > 0))
    return 1;
  num = sk_danetls_record_num(from->dane.trecs);
  dane_final(&to->dane);
  to->dane.flags = from->dane.flags;
  to->dane.dctx = &((to)->ssl.ctx)->dane;
  to->dane.trecs = sk_danetls_record_new_reserve(((void *)0), num);
  if (to->dane.trecs == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 203, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  for (i = 0; i < num; ++i) {
    danetls_record * t = sk_danetls_record_value(from->dane.trecs, i);
    if (SSL_dane_tlsa_add((&(to)->ssl), t->usage, t->selector, t->mtype, t->data, t->dlen) <= 0)
      return 0;
  }
  return 1;
}

c_fn static int dane_mtype_set(struct dane_ctx_st * dctx, const EVP_MD * md, uint8_t mtype, uint8_t ord) {
  int i;
  if (mtype == 0 && md != ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 224, __func__), ERR_set_error)((20), (173), ((void *)0));
    return 0;
  }
  if (mtype > dctx->mdmax) {
    const EVP_MD * * mdevp;
    uint8_t * mdord;
    int n = ((int)mtype) + 1;
    mdevp = CRYPTO_realloc_array(dctx->mdevp, n, (sizeof((*mdevp))), "ssl/ssl_lib.c", 233);
    if (mdevp == ((void *)0))
      return -1;
    dctx->mdevp = mdevp;
    mdord = CRYPTO_realloc_array(dctx->mdord, n, (sizeof((*mdord))), "ssl/ssl_lib.c", 238);
    if (mdord == ((void *)0))
      return -1;
    dctx->mdord = mdord;
    for (i = dctx->mdmax + 1; i < mtype; ++i) {
      mdevp[i] = ((void *)0);
      mdord[i] = 0;
    }
    dctx->mdmax = mtype;
  }
  dctx->mdevp[mtype] = md;
  dctx->mdord[mtype] = (md == ((void *)0)) ? 0 : ord;
  return 1;
}

c_fn static const EVP_MD * tlsa_md_get(SSL_DANE * dane, uint8_t mtype) {
  if (mtype > dane->dctx->mdmax)
    return ((void *)0);
  return dane->dctx->mdevp[mtype];
}

c_fn static int dane_tlsa_add(SSL_DANE * dane, uint8_t usage, uint8_t selector, uint8_t mtype, const unsigned char * data, size_t dlen) {
  danetls_record * t;
  const EVP_MD * md = ((void *)0);
  int ilen = (int)dlen;
  int i;
  int num;
  int mdsize;
  if (dane->trecs == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 279, __func__), ERR_set_error)((20), (175), ((void *)0));
    return -1;
  }
  if (ilen < 0 || dlen != (size_t)ilen) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 284, __func__), ERR_set_error)((20), (189), ((void *)0));
    return 0;
  }
  if (usage > 3) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 289, __func__), ERR_set_error)((20), (184), ((void *)0));
    return 0;
  }
  if (selector > 1) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 294, __func__), ERR_set_error)((20), (202), ((void *)0));
    return 0;
  }
  if (mtype != 0) {
    md = tlsa_md_get(dane, mtype);
    if (md == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 301, __func__), ERR_set_error)((20), (200), ((void *)0));
      return 0;
    }
  }
  if (md != ((void *)0)) {
    mdsize = EVP_MD_get_size(md);
    if (mdsize <= 0 || dlen != (size_t)mdsize) {
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 309, __func__), ERR_set_error)((20), (192), ((void *)0));
      return 0;
    }
  }
  if (!data) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 314, __func__), ERR_set_error)((20), (203), ((void *)0));
    return 0;
  }
  if ((t = CRYPTO_zalloc((sizeof((*t))), "ssl/ssl_lib.c", 318)) == ((void *)0))
    return -1;
  t->usage = usage;
  t->selector = selector;
  t->mtype = mtype;
  t->data = CRYPTO_malloc(dlen, "ssl/ssl_lib.c", 324);
  if (t->data == ((void *)0)) {
    tlsa_free(t);
    return -1;
  }
  memcpy(t->data, data, dlen);
  t->dlen = dlen;
  if (mtype == 0) {
    const unsigned char * p = data;
    X509 * cert = ((void *)0);
    EVP_PKEY * pkey = ((void *)0);
    switch (selector) {
    case 0:
      if (!d2i_X509(&cert, &p, ilen) || p < data || dlen != (size_t)(p - data)) {
        X509_free(cert);
        tlsa_free(t);
        (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 343, __func__), ERR_set_error)((20), (180), ((void *)0));
        return 0;
      }
    if (X509_get0_pubkey(cert) == ((void *)0)) {
      X509_free(cert);
      tlsa_free(t);
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 349, __func__), ERR_set_error)((20), (180), ((void *)0));
      return 0;
    }
    if (((((uint32_t)1) << usage) & (((((uint32_t)1) << 0)) | ((((uint32_t)1) << 2)))) == 0) {
      X509_free(cert);
      break;
    }
    if ((dane->certs == ((void *)0) && (dane->certs = ((struct stack_st_X509 *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_cmpfunc_thunk), sk_X509_copyfunc_thunk), sk_X509_freefunc_thunk))) == ((void *)0)) || !OPENSSL_sk_push(ossl_check_X509_sk_type(dane->certs), ossl_check_X509_type(cert))) {
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 378, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
      X509_free(cert);
      tlsa_free(t);
      return -1;
    }
    break;
    case 1:
      if (!d2i_PUBKEY(&pkey, &p, ilen) || p < data || dlen != (size_t)(p - data)) {
        EVP_PKEY_free(pkey);
        tlsa_free(t);
        (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 389, __func__), ERR_set_error)((20), (201), ((void *)0));
        return 0;
      }
    if (usage == 2)
      t->spki = pkey;
    else
      EVP_PKEY_free(pkey);
    break;
    }
  }
  num = sk_danetls_record_num(dane->trecs);
  for (i = 0; i < num; ++i) {
    danetls_record * rec = sk_danetls_record_value(dane->trecs, i);
    if (rec->usage > usage)
      continue;
    if (rec->usage < usage)
      break;
    if (rec->selector > selector)
      continue;
    if (rec->selector < selector)
      break;
    if (dane->dctx->mdord[rec->mtype] > dane->dctx->mdord[mtype])
      continue;
    break;
  }
  if (!sk_danetls_record_insert(dane->trecs, t, i)) {
    tlsa_free(t);
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 439, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    return -1;
  }
  dane->umask |= (((uint32_t)1) << usage);
  return 1;
}

c_fn static int ssl_check_allowed_versions(int min_version, int max_version) {
  int minisdtls = 0;
  int maxisdtls = 0;
  if (min_version == 256 || min_version >> 8 == 254)
    minisdtls = 1;
  if (max_version == 256 || max_version >> 8 == 254)
    maxisdtls = 1;
  if ((minisdtls && !maxisdtls && max_version != 0) || (maxisdtls && !minisdtls && min_version != 0)) {
    return 0;
  }
  if (minisdtls || maxisdtls) {
    if (min_version == 0)
      min_version = 65279;
    if (max_version == 0)
      max_version = 65276;
    if (0)
      return 0;
  } else {
    if (min_version == 0)
      min_version = 769;
    if (max_version == 0)
      max_version = 772;
    if (0)
      return 0;
  }
  return 1;
}

c_fn int SSL_clear(SSL * s) {
  if (s->method == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 569, __func__), ERR_set_error)((20), (188), ((void *)0));
    return 0;
  }
  return s->method->ssl_reset(s);
}

c_fn static void ssl_connection_clear_tls13_secrets(SSL_CONNECTION * sc) {
  OPENSSL_cleanse(sc->early_secret, (sizeof((sc->early_secret))));
  OPENSSL_cleanse(sc->handshake_secret, (sizeof((sc->handshake_secret))));
  OPENSSL_cleanse(sc->master_secret, (sizeof((sc->master_secret))));
  OPENSSL_cleanse(sc->resumption_master_secret, (sizeof((sc->resumption_master_secret))));
  OPENSSL_cleanse(sc->client_finished_secret, (sizeof((sc->client_finished_secret))));
  OPENSSL_cleanse(sc->server_finished_secret, (sizeof((sc->server_finished_secret))));
  OPENSSL_cleanse(sc->client_app_traffic_secret, (sizeof((sc->client_app_traffic_secret))));
  OPENSSL_cleanse(sc->server_app_traffic_secret, (sizeof((sc->server_app_traffic_secret))));
  OPENSSL_cleanse(sc->exporter_master_secret, (sizeof((sc->exporter_master_secret))));
  OPENSSL_cleanse(sc->early_exporter_master_secret, (sizeof((sc->early_exporter_master_secret))));
}

c_fn int ossl_ssl_connection_reset(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  ssl_connection_clear_tls13_secrets(sc);
  if (ssl_clear_bad_session(sc)) {
    SSL_SESSION_free(sc->session);
    sc->session = ((void *)0);
  }
  SSL_SESSION_free(sc->psksession);
  sc->psksession = ((void *)0);
  CRYPTO_free(sc->psksession_id, "ssl/ssl_lib.c", 612);
  sc->psksession_id = ((void *)0);
  sc->psksession_id_len = 0;
  sc->hello_retry_request = SSL_HRR_NONE;
  sc->dtls13_process_hello = 0;
  sc->sent_tickets = 0;
  sc->error = 0;
  sc->hit = 0;
  sc->shutdown = 0;
  sc->ext.early_data_suppressed = 0;
  sc->ext.early_exporter_ready = 0;
  SSL_SESSION_free(sc->ext.early_data_session);
  sc->ext.early_data_session = ((void *)0);
  sc->ext.tick_age_checked = 0;
  sc->ext.tick_age_ms = 0;
  if (sc->renegotiate) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 630, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ossl_statem_clear(sc);
  sc->version = s->method->version;
  sc->client_version = sc->version;
  sc->rwstate = 1;
  BUF_MEM_free(sc->init_buf);
  sc->init_buf = ((void *)0);
  sc->first_packet = 0;
  sc->key_update = -1;
  memset(sc->ext.compress_certificate_from_peer, 0, (sizeof((sc->ext.compress_certificate_from_peer))));
  sc->ext.compress_certificate_sent = 0;
  EVP_MD_CTX_free(sc->pha_dgst);
  sc->pha_dgst = ((void *)0);
  sc->dane.mdpth = -1;
  sc->dane.pdpth = -1;
  X509_free(sc->dane.mcert);
  sc->dane.mcert = ((void *)0);
  sc->dane.mtlsa = ((void *)0);
  X509_VERIFY_PARAM_move_peername(sc->param, ((void *)0));
  CRYPTO_free(sc->shared_sigalgs, "ssl/ssl_lib.c", 663);
  sc->shared_sigalgs = ((void *)0);
  sc->shared_sigalgslen = 0;
  if (s->method != s->defltmeth) {
    BIO_ADDR saved_peer_addr = { .sa = { 0 } };
    DTLS_RX * saved_rx = ((void *)0);
    SSL * saved_listener = ((void *)0);
    OSSL_TIME saved_created_at = ossl_time_zero();
    unsigned int saved_req_blocking_mode = DTLS_BLOCKING_MODE_INHERIT;
    int is_dtls_listener_conn = 0;
    if (((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && sc->d1 != ((void *)0) && sc->d1->listener != ((void *)0)) {
      is_dtls_listener_conn = 1;
      saved_peer_addr = sc->d1->peer_addr;
      saved_rx = sc->d1->rx;
      saved_listener = sc->d1->listener;
      saved_created_at = sc->d1->created_at;
      saved_req_blocking_mode = sc->d1->req_blocking_mode;
      sc->d1->rx = ((void *)0);
      sc->d1->listener = ((void *)0);
    }
    s->method->ssl_deinit(s);
    s->method = s->defltmeth;
    if (!s->method->ssl_init(s)) {
      if (is_dtls_listener_conn) {
        DTLS_LISTENER * dl = (DTLS_LISTENER *)saved_listener;
        ossl_dtls_listener_unregister_established_conn(saved_listener, &saved_peer_addr);
        ossl_crypto_mutex_lock(dl->mutex);
        sc->listener_rx = ((void *)0);
        ossl_crypto_mutex_unlock(dl->mutex);
        ossl_dtls_rx_free(saved_rx);
        SSL_free(saved_listener);
      }
      return 0;
    }
    if (is_dtls_listener_conn && sc->d1 != ((void *)0)) {
      sc->d1->peer_addr = saved_peer_addr;
      sc->d1->rx = saved_rx;
      sc->d1->listener = saved_listener;
      sc->d1->created_at = saved_created_at;
      sc->d1->req_blocking_mode = saved_req_blocking_mode;
    }
  } else {
    if (!s->method->ssl_clear(s))
      return 0;
  }
  ossl_quic_tls_clear(sc->qtls);
  if (!RECORD_LAYER_reset(&sc->rlayer))
    return 0;
  return 1;
}

c_fn int SSL_CTX_set_ssl_version(SSL_CTX * ctx, const SSL_METHOD * meth) {
  struct stack_st_SSL_CIPHER * sk;
  if ((((ctx)->method) == OSSL_QUIC_client_method() || ((ctx)->method) == OSSL_QUIC_client_thread_method() || ((ctx)->method) == OSSL_QUIC_server_method() || ((ctx)->method) == OSSL_QUIC_method())) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 758, __func__), ERR_set_error)((20), (266), ((void *)0));
    return 0;
  }
  ctx->method = meth;
  if (!SSL_CTX_set_ciphersuites(ctx, OSSL_default_ciphersuites())) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 765, __func__), ERR_set_error)((20), (230), ((void *)0));
    return 0;
  }
  sk = ssl_create_cipher_list(ctx, ctx->tls13_ciphersuites, &(ctx->cipher_list), &(ctx->cipher_list_by_id), OSSL_default_cipher_list(), ctx->cert);
  if ((sk == ((void *)0)) || (OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(sk)) <= 0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 774, __func__), ERR_set_error)((20), (230), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn SSL * SSL_new(SSL_CTX * ctx) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 784, __func__), ERR_set_error)((20), (195), ((void *)0));
    return ((void *)0);
  }
  if (ctx->method == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 788, __func__), ERR_set_error)((20), (228), ((void *)0));
    return ((void *)0);
  }
  return ctx->method->ssl_new(ctx);
}

c_fn int ossl_ssl_init(SSL * ssl, SSL_CTX * ctx, const SSL_METHOD * method, int type) {
  if (!SSL_CTX_up_ref(ctx))
    return 0;
  ssl->lock = CRYPTO_THREAD_lock_new();
  if (ssl->lock == ((void *)0) || !CRYPTO_NEW_REF(&ssl->references, 1))
    goto err;
  if (!CRYPTO_new_ex_data(0, ssl, &ssl->ex_data)) {
    CRYPTO_FREE_REF(&ssl->references);
    goto err;
  }
  ssl->ctx = ctx;
  ssl->type = type;
  ssl->defltmeth = ssl->method = method;
  return 1;
  err:
  CRYPTO_THREAD_lock_free(ssl->lock);
  ssl->lock = ((void *)0);
  SSL_CTX_free(ctx);
  return 0;
}

c_fn SSL * ossl_ssl_connection_new_int(SSL_CTX * ctx, SSL * user_ssl, const SSL_METHOD * method) {
  SSL_CONNECTION * s;
  SSL * ssl;
  s = CRYPTO_zalloc((sizeof((*s))), "ssl/ssl_lib.c", 828);
  if (s == ((void *)0))
    return ((void *)0);
  ssl = &s->ssl;
  s->user_ssl = (user_ssl == ((void *)0)) ? ssl : user_ssl;
  if (!ossl_ssl_init(ssl, ctx, method, 0)) {
    CRYPTO_free(s, "ssl/ssl_lib.c", 836);
    s = ((void *)0);
    ssl = ((void *)0);
    goto sslerr;
  }
  RECORD_LAYER_init(&s->rlayer, s);
  s->options = ctx->options;
  s->dane.flags = ctx->dane.flags;
  if (method->version == ctx->method->version) {
    s->min_proto_version = ctx->min_proto_version;
    s->max_proto_version = ctx->max_proto_version;
  }
  s->mode = ctx->mode;
  s->max_cert_list = ctx->max_cert_list;
  s->max_early_data = ctx->max_early_data;
  s->recv_max_early_data = ctx->recv_max_early_data;
  s->num_tickets = ctx->num_tickets;
  s->pha_enabled = ctx->pha_enabled;
  s->tls13_ciphersuites = ((struct stack_st_SSL_CIPHER *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_dup(ossl_check_const_SSL_CIPHER_sk_type(ctx->tls13_ciphersuites)), sk_SSL_CIPHER_cmpfunc_thunk), sk_SSL_CIPHER_copyfunc_thunk), sk_SSL_CIPHER_freefunc_thunk));
  if (s->tls13_ciphersuites == ((void *)0))
    goto cerr;
  s->cert = ssl_cert_dup(ctx->cert);
  if (s->cert == ((void *)0))
    goto sslerr;
  ((&s->rlayer)->read_ahead = (ctx->read_ahead));
  s->msg_callback = ctx->msg_callback;
  s->msg_callback_arg = ctx->msg_callback_arg;
  s->verify_mode = ctx->verify_mode;
  s->not_resumable_session_cb = ctx->not_resumable_session_cb;
  s->rlayer.record_padding_cb = ctx->record_padding_cb;
  s->rlayer.record_padding_arg = ctx->record_padding_arg;
  s->rlayer.block_padding = ctx->block_padding;
  s->rlayer.hs_padding = ctx->hs_padding;
  s->sid_ctx_length = ctx->sid_ctx_length;
  if (!__builtin_expect(!!((s->sid_ctx_length <= (sizeof((s->sid_ctx)))) != 0), 1))
    goto err;
  memcpy(&s->sid_ctx, &ctx->sid_ctx, (sizeof((s->sid_ctx))));
  s->verify_callback = ctx->default_verify_callback;
  s->generate_session_id = ctx->generate_session_id;
  s->param = X509_VERIFY_PARAM_new();
  if (s->param == ((void *)0))
    goto asn1err;
  X509_VERIFY_PARAM_inherit(s->param, ctx->param);
  s->quiet_shutdown = (((ctx)->method) == OSSL_QUIC_client_method() || ((ctx)->method) == OSSL_QUIC_client_thread_method() || ((ctx)->method) == OSSL_QUIC_server_method() || ((ctx)->method) == OSSL_QUIC_method()) ? 0 : ctx->quiet_shutdown;
  if (!(((ctx)->method) == OSSL_QUIC_client_method() || ((ctx)->method) == OSSL_QUIC_client_thread_method() || ((ctx)->method) == OSSL_QUIC_server_method() || ((ctx)->method) == OSSL_QUIC_method()))
    s->ext.max_fragment_len_mode = ctx->ext.max_fragment_len_mode;
  s->max_send_fragment = ctx->max_send_fragment;
  s->split_send_fragment = ctx->split_send_fragment;
  s->max_pipelines = ctx->max_pipelines;
  s->rlayer.default_read_buf_len = ctx->default_read_buf_len;
  s->ext.debug_cb = 0;
  s->ext.debug_arg = ((void *)0);
  s->ext.ticket_expected = 0;
  s->ext.status_type = ctx->ext.status_type;
  s->ext.status_expected = 0;
  s->ext.ocsp.ids = ((void *)0);
  s->ext.ocsp.exts = ((void *)0);
  s->ext.ocsp.resp = ((void *)0);
  s->ext.ocsp.resp_len = 0;
  s->ext.ocsp.resp_ex = ((void *)0);
  if (!SSL_CTX_up_ref(ctx))
    goto err;
  s->session_ctx = ctx;
  if (ctx->ext.supportedgroups != ((void *)0)) {
    size_t add = 0;
    if (ctx->ext.supportedgroups_len == 0)
      add = 1;
    s->ext.supportedgroups = CRYPTO_memdup((ctx->ext.supportedgroups), (ctx->ext.supportedgroups_len + add) * (sizeof((*ctx->ext.supportedgroups))), "ssl/ssl_lib.c", 931);
    if (s->ext.supportedgroups == ((void *)0)) {
      s->ext.supportedgroups_len = 0;
      goto err;
    }
    s->ext.supportedgroups_len = ctx->ext.supportedgroups_len;
  }
  if (ctx->ext.keyshares != ((void *)0)) {
    size_t add = 0;
    if (ctx->ext.keyshares_len == 0)
      add = 1;
    s->ext.keyshares = CRYPTO_memdup((ctx->ext.keyshares), (ctx->ext.keyshares_len + add) * (sizeof((*ctx->ext.keyshares))), "ssl/ssl_lib.c", 946);
    if (s->ext.keyshares == ((void *)0)) {
      s->ext.keyshares_len = 0;
      goto err;
    }
    s->ext.keyshares_len = ctx->ext.keyshares_len;
  }
  if (ctx->ext.tuples != ((void *)0)) {
    size_t add = 0;
    if (ctx->ext.tuples_len == 0)
      add = 1;
    s->ext.tuples = CRYPTO_memdup((ctx->ext.tuples), (ctx->ext.tuples_len + add) * (sizeof((*ctx->ext.tuples))), "ssl/ssl_lib.c", 961);
    if (s->ext.tuples == ((void *)0)) {
      s->ext.tuples_len = 0;
      goto err;
    }
    s->ext.tuples_len = ctx->ext.tuples_len;
  }
  s->ext.npn = ((void *)0);
  if (ctx->ext.alpn != ((void *)0)) {
    s->ext.alpn = CRYPTO_malloc(ctx->ext.alpn_len, "ssl/ssl_lib.c", 974);
    if (s->ext.alpn == ((void *)0)) {
      s->ext.alpn_len = 0;
      goto err;
    }
    memcpy(s->ext.alpn, ctx->ext.alpn, ctx->ext.alpn_len);
    s->ext.alpn_len = ctx->ext.alpn_len;
  }
  s->verified_chain = ((void *)0);
  s->verify_result = 0;
  s->default_passwd_callback = ctx->default_passwd_callback;
  s->default_passwd_callback_userdata = ctx->default_passwd_callback_userdata;
  s->key_update = -1;
  if (!(((ctx)->method) == OSSL_QUIC_client_method() || ((ctx)->method) == OSSL_QUIC_client_thread_method() || ((ctx)->method) == OSSL_QUIC_server_method() || ((ctx)->method) == OSSL_QUIC_method())) {
    s->allow_early_data_cb = ctx->allow_early_data_cb;
    s->allow_early_data_cb_data = ctx->allow_early_data_cb_data;
  }
  if (!method->ssl_init(ssl))
    goto sslerr;
  s->server = (method->ssl_accept == ssl_undefined_function) ? 0 : 1;
  if (!method->ssl_reset(ssl))
    goto sslerr;
  s->psk_client_callback = ctx->psk_client_callback;
  s->psk_server_callback = ctx->psk_server_callback;
  s->psk_find_session_cb = ctx->psk_find_session_cb;
  s->psk_use_session_cb = ctx->psk_use_session_cb;
  s->async_cb = ctx->async_cb;
  s->async_cb_arg = ctx->async_cb_arg;
  s->job = ((void *)0);
  if (ctx->client_cert_type != ((void *)0)) {
    s->client_cert_type = CRYPTO_memdup((ctx->client_cert_type), ctx->client_cert_type_len, "ssl/ssl_lib.c", 1021);
    if (s->client_cert_type == ((void *)0))
      goto sslerr;
    s->client_cert_type_len = ctx->client_cert_type_len;
  }
  if (ctx->server_cert_type != ((void *)0)) {
    s->server_cert_type = CRYPTO_memdup((ctx->server_cert_type), ctx->server_cert_type_len, "ssl/ssl_lib.c", 1028);
    if (s->server_cert_type == ((void *)0))
      goto sslerr;
    s->server_cert_type_len = ctx->server_cert_type_len;
  }
  if (!SSL_set_ct_validation_callback(ssl, ctx->ct_validation_callback, ctx->ct_validation_callback_arg))
    goto sslerr;
  if (!ossl_ech_conn_init(s, ctx, method))
    goto sslerr;
  s->ssl_pkey_num = 9 + ctx->sigalg_list_len;
  s->dtls13_process_hello = 0;
  return ssl;
  cerr:
  (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 1049, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
  goto err;
  asn1err:
  (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 1052, __func__), ERR_set_error)((20), ((13 | (2 << 18L))), ((void *)0));
  goto err;
  sslerr:
  (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 1055, __func__), ERR_set_error)((20), ((20 | (2 << 18L))), ((void *)0));
  err:
  SSL_free(ssl);
  return ((void *)0);
}

c_fn SSL * ossl_ssl_connection_new(SSL_CTX * ctx) {
  return ossl_ssl_connection_new_int(ctx, ((void *)0), ctx->method);
}

c_fn int SSL_is_dtls(const SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (s == ((void *)0))
    return 0;
  if (s->type == 128 || s->type == 129)
    return 0;
  if (((s) != ((void *)0) && (s)->type == 1))
    return 1;
  if (sc == ((void *)0))
    return 0;
  return ((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) ? 1 : 0;
}

c_fn int SSL_is_tls(const SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (s->type == 128 || s->type == 129)
    return 0;
  if (sc == ((void *)0))
    return 0;
  return ((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) ? 0 : 1;
}

c_fn int SSL_is_quic(const SSL * s) {
  return ((s) != ((void *)0) && ((((s)->type) & 128) != 0));
}

c_fn int SSL_CTX_is_quic(const SSL_CTX * c) {
  return (((c)->method) == OSSL_QUIC_client_method() || ((c)->method) == OSSL_QUIC_client_thread_method() || ((c)->method) == OSSL_QUIC_server_method() || ((c)->method) == OSSL_QUIC_method());
}

c_fn int SSL_CTX_is_server(const SSL_CTX * c) {
  if (c == ((void *)0) || c->method == ((void *)0))
    return 0;
  return (c->method->ssl_accept == ssl_undefined_function) ? 0 : 1;
}

c_fn int SSL_up_ref(SSL * s) {
  int i;
  if (!CRYPTO_UP_REF(&s->references, &i))
    return 0;
  ((void)0);
  ;
  ;
  return ((i > 1) ? 1 : 0);
}

c_fn int SSL_CTX_set_session_id_context(SSL_CTX * ctx, const unsigned char * sid_ctx, unsigned int sid_ctx_len) {
  if (sid_ctx_len > 32) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 1138, __func__), ERR_set_error)((20), (273), ((void *)0));
    return 0;
  }
  ctx->sid_ctx_length = sid_ctx_len;
  memcpy(ctx->sid_ctx, sid_ctx, sid_ctx_len);
  return 1;
}

c_fn int SSL_set_session_id_context(SSL * ssl, const unsigned char * sid_ctx, unsigned int sid_ctx_len) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (sid_ctx_len > 32) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 1156, __func__), ERR_set_error)((20), (273), ((void *)0));
    return 0;
  }
  sc->sid_ctx_length = sid_ctx_len;
  memcpy(sc->sid_ctx, sid_ctx, sid_ctx_len);
  return 1;
}

c_fn int SSL_CTX_set_generate_session_id(SSL_CTX * ctx, GEN_SESSION_CB cb) {
  if (!CRYPTO_THREAD_write_lock(ctx->lock))
    return 0;
  ctx->generate_session_id = cb;
  CRYPTO_THREAD_unlock(ctx->lock);
  return 1;
}

c_fn int SSL_set_generate_session_id(SSL * ssl, GEN_SESSION_CB cb) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0) || !CRYPTO_THREAD_write_lock(ssl->lock))
    return 0;
  sc->generate_session_id = cb;
  CRYPTO_THREAD_unlock(ssl->lock);
  return 1;
}

c_fn int ssl_has_matching_session_id(const SSL_CONNECTION * sc, const unsigned char * id, unsigned int id_len) {
  SSL_SESSION r;
  SSL_SESSION * p;
  if (sc == ((void *)0) || id_len > (sizeof((r.session_id))))
    return -1;
  r.ssl_version = sc->version;
  r.session_id_length = id_len;
  memcpy(r.session_id, id, id_len);
  if (!CRYPTO_THREAD_read_lock(sc->session_ctx->lock))
    return -1;
  p = lh_SSL_SESSION_retrieve(sc->session_ctx->sessions, &r);
  CRYPTO_THREAD_unlock(sc->session_ctx->lock);
  return (p != ((void *)0));
}

c_fn int SSL_has_matching_session_id(const SSL * ssl, const unsigned char * id, unsigned int id_len) {
  const SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (const SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  return ssl_has_matching_session_id(sc, id, id_len) > 0;
}

c_fn int SSL_CTX_set_purpose(SSL_CTX * s, int purpose) {
  return X509_VERIFY_PARAM_set_purpose(s->param, purpose);
}

c_fn int SSL_set_purpose(SSL * s, int purpose) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return X509_VERIFY_PARAM_set_purpose(sc->param, purpose);
}

c_fn int SSL_CTX_set_trust(SSL_CTX * s, int trust) {
  return X509_VERIFY_PARAM_set_trust(s->param, trust);
}

c_fn int SSL_set_trust(SSL * s, int trust) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return X509_VERIFY_PARAM_set_trust(sc->param, trust);
}

c_fn int SSL_set1_dnsname(SSL * s, const char * host) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return X509_VERIFY_PARAM_set1_host(sc->param, host, 0);
}

c_fn int SSL_add1_dnsname(SSL * s, const char * host) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return X509_VERIFY_PARAM_add1_host(sc->param, host, strlen(host));
}

c_fn int SSL_set1_ipaddr(SSL * s, const char * ipaddr) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return X509_VERIFY_PARAM_set1_ip_asc(sc->param, ipaddr);
}

c_fn int SSL_add1_ipaddr(SSL * s, const char * ipaddr) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return X509_VERIFY_PARAM_add1_ip_asc(sc->param, ipaddr);
}

c_fn int SSL_set1_host(SSL * s, const char * host) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  (void)X509_VERIFY_PARAM_set1_host(sc->param, ((void *)0), 0);
  (void)X509_VERIFY_PARAM_set1_ip(sc->param, ((void *)0), 0);
  if (host == ((void *)0))
    return 1;
  return X509_VERIFY_PARAM_set1_ip_asc(sc->param, host) || X509_VERIFY_PARAM_set1_host(sc->param, host, 0);
}

c_fn int SSL_add1_host(SSL * s, const char * host) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (host != ((void *)0)) {
    ASN1_OCTET_STRING * ip;
    char * old_ip;
    ip = a2i_IPADDRESS(host);
    if (ip != ((void *)0)) {
      ASN1_OCTET_STRING_free(ip);
      old_ip = X509_VERIFY_PARAM_get1_ip_asc(sc->param);
      if (old_ip != ((void *)0)) {
        CRYPTO_free(old_ip, "ssl/ssl_lib.c", 1331);
        (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 1333, __func__), ERR_set_error)(20, (262 | (2 << 18L)), "IP address was already set");
        return 0;
      }
      return X509_VERIFY_PARAM_set1_ip_asc(sc->param, host);
    }
  }
  return X509_VERIFY_PARAM_add1_host(sc->param, host, 0);
}

c_fn void SSL_set_hostflags(SSL * s, unsigned int flags) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  X509_VERIFY_PARAM_set_hostflags(sc->param, flags);
}

c_fn const char * SSL_get0_peername(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  return X509_VERIFY_PARAM_get0_peername(sc->param);
}

c_fn int SSL_CTX_dane_enable(SSL_CTX * ctx) {
  return dane_ctx_enable(&ctx->dane);
}

c_fn unsigned long SSL_CTX_dane_set_flags(SSL_CTX * ctx, unsigned long flags) {
  unsigned long orig = ctx->dane.flags;
  ctx->dane.flags |= flags;
  return orig;
}

c_fn unsigned long SSL_CTX_dane_clear_flags(SSL_CTX * ctx, unsigned long flags) {
  unsigned long orig = ctx->dane.flags;
  ctx->dane.flags &= ~flags;
  return orig;
}

c_fn int SSL_dane_enable(SSL * s, const char * basedomain) {
  SSL_DANE * dane;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  dane = &sc->dane;
  if (s->ctx->dane.mdmax == 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 1397, __func__), ERR_set_error)((20), (167), ((void *)0));
    return 0;
  }
  if (dane->trecs != ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 1401, __func__), ERR_set_error)((20), (172), ((void *)0));
    return 0;
  }
  if (sc->ext.hostname == ((void *)0)) {
    if (!SSL_ctrl(s, 55, 0, (void *)basedomain)) {
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 1412, __func__), ERR_set_error)((20), (204), ((void *)0));
      return -1;
    }
  }
  if (!X509_VERIFY_PARAM_set1_host(sc->param, basedomain, 0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 1419, __func__), ERR_set_error)((20), (204), ((void *)0));
    return -1;
  }
  dane->mdpth = -1;
  dane->pdpth = -1;
  dane->dctx = &s->ctx->dane;
  dane->trecs = sk_danetls_record_new_null();
  if (dane->trecs == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 1429, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    return -1;
  }
  return 1;
}

c_fn unsigned long SSL_dane_set_flags(SSL * ssl, unsigned long flags) {
  unsigned long orig;
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  orig = sc->dane.flags;
  sc->dane.flags |= flags;
  return orig;
}

c_fn unsigned long SSL_dane_clear_flags(SSL * ssl, unsigned long flags) {
  unsigned long orig;
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  orig = sc->dane.flags;
  sc->dane.flags &= ~flags;
  return orig;
}

c_fn int SSL_get0_dane_authority(SSL * s, X509 * * mcert, EVP_PKEY * * mspki) {
  SSL_DANE * dane;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return -1;
  dane = &sc->dane;
  if (!((dane) != ((void *)0) && sk_danetls_record_num((dane)->trecs) > 0) || sc->verify_result != 0)
    return -1;
  if (dane->mtlsa) {
    if (mcert)
      *mcert = dane->mcert;
    if (mspki)
      *mspki = (dane->mcert == ((void *)0)) ? dane->mtlsa->spki : ((void *)0);
  }
  return dane->mdpth;
}

c_fn int SSL_get0_dane_tlsa(SSL * s, uint8_t * usage, uint8_t * selector, uint8_t * mtype, const unsigned char * * data, size_t * dlen) {
  SSL_DANE * dane;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return -1;
  dane = &sc->dane;
  if (!((dane) != ((void *)0) && sk_danetls_record_num((dane)->trecs) > 0) || sc->verify_result != 0)
    return -1;
  if (dane->mtlsa) {
    if (usage)
      *usage = dane->mtlsa->usage;
    if (selector)
      *selector = dane->mtlsa->selector;
    if (mtype)
      *mtype = dane->mtlsa->mtype;
    if (data)
      *data = dane->mtlsa->data;
    if (dlen)
      *dlen = dane->mtlsa->dlen;
  }
  return dane->mdpth;
}

c_fn SSL_DANE * SSL_get0_dane(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  return &sc->dane;
}

c_fn int SSL_dane_tlsa_add(SSL * s, uint8_t usage, uint8_t selector, uint8_t mtype, const unsigned char * data, size_t dlen) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return dane_tlsa_add(&sc->dane, usage, selector, mtype, data, dlen);
}

c_fn int SSL_CTX_dane_mtype_set(SSL_CTX * ctx, const EVP_MD * md, uint8_t mtype, uint8_t ord) {
  return dane_mtype_set(&ctx->dane, md, mtype, ord);
}

c_fn int SSL_CTX_set1_param(SSL_CTX * ctx, X509_VERIFY_PARAM * vpm) {
  return X509_VERIFY_PARAM_set1(ctx->param, vpm);
}

c_fn int SSL_set1_param(SSL * ssl, X509_VERIFY_PARAM * vpm) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return X509_VERIFY_PARAM_set1(sc->param, vpm);
}

c_fn X509_VERIFY_PARAM * SSL_CTX_get0_param(SSL_CTX * ctx) {
  return ctx->param;
}

c_fn X509_VERIFY_PARAM * SSL_get0_param(SSL * ssl) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  return sc->param;
}

c_fn void SSL_certs_clear(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  ssl_cert_clear_certs(sc->cert);
}

c_fn void SSL_free(SSL * s) {
  int i;
  if (s == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&s->references, &i);
  ((void)0);
  ;
  if (i > 0)
    return;
  ;
  if (s->method != ((void *)0))
    s->method->ssl_free(s);
  CRYPTO_free_ex_data(0, s, &s->ex_data);
  SSL_CTX_free(s->ctx);
  CRYPTO_THREAD_lock_free(s->lock);
  CRYPTO_FREE_REF(&s->references);
  CRYPTO_free(s, "ssl/ssl_lib.c", 1599);
}

c_fn void ossl_ssl_connection_free(SSL * ssl) {
  SSL_CONNECTION * s;
  s = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (s == ((void *)0)) {
    if (ssl != ((void *)0) && ssl->method != ((void *)0))
      ssl->method->ssl_deinit(ssl);
    return;
  }
  ;
  if (s->d1 != ((void *)0) && s->rlayer.wrl != ((void *)0))
    dtls1_clear_current_wrl_from_sent_buffer(s);
  ssl_free_wbio_buffer(s);
  RECORD_LAYER_clear(&s->rlayer);
  X509_VERIFY_PARAM_free(s->param);
  dane_final(&s->dane);
  BUF_MEM_free(s->init_buf);
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(s->cipher_list));
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(s->cipher_list_by_id));
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(s->tls13_ciphersuites));
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(s->peer_ciphers));
  if (s->session != ((void *)0)) {
    ssl_clear_bad_session(s);
    SSL_SESSION_free(s->session);
  }
  SSL_SESSION_free(s->psksession);
  SSL_SESSION_free(s->ext.early_data_session);
  CRYPTO_free(s->psksession_id, "ssl/ssl_lib.c", 1648);
  ssl_cert_free(s->cert);
  CRYPTO_free(s->shared_sigalgs, "ssl/ssl_lib.c", 1651);
  CRYPTO_free(s->ext.hostname, "ssl/ssl_lib.c", 1654);
  SSL_CTX_free(s->session_ctx);
  CRYPTO_free(s->ext.peer_ecpointformats, "ssl/ssl_lib.c", 1656);
  CRYPTO_free(s->ext.supportedgroups, "ssl/ssl_lib.c", 1657);
  CRYPTO_free(s->ext.keyshares, "ssl/ssl_lib.c", 1658);
  CRYPTO_free(s->ext.tuples, "ssl/ssl_lib.c", 1659);
  CRYPTO_free(s->ext.peer_supportedgroups, "ssl/ssl_lib.c", 1660);
  OPENSSL_sk_pop_free(ossl_check_X509_EXTENSION_sk_type(s->ext.ocsp.exts), ossl_check_X509_EXTENSION_freefunc_type(X509_EXTENSION_free));
  CRYPTO_free(s->ext.ocsp.resp, "ssl/ssl_lib.c", 1664);
  s->ext.ocsp.resp = ((void *)0);
  s->ext.ocsp.resp_len = 0;
  OPENSSL_sk_pop_free(ossl_check_OCSP_RESPID_sk_type(s->ext.ocsp.ids), ossl_check_OCSP_RESPID_freefunc_type(OCSP_RESPID_free));
  sk_OCSP_RESPONSE_pop_free(s->ext.ocsp.resp_ex, OCSP_RESPONSE_free);
  s->ext.ocsp.resp_ex = ((void *)0);
  SCT_LIST_free(s->scts);
  CRYPTO_free(s->ext.scts, "ssl/ssl_lib.c", 1674);
  CRYPTO_free(s->ext.alpn, "ssl/ssl_lib.c", 1676);
  CRYPTO_free(s->ext.tls13_cookie, "ssl/ssl_lib.c", 1677);
  if (s->clienthello != ((void *)0))
    CRYPTO_free(s->clienthello->pre_proc_exts, "ssl/ssl_lib.c", 1679);
  CRYPTO_free(s->clienthello, "ssl/ssl_lib.c", 1680);
  CRYPTO_free(s->pha_context, "ssl/ssl_lib.c", 1681);
  EVP_MD_CTX_free(s->pha_dgst);
  OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(s->ca_names), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
  OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(s->client_ca_names), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
  CRYPTO_free(s->client_cert_type, "ssl/ssl_lib.c", 1687);
  CRYPTO_free(s->server_cert_type, "ssl/ssl_lib.c", 1688);
  OSSL_STACK_OF_X509_free(s->verified_chain);
  if (ssl->method != ((void *)0))
    ssl->method->ssl_deinit(ssl);
  ASYNC_WAIT_CTX_free(s->waitctx);
  CRYPTO_free(s->ext.npn, "ssl/ssl_lib.c", 1698);
  OPENSSL_sk_free(ossl_check_SRTP_PROTECTION_PROFILE_sk_type(s->srtp_profiles));
  BIO_free_all(s->wbio);
  s->wbio = ((void *)0);
  BIO_free_all(s->rbio);
  s->rbio = ((void *)0);
  CRYPTO_free(s->s3.tmp.valid_flags, "ssl/ssl_lib.c", 1715);
  ossl_ech_conn_clear(&s->ext.ech);
  ssl_connection_clear_tls13_secrets(s);
}

c_fn void SSL_set0_rbio(SSL * s, BIO * rbio) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0))) {
    ossl_quic_conn_set0_net_rbio(s, rbio);
    return;
  }
  if (((s) != ((void *)0) && (s)->type == 1)) {
    ossl_dtls_listener_set0_net_rbio(s, rbio);
    return;
  }
  if (sc == ((void *)0))
    return;
  BIO_free_all(sc->rbio);
  sc->rbio = rbio;
  sc->rlayer.rrlmethod->set1_bio(sc->rlayer.rrl, sc->rbio);
}

c_fn void SSL_set0_wbio(SSL * s, BIO * wbio) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0))) {
    ossl_quic_conn_set0_net_wbio(s, wbio);
    return;
  }
  if (((s) != ((void *)0) && (s)->type == 1)) {
    ossl_dtls_listener_set0_net_wbio(s, wbio);
    return;
  }
  if (sc == ((void *)0))
    return;
  if (sc->bbio != ((void *)0))
    sc->wbio = BIO_pop(sc->wbio);
  BIO_free_all(sc->wbio);
  sc->wbio = wbio;
  if (sc->bbio != ((void *)0))
    sc->wbio = BIO_push(sc->bbio, sc->wbio);
  sc->rlayer.wrlmethod->set1_bio(sc->rlayer.wrl, sc->wbio);
}

c_fn void SSL_set_bio(SSL * s, BIO * rbio, BIO * wbio) {
  if (rbio == SSL_get_rbio(s) && wbio == SSL_get_wbio(s))
    return;
  if (rbio != ((void *)0) && rbio == wbio) {
    if (!BIO_up_ref(rbio))
      return;
  }
  if (rbio == SSL_get_rbio(s)) {
    SSL_set0_wbio(s, wbio);
    return;
  }
  if (wbio == SSL_get_wbio(s) && SSL_get_rbio(s) != SSL_get_wbio(s)) {
    SSL_set0_rbio(s, rbio);
    return;
  }
  SSL_set0_rbio(s, rbio);
  SSL_set0_wbio(s, wbio);
}

c_fn BIO * SSL_get_rbio(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_conn_get_net_rbio(s);
  if (((s) != ((void *)0) && (s)->type == 1))
    return ossl_dtls_listener_get_net_rbio(s);
  if (sc == ((void *)0))
    return ((void *)0);
  return sc->rbio;
}

c_fn BIO * SSL_get_wbio(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_conn_get_net_wbio(s);
  if (((s) != ((void *)0) && (s)->type == 1))
    return ossl_dtls_listener_get_net_wbio(s);
  if (sc == ((void *)0))
    return ((void *)0);
  if (sc->bbio != ((void *)0)) {
    return BIO_next(sc->bbio);
  }
  return sc->wbio;
}

c_fn int SSL_get_fd(const SSL * s) {
  return SSL_get_rfd(s);
}

c_fn int SSL_get_rfd(const SSL * s) {
  int ret = -1;
  BIO * b;
  BIO * r;
  b = SSL_get_rbio(s);
  r = BIO_find_type(b, 256);
  if (r != ((void *)0))
    BIO_ctrl(r, 105, 0, (char *)(&ret));
  return ret;
}

c_fn int SSL_get_wfd(const SSL * s) {
  int ret = -1;
  BIO * b;
  BIO * r;
  b = SSL_get_wbio(s);
  r = BIO_find_type(b, 256);
  if (r != ((void *)0))
    BIO_ctrl(r, 105, 0, (char *)(&ret));
  return ret;
}

c_fn static const BIO_METHOD * fd_method(SSL * s) {
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return BIO_s_datagram();
  return BIO_s_socket();
}

c_fn int SSL_set_fd(SSL * s, int fd) {
  int ret = 0;
  BIO * bio = ((void *)0);
  if (s->type == 129) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 1921, __func__), ERR_set_error)((20), (356), ((void *)0));
    goto err;
  }
  bio = BIO_new(fd_method(s));
  if (bio == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 1928, __func__), ERR_set_error)((20), ((7 | (2 << 18L))), ((void *)0));
    goto err;
  }
  BIO_int_ctrl(bio, 104, 0, fd);
  SSL_set_bio(s, bio, bio);
  ret = 1;
  err:
  return ret;
}

c_fn int SSL_set_wfd(SSL * s, int fd) {
  BIO * rbio = SSL_get_rbio(s);
  int desired_type = ((s) != ((void *)0) && ((((s)->type) & 128) != 0)) ? (21 | 1024 | 256) : (5 | 1024 | 256);
  if (s->type == 129) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 1944, __func__), ERR_set_error)((20), (356), ((void *)0));
    return 0;
  }
  if (rbio == ((void *)0) || BIO_method_type(rbio) != desired_type || (int)BIO_ctrl(rbio, 105, 0, (char *)(((void *)0))) != fd) {
    BIO * bio = BIO_new(fd_method(s));
    if (bio == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 1953, __func__), ERR_set_error)((20), ((7 | (2 << 18L))), ((void *)0));
      return 0;
    }
    BIO_int_ctrl(bio, 104, 0, fd);
    SSL_set0_wbio(s, bio);
  } else {
    if (!BIO_up_ref(rbio))
      return 0;
    SSL_set0_wbio(s, rbio);
  }
  return 1;
}

c_fn int SSL_set_rfd(SSL * s, int fd) {
  BIO * wbio = SSL_get_wbio(s);
  int desired_type = ((s) != ((void *)0) && ((((s)->type) & 128) != 0)) ? (21 | 1024 | 256) : (5 | 1024 | 256);
  if (s->type == 129) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 1972, __func__), ERR_set_error)((20), (356), ((void *)0));
    return 0;
  }
  if (wbio == ((void *)0) || BIO_method_type(wbio) != desired_type || ((int)BIO_ctrl(wbio, 105, 0, (char *)(((void *)0))) != fd)) {
    BIO * bio = BIO_new(fd_method(s));
    if (bio == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 1981, __func__), ERR_set_error)((20), ((7 | (2 << 18L))), ((void *)0));
      return 0;
    }
    BIO_int_ctrl(bio, 104, 0, fd);
    SSL_set0_rbio(s, bio);
  } else {
    if (!BIO_up_ref(wbio))
      return 0;
    SSL_set0_rbio(s, wbio);
  }
  return 1;
}

c_fn size_t SSL_get_finished(const SSL * s, void * buf, size_t count) {
  size_t ret = 0;
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  ret = sc->s3.tmp.finish_md_len;
  if (count > ret)
    count = ret;
  memcpy(buf, sc->s3.tmp.finish_md, count);
  return ret;
}

c_fn size_t SSL_get_peer_finished(const SSL * s, void * buf, size_t count) {
  size_t ret = 0;
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  ret = sc->s3.tmp.peer_finish_md_len;
  if (count > ret)
    count = ret;
  memcpy(buf, sc->s3.tmp.peer_finish_md, count);
  return ret;
}

c_fn int SSL_get_verify_mode(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return sc->verify_mode;
}

c_fn int SSL_get_verify_depth(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return X509_VERIFY_PARAM_get_depth(sc->param);
}

c_fn SSL_verify_cb SSL_get_verify_callback(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  return sc->verify_callback;
}

c_fn int SSL_CTX_get_verify_mode(const SSL_CTX * ctx) {
  return ctx->verify_mode;
}

c_fn int SSL_CTX_get_verify_depth(const SSL_CTX * ctx) {
  return X509_VERIFY_PARAM_get_depth(ctx->param);
}

c_fn SSL_verify_cb SSL_CTX_get_verify_callback(const SSL_CTX * ctx) {
  return ctx->default_verify_callback;
}

c_fn void SSL_set_verify(SSL * s, int mode, int (*callback)(int, X509_STORE_CTX *)) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  sc->verify_mode = mode;
  if (callback != ((void *)0))
    sc->verify_callback = callback;
}

c_fn void SSL_set_verify_depth(SSL * s, int depth) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  X509_VERIFY_PARAM_set_depth(sc->param, depth);
}

c_fn void SSL_set_read_ahead(SSL * s, int yes) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  OSSL_PARAM options[2];
  OSSL_PARAM * opts = options;
  if (sc == ((void *)0))
    return;
  ((&sc->rlayer)->read_ahead = (yes));
  *opts++ = OSSL_PARAM_construct_int(OSSL_LIBSSL_RECORD_LAYER_PARAM_read_ahead, &sc->rlayer.read_ahead);
  *opts = OSSL_PARAM_construct_end();
  sc->rlayer.rrlmethod->set_options(sc->rlayer.rrl, options);
}

c_fn int SSL_get_read_ahead(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  return ((&sc->rlayer)->read_ahead);
}

c_fn int SSL_pending(const SSL * s) {
  size_t pending = s->method->ssl_pending(s);
  return pending < 2147483647 ? (int)pending : 2147483647;
}

c_fn int SSL_has_pending(const SSL * s) {
  const SSL_CONNECTION * sc;
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_has_pending(s);
  sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && DTLS_RECORD_LAYER_buffered_app_data_pending(&sc->rlayer))
    return 1;
  if (RECORD_LAYER_processed_read_pending(&sc->rlayer))
    return 1;
  return RECORD_LAYER_read_pending(&sc->rlayer);
}

c_fn X509 * SSL_get1_peer_certificate(const SSL * s) {
  X509 * r = SSL_get0_peer_certificate(s);
  if (r != ((void *)0) && !X509_up_ref(r))
    return ((void *)0);
  return r;
}

c_fn X509 * SSL_get0_peer_certificate(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  if (sc->session == ((void *)0))
    return ((void *)0);
  else
    return sc->session->peer;
}

c_fn struct stack_st_X509 * SSL_get_peer_cert_chain(const SSL * s) {
  struct stack_st_X509 * r;
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  if (sc->session == ((void *)0))
    r = ((void *)0);
  else
    r = sc->session->peer_chain;
  return r;
}

c_fn int ossl_ssl_copy_session_id(SSL * t, const SSL * f) {
  int i;
  SSL_CONNECTION * tsc = ((t) == ((void *)0) ? ((void *)0) : ((t)->type == 0 ? (SSL_CONNECTION *)(t) : ((void *)0)));
  const SSL_CONNECTION * fsc = ((f) == ((void *)0) ? ((void *)0) : ((f)->type == 0 ? (const SSL_CONNECTION *)(f) : ((void *)0)));
  if (tsc == ((void *)0) || fsc == ((void *)0))
    return 0;
  if (tsc->ssl_pkey_num != fsc->cert->ssl_pkey_num) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2234, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!SSL_set_session(t, SSL_get_session(f))) {
    return 0;
  }
  if (t->method != f->method) {
    t->method->ssl_deinit(t);
    t->method = f->method;
    if (t->method->ssl_init(t) == 0)
      return 0;
  }
  if (!CRYPTO_UP_REF(&fsc->cert->references, &i))
    return 0;
  ssl_cert_free(tsc->cert);
  tsc->cert = fsc->cert;
  if (!SSL_set_session_id_context(t, fsc->sid_ctx, (int)fsc->sid_ctx_length)) {
    return 0;
  }
  return 1;
}

c_fn int SSL_copy_session_id(SSL * t, const SSL * f) {
  return ossl_ssl_copy_session_id(t, f);
}

c_fn int SSL_CTX_check_private_key(const SSL_CTX * ctx) {
  if ((ctx == ((void *)0)) || (ctx->cert->key->x509 == ((void *)0))) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2276, __func__), ERR_set_error)((20), (177), ((void *)0));
    return 0;
  }
  if (ctx->cert->key->privatekey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2280, __func__), ERR_set_error)((20), (190), ((void *)0));
    return 0;
  }
  return X509_check_private_key(ctx->cert->key->x509, ctx->cert->key->privatekey);
}

c_fn int SSL_check_private_key(const SSL * ssl) {
  const SSL_CONNECTION * sc;
  if ((sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (const SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2292, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (sc->cert->key->x509 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2296, __func__), ERR_set_error)((20), (177), ((void *)0));
    return 0;
  }
  if (sc->cert->key->privatekey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2300, __func__), ERR_set_error)((20), (190), ((void *)0));
    return 0;
  }
  return X509_check_private_key(sc->cert->key->x509, sc->cert->key->privatekey);
}

c_fn int SSL_waiting_for_async(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (sc->job)
    return 1;
  return 0;
}

c_fn int SSL_get_all_async_fds(SSL * s, int * fds, size_t * numfds) {
  ASYNC_WAIT_CTX * ctx;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if ((ctx = sc->waitctx) == ((void *)0))
    return 0;
  return ASYNC_WAIT_CTX_get_all_fds(ctx, fds, numfds);
}

c_fn int SSL_get_changed_async_fds(SSL * s, int * addfd, size_t * numaddfds, int * delfd, size_t * numdelfds) {
  ASYNC_WAIT_CTX * ctx;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if ((ctx = sc->waitctx) == ((void *)0))
    return 0;
  return ASYNC_WAIT_CTX_get_changed_fds(ctx, addfd, numaddfds, delfd, numdelfds);
}

c_fn int SSL_CTX_set_async_callback(SSL_CTX * ctx, SSL_async_callback_fn callback) {
  ctx->async_cb = callback;
  return 1;
}

c_fn int SSL_CTX_set_async_callback_arg(SSL_CTX * ctx, void * arg) {
  ctx->async_cb_arg = arg;
  return 1;
}

c_fn int SSL_set_async_callback(SSL * s, SSL_async_callback_fn callback) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  sc->async_cb = callback;
  return 1;
}

c_fn int SSL_set_async_callback_arg(SSL * s, void * arg) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  sc->async_cb_arg = arg;
  return 1;
}

c_fn int SSL_get_async_status(SSL * s, int * status) {
  ASYNC_WAIT_CTX * ctx;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if ((ctx = sc->waitctx) == ((void *)0))
    return 0;
  *status = ASYNC_WAIT_CTX_get_status(ctx);
  return 1;
}

c_fn static int ssl_reset_error_state(SSL_CONNECTION * sc) {
  if (sc == ((void *)0))
    return 1;
  if (sc->statem.state == MSG_FLOW_ERROR) {
    sc->statem.error_state = ERROR_STATE_SSL;
    return 0;
  }
  sc->statem.error_state = ERROR_STATE_NOERROR;
  return 1;
}

c_fn static void ssl_update_error_state(SSL_CONNECTION * sc) {
  unsigned long l;
  if (sc == ((void *)0))
    return;
  if (sc->statem.state == MSG_FLOW_ERROR && sc->statem.error_state == ERROR_STATE_NOERROR) {
    l = ERR_peek_error();
    if (l == 0 || ERR_GET_LIB(l) == 2)
      sc->statem.error_state = ERROR_STATE_SYSCALL;
    else
      sc->statem.error_state = ERROR_STATE_SSL;
  }
}

c_fn int SSL_accept(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0))) {
    return s->method->ssl_accept(s);
  }
  if (sc == ((void *)0))
    return 0;
  if (sc->handshake_func == ((void *)0)) {
    SSL_set_accept_state(s);
  }
  return SSL_do_handshake(s);
}

c_fn int SSL_connect(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0))) {
    return s->method->ssl_connect(s);
  }
  if (sc == ((void *)0))
    return 0;
  if (sc->handshake_func == ((void *)0)) {
    SSL_set_connect_state(s);
  }
  return SSL_do_handshake(s);
}

c_fn long SSL_get_default_timeout(const SSL * s) {
  return (long)(ossl_time2ticks(s->method->get_timeout()) / ((uint64_t)1000000000));
}

c_fn static int ssl_async_wait_ctx_cb(void * arg) {
  SSL * s = (SSL *)arg;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return sc->async_cb(s, sc->async_cb_arg);
}

c_fn static int ssl_start_async_job(SSL * s, struct ssl_async_args * args, int (*func)(void *)) {
  int ret;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (sc->waitctx == ((void *)0)) {
    sc->waitctx = ASYNC_WAIT_CTX_new();
    if (sc->waitctx == ((void *)0))
      return -1;
    if (sc->async_cb != ((void *)0) && !ASYNC_WAIT_CTX_set_callback(sc->waitctx, ssl_async_wait_ctx_cb, s))
      return -1;
  }
  sc->rwstate = 1;
  switch (ASYNC_start_job(&sc->job, sc->waitctx, &ret, func, args, (sizeof(struct ssl_async_args)))) {
  case 0:
    sc->rwstate = 1;
  (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2523, __func__), ERR_set_error)((20), (405), ((void *)0));
  sc->statem.error_state = ERROR_STATE_SSL;
  return -1;
  case 2:
    sc->rwstate = 5;
  return -1;
  case 1:
    sc->rwstate = 6;
  return -1;
  case 3:
    sc->job = ((void *)0);
  return ret;
  default:
    sc->rwstate = 1;
  (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2537, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  sc->statem.error_state = ERROR_STATE_SSL;
  return -1;
  }
}

c_fn static int ssl_io_intern(void * vargs) {
  struct ssl_async_args * args;
  SSL * s;
  void * buf;
  size_t num;
  SSL_CONNECTION * sc;
  args = (struct ssl_async_args *)vargs;
  s = args->s;
  buf = args->buf;
  num = args->num;
  if ((sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))))) == ((void *)0))
    return -1;
  switch (args->type) {
  case READFUNC:
    return args->f.func_read(s, buf, num, &sc->asyncrw);
  case WRITEFUNC:
    return args->f.func_write(s, buf, num, &sc->asyncrw);
  case OTHERFUNC:
    return args->f.func_other(s);
  }
  return -1;
}

c_fn int ssl_read_internal(SSL * s, void * buf, size_t num, size_t * readbytes) {
  int ret;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return s->method->ssl_read(s, buf, num, readbytes);
  if (sc == ((void *)0))
    return -1;
  if (ssl_reset_error_state(sc) == 0)
    return -1;
  if (sc->handshake_func == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2587, __func__), ERR_set_error)((20), (276), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return -1;
  }
  if (sc->shutdown & 2) {
    sc->rwstate = 1;
    return 0;
  }
  if (sc->early_data_state == SSL_EARLY_DATA_CONNECT_RETRY || sc->early_data_state == SSL_EARLY_DATA_ACCEPT_RETRY) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2599, __func__), ERR_set_error)((20), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return 0;
  }
  if (!ossl_statem_check_finish_init(sc, 0))
    return -1;
  if ((sc->mode & 256U) && ASYNC_get_current_job() == ((void *)0)) {
    struct ssl_async_args args;
    args.s = s;
    args.buf = buf;
    args.num = num;
    args.type = READFUNC;
    args.f.func_read = s->method->ssl_read;
    ret = ssl_start_async_job(s, &args, ssl_io_intern);
    *readbytes = sc->asyncrw;
    ssl_update_error_state(sc);
    return ret;
  } else {
    ret = s->method->ssl_read(s, buf, num, readbytes);
    ssl_update_error_state(sc);
    return ret;
  }
}

c_fn int SSL_read(SSL * s, void * buf, int num) {
  int ret;
  size_t readbytes;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (num < 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2637, __func__), ERR_set_error)((20), (271), ((void *)0));
    if (sc != ((void *)0))
      sc->statem.error_state = ERROR_STATE_SSL;
    return -1;
  }
  ret = ssl_read_internal(s, buf, (size_t)num, &readbytes);
  if (ret > 0)
    ret = (int)readbytes;
  return ret;
}

c_fn int SSL_read_ex(SSL * s, void * buf, size_t num, size_t * readbytes) {
  int ret;
  ret = ssl_read_internal(s, buf, num, readbytes);
  if (ret < 0)
    ret = 0;
  return ret;
}

c_fn int SSL_read_early_data(SSL * s, void * buf, size_t num, size_t * readbytes) {
  int ret;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2673, __func__), ERR_set_error)((20), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ssl_reset_error_state(sc) == 0)
    return 0;
  if (!sc->server) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2681, __func__), ERR_set_error)((20), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return 0;
  }
  switch (sc->early_data_state) {
  case SSL_EARLY_DATA_NONE:
    if (!SSL_in_before(s)) {
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2689, __func__), ERR_set_error)((20), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      sc->statem.error_state = ERROR_STATE_SSL;
      return 0;
    }
  case SSL_EARLY_DATA_ACCEPT_RETRY:
    sc->early_data_state = SSL_EARLY_DATA_ACCEPTING;
  ret = SSL_accept(s);
  if (ret <= 0) {
    sc->early_data_state = SSL_EARLY_DATA_ACCEPT_RETRY;
    return 0;
  }
  case SSL_EARLY_DATA_READ_RETRY:
    if (sc->ext.early_data == 2) {
      sc->early_data_state = SSL_EARLY_DATA_READING;
      ret = SSL_read_ex(s, buf, num, readbytes);
      if (ret > 0 || (ret <= 0 && sc->early_data_state != SSL_EARLY_DATA_FINISHED_READING)) {
        sc->early_data_state = SSL_EARLY_DATA_READ_RETRY;
        return ret > 0 ? 1 : 0;
      }
    } else {
      sc->early_data_state = SSL_EARLY_DATA_FINISHED_READING;
    }
  *readbytes = 0;
  return 2;
  default:
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2726, __func__), ERR_set_error)((20), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  sc->statem.error_state = ERROR_STATE_SSL;
  return 0;
  }
}

c_fn int SSL_get_early_data_status(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  return sc->ext.early_data;
}

c_fn static int ssl_peek_internal(SSL * s, void * buf, size_t num, size_t * readbytes) {
  int ret;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return s->method->ssl_peek(s, buf, num, readbytes);
  if (sc == ((void *)0))
    return 0;
  if (ssl_reset_error_state(sc) == 0)
    return -1;
  if (sc->handshake_func == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2760, __func__), ERR_set_error)((20), (276), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return -1;
  }
  if (sc->shutdown & 2) {
    return 0;
  }
  if ((sc->mode & 256U) && ASYNC_get_current_job() == ((void *)0)) {
    struct ssl_async_args args;
    args.s = s;
    args.buf = buf;
    args.num = num;
    args.type = READFUNC;
    args.f.func_read = s->method->ssl_peek;
    ret = ssl_start_async_job(s, &args, ssl_io_intern);
    *readbytes = sc->asyncrw;
    ssl_update_error_state(sc);
    return ret;
  } else {
    ret = s->method->ssl_peek(s, buf, num, readbytes);
    ssl_update_error_state(sc);
    return ret;
  }
}

c_fn int SSL_peek(SSL * s, void * buf, int num) {
  int ret;
  size_t readbytes;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (num < 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2795, __func__), ERR_set_error)((20), (271), ((void *)0));
    if (sc != ((void *)0))
      sc->statem.error_state = ERROR_STATE_SSL;
    return -1;
  }
  ret = ssl_peek_internal(s, buf, (size_t)num, &readbytes);
  if (ret > 0)
    ret = (int)readbytes;
  return ret;
}

c_fn int SSL_peek_ex(SSL * s, void * buf, size_t num, size_t * readbytes) {
  int ret;
  ret = ssl_peek_internal(s, buf, num, readbytes);
  if (ret < 0)
    ret = 0;
  return ret;
}

c_fn int ssl_write_internal(SSL * s, const void * buf, size_t num, uint64_t flags, size_t * written) {
  int ret;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_write_flags(s, buf, num, flags, written);
  if (sc == ((void *)0))
    return 0;
  if (ssl_reset_error_state(sc) == 0)
    return -1;
  if (sc->handshake_func == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2842, __func__), ERR_set_error)((20), (276), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return -1;
  }
  if (sc->shutdown & 1) {
    sc->rwstate = 1;
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2849, __func__), ERR_set_error)((20), (207), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return -1;
  }
  if (flags != 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2855, __func__), ERR_set_error)((20), (412), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return -1;
  }
  if (sc->early_data_state == SSL_EARLY_DATA_CONNECT_RETRY || sc->early_data_state == SSL_EARLY_DATA_ACCEPT_RETRY || sc->early_data_state == SSL_EARLY_DATA_READ_RETRY) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2863, __func__), ERR_set_error)((20), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return 0;
  }
  if (!ossl_statem_check_finish_init(sc, 1))
    return -1;
  if ((sc->mode & 256U) && ASYNC_get_current_job() == ((void *)0)) {
    struct ssl_async_args args;
    args.s = s;
    args.buf = (void *)buf;
    args.num = num;
    args.type = WRITEFUNC;
    args.f.func_write = s->method->ssl_write;
    ret = ssl_start_async_job(s, &args, ssl_io_intern);
    *written = sc->asyncrw;
    ssl_update_error_state(sc);
    return ret;
  } else {
    ret = s->method->ssl_write(s, buf, num, written);
    ssl_update_error_state(sc);
    return ret;
  }
}

c_fn ossl_ssize_t SSL_sendfile(SSL * s, int fd, off_t offset, size_t size, int flags) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  int ret;
  if (sc == ((void *)0))
    return 0;
  if (ssl_reset_error_state(sc) == 0)
    return -1;
  if (sc->handshake_func == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2906, __func__), ERR_set_error)((20), (276), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return -1;
  }
  if (sc->shutdown & 1) {
    sc->rwstate = 1;
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2913, __func__), ERR_set_error)((20), (207), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return -1;
  }
  if (!(0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2919, __func__), ERR_set_error)((20), (276), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return -1;
  }
  if (sc->s3.alert_dispatch != 0) {
    ret = (ossl_ssize_t)s->method->ssl_dispatch_alert(s);
    ssl_update_error_state(sc);
    if (ret <= 0) {
      return ret;
    }
  }
  sc->rwstate = 2;
  if ((int)BIO_ctrl(sc->wbio, 11, 0, ((void *)0)) <= 0) {
    if (!BIO_test_flags(sc->wbio, 8)) {
      sc->rwstate = 1;
    } else {
      (*__errno_location()) = (11);
    }
    return -1;
  }
  (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2948, __func__), ERR_set_error)(20, (259 | ((1 << 18L) | (2 << 18L))), "can't call ktls_sendfile(), ktls disabled");
  sc->statem.error_state = ERROR_STATE_SSL;
  return -1;
}

c_fn int SSL_write(SSL * s, const void * buf, int num) {
  int ret;
  size_t written;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (num < 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 2979, __func__), ERR_set_error)((20), (271), ((void *)0));
    if (sc != ((void *)0))
      sc->statem.error_state = ERROR_STATE_SSL;
    return -1;
  }
  ret = ssl_write_internal(s, buf, (size_t)num, 0, &written);
  if (ret > 0)
    ret = (int)written;
  return ret;
}

c_fn int SSL_write_ex(SSL * s, const void * buf, size_t num, size_t * written) {
  return SSL_write_ex2(s, buf, num, 0, written);
}

c_fn int SSL_write_ex2(SSL * s, const void * buf, size_t num, uint64_t flags, size_t * written) {
  int ret;
  ret = ssl_write_internal(s, buf, num, flags, written);
  if (ret < 0)
    ret = 0;
  return ret;
}

c_fn int SSL_write_early_data(SSL * s, const void * buf, size_t num, size_t * written) {
  int ret;
  int early_data_state;
  size_t writtmp;
  uint32_t partialwrite;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  if (ssl_reset_error_state(sc) == 0)
    return 0;
  switch (sc->early_data_state) {
  case SSL_EARLY_DATA_NONE:
    if (!sc->server && sc->ext.early_data_suppressed && !SSL_in_before(s)) {
      sc->early_data_state = SSL_EARLY_DATA_CONNECTING;
      ret = SSL_connect(s);
      sc->early_data_state = SSL_EARLY_DATA_NONE;
      if (ret <= 0)
        return 0;
      *written = num;
      return 1;
    }
  if (sc->server || !SSL_in_before(s) || ((sc->session == ((void *)0) || sc->session->ext.max_early_data == 0) && (sc->psk_use_session_cb == ((void *)0)))) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3060, __func__), ERR_set_error)((20), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return 0;
  }
  case SSL_EARLY_DATA_CONNECT_RETRY:
    sc->early_data_state = SSL_EARLY_DATA_CONNECTING;
  ret = SSL_connect(s);
  if (ret <= 0) {
    if (!sc->ext.early_data_suppressed)
      sc->early_data_state = SSL_EARLY_DATA_CONNECT_RETRY;
    return 0;
  }
  if (sc->early_data_state == SSL_EARLY_DATA_NONE && sc->ext.early_data_suppressed) {
    *written = num;
    return 1;
  }
  case SSL_EARLY_DATA_WRITE_RETRY:
    sc->early_data_state = SSL_EARLY_DATA_WRITING;
  partialwrite = sc->mode & 1U;
  sc->mode &= ~1U;
  ret = SSL_write_ex(s, buf, num, &writtmp);
  sc->mode |= partialwrite;
  if (!ret) {
    sc->early_data_state = SSL_EARLY_DATA_WRITE_RETRY;
    return ret;
  }
  sc->early_data_state = SSL_EARLY_DATA_WRITE_FLUSH;
  case SSL_EARLY_DATA_WRITE_FLUSH:
    if (statem_flush(sc) != 1)
      return 0;
  *written = num;
  sc->early_data_state = SSL_EARLY_DATA_WRITE_RETRY;
  return 1;
  case SSL_EARLY_DATA_FINISHED_READING:
  case SSL_EARLY_DATA_READ_RETRY:
    early_data_state = sc->early_data_state;
  sc->early_data_state = SSL_EARLY_DATA_UNAUTH_WRITING;
  ret = SSL_write_ex(s, buf, num, written);
  if (ret)
    (void)(int)BIO_ctrl(sc->wbio, 11, 0, ((void *)0));
  sc->early_data_state = early_data_state;
  return ret;
  default:
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3130, __func__), ERR_set_error)((20), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  sc->statem.error_state = ERROR_STATE_SSL;
  return 0;
  }
}

c_fn int SSL_shutdown(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  int ret;
  if (ssl_reset_error_state(sc) == 0)
    return -1;
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_conn_shutdown(s, 0, ((void *)0), 0);
  if (sc == ((void *)0))
    return -1;
  if (sc->handshake_func == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3159, __func__), ERR_set_error)((20), (276), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return -1;
  }
  if ((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) && !((sc)->s3.tmp.finish_md_len == 0 || (sc)->s3.tmp.peer_finish_md_len == 0) && sc->statem.state == MSG_FLOW_FINISHED && sc->statem.hand_state == TLS_ST_OK && sc->key_update == 0 && !sc->d1->key_update_write_pending) {
    sc->key_update = -1;
    ossl_statem_set_in_init(sc, 0);
  }
  if (!SSL_in_init(s)) {
    if ((sc->mode & 256U) && ASYNC_get_current_job() == ((void *)0)) {
      struct ssl_async_args args;
      memset(&args, 0, (sizeof((args))));
      args.s = s;
      args.type = OTHERFUNC;
      args.f.func_other = s->method->ssl_shutdown;
      ret = ssl_start_async_job(s, &args, ssl_io_intern);
    } else {
      ret = s->method->ssl_shutdown(s);
    }
  } else {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3194, __func__), ERR_set_error)((20), (407), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return -1;
  }
  ssl_update_error_state(sc);
  return ret;
}

c_fn static int ssl_dispatch_fatal_alert(SSL * s, SSL_CONNECTION * sc) {
  int ret;
  if (sc->s3.alert_dispatch == 1 && RECORD_LAYER_write_pending(&sc->rlayer)) {
    ret = ossl_tls_handle_rlayer_return(sc, 1, sc->rlayer.wrlmethod->retry_write_records(sc->rlayer.wrl), "ssl/ssl_lib.c", 3216);
    if (ret <= 0)
      return ret;
    sc->rlayer.wpend_tot = 0;
  }
  if (sc->s3.alert_dispatch != 0) {
    ret = s->method->ssl_dispatch_alert(s);
    if (ret <= 0)
      return ret;
  }
  if (sc->wbio != ((void *)0)) {
    sc->rwstate = 2;
    if ((int)BIO_ctrl(sc->wbio, 11, 0, ((void *)0)) <= 0)
      return -1;
    sc->rwstate = 1;
  }
  return 1;
}

c_fn int SSL_send_fatal_alert(SSL * s, uint8_t alert) {
  SSL_CONNECTION * sc;
  int desc;
  int ret;
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0))) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3246, __func__), ERR_set_error)((20), (266), ((void *)0));
    return -1;
  }
  sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3253, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return -1;
  }
  if (ssl_reset_error_state(sc) == 0) {
    if (!sc->s3.app_fatal_alert) {
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3264, __func__), ERR_set_error)((20), (207), ((void *)0));
      return -1;
    }
    sc->statem.error_state = ERROR_STATE_NOERROR;
  }
  sc->rwstate = 1;
  if (sc->handshake_func == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3272, __func__), ERR_set_error)((20), (276), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return -1;
  }
  if (ossl_statem_get_in_handshake(sc)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3285, __func__), ERR_set_error)((20), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return -1;
  }
  if ((((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536)) || (sc)->early_data_state == SSL_EARLY_DATA_CONNECTING || (sc)->early_data_state == SSL_EARLY_DATA_CONNECT_RETRY || (sc)->early_data_state == SSL_EARLY_DATA_WRITING || (sc)->early_data_state == SSL_EARLY_DATA_WRITE_RETRY || (sc)->hello_retry_request == SSL_HRR_PENDING))
    desc = tls13_alert_code(alert);
  else
    desc = s->method->ssl3_enc->alert_value(alert);
  if (desc < 0 || desc == 0 || desc == 90) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3300, __func__), ERR_set_error)((20), (205), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return -1;
  }
  if (sc->s3.app_fatal_alert) {
    if (sc->s3.send_alert[0] != 2 || sc->s3.send_alert[1] != desc) {
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3313, __func__), ERR_set_error)((20), (207), ((void *)0));
      sc->statem.error_state = ERROR_STATE_SSL;
      return -1;
    }
  } else
    if (sc->s3.alert_dispatch != 0) {
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3322, __func__), ERR_set_error)((20), (207), ((void *)0));
      sc->statem.error_state = ERROR_STATE_SSL;
      return -1;
    } else {
      if ((sc->shutdown & 1) != 0) {
        (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3328, __func__), ERR_set_error)((20), (207), ((void *)0));
        sc->statem.error_state = ERROR_STATE_SSL;
        return -1;
      }
      if (((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8))
        dtls1_stop_timer(sc);
      sc->s3.app_fatal_alert = 1;
      ossl_statem_send_fatal(sc, alert);
    }
  ret = ssl_dispatch_fatal_alert(s, sc);
  if (ret > 0 || !(SSL_want(s) == 2))
    sc->s3.app_fatal_alert = 0;
  if (ret <= 0 && !(SSL_want(s) == 2))
    ssl_update_error_state(sc);
  return ret;
}

c_fn int SSL_key_update(SSL * s, int updatetype) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_key_update(s, updatetype);
  if (sc == ((void *)0))
    return 0;
  if (!((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536))) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3371, __func__), ERR_set_error)((20), (266), ((void *)0));
    return 0;
  }
  if (updatetype != 0 && updatetype != 1) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3377, __func__), ERR_set_error)((20), (120), ((void *)0));
    return 0;
  }
  if (!SSL_is_init_finished(s)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3382, __func__), ERR_set_error)((20), (121), ((void *)0));
    return 0;
  }
  if (RECORD_LAYER_write_pending(&sc->rlayer)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3387, __func__), ERR_set_error)((20), (127), ((void *)0));
    return 0;
  }
  if ((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) && sc->d1->key_update_write_pending) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3400, __func__), ERR_set_error)((20), (285), ((void *)0));
    return 0;
  }
  ossl_statem_set_in_init(sc, 1);
  sc->key_update = updatetype;
  return 1;
}

c_fn int SSL_get_key_update_type(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_get_key_update_type(s);
  if (sc == ((void *)0))
    return 0;
  return sc->key_update;
}

c_fn static int can_renegotiate(const SSL_CONNECTION * sc) {
  if (((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536))) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3431, __func__), ERR_set_error)((20), (266), ((void *)0));
    return 0;
  }
  if ((sc->options & ((uint64_t)1 << (uint64_t)30)) != 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3436, __func__), ERR_set_error)((20), (339), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int SSL_renegotiate(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  if (!can_renegotiate(sc))
    return 0;
  sc->renegotiate = 1;
  sc->new_session = 1;
  return s->method->ssl_renegotiate(s);
}

c_fn int SSL_renegotiate_abbreviated(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  if (!can_renegotiate(sc))
    return 0;
  sc->renegotiate = 1;
  sc->new_session = 0;
  return s->method->ssl_renegotiate(s);
}

c_fn int SSL_renegotiate_pending(const SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  return (sc->renegotiate != 0);
}

c_fn int SSL_new_session_ticket(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if ((SSL_in_init(s) && sc->ext.extra_tickets_expected == 0) || ((sc)->s3.tmp.finish_md_len == 0 || (sc)->s3.tmp.peer_finish_md_len == 0) || !sc->server || !((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536)))
    return 0;
  if ((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) && sc->d1->key_update_write_pending)
    return 0;
  sc->ext.extra_tickets_expected++;
  if (!RECORD_LAYER_write_pending(&sc->rlayer) && !SSL_in_init(s))
    ossl_statem_set_in_init(sc, 1);
  return 1;
}

c_fn long SSL_ctrl(SSL * s, int cmd, long larg, void * parg) {
  return ossl_ctrl_internal(s, cmd, larg, parg, 0);
}

c_fn long ossl_ctrl_internal(SSL * s, int cmd, long larg, void * parg, int no_quic) {
  long l;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (!no_quic && ((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return s->method->ssl_ctrl(s, cmd, larg, parg);
  if (sc == ((void *)0))
    return 0;
  switch (cmd) {
  case 40:
    return ((&sc->rlayer)->read_ahead);
  case 41:
    l = ((&sc->rlayer)->read_ahead);
  ((&sc->rlayer)->read_ahead = (larg));
  return l;
  case 33:
    {
      OSSL_PARAM options[2];
      OSSL_PARAM * opts = options;
      sc->mode |= larg;
      *opts++ = OSSL_PARAM_construct_uint32(OSSL_LIBSSL_RECORD_LAYER_PARAM_mode, &sc->mode);
      *opts = OSSL_PARAM_construct_end();
      sc->rlayer.rrlmethod->set_options(sc->rlayer.rrl, options);
      return sc->mode;
    }
  case 78:
    return (sc->mode &= ~larg);
  case 50:
    return (long)sc->max_cert_list;
  case 51:
    if (larg < 0)
      return 0;
  l = (long)sc->max_cert_list;
  sc->max_cert_list = (size_t)larg;
  return l;
  case 52:
    if (larg < 512 || larg > 16384)
      return 0;
  sc->max_send_fragment = larg;
  if (sc->max_send_fragment < sc->split_send_fragment)
    sc->split_send_fragment = sc->max_send_fragment;
  sc->rlayer.wrlmethod->set_max_frag_len(sc->rlayer.wrl, larg);
  return 1;
  case 125:
    if ((size_t)larg > sc->max_send_fragment || larg == 0)
      return 0;
  sc->split_send_fragment = larg;
  return 1;
  case 126:
    if (larg < 1 || larg > 32)
      return 0;
  sc->max_pipelines = larg;
  if (sc->rlayer.rrlmethod->set_max_pipelines != ((void *)0))
    sc->rlayer.rrlmethod->set_max_pipelines(sc->rlayer.rrl, (size_t)larg);
  return 1;
  case 76:
    return sc->s3.send_connection_binding;
  case 136:
    sc->rwstate = 8;
  return 1;
  case 99:
    return (sc->cert->cert_flags |= larg);
  case 100:
    return (sc->cert->cert_flags &= ~larg);
  case 110:
    if (parg) {
      if (sc->s3.tmp.ciphers_raw == ((void *)0))
        return 0;
      *(unsigned char * *)parg = sc->s3.tmp.ciphers_raw;
      return (int)sc->s3.tmp.ciphers_rawlen;
    } else {
      return 2;
    }
  case 122:
    if (!sc->session || SSL_in_init(s) || ossl_statem_get_in_handshake(sc))
      return -1;
  if (sc->session->flags & 1)
    return 1;
  else
    return 0;
  case 123:
    return ssl_check_allowed_versions(larg, sc->max_proto_version) && ssl_set_version_bound(s->defltmeth->version, (int)larg, &sc->min_proto_version);
  case 130:
    return sc->min_proto_version;
  case 124:
    return ssl_check_allowed_versions(sc->min_proto_version, larg) && ssl_set_version_bound(s->defltmeth->version, (int)larg, &sc->max_proto_version);
  case 131:
    return sc->max_proto_version;
  default:
    if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
      return SSL_ctrl((SSL *)sc, cmd, larg, parg);
    else
      return s->method->ssl_ctrl(s, cmd, larg, parg);
  }
}

c_fn long SSL_callback_ctrl(SSL * s, int cmd, void (*fp)(void)) {
  return s->method->ssl_callback_ctrl(s, cmd, fp);
}

c_fn struct lhash_st_SSL_SESSION * SSL_CTX_sessions(SSL_CTX * ctx) {
  return ctx->sessions;
}

c_fn static int ssl_tsan_load(SSL_CTX * ctx, _Atomic(int) * stat) {
  int res = 0;
  if (ssl_tsan_lock(ctx)) {
    res = __c11_atomic_load((stat), memory_order_relaxed);
    ssl_tsan_unlock(ctx);
  }
  return res;
}

c_fn long SSL_CTX_ctrl(SSL_CTX * ctx, int cmd, long larg, void * parg) {
  long l;
  if (cmd == 92 && larg == 1)
    return tls1_set_groups_list(ctx, ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), parg);
  if (ctx == ((void *)0)) {
    switch (cmd) {
    case 98:
    case 102:
      return tls1_set_sigalgs_list(ctx, ((void *)0), parg, 0);
    default:
      return 0;
    }
  }
  switch (cmd) {
  case 40:
    return ctx->read_ahead;
  case 41:
    l = ctx->read_ahead;
  ctx->read_ahead = larg;
  return l;
  case 16:
    ctx->msg_callback_arg = parg;
  return 1;
  case 50:
    return (long)ctx->max_cert_list;
  case 51:
    if (larg < 0)
      return 0;
  l = (long)ctx->max_cert_list;
  ctx->max_cert_list = (size_t)larg;
  return l;
  case 42:
    if (larg < 0)
      return 0;
  l = (long)ctx->session_cache_size;
  ctx->session_cache_size = (size_t)larg;
  return l;
  case 43:
    return (long)ctx->session_cache_size;
  case 44:
    l = ctx->session_cache_mode;
  ctx->session_cache_mode = larg;
  return l;
  case 45:
    return ctx->session_cache_mode;
  case 20:
    return lh_SSL_SESSION_num_items(ctx->sessions);
  case 21:
    return ssl_tsan_load(ctx, &ctx->stats.sess_connect);
  case 22:
    return ssl_tsan_load(ctx, &ctx->stats.sess_connect_good);
  case 23:
    return ssl_tsan_load(ctx, &ctx->stats.sess_connect_renegotiate);
  case 24:
    return ssl_tsan_load(ctx, &ctx->stats.sess_accept);
  case 25:
    return ssl_tsan_load(ctx, &ctx->stats.sess_accept_good);
  case 26:
    return ssl_tsan_load(ctx, &ctx->stats.sess_accept_renegotiate);
  case 27:
    return ssl_tsan_load(ctx, &ctx->stats.sess_hit);
  case 28:
    return ssl_tsan_load(ctx, &ctx->stats.sess_cb_hit);
  case 29:
    return ssl_tsan_load(ctx, &ctx->stats.sess_miss);
  case 30:
    return ssl_tsan_load(ctx, &ctx->stats.sess_timeout);
  case 31:
    return ssl_tsan_load(ctx, &ctx->stats.sess_cache_full);
  case 33:
    return (ctx->mode |= larg);
  case 78:
    return (ctx->mode &= ~larg);
  case 52:
    if (larg < 512 || larg > 16384)
      return 0;
  ctx->max_send_fragment = larg;
  if (ctx->max_send_fragment < ctx->split_send_fragment)
    ctx->split_send_fragment = ctx->max_send_fragment;
  return 1;
  case 125:
    if ((size_t)larg > ctx->max_send_fragment || larg == 0)
      return 0;
  ctx->split_send_fragment = larg;
  return 1;
  case 126:
    if (larg < 1 || larg > 32)
      return 0;
  ctx->max_pipelines = larg;
  return 1;
  case 99:
    return (ctx->cert->cert_flags |= larg);
  case 100:
    return (ctx->cert->cert_flags &= ~larg);
  case 123:
    return ssl_check_allowed_versions(larg, ctx->max_proto_version) && ssl_set_version_bound(ctx->method->version, (int)larg, &ctx->min_proto_version);
  case 130:
    return ctx->min_proto_version;
  case 124:
    return ssl_check_allowed_versions(ctx->min_proto_version, larg) && ssl_set_version_bound(ctx->method->version, (int)larg, &ctx->max_proto_version);
  case 131:
    return ctx->max_proto_version;
  default:
    return ctx->method->ssl_ctx_ctrl(ctx, cmd, larg, parg);
  }
}

c_fn long SSL_CTX_callback_ctrl(SSL_CTX * ctx, int cmd, void (*fp)(void)) {
  switch (cmd) {
  case 15:
    ctx->msg_callback = (void (*)(int, int, int, const void *, size_t, SSL *, void *))(fp);
  return 1;
  default:
    return ctx->method->ssl_ctx_callback_ctrl(ctx, cmd, fp);
  }
}

c_fn int ssl_cipher_id_cmp(const SSL_CIPHER * a, const SSL_CIPHER * b) {
  if (a->id > b->id)
    return 1;
  if (a->id < b->id)
    return -1;
  return 0;
}

c_fn int ssl_cipher_ptr_id_cmp(const SSL_CIPHER *const * ap, const SSL_CIPHER *const * bp) {
  if ((*ap)->id > (*bp)->id)
    return 1;
  if ((*ap)->id < (*bp)->id)
    return -1;
  return 0;
}

c_fn struct stack_st_SSL_CIPHER * SSL_get_ciphers(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc != ((void *)0)) {
    if (sc->cipher_list != ((void *)0)) {
      return sc->cipher_list;
    } else
      if ((s->ctx != ((void *)0)) && (s->ctx->cipher_list != ((void *)0))) {
        return s->ctx->cipher_list;
      }
  }
  return ((void *)0);
}

c_fn struct stack_st_SSL_CIPHER * SSL_get_client_ciphers(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0) || !sc->server)
    return ((void *)0);
  return sc->peer_ciphers;
}

c_fn struct stack_st_SSL_CIPHER * SSL_get1_supported_ciphers(SSL * s) {
  struct stack_st_SSL_CIPHER * sk = ((void *)0);
  struct stack_st_SSL_CIPHER * ciphers;
  int i;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  ciphers = SSL_get_ciphers(s);
  if (!ciphers)
    return ((void *)0);
  if (!ssl_set_client_disabled(sc))
    return ((void *)0);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(ciphers)); i++) {
    const SSL_CIPHER * c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(ciphers), (i)));
    if (!ssl_cipher_disabled(sc, c, (1 | (1 << 16)))) {
      if (!sk)
        sk = ((struct stack_st_SSL_CIPHER *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_SSL_CIPHER_cmpfunc_thunk), sk_SSL_CIPHER_copyfunc_thunk), sk_SSL_CIPHER_freefunc_thunk));
      if (!sk)
        return ((void *)0);
      if (!OPENSSL_sk_push(ossl_check_SSL_CIPHER_sk_type(sk), ossl_check_SSL_CIPHER_type(c))) {
        OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(sk));
        return ((void *)0);
      }
    }
  }
  return sk;
}

c_fn struct stack_st_SSL_CIPHER * ssl_get_ciphers_by_id(SSL_CONNECTION * s) {
  if (s != ((void *)0)) {
    if (s->cipher_list_by_id != ((void *)0))
      return s->cipher_list_by_id;
    else
      if (s->ssl.ctx != ((void *)0) && s->ssl.ctx->cipher_list_by_id != ((void *)0))
        return s->ssl.ctx->cipher_list_by_id;
  }
  return ((void *)0);
}

c_fn const char * SSL_get_cipher_list(const SSL * s, int n) {
  const SSL_CIPHER * c;
  struct stack_st_SSL_CIPHER * sk;
  if (s == ((void *)0))
    return ((void *)0);
  sk = SSL_get_ciphers(s);
  if ((sk == ((void *)0)) || (OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(sk)) <= n))
    return ((void *)0);
  c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(sk), (n)));
  if (c == ((void *)0))
    return ((void *)0);
  return c->name;
}

c_fn struct stack_st_SSL_CIPHER * SSL_CTX_get_ciphers(const SSL_CTX * ctx) {
  if (ctx != ((void *)0))
    return ctx->cipher_list;
  return ((void *)0);
}

c_fn static int cipher_list_tls12_num(struct stack_st_SSL_CIPHER * sk, int isdtls) {
  int i;
  int num = 0;
  const SSL_CIPHER * c;
  const int version1_3 = isdtls ? 65276 : 772;
  if (sk == ((void *)0))
    return 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(sk)); ++i) {
    int minversion;
    c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(sk), (i)));
    minversion = isdtls ? c->min_dtls : c->min_tls;
    if (((isdtls) ? ((!__builtin_expect(!!(((minversion) > 0) != 0), 1) || !__builtin_expect(!!(((version1_3) > 0) != 0), 1) || (minversion) == (version1_3)) ? 0 : ((((((minversion)) == 256) ? 65280 : ((minversion))) > ((((version1_3)) == 256) ? 65280 : ((version1_3)))) ? -1 : 1)) : ((!__builtin_expect(!!(((minversion) > 0) != 0), 1) || !__builtin_expect(!!(((version1_3) > 0) != 0), 1) || (minversion) == (version1_3)) ? 0 : ((minversion) < (version1_3) ? -1 : 1))) >= 0)
      continue;
    num++;
  }
  return num;
}

c_fn int SSL_CTX_set_cipher_list(SSL_CTX * ctx, const char * str) {
  struct stack_st_SSL_CIPHER * sk;
  sk = ssl_create_cipher_list(ctx, ctx->tls13_ciphersuites, &ctx->cipher_list, &ctx->cipher_list_by_id, str, ctx->cert);
  if (sk == ((void *)0))
    return 0;
  if (ctx->method->num_ciphers() > 0 && cipher_list_tls12_num(sk, ((ctx->method->ssl3_enc->enc_flags & 8) != 0)) == 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3961, __func__), ERR_set_error)((20), (185), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int SSL_set_cipher_list(SSL * s, const char * str) {
  struct stack_st_SSL_CIPHER * sk;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  SSL_CTX * ctx;
  if (sc == ((void *)0))
    return 0;
  ctx = s->ctx;
  sk = ssl_create_cipher_list(ctx, sc->tls13_ciphersuites, &sc->cipher_list, &sc->cipher_list_by_id, str, sc->cert);
  if (sk == ((void *)0))
    return 0;
  if (ctx->method->num_ciphers() > 0 && cipher_list_tls12_num(sk, ((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8)) == 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 3986, __func__), ERR_set_error)((20), (185), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn char * SSL_get_shared_ciphers(const SSL * s, char * buf, int size) {
  char * p;
  struct stack_st_SSL_CIPHER * clntsk;
  struct stack_st_SSL_CIPHER * srvrsk;
  const SSL_CIPHER * c;
  int i;
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (size < 2 || buf == ((void *)0))
    return ((void *)0);
  buf[0] = '\x00';
  if (sc == ((void *)0) || !sc->server)
    return ((void *)0);
  p = buf;
  clntsk = sc->peer_ciphers;
  srvrsk = SSL_get_ciphers(s);
  if (clntsk == ((void *)0) || OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(clntsk)) == 0 || srvrsk == ((void *)0) || OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(srvrsk)) == 0)
    return buf;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(clntsk)); i++) {
    int n;
    c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(clntsk), (i)));
    if (OPENSSL_sk_find(ossl_check_SSL_CIPHER_sk_type(srvrsk), ossl_check_SSL_CIPHER_type(c)) < 0)
      continue;
    n = (int)OPENSSL_strnlen(c->name, size);
    if (n >= size)
      break;
    memcpy(p, c->name, n);
    p += n;
    *(p++) = ':';
    size -= n + 1;
  }
  if (p != buf)
    p[-1] = '\x00';
  return buf;
}

c_fn const char * SSL_get_servername(const SSL * s, int type) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  int server;
  if (sc == ((void *)0))
    return ((void *)0);
  server = sc->handshake_func == ((void *)0) ? 0 : sc->server;
  if (type != 0)
    return ((void *)0);
  if (server) {
    if (sc->hit && !((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536)))
      return sc->session->ext.hostname;
  } else {
    if (SSL_in_before(s)) {
      const int version1_3 = ((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
      if (sc->ext.hostname == ((void *)0) && sc->session != ((void *)0) && sc->session->ssl_version != version1_3)
        return sc->session->ext.hostname;
    } else {
      if (!((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536)) && sc->hit && sc->session->ext.hostname != ((void *)0))
        return sc->session->ext.hostname;
    }
  }
  return sc->ext.hostname;
}

c_fn int SSL_get_servername_type(const SSL * s) {
  if (SSL_get_servername(s, 0) != ((void *)0))
    return 0;
  return -1;
}

c_fn int SSL_select_next_proto(unsigned char * * out, unsigned char * outlen, const unsigned char * server, unsigned int server_len, const unsigned char * client, unsigned int client_len) {
  PACKET cpkt;
  PACKET csubpkt;
  PACKET spkt;
  PACKET ssubpkt;
  if (!PACKET_buf_init(&cpkt, client, client_len) || !PACKET_get_length_prefixed_1(&cpkt, &csubpkt) || PACKET_remaining(&csubpkt) == 0) {
    *out = ((void *)0);
    *outlen = 0;
    return 2;
  }
  *out = (unsigned char *)PACKET_data(&csubpkt);
  *outlen = (unsigned char)PACKET_remaining(&csubpkt);
  if (PACKET_buf_init(&spkt, server, server_len)) {
    while (PACKET_get_length_prefixed_1(&spkt, &ssubpkt)) {
      if (PACKET_remaining(&ssubpkt) == 0)
        continue;
      if (PACKET_buf_init(&cpkt, client, client_len)) {
        while (PACKET_get_length_prefixed_1(&cpkt, &csubpkt)) {
          if (PACKET_equal(&csubpkt, PACKET_data(&ssubpkt), PACKET_remaining(&ssubpkt))) {
            *out = (unsigned char *)PACKET_data(&ssubpkt);
            *outlen = (unsigned char)PACKET_remaining(&ssubpkt);
            return 1;
          }
        }
      } else {
        return 2;
      }
    }
  }
  return 2;
}

c_fn void SSL_get0_next_proto_negotiated(const SSL * s, const unsigned char * * data, unsigned int * len) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0)) {
    *data = ((void *)0);
    *len = 0;
    return;
  }
  *data = sc->ext.npn;
  if (*data == ((void *)0)) {
    *len = 0;
  } else {
    *len = (unsigned int)sc->ext.npn_len;
  }
}

c_fn void SSL_CTX_set_next_protos_advertised_cb(SSL_CTX * ctx, SSL_CTX_npn_advertised_cb_func cb, void * arg) {
  if ((((ctx)->method) == OSSL_QUIC_client_method() || ((ctx)->method) == OSSL_QUIC_client_thread_method() || ((ctx)->method) == OSSL_QUIC_server_method() || ((ctx)->method) == OSSL_QUIC_method()))
    return;
  ctx->ext.npn_advertised_cb = cb;
  ctx->ext.npn_advertised_cb_arg = arg;
}

c_fn void SSL_CTX_set_next_proto_select_cb(SSL_CTX * ctx, SSL_CTX_npn_select_cb_func cb, void * arg) {
  if ((((ctx)->method) == OSSL_QUIC_client_method() || ((ctx)->method) == OSSL_QUIC_client_thread_method() || ((ctx)->method) == OSSL_QUIC_server_method() || ((ctx)->method) == OSSL_QUIC_method()))
    return;
  ctx->ext.npn_select_cb = cb;
  ctx->ext.npn_select_cb_arg = arg;
}

c_fn static int alpn_value_ok(const unsigned char * protos, unsigned int protos_len) {
  unsigned int idx;
  if (protos_len < 2 || protos == ((void *)0))
    return 0;
  for (idx = 0; idx < protos_len; idx += protos[idx] + 1) {
    if (protos[idx] == 0)
      return 0;
  }
  return idx == protos_len;
}

c_fn int SSL_CTX_set_alpn_protos(SSL_CTX * ctx, const unsigned char * protos, unsigned int protos_len) {
  unsigned char * alpn;
  if (protos_len == 0 || protos == ((void *)0)) {
    CRYPTO_free(ctx->ext.alpn, "ssl/ssl_lib.c", 4307);
    ctx->ext.alpn = ((void *)0);
    ctx->ext.alpn_len = 0;
    return 0;
  }
  if (!alpn_value_ok(protos, protos_len))
    return 1;
  alpn = CRYPTO_memdup((protos), protos_len, "ssl/ssl_lib.c", 4316);
  if (alpn == ((void *)0))
    return 1;
  CRYPTO_free(ctx->ext.alpn, "ssl/ssl_lib.c", 4319);
  ctx->ext.alpn = alpn;
  ctx->ext.alpn_len = protos_len;
  return 0;
}

c_fn int SSL_set_alpn_protos(SSL * ssl, const unsigned char * protos, unsigned int protos_len) {
  unsigned char * alpn;
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return 1;
  if (protos_len == 0 || protos == ((void *)0)) {
    CRYPTO_free(sc->ext.alpn, "ssl/ssl_lib.c", 4341);
    sc->ext.alpn = ((void *)0);
    sc->ext.alpn_len = 0;
    return 0;
  }
  if (!alpn_value_ok(protos, protos_len))
    return 1;
  alpn = CRYPTO_memdup((protos), protos_len, "ssl/ssl_lib.c", 4350);
  if (alpn == ((void *)0))
    return 1;
  CRYPTO_free(sc->ext.alpn, "ssl/ssl_lib.c", 4353);
  sc->ext.alpn = alpn;
  sc->ext.alpn_len = protos_len;
  return 0;
}

c_fn void SSL_CTX_get0_alpn_protos(SSL_CTX * ctx, const unsigned char * * protos, unsigned int * protos_len) {
  unsigned char * p = ((void *)0);
  unsigned int len = 0;
  if (ctx != ((void *)0)) {
    p = ctx->ext.alpn;
    len = (unsigned int)ctx->ext.alpn_len;
  }
  if (protos != ((void *)0))
    *protos = p;
  if (protos_len != ((void *)0))
    *protos_len = len;
}

c_fn void SSL_get0_alpn_protos(SSL * ssl, const unsigned char * * protos, unsigned int * protos_len) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  unsigned char * p = ((void *)0);
  unsigned int len = 0;
  if (sc != ((void *)0)) {
    p = sc->ext.alpn;
    len = (unsigned int)sc->ext.alpn_len;
  }
  if (protos != ((void *)0))
    *protos = p;
  if (protos_len != ((void *)0))
    *protos_len = len;
}

c_fn void SSL_CTX_set_alpn_select_cb(SSL_CTX * ctx, SSL_CTX_alpn_select_cb_func cb, void * arg) {
  ctx->ext.alpn_select_cb = cb;
  ctx->ext.alpn_select_cb_arg = arg;
}

c_fn void SSL_get0_alpn_selected(const SSL * ssl, const unsigned char * * data, unsigned int * len) {
  const SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (const SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0)) {
    *data = ((void *)0);
    *len = 0;
    return;
  }
  *data = sc->s3.alpn_selected;
  if (*data == ((void *)0))
    *len = 0;
  else
    *len = (unsigned int)sc->s3.alpn_selected_len;
}

c_fn int SSL_export_keying_material(SSL * s, unsigned char * out, size_t olen, const char * label, size_t llen, const unsigned char * context, size_t contextlen, int use_context) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0) || sc->session == ((void *)0))
    return -1;
  return sc->ssl.method->ssl3_enc->export_keying_material(sc, out, olen, label, llen, context, contextlen, use_context);
}

c_fn int SSL_export_keying_material_early(SSL * s, unsigned char * out, size_t olen, const char * label, size_t llen, const unsigned char * context, size_t contextlen) {
  int version1_3;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return -1;
  version1_3 = ((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  if (sc->version != version1_3)
    return 0;
  return tls13_export_keying_material_early(sc, out, olen, label, llen, context, contextlen);
}

c_fn static unsigned long ssl_session_hash(const SSL_SESSION * a) {
  const unsigned char * session_id = a->session_id;
  unsigned long l;
  unsigned char tmp_storage[4];
  if (a->session_id_length < (sizeof((tmp_storage)))) {
    memset(tmp_storage, 0, (sizeof((tmp_storage))));
    memcpy(tmp_storage, a->session_id, a->session_id_length);
    session_id = tmp_storage;
  }
  l = (unsigned long)((unsigned long)session_id[0]) | ((unsigned long)session_id[1] << 8L) | ((unsigned long)session_id[2] << 16L) | ((unsigned long)session_id[3] << 24L);
  return l;
}

c_fn static int ssl_session_cmp(const SSL_SESSION * a, const SSL_SESSION * b) {
  if (a->ssl_version != b->ssl_version)
    return 1;
  if (a->session_id_length != b->session_id_length)
    return 1;
  return memcmp(a->session_id, b->session_id, a->session_id_length);
}

c_fn SSL_CTX * SSL_CTX_new_ex(OSSL_LIB_CTX * libctx, const char * propq, const SSL_METHOD * meth) {
  SSL_CTX * ret = ((void *)0);
  if (meth == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4622, __func__), ERR_set_error)((20), (196), ((void *)0));
    return ((void *)0);
  }
  if (!OPENSSL_init_ssl(2097152L, ((void *)0)))
    return ((void *)0);
  if (SSL_get_ex_data_X509_STORE_CTX_idx() < 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4631, __func__), ERR_set_error)((20), (269), ((void *)0));
    goto err;
  }
  ret = CRYPTO_zalloc((sizeof((*ret))), "ssl/ssl_lib.c", 4635);
  if (ret == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_NEW_REF(&ret->references, 1)) {
    CRYPTO_free(ret, "ssl/ssl_lib.c", 4641);
    return ((void *)0);
  }
  ret->lock = CRYPTO_THREAD_lock_new();
  if (ret->lock == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4647, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ret->libctx = libctx;
  if (propq != ((void *)0)) {
    ret->propq = CRYPTO_strdup(propq, "ssl/ssl_lib.c", 4661);
    if (ret->propq == ((void *)0))
      goto err;
  }
  if ((ret->hmac = EVP_MAC_fetch(libctx, "HMAC", propq)) == ((void *)0))
    goto err;
  if ((ret->sha256 = EVP_MD_fetch(libctx, "SHA2-256", propq)) == ((void *)0))
    goto err;
  if ((ret->tktenc = EVP_CIPHER_fetch(libctx, "AES-256-CBC", propq)) == ((void *)0))
    goto err;
  if ((ret->sha1 = EVP_MD_fetch(libctx, "SHA1", propq)) == ((void *)0))
    goto err;
  if ((ret->tls1prf = EVP_KDF_fetch(libctx, "TLS1-PRF", propq)) == ((void *)0))
    goto err;
  ret->method = meth;
  ret->min_proto_version = 0;
  ret->max_proto_version = 0;
  ret->mode = 4U;
  ret->session_cache_mode = 2;
  ret->session_cache_size = (1024 * 20);
  ret->session_timeout = meth->get_timeout();
  ret->max_cert_list = (1024 * 100);
  ret->verify_mode = 0;
  ret->sessions = lh_SSL_SESSION_new(ssl_session_hash, ssl_session_cmp);
  if (ret->sessions == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4693, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ret->cert_store = X509_STORE_new();
  if (ret->cert_store == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4698, __func__), ERR_set_error)((20), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!SSL_CTX_is_server(ret)) {
    ret->handshake_certs = sk_X509_HS_CACHE_ENT_new(((void *)0));
    if (ret->handshake_certs == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4705, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  ret->ctlog_store = CTLOG_STORE_new_ex(libctx, propq);
  if (ret->ctlog_store == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4712, __func__), ERR_set_error)((20), ((50 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ssl_load_ciphers(ret)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4719, __func__), ERR_set_error)((20), ((20 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ssl_load_groups(ret)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4724, __func__), ERR_set_error)((20), ((20 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ssl_load_sigalgs(ret)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4730, __func__), ERR_set_error)((20), ((20 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ssl_setup_sigalgs(ret)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4736, __func__), ERR_set_error)((20), ((20 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!SSL_CTX_set_ciphersuites(ret, OSSL_default_ciphersuites())) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4741, __func__), ERR_set_error)((20), ((20 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((ret->cert = ssl_cert_new(9 + ret->sigalg_list_len)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4746, __func__), ERR_set_error)((20), ((20 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ssl_create_cipher_list(ret, ret->tls13_ciphersuites, &ret->cipher_list, &ret->cipher_list_by_id, OSSL_default_cipher_list(), ret->cert) || OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(ret->cipher_list)) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4755, __func__), ERR_set_error)((20), (161), ((void *)0));
    goto err;
  }
  ret->param = X509_VERIFY_PARAM_new();
  if (ret->param == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4761, __func__), ERR_set_error)((20), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((ret->ca_names = ((struct stack_st_X509_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_NAME_cmpfunc_thunk), sk_X509_NAME_copyfunc_thunk), sk_X509_NAME_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4766, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((ret->client_ca_names = ((struct stack_st_X509_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_NAME_cmpfunc_thunk), sk_X509_NAME_copyfunc_thunk), sk_X509_NAME_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4771, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!CRYPTO_new_ex_data(1, ret, &ret->ex_data)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4776, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((ret->ext.secure = CRYPTO_secure_zalloc((sizeof((*ret->ext.secure))), "ssl/ssl_lib.c", 4780)) == ((void *)0))
    goto err;
  if (!(meth->ssl3_enc->enc_flags & 8))
    ret->comp_methods = SSL_COMP_get_compression_methods();
  ret->max_send_fragment = 16384;
  ret->split_send_fragment = 16384;
  if ((RAND_bytes_ex(libctx, ret->ext.tick_key_name, (sizeof((ret->ext.tick_key_name))), 0) <= 0) || (RAND_priv_bytes_ex(libctx, ret->ext.secure->tick_hmac_key, (sizeof((ret->ext.secure->tick_hmac_key))), 0) <= 0) || (RAND_priv_bytes_ex(libctx, ret->ext.secure->tick_aes_key, (sizeof((ret->ext.secure->tick_aes_key))), 0) <= 0))
    ret->options |= ((uint64_t)1 << (uint64_t)14);
  if (RAND_priv_bytes_ex(libctx, ret->ext.cookie_hmac_key, (sizeof((ret->ext.cookie_hmac_key))), 0) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4805, __func__), ERR_set_error)((20), ((36 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ssl_ctx_srp_ctx_init_intern(ret)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4811, __func__), ERR_set_error)((20), ((20 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ret->options |= ((uint64_t)1 << (uint64_t)17) | ((uint64_t)1 << (uint64_t)20);
  ret->ext.status_type = -1;
  ret->max_early_data = 0;
  ret->recv_max_early_data = 16384;
  ret->num_tickets = 2;
  if (meth == OSSL_QUIC_client_method())
    if ((ret->tokencache = ossl_quic_new_token_store()) == ((void *)0))
      goto err;
  ret->domain_flags = 0;
  if (((meth) == OSSL_QUIC_client_method() || (meth) == OSSL_QUIC_client_thread_method() || (meth) == OSSL_QUIC_server_method() || (meth) == OSSL_QUIC_method())) {
    if (meth == OSSL_QUIC_client_thread_method())
      ret->domain_flags = (1U << 1) | (1U << 2) | (1U << 3);
    else
      ret->domain_flags = (1U << 1) | (1U << 4);
  }
  if (!ssl_ctx_system_config(ret)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 4899, __func__), ERR_set_error)((20), (419), ((void *)0));
    goto err;
  }
  return ret;
  err:
  SSL_CTX_free(ret);
  return ((void *)0);
}

c_fn SSL_CTX * SSL_CTX_new(const SSL_METHOD * meth) {
  return SSL_CTX_new_ex(((void *)0), ((void *)0), meth);
}

c_fn int SSL_CTX_up_ref(SSL_CTX * ctx) {
  int i;
  if (!CRYPTO_UP_REF(&ctx->references, &i))
    return 0;
  ((void)0);
  ;
  ;
  return ((i > 1) ? 1 : 0);
}

c_fn static void free_hs_cache_ent(X509_HS_CACHE_ENT * entry) {
  X509_free(entry->cert);
  CRYPTO_free(entry, "ssl/ssl_lib.c", 4971);
  return;
}

c_fn void SSL_CTX_free(SSL_CTX * a) {
  int i;
  size_t j;
  if (a == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&a->references, &i);
  ((void)0);
  ;
  if (i > 0)
    return;
  ;
  X509_VERIFY_PARAM_free(a->param);
  dane_ctx_final(&a->dane);
  if (a->sessions != ((void *)0))
    SSL_CTX_flush_sessions_ex(a, 0);
  EVP_MAC_free(a->hmac);
  EVP_MD_free(a->sha256);
  EVP_CIPHER_free(a->tktenc);
  EVP_MD_free(a->sha1);
  EVP_KDF_free(a->tls1prf);
  CRYPTO_free_ex_data(1, a, &a->ex_data);
  lh_SSL_SESSION_free(a->sessions);
  X509_STORE_free(a->cert_store);
  CTLOG_STORE_free(a->ctlog_store);
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(a->cipher_list));
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(a->cipher_list_by_id));
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(a->tls13_ciphersuites));
  ssl_cert_free(a->cert);
  OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(a->ca_names), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
  OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(a->client_ca_names), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
  OSSL_STACK_OF_X509_free(a->extra_certs);
  a->comp_methods = ((void *)0);
  OPENSSL_sk_free(ossl_check_SRTP_PROTECTION_PROFILE_sk_type(a->srtp_profiles));
  ssl_ctx_srp_ctx_free_intern(a);
  CRYPTO_free(a->ext.supportedgroups, "ssl/ssl_lib.c", 5042);
  CRYPTO_free(a->ext.keyshares, "ssl/ssl_lib.c", 5043);
  CRYPTO_free(a->ext.tuples, "ssl/ssl_lib.c", 5044);
  CRYPTO_free(a->ext.alpn, "ssl/ssl_lib.c", 5045);
  CRYPTO_secure_clear_free(a->ext.secure, (sizeof((*a->ext.secure))), "ssl/ssl_lib.c", 5046);
  for (j = 0; j < ((sizeof((a->ssl_cipher_methods))) / (sizeof(((a->ssl_cipher_methods)[0])))); j++)
    ssl_evp_cipher_free(a->ssl_cipher_methods[j]);
  for (j = 0; j < 15; j++)
    ssl_evp_md_free(a->ssl_digest_methods[j]);
  for (j = 0; j < a->group_list_len; j++) {
    CRYPTO_free(a->group_list[j].tlsname, "ssl/ssl_lib.c", 5053);
    CRYPTO_free(a->group_list[j].realname, "ssl/ssl_lib.c", 5054);
    CRYPTO_free(a->group_list[j].algorithm, "ssl/ssl_lib.c", 5055);
  }
  CRYPTO_free(a->group_list, "ssl/ssl_lib.c", 5057);
  for (j = 0; j < a->sigalg_list_len; j++) {
    CRYPTO_free(a->sigalg_list[j].name, "ssl/ssl_lib.c", 5059);
    CRYPTO_free(a->sigalg_list[j].sigalg_name, "ssl/ssl_lib.c", 5060);
    CRYPTO_free(a->sigalg_list[j].sigalg_oid, "ssl/ssl_lib.c", 5061);
    CRYPTO_free(a->sigalg_list[j].sig_name, "ssl/ssl_lib.c", 5062);
    CRYPTO_free(a->sigalg_list[j].sig_oid, "ssl/ssl_lib.c", 5063);
    CRYPTO_free(a->sigalg_list[j].hash_name, "ssl/ssl_lib.c", 5064);
    CRYPTO_free(a->sigalg_list[j].hash_oid, "ssl/ssl_lib.c", 5065);
    CRYPTO_free(a->sigalg_list[j].keytype, "ssl/ssl_lib.c", 5066);
    CRYPTO_free(a->sigalg_list[j].keytype_oid, "ssl/ssl_lib.c", 5067);
  }
  CRYPTO_free(a->sigalg_list, "ssl/ssl_lib.c", 5069);
  CRYPTO_free(a->ssl_cert_info, "ssl/ssl_lib.c", 5070);
  CRYPTO_free(a->sigalg_lookup_cache, "ssl/ssl_lib.c", 5072);
  CRYPTO_free(a->tls12_sigalgs, "ssl/ssl_lib.c", 5073);
  CRYPTO_free(a->client_cert_type, "ssl/ssl_lib.c", 5075);
  CRYPTO_free(a->server_cert_type, "ssl/ssl_lib.c", 5076);
  sk_X509_HS_CACHE_ENT_pop_free(a->handshake_certs, free_hs_cache_ent);
  CRYPTO_THREAD_lock_free(a->lock);
  CRYPTO_FREE_REF(&a->references);
  CRYPTO_free(a->propq, "ssl/ssl_lib.c", 5085);
  CRYPTO_free(a->qlog_title, "ssl/ssl_lib.c", 5087);
  ossl_quic_free_token_store(a->tokencache);
  ossl_ech_ctx_clear(&a->ext.ech);
  CRYPTO_free(a, "ssl/ssl_lib.c", 5098);
}

c_fn X509 * ssl_ctx_find_handshake_cert(SSL_CTX * sctx, const unsigned char * certbytes, size_t cert_len, unsigned char * sha1_hash) {
  int idx;
  X509_HS_CACHE_ENT * find = ((void *)0);
  X509 * ret = ((void *)0);
  unsigned int len = 20;
  int cache_len;
  if (sctx->handshake_certs == ((void *)0))
    return ((void *)0);
  if (!EVP_Digest(certbytes, cert_len, sha1_hash, &len, sctx->sha1, ((void *)0)))
    return ((void *)0);
  if (len != 20)
    return ((void *)0);
  if (!CRYPTO_THREAD_read_lock(sctx->lock))
    return ((void *)0);
  cache_len = sk_X509_HS_CACHE_ENT_num(sctx->handshake_certs);
  for (idx = 0; idx < cache_len; idx++) {
    find = sk_X509_HS_CACHE_ENT_value(sctx->handshake_certs, idx);
    if (!memcmp(find->sha1_hash, sha1_hash, 20)) {
      if (!X509_up_ref(find->cert))
        break;
      ret = find->cert;
      break;
    }
  }
  CRYPTO_THREAD_unlock(sctx->lock);
  return ret;
}

c_fn X509 * ssl_ctx_add_handshake_cert(SSL_CTX * sctx, X509 * cert, unsigned char * sha1_hash) {
  X509_HS_CACHE_ENT * tmp;
  X509_HS_CACHE_ENT * del;
  X509 * ret = cert;
  if (sctx->handshake_certs == ((void *)0))
    return cert;
  if (X509_check_purpose(cert, -1, 0) <= 0)
    return cert;
  tmp = CRYPTO_malloc((sizeof(X509_HS_CACHE_ENT)), "ssl/ssl_lib.c", 5157);
  if (tmp == ((void *)0))
    return cert;
  memcpy(tmp->sha1_hash, sha1_hash, 20);
  tmp->cert = cert;
  if (!X509_up_ref(cert)) {
    CRYPTO_free(tmp, "ssl/ssl_lib.c", 5174);
    return cert;
  }
  if (!CRYPTO_THREAD_write_lock(sctx->lock)) {
    free_hs_cache_ent(tmp);
    return cert;
  }
  if (sk_X509_HS_CACHE_ENT_num(sctx->handshake_certs) > 64) {
    del = sk_X509_HS_CACHE_ENT_delete(sctx->handshake_certs, 0);
    if (del != ((void *)0))
      free_hs_cache_ent(del);
  }
  if (!sk_X509_HS_CACHE_ENT_push(sctx->handshake_certs, tmp)) {
    free_hs_cache_ent(tmp);
    ret = cert;
  }
  CRYPTO_THREAD_unlock(sctx->lock);
  return ret;
}

c_fn void SSL_CTX_set_default_passwd_cb(SSL_CTX * ctx, pem_password_cb * cb) {
  ctx->default_passwd_callback = cb;
}

c_fn void SSL_CTX_set_default_passwd_cb_userdata(SSL_CTX * ctx, void * u) {
  ctx->default_passwd_callback_userdata = u;
}

c_fn pem_password_cb * SSL_CTX_get_default_passwd_cb(SSL_CTX * ctx) {
  return ctx->default_passwd_callback;
}

c_fn void * SSL_CTX_get_default_passwd_cb_userdata(SSL_CTX * ctx) {
  return ctx->default_passwd_callback_userdata;
}

c_fn void SSL_set_default_passwd_cb(SSL * s, pem_password_cb * cb) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  sc->default_passwd_callback = cb;
}

c_fn void SSL_set_default_passwd_cb_userdata(SSL * s, void * u) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  sc->default_passwd_callback_userdata = u;
}

c_fn pem_password_cb * SSL_get_default_passwd_cb(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  return sc->default_passwd_callback;
}

c_fn void * SSL_get_default_passwd_cb_userdata(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  return sc->default_passwd_callback_userdata;
}

c_fn void SSL_CTX_set_cert_verify_callback(SSL_CTX * ctx, int (*cb)(X509_STORE_CTX *, void *), void * arg) {
  ctx->app_verify_callback = cb;
  ctx->app_verify_arg = arg;
}

c_fn void SSL_CTX_set_verify(SSL_CTX * ctx, int mode, int (*cb)(int, X509_STORE_CTX *)) {
  ctx->verify_mode = mode;
  ctx->default_verify_callback = cb;
}

c_fn void SSL_CTX_set_verify_depth(SSL_CTX * ctx, int depth) {
  X509_VERIFY_PARAM_set_depth(ctx->param, depth);
}

c_fn void SSL_CTX_set_cert_cb(SSL_CTX * c, int (*cb)(SSL *, void *), void * arg) {
  ssl_cert_set_cert_cb(c->cert, cb, arg);
}

c_fn void SSL_set_cert_cb(SSL * s, int (*cb)(SSL *, void *), void * arg) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  ssl_cert_set_cert_cb(sc->cert, cb, arg);
}

c_fn void ssl_set_masks(SSL_CONNECTION * s) {
  CERT * c = s->cert;
  uint32_t * pvalid = s->s3.tmp.valid_flags;
  int rsa_enc;
  int rsa_sign;
  int dh_tmp;
  int dsa_sign;
  unsigned long mask_k;
  unsigned long mask_a;
  int have_ecc_cert;
  int ecdsa_ok;
  if (c == ((void *)0))
    return;
  dh_tmp = (c->dh_tmp != ((void *)0) || c->dh_tmp_cb != ((void *)0) || c->dh_tmp_auto || tls1_shared_group(s, -2, 0) != 0);
  rsa_enc = pvalid[0] & 1;
  rsa_sign = pvalid[0] & 1;
  dsa_sign = pvalid[2] & 1;
  have_ecc_cert = pvalid[3] & 1;
  mask_k = 0;
  mask_a = 0;
  ((void)0);
  if (ssl_has_cert(s, 6)) {
    mask_k |= 16U | 512U;
    mask_a |= 128U;
  }
  if (ssl_has_cert(s, 5)) {
    mask_k |= 16U | 512U;
    mask_a |= 128U;
  }
  if (ssl_has_cert(s, 4)) {
    mask_k |= 16U;
    mask_a |= 32U;
  }
  if (rsa_enc)
    mask_k |= 1U;
  if (dh_tmp)
    mask_k |= 2U;
  if (rsa_enc || rsa_sign || (ssl_has_cert(s, 1) && pvalid[1] & 256 && (SSL_version(&s->ssl) == (SSL_is_dtls(&s->ssl) ? (((255 - 1) << 8) | (255 - 2)) : (((2 + 1) << 8) | (1 + 2))))))
    mask_a |= 1U;
  if (dsa_sign) {
    mask_a |= 2U;
  }
  mask_a |= 4U;
  if (pvalid[0] & 4096) {
    mask_a |= 1U;
    mask_k |= 1U;
  }
  if (pvalid[3] & 4096)
    mask_a |= 8U;
  if (SSL_version(&s->ssl) == (SSL_is_dtls(&s->ssl) ? (((255 - 1) << 8) | (255 - 2)) : (((2 + 1) << 8) | (1 + 2)))) {
    if (pvalid[1] & 4096)
      mask_a |= 1U;
    if (pvalid[7] & 4096 || pvalid[8] & 4096)
      mask_a |= 8U;
  }
  if (have_ecc_cert) {
    uint32_t ex_kusage;
    ex_kusage = X509_get_key_usage(c->pkeys[3].x509);
    ecdsa_ok = ex_kusage & 128;
    if (!(pvalid[3] & 2))
      ecdsa_ok = 0;
    if (ecdsa_ok)
      mask_a |= 8U;
  }
  if (!(mask_a & 8U) && ssl_has_cert(s, 7) && pvalid[7] & 256 && (SSL_version(&s->ssl) == (SSL_is_dtls(&s->ssl) ? (((255 - 1) << 8) | (255 - 2)) : (((2 + 1) << 8) | (1 + 2)))))
    mask_a |= 8U;
  if (!(mask_a & 8U) && ssl_has_cert(s, 8) && pvalid[8] & 256 && (SSL_version(&s->ssl) == (SSL_is_dtls(&s->ssl) ? (((255 - 1) << 8) | (255 - 2)) : (((2 + 1) << 8) | (1 + 2)))))
    mask_a |= 8U;
  mask_k |= 4U;
  mask_k |= 8U;
  mask_a |= 16U;
  if (mask_k & 1U)
    mask_k |= 64U;
  if (mask_k & 2U)
    mask_k |= 256U;
  if (mask_k & 4U)
    mask_k |= 128U;
  s->s3.tmp.mask_k = mask_k;
  s->s3.tmp.mask_a = mask_a;
}

c_fn int ssl_check_srvr_ecc_cert_and_alg(X509 * x, SSL_CONNECTION * s) {
  if (s->s3.tmp.new_cipher->algorithm_auth & 8U) {
    if (!(X509_get_key_usage(x) & 128)) {
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 5428, __func__), ERR_set_error)((20), (318), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn int ssl_get_server_cert_serverinfo(SSL_CONNECTION * s, const unsigned char * * serverinfo, size_t * serverinfo_length) {
  CERT_PKEY * cpk = s->s3.tmp.cert;
  *serverinfo_length = 0;
  if (cpk == ((void *)0) || cpk->serverinfo == ((void *)0))
    return 0;
  *serverinfo = cpk->serverinfo;
  *serverinfo_length = cpk->serverinfo_length;
  return 1;
}

c_fn void ssl_update_cache(SSL_CONNECTION * s, int mode) {
  int i;
  if (s->session->session_id_length == 0 || s->session->not_resumable)
    return;
  if (s->server && s->session->sid_ctx_length == 0 && (s->verify_mode & 1) != 0)
    return;
  i = s->session_ctx->session_cache_mode;
  if ((i & mode) != 0 && (!s->hit || ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)))) {
    if ((i & 512) == 0 && (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) || !s->server || (s->max_early_data > 0 && (s->options & ((uint64_t)1 << (uint64_t)24)) == 0) || s->session_ctx->remove_session_cb != ((void *)0) || (s->options & ((uint64_t)1 << (uint64_t)14)) != 0))
      SSL_CTX_add_session(s->session_ctx, s->session);
    if (s->session_ctx->new_session_cb != ((void *)0) && SSL_SESSION_up_ref(s->session)) {
      if (!s->session_ctx->new_session_cb(((s)->user_ssl), s->session))
        SSL_SESSION_free(s->session);
    }
  }
  if ((!(i & 128)) && ((i & mode) == mode)) {
    _Atomic(int) * stat;
    if (mode & 1)
      stat = &s->session_ctx->stats.sess_connect_good;
    else
      stat = &s->session_ctx->stats.sess_accept_good;
    if ((ssl_tsan_load(s->session_ctx, stat) & 255) == 255)
      SSL_CTX_flush_sessions_ex(s->session_ctx, time(((void *)0)));
  }
}

c_fn const SSL_METHOD * SSL_CTX_get_ssl_method(const SSL_CTX * ctx) {
  return ctx->method;
}

c_fn const SSL_METHOD * SSL_get_ssl_method(const SSL * s) {
  return s->method;
}

c_fn int SSL_set_ssl_method(SSL * s, const SSL_METHOD * meth) {
  int ret = 1;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0) || (s->type != 0 && s->method != meth) || (s->type == 0 && ((meth) == OSSL_QUIC_client_method() || (meth) == OSSL_QUIC_client_thread_method() || (meth) == OSSL_QUIC_server_method() || (meth) == OSSL_QUIC_method())))
    return 0;
  if (s->method != meth) {
    const SSL_METHOD * sm = s->method;
    int (*hf)(SSL *) = sc->handshake_func;
    if (sm->version == meth->version)
      s->method = meth;
    else {
      sm->ssl_deinit(s);
      s->method = meth;
      ret = s->method->ssl_init(s);
    }
    if (hf == sm->ssl_connect)
      sc->handshake_func = meth->ssl_connect;
    else
      if (hf == sm->ssl_accept)
        sc->handshake_func = meth->ssl_accept;
  }
  return ret;
}

c_fn int SSL_get_error(const SSL * s, int i) {
  return ossl_ssl_get_error(s, i, 1);
}

c_fn int ossl_ssl_get_error(const SSL * s, int i, int check_err) {
  int reason;
  BIO * bio;
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (i > 0)
    return 0;
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0))) {
    reason = ossl_quic_get_error(s, i);
    if (reason != 0)
      return reason;
  }
  if (sc == ((void *)0))
    return 1;
  if (check_err != 0) {
    if (sc->statem.error_state == ERROR_STATE_SSL)
      return 1;
    if (sc->statem.error_state == ERROR_STATE_SYSCALL)
      return 5;
  }
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0))) {
    if (SSL_want(s) == 3) {
      bio = SSL_get_rbio(s);
      if (bio == ((void *)0)) {
        if (sc != ((void *)0) && ((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && sc->d1 != ((void *)0) && sc->d1->listener != ((void *)0))
          return 2;
        return 5;
      }
      if (BIO_test_flags(bio, 1))
        return 2;
      else
        if (BIO_test_flags(bio, 2))
          return 3;
        else
          if (BIO_test_flags(bio, 4)) {
            reason = BIO_get_retry_reason(bio);
            if (reason == 2)
              return 7;
            else
              if (reason == 3)
                return 8;
              else
                return 5;
          }
    }
    if (SSL_want(s) == 2) {
      bio = sc->wbio;
      if (bio == ((void *)0)) {
        if (sc != ((void *)0) && ((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && sc->d1 != ((void *)0) && sc->d1->listener != ((void *)0))
          return 3;
        return 5;
      }
      if (BIO_test_flags(bio, 2))
        return 3;
      else
        if (BIO_test_flags(bio, 1))
          return 2;
        else
          if (BIO_test_flags(bio, 4)) {
            reason = BIO_get_retry_reason(bio);
            if (reason == 2)
              return 7;
            else
              if (reason == 3)
                return 8;
              else
                return 5;
          }
    }
  }
  if (SSL_want(s) == 4)
    return 4;
  if (SSL_want(s) == 8)
    return 12;
  if (SSL_want(s) == 5)
    return 9;
  if (SSL_want(s) == 6)
    return 10;
  if (SSL_want(s) == 7)
    return 11;
  if ((sc->shutdown & 2) && (sc->s3.warn_alert == 0))
    return 6;
  return 5;
}

c_fn static int ssl_do_handshake_intern(void * vargs) {
  struct ssl_async_args * args = (struct ssl_async_args *)vargs;
  SSL * s = args->s;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return -1;
  return sc->handshake_func(s);
}

c_fn int SSL_do_handshake(SSL * s) {
  int ret = 1;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_do_handshake(s);
  if (sc == ((void *)0))
    return -1;
  if (ssl_reset_error_state(sc) == 0)
    return -1;
  sc->statem.error_state = ERROR_STATE_NOERROR;
  if (sc->handshake_func == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 5725, __func__), ERR_set_error)((20), (144), ((void *)0));
    sc->statem.error_state = ERROR_STATE_SSL;
    return -1;
  }
  if (!ossl_statem_check_finish_init(sc, -1)) {
    ssl_update_error_state(sc);
    return -1;
  }
  s->method->ssl_renegotiate_check(s, 0);
  if (SSL_in_init(s) || SSL_in_before(s)) {
    if ((sc->mode & 256U) && ASYNC_get_current_job() == ((void *)0)) {
      struct ssl_async_args args;
      memset(&args, 0, (sizeof((args))));
      args.s = s;
      ret = ssl_start_async_job(s, &args, ssl_do_handshake_intern);
    } else {
      ret = sc->handshake_func(s);
    }
  }
  ssl_update_error_state(sc);
  return ret;
}

c_fn void SSL_set_accept_state(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0))) {
    (void)ossl_quic_set_accept_state(s, 0);
    return;
  }
  if (sc == ((void *)0))
    return;
  sc->server = 1;
  sc->shutdown = 0;
  ossl_statem_clear(sc);
  sc->handshake_func = s->method->ssl_accept;
  RECORD_LAYER_reset(&sc->rlayer);
}

c_fn void SSL_set_connect_state(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0))) {
    (void)ossl_quic_set_connect_state(s, 0);
    return;
  }
  if (sc == ((void *)0))
    return;
  sc->server = 0;
  sc->shutdown = 0;
  ossl_statem_clear(sc);
  sc->handshake_func = s->method->ssl_connect;
  RECORD_LAYER_reset(&sc->rlayer);
}

c_fn int ssl_undefined_function(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc != ((void *)0))
    sc->statem.error_state = ERROR_STATE_SSL;
  (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 5804, __func__), ERR_set_error)((20), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return 0;
}

c_fn int ssl_undefined_void_function(void) {
  (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 5810, __func__), ERR_set_error)((20), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return 0;
}

c_fn const char * ssl_protocol_to_string(int version) {
  switch (version) {
  case 772:
    return "TLSv1.3";
  case 771:
    return "TLSv1.2";
  case 770:
    return "TLSv1.1";
  case 769:
    return "TLSv1";
  case 768:
    return "SSLv3";
  case 256:
    return "DTLSv0.9";
  case 65279:
    return "DTLSv1";
  case 65277:
    return "DTLSv1.2";
  case 65276:
    return "DTLSv1.3";
  default:
    return "unknown";
  }
}

c_fn const char * SSL_get_version(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (s->type == 128 || s->type == 129)
    return "QUICv1";
  if (sc == ((void *)0))
    return ((void *)0);
  return ssl_protocol_to_string(sc->version);
}

c_fn int SSL_get_handshake_rtt(const SSL * s, uint64_t * rtt) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return -1;
  if (sc->ts_msg_write.t <= 0 || sc->ts_msg_read.t <= 0)
    return 0;
  if (sc->ts_msg_read.t < sc->ts_msg_write.t)
    return -1;
  *rtt = (ossl_time2ticks(ossl_time_subtract(sc->ts_msg_read, sc->ts_msg_write)) / ((((uint64_t)1000000000) / 1000) / 1000));
  return 1;
}

c_fn static int dup_ca_names(struct stack_st_X509_NAME * * dst, struct stack_st_X509_NAME * src) {
  struct stack_st_X509_NAME * sk;
  X509_NAME * xn;
  int i;
  if (src == ((void *)0)) {
    *dst = ((void *)0);
    return 1;
  }
  if ((sk = ((struct stack_st_X509_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_NAME_cmpfunc_thunk), sk_X509_NAME_copyfunc_thunk), sk_X509_NAME_freefunc_thunk))) == ((void *)0))
    return 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_NAME_sk_type(src)); i++) {
    xn = X509_NAME_dup(((X509_NAME *)OPENSSL_sk_value(ossl_check_const_X509_NAME_sk_type(src), (i))));
    if (xn == ((void *)0)) {
      OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(sk), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
      return 0;
    }
    if (OPENSSL_sk_insert(ossl_check_X509_NAME_sk_type(sk), ossl_check_X509_NAME_type(xn), (i)) == 0) {
      X509_NAME_free(xn);
      OPENSSL_sk_pop_free(ossl_check_X509_NAME_sk_type(sk), ossl_check_X509_NAME_freefunc_type(X509_NAME_free));
      return 0;
    }
  }
  *dst = sk;
  return 1;
}

c_fn SSL * SSL_dup(SSL * s) {
  SSL * ret;
  int i;
  SSL_CONNECTION * retsc;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return ((void *)0);
  if (!SSL_in_init(s) || !SSL_in_before(s)) {
    if (!CRYPTO_UP_REF(&s->references, &i))
      return ((void *)0);
    return s;
  }
  if ((ret = SSL_new(SSL_get_SSL_CTX(s))) == ((void *)0))
    return ((void *)0);
  if ((retsc = ((ret) == ((void *)0) ? ((void *)0) : ((ret)->type == 0 ? (SSL_CONNECTION *)(ret) : ((void *)0)))) == ((void *)0))
    goto err;
  if (sc->session != ((void *)0)) {
    if (!ossl_ssl_copy_session_id(ret, s))
      goto err;
  } else {
    if (!SSL_set_ssl_method(ret, s->method))
      goto err;
    if (sc->cert != ((void *)0)) {
      ssl_cert_free(retsc->cert);
      retsc->cert = ssl_cert_dup(sc->cert);
      if (retsc->cert == ((void *)0))
        goto err;
    }
    if (!SSL_set_session_id_context(ret, sc->sid_ctx, (int)sc->sid_ctx_length))
      goto err;
  }
  if (!ssl_dane_dup(retsc, sc))
    goto err;
  retsc->version = sc->version;
  retsc->options = sc->options;
  retsc->min_proto_version = sc->min_proto_version;
  retsc->max_proto_version = sc->max_proto_version;
  retsc->mode = sc->mode;
  SSL_ctrl(ret, 51, SSL_ctrl(s, 50, 0, ((void *)0)), ((void *)0));
  SSL_set_read_ahead(ret, SSL_get_read_ahead(s));
  retsc->msg_callback = sc->msg_callback;
  retsc->msg_callback_arg = sc->msg_callback_arg;
  SSL_set_verify(ret, SSL_get_verify_mode(s), SSL_get_verify_callback(s));
  SSL_set_verify_depth(ret, SSL_get_verify_depth(s));
  retsc->generate_session_id = sc->generate_session_id;
  SSL_set_info_callback(ret, SSL_get_info_callback(s));
  if (!CRYPTO_dup_ex_data(0, &ret->ex_data, &s->ex_data))
    goto err;
  retsc->server = sc->server;
  if (sc->handshake_func) {
    if (sc->server)
      SSL_set_accept_state(ret);
    else
      SSL_set_connect_state(ret);
  }
  retsc->shutdown = sc->shutdown;
  retsc->hit = sc->hit;
  retsc->default_passwd_callback = sc->default_passwd_callback;
  retsc->default_passwd_callback_userdata = sc->default_passwd_callback_userdata;
  X509_VERIFY_PARAM_inherit(retsc->param, sc->param);
  if (sc->cipher_list != ((void *)0)) {
    if ((retsc->cipher_list = ((struct stack_st_SSL_CIPHER *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_dup(ossl_check_const_SSL_CIPHER_sk_type(sc->cipher_list)), sk_SSL_CIPHER_cmpfunc_thunk), sk_SSL_CIPHER_copyfunc_thunk), sk_SSL_CIPHER_freefunc_thunk))) == ((void *)0))
      goto err;
  }
  if (sc->cipher_list_by_id != ((void *)0))
    if ((retsc->cipher_list_by_id = ((struct stack_st_SSL_CIPHER *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_dup(ossl_check_const_SSL_CIPHER_sk_type(sc->cipher_list_by_id)), sk_SSL_CIPHER_cmpfunc_thunk), sk_SSL_CIPHER_copyfunc_thunk), sk_SSL_CIPHER_freefunc_thunk))) == ((void *)0))
      goto err;
  if (!dup_ca_names(&retsc->ca_names, sc->ca_names) || !dup_ca_names(&retsc->client_ca_names, sc->client_ca_names))
    goto err;
  if (sc->server_cert_type != ((void *)0)) {
    CRYPTO_free(retsc->server_cert_type, "ssl/ssl_lib.c", 6017);
    retsc->server_cert_type = CRYPTO_memdup((sc->server_cert_type), sc->server_cert_type_len, "ssl/ssl_lib.c", 6019);
    if (retsc->server_cert_type == ((void *)0))
      goto err;
    retsc->server_cert_type_len = sc->server_cert_type_len;
  }
  if (sc->client_cert_type != ((void *)0)) {
    CRYPTO_free(retsc->client_cert_type, "ssl/ssl_lib.c", 6026);
    retsc->client_cert_type = CRYPTO_memdup((sc->client_cert_type), sc->client_cert_type_len, "ssl/ssl_lib.c", 6028);
    if (retsc->client_cert_type == ((void *)0))
      goto err;
    retsc->client_cert_type_len = sc->client_cert_type_len;
  }
  retsc->ct_validation_callback = sc->ct_validation_callback;
  retsc->ct_validation_callback_arg = sc->ct_validation_callback_arg;
  retsc->ext.status_type = sc->ext.status_type;
  return ret;
  err:
  SSL_free(ret);
  return ((void *)0);
}

c_fn X509 * SSL_get_certificate(const SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  if (sc->cert != ((void *)0))
    return sc->cert->key->x509;
  else
    return ((void *)0);
}

c_fn struct evp_pkey_st * SSL_get_privatekey(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  if (sc->cert != ((void *)0))
    return sc->cert->key->privatekey;
  else
    return ((void *)0);
}

c_fn X509 * SSL_CTX_get0_certificate(const SSL_CTX * ctx) {
  if (ctx->cert != ((void *)0))
    return ctx->cert->key->x509;
  else
    return ((void *)0);
}

c_fn EVP_PKEY * SSL_CTX_get0_privatekey(const SSL_CTX * ctx) {
  if (ctx->cert != ((void *)0))
    return ctx->cert->key->privatekey;
  else
    return ((void *)0);
}

c_fn const SSL_CIPHER * SSL_get_current_cipher(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  if ((sc->session != ((void *)0)) && (sc->session->cipher != ((void *)0)))
    return sc->session->cipher;
  return ((void *)0);
}

c_fn const SSL_CIPHER * SSL_get_pending_cipher(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  return sc->s3.tmp.new_cipher;
}

c_fn const COMP_METHOD * SSL_get_current_compression(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return ((void *)0);
  return sc->rlayer.wrlmethod->get_compression(sc->rlayer.wrl);
}

c_fn const COMP_METHOD * SSL_get_current_expansion(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return ((void *)0);
  return sc->rlayer.rrlmethod->get_compression(sc->rlayer.rrl);
}

c_fn int ssl_init_wbio_buffer(SSL_CONNECTION * s) {
  BIO * bbio;
  if (s->bbio != ((void *)0)) {
    return 1;
  }
  bbio = BIO_new(BIO_f_buffer());
  if (bbio == ((void *)0) || BIO_int_ctrl(bbio, 117, 1, 0) <= 0) {
    BIO_free(bbio);
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 6152, __func__), ERR_set_error)((20), ((7 | (2 << 18L))), ((void *)0));
    return 0;
  }
  s->bbio = bbio;
  s->wbio = BIO_push(bbio, s->wbio);
  s->rlayer.wrlmethod->set1_bio(s->rlayer.wrl, s->wbio);
  return 1;
}

c_fn int ssl_free_wbio_buffer(SSL_CONNECTION * s) {
  if (s->bbio == ((void *)0))
    return 1;
  s->wbio = BIO_pop(s->wbio);
  s->rlayer.wrlmethod->set1_bio(s->rlayer.wrl, s->wbio);
  BIO_free(s->bbio);
  s->bbio = ((void *)0);
  return 1;
}

c_fn void SSL_CTX_set_quiet_shutdown(SSL_CTX * ctx, int mode) {
  ctx->quiet_shutdown = mode;
}

c_fn int SSL_CTX_get_quiet_shutdown(const SSL_CTX * ctx) {
  return ctx->quiet_shutdown;
}

c_fn void SSL_set_quiet_shutdown(SSL * s, int mode) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return;
  sc->quiet_shutdown = mode;
}

c_fn int SSL_get_quiet_shutdown(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  return sc->quiet_shutdown;
}

c_fn void SSL_set_shutdown(SSL * s, int mode) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return;
  sc->shutdown = mode;
}

c_fn int SSL_get_shutdown(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : ((void *)0)));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_get_shutdown(s);
  if (sc == ((void *)0))
    return 0;
  return sc->shutdown;
}

c_fn int SSL_version(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (s->type == 128 || s->type == 129)
    return 1;
  if (sc == ((void *)0))
    return 0;
  return sc->version;
}

c_fn int SSL_client_version(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (s->type == 128 || s->type == 129)
    return 1;
  if (sc == ((void *)0))
    return 0;
  return sc->client_version;
}

c_fn SSL_CTX * SSL_get_SSL_CTX(const SSL * ssl) {
  return ssl->ctx;
}

c_fn SSL_CTX * SSL_set_SSL_CTX(SSL * ssl, SSL_CTX * ctx) {
  CERT * new_cert;
  uint32_t * new_valid_flags = ((void *)0);
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (sc == ((void *)0))
    return ((void *)0);
  if (ssl->ctx == ctx)
    return ssl->ctx;
  if (ctx == ((void *)0))
    ctx = sc->session_ctx;
  new_cert = ssl_cert_dup(ctx->cert);
  if (new_cert == ((void *)0))
    goto err;
  if (!custom_exts_copy_conn(&new_cert->custext, &sc->cert->custext))
    goto err;
  if (!custom_exts_copy_flags(&new_cert->custext, &sc->cert->custext))
    goto err;
  if (!__builtin_expect(!!((sc->sid_ctx_length <= (sizeof((sc->sid_ctx)))) != 0), 1))
    goto err;
  if (sc->s3.tmp.valid_flags != ((void *)0)) {
    if (!__builtin_expect(!!((new_cert->ssl_pkey_num >= 9) != 0), 1))
      goto err;
    new_valid_flags = CRYPTO_calloc(new_cert->ssl_pkey_num, (sizeof((*new_valid_flags))), "ssl/ssl_lib.c", 6321);
    if (new_valid_flags == ((void *)0))
      goto err;
    memcpy(new_valid_flags, sc->s3.tmp.valid_flags, 9 * (sizeof((*new_valid_flags))));
  }
  if (!SSL_CTX_up_ref(ctx))
    goto err;
  if ((ssl->ctx != ((void *)0)) && (sc->sid_ctx_length == ssl->ctx->sid_ctx_length) && (memcmp(sc->sid_ctx, ssl->ctx->sid_ctx, sc->sid_ctx_length) == 0)) {
    sc->sid_ctx_length = ctx->sid_ctx_length;
    memcpy(&sc->sid_ctx, &ctx->sid_ctx, (sizeof((sc->sid_ctx))));
  }
  ssl_cert_free(sc->cert);
  sc->cert = new_cert;
  sc->ssl_pkey_num = new_cert->ssl_pkey_num;
  if (new_valid_flags != ((void *)0)) {
    CRYPTO_free(sc->s3.tmp.valid_flags, "ssl/ssl_lib.c", 6346);
    sc->s3.tmp.valid_flags = new_valid_flags;
  }
  SSL_CTX_free(ssl->ctx);
  ssl->ctx = ctx;
  return ssl->ctx;
  err:
  CRYPTO_free(new_valid_flags, "ssl/ssl_lib.c", 6355);
  ssl_cert_free(new_cert);
  return ((void *)0);
}

c_fn int SSL_CTX_set_default_verify_paths(SSL_CTX * ctx) {
  return X509_STORE_set_default_paths_ex(ctx->cert_store, ctx->libctx, ctx->propq);
}

c_fn int SSL_CTX_set_default_verify_dir(SSL_CTX * ctx) {
  X509_LOOKUP * lookup;
  lookup = X509_STORE_add_lookup(ctx->cert_store, X509_LOOKUP_hash_dir());
  if (lookup == ((void *)0))
    return 0;
  ERR_set_mark();
  X509_LOOKUP_ctrl((lookup), 2, (((void *)0)), (long)(3), ((void *)0));
  ERR_pop_to_mark();
  return 1;
}

c_fn int SSL_CTX_set_default_verify_file(SSL_CTX * ctx) {
  X509_LOOKUP * lookup;
  lookup = X509_STORE_add_lookup(ctx->cert_store, X509_LOOKUP_file());
  if (lookup == ((void *)0))
    return 0;
  ERR_set_mark();
  X509_LOOKUP_ctrl_ex((lookup), 1, (((void *)0)), (long)(3), ((void *)0), (ctx->libctx), (ctx->propq));
  ERR_pop_to_mark();
  return 1;
}

c_fn int SSL_CTX_set_default_verify_store(SSL_CTX * ctx) {
  X509_LOOKUP * lookup;
  lookup = X509_STORE_add_lookup(ctx->cert_store, X509_LOOKUP_store());
  if (lookup == ((void *)0))
    return 0;
  ERR_set_mark();
  X509_LOOKUP_ctrl_ex((lookup), 3, (((void *)0)), 0, ((void *)0), (ctx->libctx), (ctx->propq));
  ERR_pop_to_mark();
  return 1;
}

c_fn int SSL_CTX_load_verify_file(SSL_CTX * ctx, const char * CAfile) {
  return X509_STORE_load_file_ex(ctx->cert_store, CAfile, ctx->libctx, ctx->propq);
}

c_fn int SSL_CTX_load_verify_dir(SSL_CTX * ctx, const char * CApath) {
  return X509_STORE_load_path(ctx->cert_store, CApath);
}

c_fn int SSL_CTX_load_verify_store(SSL_CTX * ctx, const char * CAstore) {
  return X509_STORE_load_store_ex(ctx->cert_store, CAstore, ctx->libctx, ctx->propq);
}

c_fn int SSL_CTX_load_verify_locations(SSL_CTX * ctx, const char * CAfile, const char * CApath) {
  if (CAfile == ((void *)0) && CApath == ((void *)0))
    return 0;
  if (CAfile != ((void *)0) && !SSL_CTX_load_verify_file(ctx, CAfile))
    return 0;
  if (CApath != ((void *)0) && !SSL_CTX_load_verify_dir(ctx, CApath))
    return 0;
  return 1;
}

c_fn void SSL_set_info_callback(SSL * ssl, void (*cb)(const SSL *, int, int)) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  sc->info_callback = cb;
}

c_fn c2lean_fnret_1 SSL_get_info_callback(const SSL * ssl) {
  const SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (const SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  return sc->info_callback;
}

c_fn void SSL_set_verify_result(SSL * ssl, long arg) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  sc->verify_result = arg;
}

c_fn long SSL_get_verify_result(const SSL * ssl) {
  const SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (const SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return sc->verify_result;
}

c_fn size_t SSL_get_client_random(const SSL * ssl, unsigned char * out, size_t outlen) {
  const SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (const SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (outlen == 0)
    return (sizeof((sc->s3.client_random)));
  if (outlen > (sizeof((sc->s3.client_random))))
    outlen = (sizeof((sc->s3.client_random)));
  memcpy(out, sc->s3.client_random, outlen);
  return outlen;
}

c_fn size_t SSL_get_server_random(const SSL * ssl, unsigned char * out, size_t outlen) {
  const SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (const SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (outlen == 0)
    return (sizeof((sc->s3.server_random)));
  if (outlen > (sizeof((sc->s3.server_random))))
    outlen = (sizeof((sc->s3.server_random)));
  memcpy(out, sc->s3.server_random, outlen);
  return outlen;
}

c_fn size_t SSL_SESSION_get_master_key(const SSL_SESSION * session, unsigned char * out, size_t outlen) {
  if (outlen == 0)
    return session->master_key_length;
  if (outlen > session->master_key_length)
    outlen = session->master_key_length;
  memcpy(out, session->master_key, outlen);
  return outlen;
}

c_fn int SSL_SESSION_set1_master_key(SSL_SESSION * sess, const unsigned char * in, size_t len) {
  if (len > (sizeof((sess->master_key))))
    return 0;
  memcpy(sess->master_key, in, len);
  sess->master_key_length = len;
  return 1;
}

c_fn int SSL_set_ex_data(SSL * s, int idx, void * arg) {
  return CRYPTO_set_ex_data(&s->ex_data, idx, arg);
}

c_fn void * SSL_get_ex_data(const SSL * s, int idx) {
  return CRYPTO_get_ex_data(&s->ex_data, idx);
}

c_fn int SSL_CTX_set_ex_data(SSL_CTX * s, int idx, void * arg) {
  return CRYPTO_set_ex_data(&s->ex_data, idx, arg);
}

c_fn void * SSL_CTX_get_ex_data(const SSL_CTX * s, int idx) {
  return CRYPTO_get_ex_data(&s->ex_data, idx);
}

c_fn X509_STORE * SSL_CTX_get_cert_store(const SSL_CTX * ctx) {
  return ctx->cert_store;
}

c_fn void SSL_CTX_set_cert_store(SSL_CTX * ctx, X509_STORE * store) {
  if (ctx->cert_store == store)
    return;
  X509_STORE_free(ctx->cert_store);
  ctx->cert_store = store;
}

c_fn void SSL_CTX_set1_cert_store(SSL_CTX * ctx, X509_STORE * store) {
  if (ctx->cert_store == store)
    return;
  if (store != ((void *)0) && !X509_STORE_up_ref(store))
    return;
  SSL_CTX_set_cert_store(ctx, store);
}

c_fn int SSL_want(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_want(s);
  if (sc == ((void *)0))
    return 1;
  return sc->rwstate;
}

c_fn int SSL_CTX_use_psk_identity_hint(SSL_CTX * ctx, const char * identity_hint) {
  if (identity_hint != ((void *)0) && strlen(identity_hint) > 256) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 6611, __func__), ERR_set_error)((20), (146), ((void *)0));
    return 0;
  }
  CRYPTO_free(ctx->cert->psk_identity_hint, "ssl/ssl_lib.c", 6614);
  if (identity_hint != ((void *)0)) {
    ctx->cert->psk_identity_hint = CRYPTO_strdup(identity_hint, "ssl/ssl_lib.c", 6616);
    if (ctx->cert->psk_identity_hint == ((void *)0))
      return 0;
  } else
    ctx->cert->psk_identity_hint = ((void *)0);
  return 1;
}

c_fn int SSL_use_psk_identity_hint(SSL * s, const char * identity_hint) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (identity_hint != ((void *)0) && strlen(identity_hint) > 256) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 6632, __func__), ERR_set_error)((20), (146), ((void *)0));
    return 0;
  }
  CRYPTO_free(sc->cert->psk_identity_hint, "ssl/ssl_lib.c", 6635);
  if (identity_hint != ((void *)0)) {
    sc->cert->psk_identity_hint = CRYPTO_strdup(identity_hint, "ssl/ssl_lib.c", 6637);
    if (sc->cert->psk_identity_hint == ((void *)0))
      return 0;
  } else
    sc->cert->psk_identity_hint = ((void *)0);
  return 1;
}

c_fn const char * SSL_get_psk_identity_hint(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0) || sc->session == ((void *)0))
    return ((void *)0);
  return sc->session->psk_identity_hint;
}

c_fn const char * SSL_get_psk_identity(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0) || sc->session == ((void *)0))
    return ((void *)0);
  return sc->session->psk_identity;
}

c_fn void SSL_set_psk_client_callback(SSL * s, SSL_psk_client_cb_func cb) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  sc->psk_client_callback = cb;
}

c_fn void SSL_CTX_set_psk_client_callback(SSL_CTX * ctx, SSL_psk_client_cb_func cb) {
  ctx->psk_client_callback = cb;
}

c_fn void SSL_set_psk_server_callback(SSL * s, SSL_psk_server_cb_func cb) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  sc->psk_server_callback = cb;
}

c_fn void SSL_CTX_set_psk_server_callback(SSL_CTX * ctx, SSL_psk_server_cb_func cb) {
  ctx->psk_server_callback = cb;
}

c_fn void SSL_set_psk_find_session_callback(SSL * s, SSL_psk_find_session_cb_func cb) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  sc->psk_find_session_cb = cb;
}

c_fn void SSL_CTX_set_psk_find_session_callback(SSL_CTX * ctx, SSL_psk_find_session_cb_func cb) {
  ctx->psk_find_session_cb = cb;
}

c_fn void SSL_set_psk_use_session_callback(SSL * s, SSL_psk_use_session_cb_func cb) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  sc->psk_use_session_cb = cb;
}

c_fn void SSL_CTX_set_psk_use_session_callback(SSL_CTX * ctx, SSL_psk_use_session_cb_func cb) {
  ctx->psk_use_session_cb = cb;
}

c_fn void SSL_CTX_set_msg_callback(SSL_CTX * ctx, void (*cb)(int, int, int, const void *, size_t, SSL *, void *)) {
  SSL_CTX_callback_ctrl(ctx, 15, (void (*)(void))cb);
}

c_fn void SSL_set_msg_callback(SSL * ssl, void (*cb)(int, int, int, const void *, size_t, SSL *, void *)) {
  SSL_callback_ctrl(ssl, 15, (void (*)(void))cb);
}

c_fn void SSL_CTX_set_not_resumable_session_callback(SSL_CTX * ctx, int (*cb)(SSL *, int)) {
  SSL_CTX_callback_ctrl(ctx, 79, (void (*)(void))cb);
}

c_fn void SSL_set_not_resumable_session_callback(SSL * ssl, int (*cb)(SSL *, int)) {
  SSL_callback_ctrl(ssl, 79, (void (*)(void))cb);
}

c_fn void SSL_CTX_set_record_padding_callback(SSL_CTX * ctx, size_t (*cb)(SSL *, int, size_t, void *)) {
  ctx->record_padding_cb = cb;
}

c_fn void SSL_CTX_set_record_padding_callback_arg(SSL_CTX * ctx, void * arg) {
  ctx->record_padding_arg = arg;
}

c_fn void * SSL_CTX_get_record_padding_callback_arg(const SSL_CTX * ctx) {
  return ctx->record_padding_arg;
}

c_fn int SSL_CTX_set_block_padding_ex(SSL_CTX * ctx, size_t app_block_size, size_t hs_block_size) {
  if ((((ctx)->method) == OSSL_QUIC_client_method() || ((ctx)->method) == OSSL_QUIC_client_thread_method() || ((ctx)->method) == OSSL_QUIC_server_method() || ((ctx)->method) == OSSL_QUIC_method()) && (app_block_size > 1 || hs_block_size > 1))
    return 0;
  if (app_block_size == 1) {
    ctx->block_padding = 0;
  } else
    if (app_block_size <= 16384) {
      ctx->block_padding = app_block_size;
    } else {
      return 0;
    }
  if (hs_block_size == 1) {
    ctx->hs_padding = 0;
  } else
    if (hs_block_size <= 16384) {
      ctx->hs_padding = hs_block_size;
    } else {
      return 0;
    }
  return 1;
}

c_fn int SSL_CTX_set_block_padding(SSL_CTX * ctx, size_t block_size) {
  return SSL_CTX_set_block_padding_ex(ctx, block_size, block_size);
}

c_fn int SSL_set_record_padding_callback(SSL * ssl, size_t (*cb)(SSL *, int, size_t, void *)) {
  BIO * b;
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  b = SSL_get_wbio(ssl);
  if (b == ((void *)0) || !(0)) {
    sc->rlayer.record_padding_cb = cb;
    return 1;
  }
  return 0;
}

c_fn void SSL_set_record_padding_callback_arg(SSL * ssl, void * arg) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  sc->rlayer.record_padding_arg = arg;
}

c_fn void * SSL_get_record_padding_callback_arg(const SSL * ssl) {
  const SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (const SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  return sc->rlayer.record_padding_arg;
}

c_fn int SSL_set_block_padding_ex(SSL * ssl, size_t app_block_size, size_t hs_block_size) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0) || (((ssl) != ((void *)0) && ((((ssl)->type) & 128) != 0)) && (app_block_size > 1 || hs_block_size > 1)))
    return 0;
  if (app_block_size == 1) {
    sc->rlayer.block_padding = 0;
  } else
    if (app_block_size <= 16384) {
      sc->rlayer.block_padding = app_block_size;
    } else {
      return 0;
    }
  if (hs_block_size == 1) {
    sc->rlayer.hs_padding = 0;
  } else
    if (hs_block_size <= 16384) {
      sc->rlayer.hs_padding = hs_block_size;
    } else {
      return 0;
    }
  return 1;
}

c_fn int SSL_set_block_padding(SSL * ssl, size_t block_size) {
  return SSL_set_block_padding_ex(ssl, block_size, block_size);
}

c_fn int SSL_set_num_tickets(SSL * s, size_t num_tickets) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  sc->num_tickets = num_tickets;
  return 1;
}

c_fn size_t SSL_get_num_tickets(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return sc->num_tickets;
}

c_fn int SSL_CTX_set_num_tickets(SSL_CTX * ctx, size_t num_tickets) {
  ctx->num_tickets = num_tickets;
  return 1;
}

c_fn size_t SSL_CTX_get_num_tickets(const SSL_CTX * ctx) {
  return ctx->num_tickets;
}

c_fn int ssl_handshake_hash(SSL_CONNECTION * s, unsigned char * out, size_t outlen, size_t * hashlen) {
  EVP_MD_CTX * ctx = ((void *)0);
  EVP_MD_CTX * hdgst = s->s3.handshake_dgst;
  int hashleni = EVP_MD_CTX_get_size_ex(hdgst);
  int ret = 0;
  if (hashleni < 0 || (size_t)hashleni > outlen) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 6923, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ctx = EVP_MD_CTX_new();
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 6929, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (!EVP_MD_CTX_copy_ex(ctx, hdgst) || EVP_DigestFinal_ex(ctx, out, ((void *)0)) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 6935, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  *hashlen = hashleni;
  ret = 1;
  err:
  EVP_MD_CTX_free(ctx);
  return ret;
}

c_fn int SSL_session_reused(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return sc->hit;
}

c_fn int SSL_is_server(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return sc->server;
}

c_fn void SSL_set_debug(SSL * s, int debug) {
  (void)s;
  (void)debug;
}

c_fn void SSL_set_security_level(SSL * s, int level) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  sc->cert->sec_level = level;
}

c_fn int SSL_get_security_level(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return sc->cert->sec_level;
}

c_fn void SSL_set_security_callback(SSL * s, int (*cb)(const SSL *, const SSL_CTX *, int, int, int, void *, void *)) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  sc->cert->sec_cb = cb;
}

c_typedef int (*c2lean_fnret_2)(const SSL *, const SSL_CTX *, int, int, int, void *, void *);

c_fn c2lean_fnret_2 SSL_get_security_callback(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  return sc->cert->sec_cb;
}

c_fn void SSL_set0_security_ex_data(SSL * s, void * ex) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  sc->cert->sec_ex = ex;
}

c_fn void * SSL_get0_security_ex_data(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  return sc->cert->sec_ex;
}

c_fn void SSL_CTX_set_security_level(SSL_CTX * ctx, int level) {
  ctx->cert->sec_level = level;
}

c_fn int SSL_CTX_get_security_level(const SSL_CTX * ctx) {
  return ctx->cert->sec_level;
}

c_fn void SSL_CTX_set_security_callback(SSL_CTX * ctx, int (*cb)(const SSL *, const SSL_CTX *, int, int, int, void *, void *)) {
  ctx->cert->sec_cb = cb;
}

c_fn c2lean_fnret_2 SSL_CTX_get_security_callback(const SSL_CTX * ctx) {
  return ctx->cert->sec_cb;
}

c_fn void SSL_CTX_set0_security_ex_data(SSL_CTX * ctx, void * ex) {
  ctx->cert->sec_ex = ex;
}

c_fn void * SSL_CTX_get0_security_ex_data(const SSL_CTX * ctx) {
  return ctx->cert->sec_ex;
}

c_fn uint64_t SSL_CTX_get_options(const SSL_CTX * ctx) {
  return ctx->options;
}

c_fn uint64_t SSL_get_options(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_get_options(s);
  if (sc == ((void *)0))
    return 0;
  return sc->options;
}

c_fn uint64_t SSL_CTX_set_options(SSL_CTX * ctx, uint64_t op) {
  return ctx->options |= op;
}

c_fn uint64_t SSL_set_options(SSL * s, uint64_t op) {
  SSL_CONNECTION * sc;
  OSSL_PARAM options[2];
  OSSL_PARAM * opts = options;
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_set_options(s, op);
  sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  sc->options |= op;
  *opts++ = OSSL_PARAM_construct_uint64(OSSL_LIBSSL_RECORD_LAYER_PARAM_options, &sc->options);
  *opts = OSSL_PARAM_construct_end();
  sc->rlayer.rrlmethod->set_options(sc->rlayer.rrl, options);
  sc->rlayer.wrlmethod->set_options(sc->rlayer.wrl, options);
  return sc->options;
}

c_fn uint64_t SSL_CTX_clear_options(SSL_CTX * ctx, uint64_t op) {
  return ctx->options &= ~op;
}

c_fn uint64_t SSL_clear_options(SSL * s, uint64_t op) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  OSSL_PARAM options[2];
  OSSL_PARAM * opts = options;
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_clear_options(s, op);
  if (sc == ((void *)0))
    return 0;
  sc->options &= ~op;
  *opts++ = OSSL_PARAM_construct_uint64(OSSL_LIBSSL_RECORD_LAYER_PARAM_options, &sc->options);
  *opts = OSSL_PARAM_construct_end();
  sc->rlayer.rrlmethod->set_options(sc->rlayer.rrl, options);
  sc->rlayer.wrlmethod->set_options(sc->rlayer.wrl, options);
  return sc->options;
}

c_fn struct stack_st_X509 * SSL_get0_verified_chain(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  return sc->verified_chain;
}

c_fn static int ssl_cipher_id_cmp_BSEARCH_CMP_FN(const void * a_, const void * b_) {
  const SSL_CIPHER * a = a_;
  const SSL_CIPHER * b = b_;
  return ssl_cipher_id_cmp(a, b);
}

c_fn SSL_CIPHER * OBJ_bsearch_ssl_cipher_id(SSL_CIPHER * key, const SSL_CIPHER * base, int num) {
  return (SSL_CIPHER *)OBJ_bsearch_(key, base, num, (sizeof(SSL_CIPHER)), ssl_cipher_id_cmp_BSEARCH_CMP_FN);
}

c_proto extern void dummy_prototype(void);

c_fn static int ct_move_scts(struct stack_st_SCT * * dst, struct stack_st_SCT * src, sct_source_t origin) {
  int scts_moved = 0;
  SCT * sct = ((void *)0);
  if (*dst == ((void *)0)) {
    *dst = ((struct stack_st_SCT *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_SCT_cmpfunc_thunk), sk_SCT_copyfunc_thunk), sk_SCT_freefunc_thunk));
    if (*dst == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7195, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  while ((sct = ((SCT *)OPENSSL_sk_pop(ossl_check_SCT_sk_type(src)))) != ((void *)0)) {
    if (SCT_set_source(sct, origin) != 1)
      goto err;
    if (!OPENSSL_sk_push(ossl_check_SCT_sk_type(*dst), ossl_check_SCT_type(sct)))
      goto err;
    scts_moved += 1;
  }
  return scts_moved;
  err:
  SCT_free(sct);
  return -1;
}

c_fn static int ct_extract_tls_extension_scts(SSL_CONNECTION * s) {
  int scts_extracted = 0;
  if (s->ext.scts != ((void *)0)) {
    const unsigned char * p = s->ext.scts;
    struct stack_st_SCT * scts = o2i_SCT_LIST(((void *)0), &p, s->ext.scts_len);
    scts_extracted = ct_move_scts(&s->scts, scts, SCT_SOURCE_TLS_EXTENSION);
    SCT_LIST_free(scts);
  }
  return scts_extracted;
}

c_fn static int ct_extract_ocsp_response_scts(SSL_CONNECTION * s) {
  int scts_extracted = 0;
  OCSP_BASICRESP * br = ((void *)0);
  OCSP_RESPONSE * rsp = ((void *)0);
  struct stack_st_SCT * scts = ((void *)0);
  int ret;
  int i;
  int j;
  if (s->ext.ocsp.resp_ex == ((void *)0))
    goto err;
  for (j = 0; j < sk_OCSP_RESPONSE_num(s->ext.ocsp.resp_ex); j++) {
    rsp = sk_OCSP_RESPONSE_value(s->ext.ocsp.resp_ex, j);
    if (rsp == ((void *)0))
      goto err;
    br = OCSP_response_get1_basic(rsp);
    if (br == ((void *)0))
      goto err;
    for (i = 0; i < OCSP_resp_count(br); ++i) {
      OCSP_SINGLERESP * single = OCSP_resp_get0(br, i);
      if (single == ((void *)0))
        continue;
      scts = OCSP_SINGLERESP_get1_ext_d2i(single, 954, ((void *)0), ((void *)0));
      if (scts == ((void *)0)) {
        scts_extracted = -1;
        goto err;
      }
      ret = ct_move_scts(&s->scts, scts, SCT_SOURCE_OCSP_STAPLED_RESPONSE);
      SCT_LIST_free(scts);
      if (ret < 0) {
        scts_extracted = -1;
        goto err;
      }
      scts_extracted += ret;
    }
    OCSP_BASICRESP_free(br);
    br = ((void *)0);
  }
  err:
  OCSP_BASICRESP_free(br);
  return scts_extracted;
}

c_fn static int ct_extract_x509v3_extension_scts(SSL_CONNECTION * s) {
  int scts_extracted = 0;
  X509 * cert = s->session != ((void *)0) ? s->session->peer : ((void *)0);
  if (cert != ((void *)0)) {
    struct stack_st_SCT * scts = X509_get_ext_d2i(cert, 951, ((void *)0), ((void *)0));
    scts_extracted = ct_move_scts(&s->scts, scts, SCT_SOURCE_X509V3_EXTENSION);
    SCT_LIST_free(scts);
  }
  return scts_extracted;
}

c_fn const struct stack_st_SCT * SSL_get0_peer_scts(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return ((void *)0);
  if (!sc->scts_parsed) {
    if (ct_extract_tls_extension_scts(sc) < 0 || ct_extract_ocsp_response_scts(sc) < 0 || ct_extract_x509v3_extension_scts(sc) < 0)
      goto err;
    sc->scts_parsed = 1;
  }
  return sc->scts;
  err:
  return ((void *)0);
}

c_fn static int ct_permissive(const CT_POLICY_EVAL_CTX * ctx, const struct stack_st_SCT * scts, void * unused_arg) {
  return 1;
}

c_fn static int ct_strict(const CT_POLICY_EVAL_CTX * ctx, const struct stack_st_SCT * scts, void * unused_arg) {
  int count = scts != ((void *)0) ? OPENSSL_sk_num(ossl_check_const_SCT_sk_type(scts)) : 0;
  int i;
  for (i = 0; i < count; ++i) {
    SCT * sct = ((SCT *)OPENSSL_sk_value(ossl_check_const_SCT_sk_type(scts), (i)));
    int status = SCT_get_validation_status(sct);
    if (status == SCT_VALIDATION_STATUS_VALID)
      return 1;
  }
  (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7367, __func__), ERR_set_error)((20), (216), ((void *)0));
  return 0;
}

c_fn int SSL_set_ct_validation_callback(SSL * s, ssl_ct_validation_cb callback, void * arg) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (callback != ((void *)0) && SSL_CTX_has_client_custom_ext(s->ctx, 18)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7384, __func__), ERR_set_error)((20), (206), ((void *)0));
    return 0;
  }
  if (callback != ((void *)0)) {
    if (!SSL_ctrl(s, 65, 1, ((void *)0)))
      return 0;
  }
  sc->ct_validation_callback = callback;
  sc->ct_validation_callback_arg = arg;
  return 1;
}

c_fn int SSL_CTX_set_ct_validation_callback(SSL_CTX * ctx, ssl_ct_validation_cb callback, void * arg) {
  if (callback != ((void *)0) && SSL_CTX_has_client_custom_ext(ctx, 18)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7410, __func__), ERR_set_error)((20), (206), ((void *)0));
    return 0;
  }
  ctx->ct_validation_callback = callback;
  ctx->ct_validation_callback_arg = arg;
  return 1;
}

c_fn int SSL_ct_is_enabled(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return sc->ct_validation_callback != ((void *)0);
}

c_fn int SSL_CTX_ct_is_enabled(const SSL_CTX * ctx) {
  return ctx->ct_validation_callback != ((void *)0);
}

c_fn int ssl_validate_ct(SSL_CONNECTION * s) {
  int ret = 0;
  X509 * cert = s->session != ((void *)0) ? s->session->peer : ((void *)0);
  X509 * issuer;
  SSL_DANE * dane = &s->dane;
  CT_POLICY_EVAL_CTX * ctx = ((void *)0);
  const struct stack_st_SCT * scts;
  if (s->ct_validation_callback == ((void *)0) || cert == ((void *)0) || s->verify_result != 0 || s->verified_chain == ((void *)0) || OPENSSL_sk_num(ossl_check_const_X509_sk_type(s->verified_chain)) <= 1)
    return 1;
  if (((dane) != ((void *)0) && sk_danetls_record_num((dane)->trecs) > 0) && dane->mtlsa != ((void *)0)) {
    switch (dane->mtlsa->usage) {
    case 2:
    case 3:
      return 1;
    }
  }
  ctx = CT_POLICY_EVAL_CTX_new_ex(((s)->ssl.ctx)->libctx, ((s)->ssl.ctx)->propq);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7472, __func__), ossl_statem_fatal)((s), (80), ((50 | (2 << 18L))), ((void *)0));
    goto end;
  }
  issuer = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(s->verified_chain), (1)));
  CT_POLICY_EVAL_CTX_set1_cert(ctx, cert);
  CT_POLICY_EVAL_CTX_set1_issuer(ctx, issuer);
  CT_POLICY_EVAL_CTX_set_shared_CTLOG_STORE(ctx, ((s)->ssl.ctx)->ctlog_store);
  CT_POLICY_EVAL_CTX_set_time(ctx, (uint64_t)SSL_SESSION_get_time_ex(s->session) * 1000);
  scts = SSL_get0_peer_scts((&(s)->ssl));
  if (SCT_LIST_validate(scts, ctx) < 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7501, __func__), ossl_statem_fatal)((s), (40), (208), ((void *)0));
    goto end;
  }
  ret = s->ct_validation_callback(ctx, scts, s->ct_validation_callback_arg);
  if (ret < 0)
    ret = 0;
  if (!ret)
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7509, __func__), ossl_statem_fatal)((s), (40), (234), ((void *)0));
  end:
  CT_POLICY_EVAL_CTX_free(ctx);
  if (ret <= 0)
    s->verify_result = 71;
  return ret;
}

c_fn int SSL_CTX_enable_ct(SSL_CTX * ctx, int validation_mode) {
  switch (validation_mode) {
  default:
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7537, __func__), ERR_set_error)((20), (212), ((void *)0));
  return 0;
  case SSL_CT_VALIDATION_PERMISSIVE:
    return SSL_CTX_set_ct_validation_callback(ctx, ct_permissive, ((void *)0));
  case SSL_CT_VALIDATION_STRICT:
    return SSL_CTX_set_ct_validation_callback(ctx, ct_strict, ((void *)0));
  }
}

c_fn int SSL_enable_ct(SSL * s, int validation_mode) {
  switch (validation_mode) {
  default:
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7550, __func__), ERR_set_error)((20), (212), ((void *)0));
  return 0;
  case SSL_CT_VALIDATION_PERMISSIVE:
    return SSL_set_ct_validation_callback(s, ct_permissive, ((void *)0));
  case SSL_CT_VALIDATION_STRICT:
    return SSL_set_ct_validation_callback(s, ct_strict, ((void *)0));
  }
}

c_fn int SSL_CTX_set_default_ctlog_list_file(SSL_CTX * ctx) {
  return CTLOG_STORE_load_default_file(ctx->ctlog_store);
}

c_fn int SSL_CTX_set_ctlog_list_file(SSL_CTX * ctx, const char * path) {
  return CTLOG_STORE_load_file(ctx->ctlog_store, path);
}

c_fn void SSL_CTX_set0_ctlog_store(SSL_CTX * ctx, CTLOG_STORE * logs) {
  if (ctx->ctlog_store == logs)
    return;
  CTLOG_STORE_free(ctx->ctlog_store);
  ctx->ctlog_store = logs;
}

c_fn const CTLOG_STORE * SSL_CTX_get0_ctlog_store(const SSL_CTX * ctx) {
  return ctx->ctlog_store;
}

c_fn void SSL_CTX_set_client_hello_cb(SSL_CTX * c, SSL_client_hello_cb_fn cb, void * arg) {
  c->client_hello_cb = cb;
  c->client_hello_cb_arg = arg;
}

c_fn void SSL_CTX_set_new_pending_conn_cb(SSL_CTX * c, SSL_new_pending_conn_cb_fn cb, void * arg) {
  c->new_pending_conn_cb = cb;
  c->new_pending_conn_arg = arg;
}

c_fn int SSL_client_hello_isv2(SSL * s) {
  return 0;
}

c_fn unsigned int SSL_client_hello_get0_legacy_version(SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (sc->clienthello == ((void *)0))
    return 0;
  return sc->clienthello->legacy_version;
}

c_fn size_t SSL_client_hello_get0_random(SSL * s, const unsigned char * * out) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (sc->clienthello == ((void *)0))
    return 0;
  if (out != ((void *)0))
    *out = sc->clienthello->random;
  return 32;
}

c_fn size_t SSL_client_hello_get0_session_id(SSL * s, const unsigned char * * out) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (sc->clienthello == ((void *)0))
    return 0;
  if (out != ((void *)0))
    *out = sc->clienthello->session_id;
  return sc->clienthello->session_id_len;
}

c_fn size_t SSL_client_hello_get0_ciphers(SSL * s, const unsigned char * * out) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (sc->clienthello == ((void *)0))
    return 0;
  if (out != ((void *)0))
    *out = PACKET_data(&sc->clienthello->ciphersuites);
  return PACKET_remaining(&sc->clienthello->ciphersuites);
}

c_fn size_t SSL_client_hello_get0_compression_methods(SSL * s, const unsigned char * * out) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (sc->clienthello == ((void *)0))
    return 0;
  if (out != ((void *)0))
    *out = sc->clienthello->compressions;
  return sc->clienthello->compressions_len;
}

c_fn int SSL_client_hello_get1_extensions_present(SSL * s, int * * out, size_t * outlen) {
  RAW_EXTENSION * ext;
  int * present;
  size_t num = 0;
  size_t i;
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (sc->clienthello == ((void *)0) || out == ((void *)0) || outlen == ((void *)0))
    return 0;
  for (i = 0; i < sc->clienthello->pre_proc_exts_len; i++) {
    ext = sc->clienthello->pre_proc_exts + i;
    if (ext->present)
      num++;
  }
  if (num == 0) {
    *out = ((void *)0);
    *outlen = 0;
    return 1;
  }
  if ((present = CRYPTO_malloc_array(num, (sizeof((*present))), "ssl/ssl_lib.c", 7695)) == ((void *)0))
    return 0;
  for (i = 0; i < sc->clienthello->pre_proc_exts_len; i++) {
    ext = sc->clienthello->pre_proc_exts + i;
    if (ext->present) {
      if (ext->received_order >= num)
        goto err;
      present[ext->received_order] = ext->type;
    }
  }
  *out = present;
  *outlen = num;
  return 1;
  err:
  CRYPTO_free(present, "ssl/ssl_lib.c", 7709);
  return 0;
}

c_fn int SSL_client_hello_get_extension_order(SSL * s, uint16_t * exts, size_t * num_exts) {
  RAW_EXTENSION * ext;
  size_t num = 0;
  size_t i;
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (sc->clienthello == ((void *)0) || num_exts == ((void *)0))
    return 0;
  for (i = 0; i < sc->clienthello->pre_proc_exts_len; i++) {
    ext = sc->clienthello->pre_proc_exts + i;
    if (ext->present)
      num++;
  }
  if (num == 0) {
    *num_exts = 0;
    return 1;
  }
  if (exts == ((void *)0)) {
    *num_exts = num;
    return 1;
  }
  if (*num_exts < num)
    return 0;
  for (i = 0; i < sc->clienthello->pre_proc_exts_len; i++) {
    ext = sc->clienthello->pre_proc_exts + i;
    if (ext->present) {
      if (ext->received_order >= num)
        return 0;
      exts[ext->received_order] = ext->type;
    }
  }
  *num_exts = num;
  return 1;
}

c_fn int SSL_client_hello_get0_ext(SSL * s, unsigned int type, const unsigned char * * out, size_t * outlen) {
  size_t i;
  RAW_EXTENSION * r;
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (sc->clienthello == ((void *)0))
    return 0;
  for (i = 0; i < sc->clienthello->pre_proc_exts_len; ++i) {
    r = sc->clienthello->pre_proc_exts + i;
    if (r->present && r->type == type) {
      if (out != ((void *)0))
        *out = PACKET_data(&r->data);
      if (outlen != ((void *)0))
        *outlen = PACKET_remaining(&r->data);
      return 1;
    }
  }
  return 0;
}

c_fn int SSL_free_buffers(SSL * ssl) {
  RECORD_LAYER * rl;
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  rl = &sc->rlayer;
  return rl->rrlmethod->free_buffers(rl->rrl) && rl->wrlmethod->free_buffers(rl->wrl);
}

c_fn int SSL_alloc_buffers(SSL * ssl) {
  RECORD_LAYER * rl;
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (((ssl) != ((void *)0) && ((((ssl)->type) & 128) != 0)))
    return 1;
  rl = &sc->rlayer;
  return rl->rrlmethod->alloc_buffers(rl->rrl) && rl->wrlmethod->alloc_buffers(rl->wrl);
}

c_fn void SSL_CTX_set_keylog_callback(SSL_CTX * ctx, SSL_CTX_keylog_cb_func cb) {
  ctx->keylog_callback = cb;
}

c_fn SSL_CTX_keylog_cb_func SSL_CTX_get_keylog_callback(const SSL_CTX * ctx) {
  return ctx->keylog_callback;
}

c_fn static int nss_keylog_int(const char * prefix, SSL_CONNECTION * sc, const uint8_t * parameter_1, size_t parameter_1_len, const uint8_t * parameter_2, size_t parameter_2_len) {
  char * out = ((void *)0);
  char * cursor = ((void *)0);
  size_t out_len = 0;
  size_t i;
  size_t prefix_len;
  SSL_CTX * sctx = ((sc)->ssl.ctx);
  if (sctx->keylog_callback == ((void *)0))
    return 1;
  prefix_len = strlen(prefix);
  out_len = prefix_len + (2 * parameter_1_len) + (2 * parameter_2_len) + 3;
  if ((out = cursor = CRYPTO_malloc(out_len, "ssl/ssl_lib.c", 7848)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7849, __func__), ossl_statem_fatal)((sc), (80), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  memcpy(cursor, prefix, prefix_len);
  cursor += prefix_len;
  *cursor++ = ' ';
  for (i = 0; i < parameter_1_len; ++i)
    cursor += ossl_to_lowerhex(cursor, parameter_1[i]);
  *cursor++ = ' ';
  for (i = 0; i < parameter_2_len; ++i)
    cursor += ossl_to_lowerhex(cursor, parameter_2[i]);
  *cursor = '\x00';
  if (sctx->keylog_callback != ((void *)0))
    sctx->keylog_callback(((sc)->user_ssl), (const char *)out);
  CRYPTO_clear_free(out, out_len, "ssl/ssl_lib.c", 7871);
  return 1;
}

c_fn int ssl_log_rsa_client_key_exchange(SSL_CONNECTION * sc, const uint8_t * encrypted_premaster, size_t encrypted_premaster_len, const uint8_t * premaster, size_t premaster_len) {
  if (encrypted_premaster_len < 8) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7882, __func__), ossl_statem_fatal)((sc), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return nss_keylog_int("RSA", sc, encrypted_premaster, 8, premaster, premaster_len);
}

c_fn int ssl_log_secret(SSL_CONNECTION * sc, const char * label, const uint8_t * secret, size_t secret_len) {
  const uint8_t * client_random = sc->s3.client_random;
  if (!sc->server && sc->ext.ech.attempted == 1 && (sc->ext.ech.success == 1 || strcmp(label, "CLIENT_EARLY_TRAFFIC_SECRET") == 0 || strcmp(label, "EARLY_EXPORTER_SECRET") == 0))
    client_random = sc->ext.ech.client_random;
  return nss_keylog_int(label, sc, client_random, 32, secret, secret_len);
}

c_fn int ssl_cache_cipherlist(SSL_CONNECTION * s, PACKET * cipher_suites) {
  if (PACKET_remaining(cipher_suites) == 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7934, __func__), ossl_statem_fatal)((s), (50), (183), ((void *)0));
    return 0;
  }
  if (PACKET_remaining(cipher_suites) % 2 != 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7939, __func__), ossl_statem_fatal)((s), (50), (151), ((void *)0));
    return 0;
  }
  CRYPTO_free(s->s3.tmp.ciphers_raw, "ssl/ssl_lib.c", 7943);
  s->s3.tmp.ciphers_raw = ((void *)0);
  s->s3.tmp.ciphers_rawlen = 0;
  if (!PACKET_memdup(cipher_suites, &s->s3.tmp.ciphers_raw, &s->s3.tmp.ciphers_rawlen)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7949, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int SSL_bytes_to_cipher_list(SSL * s, const unsigned char * bytes, size_t len, int isv2format, struct stack_st_SSL_CIPHER * * sk, struct stack_st_SSL_CIPHER * * scsvs) {
  PACKET pkt;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0) || isv2format)
    return 0;
  if (!PACKET_buf_init(&pkt, bytes, len))
    return 0;
  return ossl_bytes_to_cipher_list(sc, &pkt, sk, scsvs, 0);
}

c_fn int ossl_bytes_to_cipher_list(SSL_CONNECTION * s, PACKET * cipher_suites, struct stack_st_SSL_CIPHER * * skp, struct stack_st_SSL_CIPHER * * scsvs_out, int fatal) {
  const SSL_CIPHER * c;
  struct stack_st_SSL_CIPHER * sk = ((void *)0);
  struct stack_st_SSL_CIPHER * scsvs = ((void *)0);
  int n = 2;
  unsigned char cipher[2];
  if (PACKET_remaining(cipher_suites) == 0) {
    if (fatal)
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7983, __func__), ossl_statem_fatal)((s), (47), (183), ((void *)0));
    else
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7985, __func__), ERR_set_error)((20), (183), ((void *)0));
    return 0;
  }
  if (PACKET_remaining(cipher_suites) % n != 0) {
    if (fatal)
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7992, __func__), ossl_statem_fatal)((s), (50), (151), ((void *)0));
    else
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 7994, __func__), ERR_set_error)((20), (151), ((void *)0));
    return 0;
  }
  sk = ((struct stack_st_SSL_CIPHER *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_SSL_CIPHER_cmpfunc_thunk), sk_SSL_CIPHER_copyfunc_thunk), sk_SSL_CIPHER_freefunc_thunk));
  scsvs = ((struct stack_st_SSL_CIPHER *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_SSL_CIPHER_cmpfunc_thunk), sk_SSL_CIPHER_copyfunc_thunk), sk_SSL_CIPHER_freefunc_thunk));
  if (sk == ((void *)0) || scsvs == ((void *)0)) {
    if (fatal)
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8002, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
    else
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8004, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  while (PACKET_copy_bytes(cipher_suites, cipher, n)) {
    c = ssl_get_cipher_by_char(s, cipher, 1);
    if (c != ((void *)0)) {
      if ((c->valid && !OPENSSL_sk_push(ossl_check_SSL_CIPHER_sk_type(sk), ossl_check_SSL_CIPHER_type(c))) || (!c->valid && !OPENSSL_sk_push(ossl_check_SSL_CIPHER_sk_type(scsvs), ossl_check_SSL_CIPHER_type(c)))) {
        if (fatal)
          (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8013, __func__), ossl_statem_fatal)((s), (80), ((15 | (2 << 18L))), ((void *)0));
        else
          (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8015, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
        goto err;
      }
    }
  }
  if (PACKET_remaining(cipher_suites) > 0) {
    if (fatal)
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8022, __func__), ossl_statem_fatal)((s), (50), (271), ((void *)0));
    else
      (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8024, __func__), ERR_set_error)((20), (271), ((void *)0));
    goto err;
  }
  if (skp != ((void *)0))
    *skp = sk;
  else
    OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(sk));
  if (scsvs_out != ((void *)0))
    *scsvs_out = scsvs;
  else
    OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(scsvs));
  return 1;
  err:
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(sk));
  OPENSSL_sk_free(ossl_check_SSL_CIPHER_sk_type(scsvs));
  return 0;
}

c_fn int SSL_CTX_set_max_early_data(SSL_CTX * ctx, uint32_t max_early_data) {
  ctx->max_early_data = max_early_data;
  return 1;
}

c_fn uint32_t SSL_CTX_get_max_early_data(const SSL_CTX * ctx) {
  return ctx->max_early_data;
}

c_fn int SSL_set_max_early_data(SSL * s, uint32_t max_early_data) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  sc->max_early_data = max_early_data;
  return 1;
}

c_fn uint32_t SSL_get_max_early_data(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return sc->max_early_data;
}

c_fn int SSL_CTX_set_recv_max_early_data(SSL_CTX * ctx, uint32_t recv_max_early_data) {
  ctx->recv_max_early_data = recv_max_early_data;
  return 1;
}

c_fn uint32_t SSL_CTX_get_recv_max_early_data(const SSL_CTX * ctx) {
  return ctx->recv_max_early_data;
}

c_fn int SSL_set_recv_max_early_data(SSL * s, uint32_t recv_max_early_data) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  sc->recv_max_early_data = recv_max_early_data;
  return 1;
}

c_fn uint32_t SSL_get_recv_max_early_data(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return sc->recv_max_early_data;
}

c_fn unsigned int ssl_get_max_send_fragment(const SSL_CONNECTION * sc) {
  if (sc->session != ((void *)0) && (((sc->session->ext.max_fragment_len_mode) >= 1) && ((sc->session->ext.max_fragment_len_mode) <= 4)))
    return (512U << (sc->session->ext.max_fragment_len_mode - 1));
  return (unsigned int)sc->max_send_fragment;
}

c_fn unsigned int ssl_get_split_send_fragment(const SSL_CONNECTION * sc) {
  if (sc->session != ((void *)0) && (((sc->session->ext.max_fragment_len_mode) >= 1) && ((sc->session->ext.max_fragment_len_mode) <= 4)) && sc->split_send_fragment > (512U << (sc->session->ext.max_fragment_len_mode - 1)))
    return (512U << (sc->session->ext.max_fragment_len_mode - 1));
  if (sc->split_send_fragment > sc->max_send_fragment)
    return (unsigned int)sc->max_send_fragment;
  return (unsigned int)sc->split_send_fragment;
}

c_fn int SSL_stateless(SSL * s) {
  int ret;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return 0;
  if (!SSL_clear(s))
    return 0;
  ERR_clear_error();
  sc->s3.flags |= 2048;
  ret = SSL_accept(s);
  sc->s3.flags &= ~2048;
  if (ret > 0 && sc->ext.cookieok)
    return 1;
  if (sc->hello_retry_request == SSL_HRR_PENDING && !ossl_statem_in_error(sc))
    return 0;
  return -1;
}

c_fn void SSL_CTX_set_post_handshake_auth(SSL_CTX * ctx, int val) {
  ctx->pha_enabled = val;
}

c_fn void SSL_set_post_handshake_auth(SSL * ssl, int val) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : ((void *)0)));
  if (sc == ((void *)0))
    return;
  sc->pha_enabled = val;
}

c_fn int SSL_verify_client_post_handshake(SSL * ssl) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (((ssl) != ((void *)0) && ((((ssl)->type) & 128) != 0))) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8184, __func__), ERR_set_error)((20), (266), ((void *)0));
    return 0;
  }
  if (sc == ((void *)0))
    return 0;
  if (!((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) || (!((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(sc)->ssl)->method->version >= 772 && (&(sc)->ssl)->method->version != 65536))) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8193, __func__), ERR_set_error)((20), (266), ((void *)0));
    return 0;
  }
  if (!sc->server) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8197, __func__), ERR_set_error)((20), (284), ((void *)0));
    return 0;
  }
  if (!SSL_is_init_finished(ssl)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8202, __func__), ERR_set_error)((20), (121), ((void *)0));
    return 0;
  }
  if ((((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(sc)->ssl)->method->version) == 256) ? 65280 : ((&(sc)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(sc)->ssl)->method->version != 131071) && sc->d1->key_update_write_pending) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8213, __func__), ERR_set_error)((20), (285), ((void *)0));
    return 0;
  }
  switch (sc->post_handshake_auth) {
  case SSL_PHA_NONE:
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8219, __func__), ERR_set_error)((20), (279), ((void *)0));
  return 0;
  default:
  case SSL_PHA_EXT_SENT:
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8223, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return 0;
  case SSL_PHA_EXT_RECEIVED:
    break;
  case SSL_PHA_REQUEST_PENDING:
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8228, __func__), ERR_set_error)((20), (285), ((void *)0));
  return 0;
  case SSL_PHA_REQUESTED:
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8231, __func__), ERR_set_error)((20), (286), ((void *)0));
  return 0;
  }
  sc->post_handshake_auth = SSL_PHA_REQUEST_PENDING;
  if (!send_certificate_request(sc)) {
    sc->post_handshake_auth = SSL_PHA_EXT_RECEIVED;
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8240, __func__), ERR_set_error)((20), (283), ((void *)0));
    return 0;
  }
  ossl_statem_set_in_init(sc, 1);
  return 1;
}

c_fn int SSL_CTX_set_session_ticket_cb(SSL_CTX * ctx, SSL_CTX_generate_session_ticket_fn gen_cb, SSL_CTX_decrypt_session_ticket_fn dec_cb, void * arg) {
  ctx->generate_ticket_cb = gen_cb;
  ctx->decrypt_ticket_cb = dec_cb;
  ctx->ticket_cb_data = arg;
  return 1;
}

c_fn void SSL_CTX_set_allow_early_data_cb(SSL_CTX * ctx, SSL_allow_early_data_cb_fn cb, void * arg) {
  ctx->allow_early_data_cb = cb;
  ctx->allow_early_data_cb_data = arg;
}

c_fn void SSL_set_allow_early_data_cb(SSL * s, SSL_allow_early_data_cb_fn cb, void * arg) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc == ((void *)0))
    return;
  sc->allow_early_data_cb = cb;
  sc->allow_early_data_cb_data = arg;
}

c_fn const EVP_CIPHER * ssl_evp_cipher_fetch(OSSL_LIB_CTX * libctx, const char * name, const char * properties) {
  const EVP_CIPHER * ciph;
  ERR_set_mark();
  ciph = EVP_CIPHER_fetch(libctx, name, properties);
  if (ciph != ((void *)0)) {
    OSSL_PARAM params[2];
    int decrypt_only = 0;
    params[0] = OSSL_PARAM_construct_int(OSSL_CIPHER_PARAM_decrypt_only, &decrypt_only);
    params[1] = OSSL_PARAM_construct_end();
    if (EVP_CIPHER_get_params((EVP_CIPHER *)ciph, params) && decrypt_only) {
      EVP_CIPHER_free((EVP_CIPHER *)ciph);
      ciph = ((void *)0);
    }
  }
  ERR_pop_to_mark();
  return ciph;
}

c_fn int ssl_evp_cipher_up_ref(const EVP_CIPHER * cipher) {
  if (EVP_CIPHER_get0_provider(cipher) == ((void *)0))
    return 1;
  return EVP_CIPHER_up_ref((EVP_CIPHER *)cipher);
}

c_fn void ssl_evp_cipher_free(const EVP_CIPHER * cipher) {
  if (cipher == ((void *)0))
    return;
  if (EVP_CIPHER_get0_provider(cipher) != ((void *)0)) {
    EVP_CIPHER_free((EVP_CIPHER *)cipher);
  }
}

c_fn int ssl_evp_md_up_ref(const EVP_MD * md) {
  if (EVP_MD_get0_provider(md) == ((void *)0))
    return 1;
  return EVP_MD_up_ref((EVP_MD *)md);
}

c_fn void ssl_evp_md_free(const EVP_MD * md) {
  if (md == ((void *)0))
    return;
  if (EVP_MD_get0_provider(md) != ((void *)0)) {
    EVP_MD_free((EVP_MD *)md);
  }
}

c_fn int SSL_set0_tmp_dh_pkey(SSL * s, EVP_PKEY * dhpkey) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (!ssl_security(sc, (7 | (4 << 16)), EVP_PKEY_get_security_bits(dhpkey), 0, dhpkey)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8369, __func__), ERR_set_error)((20), (394), ((void *)0));
    return 0;
  }
  if (sc->cert->dh_tmp != dhpkey) {
    EVP_PKEY_free(sc->cert->dh_tmp);
    sc->cert->dh_tmp = dhpkey;
  }
  return 1;
}

c_fn int SSL_CTX_set0_tmp_dh_pkey(SSL_CTX * ctx, EVP_PKEY * dhpkey) {
  if (!ssl_ctx_security(ctx, (7 | (4 << 16)), EVP_PKEY_get_security_bits(dhpkey), 0, dhpkey)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8383, __func__), ERR_set_error)((20), (394), ((void *)0));
    return 0;
  }
  if (ctx->cert->dh_tmp != dhpkey) {
    EVP_PKEY_free(ctx->cert->dh_tmp);
    ctx->cert->dh_tmp = dhpkey;
  }
  return 1;
}

c_fn int SSL_handle_events(SSL * s) {
  SSL_CONNECTION * sc;
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_handle_events(s);
  sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc != ((void *)0) && ((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8))
    return SSL_ctrl(s, 74, 0, ((void *)0)) >= 0;
  return 1;
}

c_fn int SSL_get_event_timeout(SSL * s, struct timeval * tv, int * is_infinite) {
  SSL_CONNECTION * sc;
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_get_event_timeout(s, tv, is_infinite);
  sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
  if (sc != ((void *)0) && ((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8) && SSL_ctrl(s, 73, 0, (void *)(tv))) {
    *is_infinite = 0;
    return 1;
  }
  tv->tv_sec = 1000000;
  tv->tv_usec = 0;
  *is_infinite = 1;
  return 1;
}

c_fn int SSL_get_rpoll_descriptor(SSL * s, BIO_POLL_DESCRIPTOR * desc) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_get_rpoll_descriptor(s, desc);
  if (sc == ((void *)0) || sc->rbio == ((void *)0))
    return 0;
  return BIO_get_rpoll_descriptor(sc->rbio, desc);
}

c_fn int SSL_get_wpoll_descriptor(SSL * s, BIO_POLL_DESCRIPTOR * desc) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_get_wpoll_descriptor(s, desc);
  if (sc == ((void *)0) || sc->wbio == ((void *)0))
    return 0;
  return BIO_get_wpoll_descriptor(sc->wbio, desc);
}

c_fn int SSL_net_read_desired(SSL * s) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return (SSL_want(s) == 3);
  return ossl_quic_get_net_read_desired(s);
}

c_fn int SSL_net_write_desired(SSL * s) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return (SSL_want(s) == 2);
  return ossl_quic_get_net_write_desired(s);
}

c_fn int SSL_set_blocking_mode(SSL * s, int blocking) {
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_conn_set_blocking_mode(s, blocking);
  if (((s) != ((void *)0) && ((s)->method->ssl3_enc->enc_flags & 8) != 0))
    return ossl_dtls_set_blocking_mode(s, blocking);
  return 0;
}

c_fn int SSL_get_blocking_mode(SSL * s) {
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_conn_get_blocking_mode(s);
  if (((s) != ((void *)0) && ((s)->method->ssl3_enc->enc_flags & 8) != 0))
    return ossl_dtls_get_blocking_mode(s);
  return -1;
}

c_fn int SSL_set1_initial_peer_addr(SSL * s, const BIO_ADDR * peer_addr) {
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_conn_set_initial_peer_addr(s, peer_addr);
  if (((s) != ((void *)0) && ((s)->method->ssl3_enc->enc_flags & 8) != 0)) {
    SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : ((void *)0)));
    if (sc == ((void *)0) || sc->d1 == ((void *)0))
      return 0;
    if (peer_addr != ((void *)0)) {
      if (!BIO_ADDR_copy(&sc->d1->peer_addr, peer_addr))
        return 0;
    } else {
      BIO_ADDR_clear(&sc->d1->peer_addr);
    }
    if (sc->rlayer.wrlmethod != ((void *)0) && sc->rlayer.wrl != ((void *)0))
      sc->rlayer.wrlmethod->set1_peer(sc->rlayer.wrl, peer_addr);
    if (sc->rlayer.rrlmethod != ((void *)0) && sc->rlayer.rrl != ((void *)0))
      sc->rlayer.rrlmethod->set1_peer(sc->rlayer.rrl, peer_addr);
    return 1;
  }
  return 0;
}

c_fn int SSL_shutdown_ex(SSL * ssl, uint64_t flags, const SSL_SHUTDOWN_EX_ARGS * args, size_t args_len) {
  if (!((ssl) != ((void *)0) && ((((ssl)->type) & 128) != 0)))
    return SSL_shutdown(ssl);
  return ossl_quic_conn_shutdown(ssl, flags, args, args_len);
}

c_fn int SSL_stream_conclude(SSL * ssl, uint64_t flags) {
  if (!((ssl) != ((void *)0) && ((((ssl)->type) & 128) != 0)))
    return 0;
  return ossl_quic_conn_stream_conclude(ssl);
}

c_fn SSL * SSL_new_stream(SSL * s, uint64_t flags) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ((void *)0);
  return ossl_quic_conn_stream_new(s, flags);
}

c_fn SSL * SSL_get0_connection(SSL * s) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return s;
  return ossl_quic_get0_connection(s);
}

c_fn int SSL_is_connection(SSL * s) {
  return SSL_get0_connection(s) == s;
}

c_fn SSL * SSL_get0_listener(SSL * s) {
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_get0_listener(s);
  if (((s) != ((void *)0) && ((s)->method->ssl3_enc->enc_flags & 8) != 0))
    return ossl_dtls_get0_listener(s);
  return ((void *)0);
}

c_fn SSL * SSL_get0_domain(SSL * s) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ((void *)0);
  return ossl_quic_get0_domain(s);
}

c_fn int SSL_is_listener(SSL * s) {
  return SSL_get0_listener(s) == s;
}

c_fn int SSL_is_domain(SSL * s) {
  return SSL_get0_domain(s) == s;
}

c_fn int SSL_get_stream_type(SSL * s) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ((1U << 0) | (1U << 1));
  return ossl_quic_get_stream_type(s);
}

c_fn uint64_t SSL_get_stream_id(SSL * s) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return (18446744073709551615UL);
  return ossl_quic_get_stream_id(s);
}

c_fn int SSL_is_stream_local(SSL * s) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return -1;
  return ossl_quic_is_stream_local(s);
}

c_fn int SSL_set_default_stream_mode(SSL * s, uint32_t mode) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return 0;
  return ossl_quic_set_default_stream_mode(s, mode);
}

c_fn int SSL_set_incoming_stream_policy(SSL * s, int policy, uint64_t aec) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return 0;
  return ossl_quic_set_incoming_stream_policy(s, policy, aec);
}

c_fn SSL * SSL_accept_stream(SSL * s, uint64_t flags) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ((void *)0);
  return ossl_quic_accept_stream(s, flags);
}

c_fn size_t SSL_get_accept_stream_queue_len(SSL * s) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return 0;
  return ossl_quic_get_accept_stream_queue_len(s);
}

c_fn int SSL_stream_reset(SSL * s, const SSL_STREAM_RESET_ARGS * args, size_t args_len) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return 0;
  return ossl_quic_stream_reset(s, args, args_len);
}

c_fn int SSL_get_stream_read_state(SSL * s) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return 0;
  return ossl_quic_get_stream_read_state(s);
}

c_fn int SSL_get_stream_write_state(SSL * s) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return 0;
  return ossl_quic_get_stream_write_state(s);
}

c_fn int SSL_get_stream_read_error_code(SSL * s, uint64_t * app_error_code) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return -1;
  return ossl_quic_get_stream_read_error_code(s, app_error_code);
}

c_fn int SSL_get_stream_write_error_code(SSL * s, uint64_t * app_error_code) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return -1;
  return ossl_quic_get_stream_write_error_code(s, app_error_code);
}

c_fn int SSL_get_conn_close_info(SSL * s, SSL_CONN_CLOSE_INFO * info, size_t info_len) {
  if (!((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return -1;
  return ossl_quic_get_conn_close_info(s, info, info_len);
}

c_fn int SSL_get_value_uint(SSL * s, uint32_t class_, uint32_t id, uint64_t * value) {
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_get_value_uint(s, class_, id, value);
  if (((s) != ((void *)0) && (s)->type == 1))
    return ossl_dtls_get_value_uint(s, class_, id, value);
  (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8827, __func__), ERR_set_error)((20), (258), ((void *)0));
  return 0;
}

c_fn int SSL_set_value_uint(SSL * s, uint32_t class_, uint32_t id, uint64_t value) {
  if (((s) != ((void *)0) && ((((s)->type) & 128) != 0)))
    return ossl_quic_set_value_uint(s, class_, id, value);
  if (((s) != ((void *)0) && (s)->type == 1))
    return ossl_dtls_set_value_uint(s, class_, id, value);
  (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8844, __func__), ERR_set_error)((20), (258), ((void *)0));
  return 0;
}

c_fn SSL * SSL_new_listener(SSL_CTX * ctx, uint64_t flags) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8851, __func__), ERR_set_error)((20), (195), ((void *)0));
    return ((void *)0);
  }
  if ((((ctx)->method) == OSSL_QUIC_client_method() || ((ctx)->method) == OSSL_QUIC_client_thread_method() || ((ctx)->method) == OSSL_QUIC_server_method() || ((ctx)->method) == OSSL_QUIC_method()))
    return ossl_quic_new_listener(ctx, flags);
  if (((ctx->method->ssl3_enc->enc_flags & 8) != 0))
    return ossl_dtls_new_listener(ctx, flags);
  return ((void *)0);
}

c_fn SSL * SSL_new_listener_from(SSL * ssl, uint64_t flags) {
  if (!((ssl) != ((void *)0) && ((((ssl)->type) & 128) != 0)))
    return ((void *)0);
  return ossl_quic_new_listener_from(ssl, flags);
}

c_fn SSL * SSL_new_from_listener(SSL * ssl, uint64_t flags) {
  if (!((ssl) != ((void *)0) && ((((ssl)->type) & 128) != 0)))
    return ((void *)0);
  return ossl_quic_new_from_listener(ssl, flags);
}

c_fn SSL * SSL_accept_connection(SSL * ssl, uint64_t flags) {
  if (((ssl) != ((void *)0) && ((((ssl)->type) & 128) != 0)))
    return ossl_quic_accept_connection(ssl, flags);
  if (((ssl) != ((void *)0) && ((ssl)->method->ssl3_enc->enc_flags & 8) != 0))
    return ossl_dtls_accept_connection(ssl, flags);
  return ((void *)0);
}

c_fn size_t SSL_get_accept_connection_queue_len(SSL * ssl) {
  if (((ssl) != ((void *)0) && ((((ssl)->type) & 128) != 0)))
    return ossl_quic_get_accept_connection_queue_len(ssl);
  if (((ssl) != ((void *)0) && ((ssl)->method->ssl3_enc->enc_flags & 8) != 0))
    return ossl_dtls_get_accept_connection_queue_len(ssl);
  return 0;
}

c_fn int SSL_get_peer_addr(SSL * ssl, BIO_ADDR * peer_addr) {
  if (((ssl) != ((void *)0) && ((((ssl)->type) & 128) != 0)))
    return ossl_quic_get_peer_addr(ssl, peer_addr);
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc != ((void *)0) && sc->d1 != ((void *)0) && BIO_ADDR_family(&sc->d1->peer_addr) != 0) {
    if (!BIO_ADDR_copy(peer_addr, &sc->d1->peer_addr))
      return 0;
    return 1;
  }
  return 0;
}

c_fn int SSL_listen_ex(SSL * listener, SSL * new_conn) {
  if (((listener) != ((void *)0) && ((((listener)->type) & 128) != 0)) && ((new_conn) != ((void *)0) && ((((new_conn)->type) & 128) != 0)))
    return ossl_quic_peeloff_conn(listener, new_conn);
  else
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8947, __func__), ERR_set_error)(20, (262 | (2 << 18L)), "SSL_listen_ex only operates on QUIC SSL objects");
  return -1;
}

c_fn int SSL_listen(SSL * ssl) {
  if (((ssl) != ((void *)0) && ((((ssl)->type) & 128) != 0)))
    return ossl_quic_listen(ssl);
  if (((ssl) != ((void *)0) && ((ssl)->method->ssl3_enc->enc_flags & 8) != 0))
    return ossl_dtls_listen(ssl);
  return 0;
}

c_fn SSL * SSL_new_domain(SSL_CTX * ctx, uint64_t flags) {
  if (!(((ctx)->method) == OSSL_QUIC_client_method() || ((ctx)->method) == OSSL_QUIC_client_thread_method() || ((ctx)->method) == OSSL_QUIC_server_method() || ((ctx)->method) == OSSL_QUIC_method()))
    return ((void *)0);
  return ossl_quic_new_domain(ctx, flags);
}

c_fn int ossl_adjust_domain_flags(uint64_t domain_flags, uint64_t * p_domain_flags) {
  if ((domain_flags & ~((1U << 0) | (1U << 1) | (1U << 2) | (1U << 3) | (1U << 4))) != 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8982, __func__), ERR_set_error)(20, (268 | (2 << 18L)), "unsupported domain flag requested");
    return 0;
  }
  if ((domain_flags & (1U << 2)) != 0)
    domain_flags |= (1U << 1);
  if ((domain_flags & ((1U << 1) | (1U << 0))) == 0)
    domain_flags |= (1U << 1);
  if ((domain_flags & (1U << 0)) != 0 && (domain_flags & (1U << 1)) != 0) {
    (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 8995, __func__), ERR_set_error)(20, (262 | (2 << 18L)), "mutually exclusive domain flags specified");
    return 0;
  }
  *p_domain_flags = domain_flags;
  return 1;
}

c_fn int SSL_CTX_set_domain_flags(SSL_CTX * ctx, uint64_t domain_flags) {
  if ((((ctx)->method) == OSSL_QUIC_client_method() || ((ctx)->method) == OSSL_QUIC_client_thread_method() || ((ctx)->method) == OSSL_QUIC_server_method() || ((ctx)->method) == OSSL_QUIC_method())) {
    if (!ossl_adjust_domain_flags(domain_flags, &domain_flags))
      return 0;
    ctx->domain_flags = domain_flags;
    return 1;
  }
  (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 9028, __func__), ERR_set_error)(20, (268 | (2 << 18L)), "domain flags unsupported on this kind of SSL_CTX");
  return 0;
}

c_fn int SSL_CTX_get_domain_flags(const SSL_CTX * ctx, uint64_t * domain_flags) {
  if ((((ctx)->method) == OSSL_QUIC_client_method() || ((ctx)->method) == OSSL_QUIC_client_thread_method() || ((ctx)->method) == OSSL_QUIC_server_method() || ((ctx)->method) == OSSL_QUIC_method())) {
    if (domain_flags != ((void *)0))
      *domain_flags = ctx->domain_flags;
    return 1;
  }
  (ERR_new(), ERR_set_debug("ssl/ssl_lib.c", 9044, __func__), ERR_set_error)(20, (268 | (2 << 18L)), "domain flags unsupported on this kind of SSL_CTX");
  return 0;
}

c_fn int SSL_get_domain_flags(const SSL * ssl, uint64_t * domain_flags) {
  if (((ssl) != ((void *)0) && ((((ssl)->type) & 128) != 0)))
    return ossl_quic_get_domain_flags(ssl, domain_flags);
  return 0;
}

c_fn int SSL_add_expected_rpk(SSL * s, EVP_PKEY * rpk) {
  unsigned char * data = ((void *)0);
  SSL_DANE * dane = SSL_get0_dane(s);
  int ret;
  if (dane == ((void *)0) || dane->dctx == ((void *)0))
    return 0;
  if ((ret = i2d_PUBKEY(rpk, &data)) <= 0)
    return 0;
  ret = SSL_dane_tlsa_add(s, 3, 1, 0, data, (size_t)ret) > 0;
  CRYPTO_free(data, "ssl/ssl_lib.c", 9075);
  return ret;
}

c_fn EVP_PKEY * SSL_get0_peer_rpk(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0) || sc->session == ((void *)0))
    return ((void *)0);
  return sc->session->peer_rpk;
}

c_fn int SSL_get_negotiated_client_cert_type(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return sc->ext.client_cert_type;
}

c_fn int SSL_get_negotiated_server_cert_type(const SSL * s) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return sc->ext.server_cert_type;
}

c_fn static int validate_cert_type(const unsigned char * val, size_t len) {
  size_t i;
  int saw_rpk = 0;
  int saw_x509 = 0;
  if (val == ((void *)0) && len == 0)
    return 1;
  if (val == ((void *)0) || len == 0)
    return 0;
  for (i = 0; i < len; i++) {
    switch (val[i]) {
    case 2:
      if (saw_rpk)
        return 0;
    saw_rpk = 1;
    break;
    case 0:
      if (saw_x509)
        return 0;
    saw_x509 = 1;
    break;
    case 1:
    case 3:
    default:
      return 0;
    }
  }
  return 1;
}

c_fn static int set_cert_type(unsigned char * * cert_type, size_t * cert_type_len, const unsigned char * val, size_t len) {
  unsigned char * tmp = ((void *)0);
  if (!validate_cert_type(val, len))
    return 0;
  if (val != ((void *)0) && (tmp = CRYPTO_memdup((val), len, "ssl/ssl_lib.c", 9151)) == ((void *)0))
    return 0;
  CRYPTO_free(*cert_type, "ssl/ssl_lib.c", 9154);
  *cert_type = tmp;
  *cert_type_len = len;
  return 1;
}

c_fn int SSL_set1_client_cert_type(SSL * s, const unsigned char * val, size_t len) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return set_cert_type(&sc->client_cert_type, &sc->client_cert_type_len, val, len);
}

c_fn int SSL_set1_server_cert_type(SSL * s, const unsigned char * val, size_t len) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return set_cert_type(&sc->server_cert_type, &sc->server_cert_type_len, val, len);
}

c_fn int SSL_CTX_set1_client_cert_type(SSL_CTX * ctx, const unsigned char * val, size_t len) {
  return set_cert_type(&ctx->client_cert_type, &ctx->client_cert_type_len, val, len);
}

c_fn int SSL_CTX_set1_server_cert_type(SSL_CTX * ctx, const unsigned char * val, size_t len) {
  return set_cert_type(&ctx->server_cert_type, &ctx->server_cert_type_len, val, len);
}

c_fn int SSL_get0_client_cert_type(const SSL * s, unsigned char * * t, size_t * len) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (t == ((void *)0) || len == ((void *)0) || sc == ((void *)0))
    return 0;
  *t = sc->client_cert_type;
  *len = sc->client_cert_type_len;
  return 1;
}

c_fn int SSL_get0_server_cert_type(const SSL * s, unsigned char * * t, size_t * len) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (t == ((void *)0) || len == ((void *)0) || sc == ((void *)0))
    return 0;
  *t = sc->server_cert_type;
  *len = sc->server_cert_type_len;
  return 1;
}

c_fn int SSL_CTX_get0_client_cert_type(const SSL_CTX * ctx, unsigned char * * t, size_t * len) {
  if (t == ((void *)0) || len == ((void *)0))
    return 0;
  *t = ctx->client_cert_type;
  *len = ctx->client_cert_type_len;
  return 1;
}

c_fn int SSL_CTX_get0_server_cert_type(const SSL_CTX * ctx, unsigned char * * t, size_t * len) {
  if (t == ((void *)0) || len == ((void *)0))
    return 0;
  *t = ctx->server_cert_type;
  *len = ctx->server_cert_type_len;
  return 1;
}

c_fn uint16_t ossl_grease_value(SSL_CONNECTION * s, int index) {
  uint16_t ret;
  if (index < 0 || index > 5)
    return 2570;
  if (!s->ext.grease_seeded) {
    if (RAND_bytes_ex(((s)->ssl.ctx)->libctx, s->ext.grease_seed, (sizeof((s->ext.grease_seed))), 0) <= 0)
      memset(s->ext.grease_seed, 66, (sizeof((s->ext.grease_seed))));
    s->ext.grease_seeded = 1;
  }
  ret = (s->ext.grease_seed[index] & 240) | 10;
  ret |= ret << 8;
  if (index == 3 && ret == ossl_grease_value(s, 2))
    ret ^= 4112;
  return ret;
}

c_tu_end sourceTU

end OpenSSL.Ssl.SslLib
