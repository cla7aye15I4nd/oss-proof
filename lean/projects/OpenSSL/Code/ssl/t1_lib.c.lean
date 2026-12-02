import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.T1Lib

open C99

c_tu_begin sourceTU "ssl/t1_lib.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __int32_t int32_t;

c_enum {
  _ISupper = ((0) < 8 ? ((1 << (0)) << 8) : ((1 << (0)) >> 8)),
  _ISlower = ((1) < 8 ? ((1 << (1)) << 8) : ((1 << (1)) >> 8)),
  _ISalpha = ((2) < 8 ? ((1 << (2)) << 8) : ((1 << (2)) >> 8)),
  _ISdigit = ((3) < 8 ? ((1 << (3)) << 8) : ((1 << (3)) >> 8)),
  _ISxdigit = ((4) < 8 ? ((1 << (4)) << 8) : ((1 << (4)) >> 8)),
  _ISspace = ((5) < 8 ? ((1 << (5)) << 8) : ((1 << (5)) >> 8)),
  _ISprint = ((6) < 8 ? ((1 << (6)) << 8) : ((1 << (6)) >> 8)),
  _ISgraph = ((7) < 8 ? ((1 << (7)) << 8) : ((1 << (7)) >> 8)),
  _ISblank = ((8) < 8 ? ((1 << (8)) << 8) : ((1 << (8)) >> 8)),
  _IScntrl = ((9) < 8 ? ((1 << (9)) << 8) : ((1 << (9)) >> 8)),
  _ISpunct = ((10) < 8 ? ((1 << (10)) << 8) : ((1 << (10)) >> 8)),
  _ISalnum = ((11) < 8 ? ((1 << (11)) << 8) : ((1 << (11)) >> 8))
};

c_pp "extern const unsigned short ** __ctype_b_loc(void) __attribute__((nothrow, const));"
c_proto extern const unsigned short * * __ctype_b_loc(void);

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

c_fwd struct stack_st_OPENSSL_CSTRING;

c_pp "__attribute__((unused))"
c_fn static inline const char * ossl_check_OPENSSL_CSTRING_type(const char * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OPENSSL_CSTRING_sk_type(struct stack_st_OPENSSL_CSTRING * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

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

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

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

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_proto int OPENSSL_strncasecmp(const char * s1, const char * s2, size_t n);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_realloc_array(void * addr, size_t num, size_t size, const char * file, int line);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto void BN_free(BIGNUM * a);

c_proto BIGNUM * BN_get_rfc2409_prime_1024(BIGNUM * bn);

c_proto BIGNUM * BN_get_rfc3526_prime_2048(BIGNUM * bn);

c_proto BIGNUM * BN_get_rfc3526_prime_3072(BIGNUM * bn);

c_proto BIGNUM * BN_get_rfc3526_prime_4096(BIGNUM * bn);

c_proto BIGNUM * BN_get_rfc3526_prime_8192(BIGNUM * bn);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2ln(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_txt2nid(const char * s);

c_proto int OBJ_ln2nid(const char * s);

c_proto int OBJ_sn2nid(const char * s);

c_proto int OBJ_create(const char * oid, const char * sn, const char * ln);

c_proto int OBJ_find_sigid_algs(int signid, int * pdig_nid, int * ppkey_nid);

c_proto int OBJ_add_sigid(int signid, int dig_id, int pkey_id);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_get_uint(const OSSL_PARAM * p, unsigned int * val);

c_proto void OSSL_PARAM_free(OSSL_PARAM * p);

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto int EVP_CIPHER_CTX_get_iv_length(const EVP_CIPHER_CTX * ctx);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_DecryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_DecryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_DecryptFinal(EVP_CIPHER_CTX * ctx, unsigned char * outm, int * outl);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_new(EVP_MAC * mac);

c_proto void EVP_MAC_CTX_free(EVP_MAC_CTX * ctx);

c_proto size_t EVP_MAC_CTX_get_mac_size(EVP_MAC_CTX * ctx);

c_proto int EVP_MAC_init(EVP_MAC_CTX * ctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto int EVP_MAC_update(EVP_MAC_CTX * ctx, const unsigned char * data, size_t datalen);

c_proto int EVP_MAC_final(EVP_MAC_CTX * ctx, unsigned char * out, size_t * outl, size_t outsize);

c_proto int EVP_PKEY_is_a(const EVP_PKEY * pkey, const char * name);

c_proto int EVP_PKEY_get_id(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_get_bits(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_get_security_bits(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_get_size(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_set_type(EVP_PKEY * pkey, int type);

c_proto EVP_PKEY * EVP_PKEY_new(void);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_digestsign_supports_digest(EVP_PKEY * pkey, OSSL_LIB_CTX * libctx, const char * name, const char * propq);

c_proto int EVP_PKEY_set1_encoded_public_key(EVP_PKEY * pkey, const unsigned char * pub, size_t publen);

c_proto EVP_KEYMGMT * EVP_KEYMGMT_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_KEYMGMT_free(EVP_KEYMGMT * keymgmt);

c_proto const OSSL_PROVIDER * EVP_KEYMGMT_get0_provider(const EVP_KEYMGMT * keymgmt);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_name(OSSL_LIB_CTX * libctx, const char * name, const char * propquery);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_fromdata_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_fromdata(EVP_PKEY_CTX * ctx, EVP_PKEY * * ppkey, int selection, OSSL_PARAM * param);

c_proto int EVP_PKEY_get_group_name(const EVP_PKEY * pkey, char * name, size_t name_sz, size_t * gname_len);

c_global extern const char *const OSSL_CAPABILITY_TLS_GROUP_alg;

c_global extern const char *const OSSL_CAPABILITY_TLS_GROUP_id;

c_global extern const char *const OSSL_CAPABILITY_TLS_GROUP_is_kem;

c_global extern const char *const OSSL_CAPABILITY_TLS_GROUP_max_dtls;

c_global extern const char *const OSSL_CAPABILITY_TLS_GROUP_max_tls;

c_global extern const char *const OSSL_CAPABILITY_TLS_GROUP_min_dtls;

c_global extern const char *const OSSL_CAPABILITY_TLS_GROUP_min_tls;

c_global extern const char *const OSSL_CAPABILITY_TLS_GROUP_name;

c_global extern const char *const OSSL_CAPABILITY_TLS_GROUP_name_internal;

c_global extern const char *const OSSL_CAPABILITY_TLS_GROUP_security_bits;

c_global extern const char *const OSSL_CAPABILITY_TLS_SIGALG_code_point;

c_global extern const char *const OSSL_CAPABILITY_TLS_SIGALG_hash_name;

c_global extern const char *const OSSL_CAPABILITY_TLS_SIGALG_hash_oid;

c_global extern const char *const OSSL_CAPABILITY_TLS_SIGALG_iana_name;

c_global extern const char *const OSSL_CAPABILITY_TLS_SIGALG_keytype;

c_global extern const char *const OSSL_CAPABILITY_TLS_SIGALG_keytype_oid;

c_global extern const char *const OSSL_CAPABILITY_TLS_SIGALG_max_dtls;

c_global extern const char *const OSSL_CAPABILITY_TLS_SIGALG_max_tls;

c_global extern const char *const OSSL_CAPABILITY_TLS_SIGALG_min_dtls;

c_global extern const char *const OSSL_CAPABILITY_TLS_SIGALG_min_tls;

c_global extern const char *const OSSL_CAPABILITY_TLS_SIGALG_name;

c_global extern const char *const OSSL_CAPABILITY_TLS_SIGALG_oid;

c_global extern const char *const OSSL_CAPABILITY_TLS_SIGALG_security_bits;

c_global extern const char *const OSSL_CAPABILITY_TLS_SIGALG_sig_name;

c_global extern const char *const OSSL_CAPABILITY_TLS_SIGALG_sig_oid;

c_global extern const char *const OSSL_MAC_PARAM_digest;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_g;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_p;

c_proto int CONF_parse_list(const char * list, int sep, int nospc, int (*list_cb)(const char *, int, void *), void * arg);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_fwd struct stack_st_X509_NAME;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_NAME_sk_type(const struct stack_st_X509_NAME * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_X509;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_X509_EXTENSION;

c_typedef struct stack_st_X509_EXTENSION X509_EXTENSIONS;

c_fwd struct stack_st_OCSP_RESPONSE;

c_proto int X509_self_signed(const X509 * cert, int verify_signature);

c_proto int X509_get_signature_info(const X509 * x, int * mdnid, int * pknid, int * secbits, uint32_t * flags);

c_proto int X509_get_signature_nid(const X509 * x);

c_proto const X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_proto int X509_chain_check_suiteb(int * perror_depth, const X509 * x, struct stack_st_X509 * chain, unsigned long flags);

c_proto int X509_NAME_cmp(const X509_NAME * a, const X509_NAME * b);

c_fwd struct stack_st_OCSP_RESPID;

c_proto int OSSL_PROVIDER_do_all(OSSL_LIB_CTX * ctx, int (*cb)(OSSL_PROVIDER *, void *), void * cbdata);

c_proto int OSSL_PROVIDER_get_capabilities(const OSSL_PROVIDER * prov, const char * capability, OSSL_CALLBACK * cb, void * arg);

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

c_proto int OSSL_PARAM_BLD_push_uint(OSSL_PARAM_BLD * bld, const char * key, unsigned int val);

c_proto int OSSL_PARAM_BLD_push_BN(OSSL_PARAM_BLD * bld, const char * key, const BIGNUM * bn);

c_fn static inline int is_ffdhe_group(const uint16_t group_id) {
  return group_id >= 256 && group_id <= 511;
}

c_fwd struct ssl_comp_st;

c_typedef struct ssl_comp_st SSL_COMP;

c_fwd struct stack_st_SSL_COMP;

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

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SSL_CIPHER_sk_type(const struct stack_st_SSL_CIPHER * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_typedef enum { TLS_ST_BEFORE, TLS_ST_OK, DTLS_ST_CR_HELLO_VERIFY_REQUEST, TLS_ST_CR_SRVR_HELLO, TLS_ST_CR_CERT, TLS_ST_CR_COMP_CERT, TLS_ST_CR_CERT_STATUS, TLS_ST_CR_KEY_EXCH, TLS_ST_CR_CERT_REQ, TLS_ST_CR_SRVR_DONE, TLS_ST_CR_SESSION_TICKET, TLS_ST_CR_CHANGE, TLS_ST_CR_FINISHED, TLS_ST_CW_CLNT_HELLO, TLS_ST_CW_CERT, TLS_ST_CW_COMP_CERT, TLS_ST_CW_KEY_EXCH, TLS_ST_CW_CERT_VRFY, TLS_ST_CW_CHANGE, TLS_ST_CW_NEXT_PROTO, TLS_ST_CW_FINISHED, TLS_ST_SW_HELLO_REQ, TLS_ST_SR_CLNT_HELLO, DTLS_ST_SW_HELLO_VERIFY_REQUEST, TLS_ST_SW_SRVR_HELLO, TLS_ST_SW_CERT, TLS_ST_SW_COMP_CERT, TLS_ST_SW_KEY_EXCH, TLS_ST_SW_CERT_REQ, TLS_ST_SW_SRVR_DONE, TLS_ST_SR_CERT, TLS_ST_SR_COMP_CERT, TLS_ST_SR_KEY_EXCH, TLS_ST_SR_CERT_VRFY, TLS_ST_SR_NEXT_PROTO, TLS_ST_SR_CHANGE, TLS_ST_SR_FINISHED, TLS_ST_SW_SESSION_TICKET, TLS_ST_SW_CERT_STATUS, TLS_ST_SW_CHANGE, TLS_ST_SW_FINISHED, TLS_ST_SW_ENCRYPTED_EXTENSIONS, TLS_ST_CR_ENCRYPTED_EXTENSIONS, TLS_ST_CR_CERT_VRFY, TLS_ST_SW_CERT_VRFY, TLS_ST_CR_HELLO_REQ, TLS_ST_SW_KEY_UPDATE, TLS_ST_CW_KEY_UPDATE, TLS_ST_SR_KEY_UPDATE, TLS_ST_CR_KEY_UPDATE, TLS_ST_EARLY_DATA, TLS_ST_PENDING_EARLY_DATA_END, TLS_ST_CW_END_OF_EARLY_DATA, TLS_ST_SR_END_OF_EARLY_DATA, TLS_ST_CR_ACK, TLS_ST_CW_ACK, TLS_ST_SR_ACK, TLS_ST_SW_ACK } OSSL_HANDSHAKE_STATE;

c_proto uint32_t SSL_CIPHER_get_id(const SSL_CIPHER * c);

c_proto void SSL_SESSION_free(SSL_SESSION * ses);

c_proto SSL_SESSION * d2i_SSL_SESSION_ex(SSL_SESSION * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq);

c_typedef int (*SSL_client_hello_cb_fn)(SSL *, int *, void *);

c_typedef int (*SSL_new_pending_conn_cb_fn)(SSL_CTX *, SSL *, void *);

c_proto long SSL_CTX_ctrl(SSL_CTX * ctx, int cmd, long larg, void * parg);

c_proto struct stack_st_SSL_CIPHER * SSL_get_ciphers(const SSL * s);

c_proto int SSL_version(const SSL * ssl);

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

c_fwd struct quic_engine_st;

c_typedef struct quic_engine_st QUIC_ENGINE;

c_fwd struct quic_obj_st;

c_typedef struct quic_obj_st QUIC_OBJ;

c_fwd struct ssl_connection_st;

c_proto struct ssl_connection_st * ossl_quic_obj_get0_handshake_layer(QUIC_OBJ * obj);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_clear_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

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

c_fn static inline int WPACKET_put_bytes__(WPACKET * pkt, uint64_t val, size_t bytes) {
  return WPACKET_put_bytes___int(pkt, val, bytes);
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
c_fn static inline OSSL_TIME ossl_ticks2time(uint64_t ticks) {
  OSSL_TIME r;
  r.t = ticks;
  return r;
}

c_typedef void (*ossl_msg_cb)(int, int, int, const void *, size_t, SSL *, void *);

c_proto int ossl_asprintf(char * * str, const char * format, ...);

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

c_proto size_t ssl_hmac_size(const SSL_HMAC * ctx);

c_proto int ssl_get_EC_curve_nid(const EVP_PKEY * pkey);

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

c_fn static inline int tls12_rpk_and_privkey(const SSL_CONNECTION * sc, int idx) {
  return ((sc->server && sc->ext.server_cert_type == 2) || (!sc->server && sc->ext.client_cert_type == 2)) && sc->cert->pkeys[idx].privatekey != ((void *)0) && sc->cert->pkeys[idx].x509 == ((void *)0);
}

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

c_fn static inline void tls1_get_peer_groups(SSL_CONNECTION * s, const uint16_t * * pgroups, size_t * pgroupslen) {
  *pgroups = s->ext.peer_supportedgroups;
  *pgroupslen = s->ext.peer_supportedgroups_len;
}

c_proto int ssl_cert_is_disabled(SSL_CTX * ctx, size_t idx);

c_proto int ssl_security(const SSL_CONNECTION * s, int op, int bits, int nid, void * other);

c_proto int ssl_ctx_security(const SSL_CTX * ctx, int op, int bits, int nid, void * other);

c_proto int ssl_get_security_level_bits(const SSL * s, const SSL_CTX * ctx, int * levelp);

c_proto int ssl_cert_lookup_by_nid(int nid, size_t * pidx, SSL_CTX * ctx);

c_proto const SSL_CERT_LOOKUP * ssl_cert_lookup_by_pkey(const EVP_PKEY * pk, size_t * pidx, SSL_CTX * ctx);

c_proto const SSL_CERT_LOOKUP * ssl_cert_lookup_by_idx(size_t idx, SSL_CTX * ctx);

c_proto int ssl3_new(SSL * s);

c_proto void ssl3_free(SSL * s);

c_proto int ssl3_clear(SSL * s);

c_proto int ssl3_set_handshake_header(SSL_CONNECTION * s, WPACKET * pkt, int htype);

c_proto int tls_close_construct_packet(SSL_CONNECTION * s, WPACKET * pkt, int htype);

c_proto int ssl3_handshake_write(SSL_CONNECTION * s);

c_proto int ssl_version_cmp(const SSL_CONNECTION * s, int versiona, int versionb);

c_proto int ssl_get_min_max_version(const SSL_CONNECTION * s, int * min_version, int * max_version, int * real_max);

c_proto int tls1_change_cipher_state(SSL_CONNECTION * s, int which);

c_proto int tls1_setup_key_block(SSL_CONNECTION * s);

c_proto size_t tls1_final_finish_mac(SSL_CONNECTION * s, const char * str, size_t slen, unsigned char * p);

c_proto int tls1_generate_master_secret(SSL_CONNECTION * s, unsigned char * out, unsigned char * p, size_t len, size_t * secret_size);

c_proto int tls13_setup_key_block(SSL_CONNECTION * s);

c_proto size_t tls13_final_finish_mac(SSL_CONNECTION * s, const char * str, size_t slen, unsigned char * p);

c_proto int tls13_change_cipher_state(SSL_CONNECTION * s, int which);

c_proto int tls13_generate_master_secret(SSL_CONNECTION * s, unsigned char * out, unsigned char * prev, size_t prevlen, size_t * secret_size);

c_proto int tls1_export_keying_material(SSL_CONNECTION * s, unsigned char * out, size_t olen, const char * label, size_t llen, const unsigned char * p, size_t plen, int use_context);

c_proto int tls13_export_keying_material(SSL_CONNECTION * s, unsigned char * out, size_t olen, const char * label, size_t llen, const unsigned char * context, size_t contextlen, int use_context);

c_proto int tls1_alert_code(int code);

c_proto int tls13_alert_code(int code);

c_proto const TLS_GROUP_INFO * tls1_group_id_lookup(SSL_CTX * ctx, uint16_t curve_id);

c_proto int tls1_group_id2nid(uint16_t group_id, int include_unknown);

c_proto uint16_t tls1_nid2group_id(int nid);

c_proto int tls1_check_group_id(SSL_CONNECTION * s, uint16_t group_id, int check_own_curves);

c_proto uint16_t tls1_shared_group(SSL_CONNECTION * s, int nmatch, int groups);

c_proto int tls_group_allowed(SSL_CONNECTION * s, uint16_t curve, int op);

c_proto void tls1_get_supported_groups(SSL_CONNECTION * s, const uint16_t * * pgroups, size_t * pgroupslen);

c_proto SSL_TICKET_STATUS tls_decrypt_ticket(SSL_CONNECTION * s, const unsigned char * etick, size_t eticklen, const unsigned char * sess_id, size_t sesslen, SSL_SESSION * * psess);

c_proto int tls_use_ticket(SSL_CONNECTION * s);

c_proto void ssl_set_sig_mask(uint32_t * pmask_a, SSL_CONNECTION * s, int op);

c_proto int tls1_set_raw_sigalgs(CERT * c, const uint16_t * psigs, size_t salglen, int client);

c_proto int tls1_check_chain(SSL_CONNECTION * s, X509 * x, EVP_PKEY * pk, struct stack_st_X509 * chain, int idx);

c_proto int ssl_security_cert(SSL_CONNECTION * s, SSL_CTX * ctx, X509 * x, int is_ee);

c_proto int tls1_save_u16(PACKET * pkt, uint16_t * * pdest, size_t * pdestlen, size_t maxnum);

c_proto int tls1_process_sigalgs(SSL_CONNECTION * s);

c_proto int tls1_lookup_md(SSL_CTX * ctx, const SIGALG_LOOKUP * lu, const EVP_MD * * pmd);

c_proto size_t tls12_get_psigalgs(SSL_CONNECTION * s, int sent, const uint16_t * * psigs);

c_proto int ssl_cipher_disabled(const SSL_CONNECTION * s, const SSL_CIPHER * c, int op);

c_proto const EVP_MD * ssl_md(SSL_CTX * ctx, int idx);

c_proto int ssl_get_md_idx(int md_nid);

c_proto SSL_HMAC * ssl_hmac_old_construct(SSL_HMAC * ret);

c_proto void ssl_hmac_old_destruct(SSL_HMAC * ctx);

c_proto int ssl_hmac_old_init(SSL_HMAC * ctx, void * key, size_t len, char * md);

c_proto int ssl_hmac_old_update(SSL_HMAC * ctx, const unsigned char * data, size_t len);

c_proto int ssl_hmac_old_final(SSL_HMAC * ctx, unsigned char * md, size_t * len);

c_proto size_t ssl_hmac_old_size(const SSL_HMAC * ctx);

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

c_struct tls_group_params_st {
  OSSL_PARAM * alg;
  OSSL_PARAM * id;
  OSSL_PARAM * internal;
  OSSL_PARAM * is_kem;
  OSSL_PARAM * max_dtls;
  OSSL_PARAM * max_tls;
  OSSL_PARAM * min_dtls;
  OSSL_PARAM * min_tls;
  OSSL_PARAM * name;
  OSSL_PARAM * secbits;
};

c_pp "__attribute__((unused))"
c_fn static int tls_group_params_decoder(const OSSL_PARAM * p, struct tls_group_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CAPABILITY_TLS_GROUP_alg ? 2103 : s == OSSL_CAPABILITY_TLS_GROUP_id ? 2494 : s == OSSL_CAPABILITY_TLS_GROUP_is_kem ? 1254 : s == OSSL_CAPABILITY_TLS_GROUP_max_dtls ? 2507 : s == OSSL_CAPABILITY_TLS_GROUP_max_tls ? 2792 : s == OSSL_CAPABILITY_TLS_GROUP_min_dtls ? 2520 : s == OSSL_CAPABILITY_TLS_GROUP_min_tls ? 2804 : s == OSSL_CAPABILITY_TLS_GROUP_name ? 1833 : s == OSSL_CAPABILITY_TLS_GROUP_name_internal ? 76 : s == OSSL_CAPABILITY_TLS_GROUP_security_bits ? 844 : -1) {
        default:
          break;
        case 2103:
          goto ossl_capability_tls_group_alg;
        case 2494:
          goto ossl_capability_tls_group_id;
        case 1254:
          goto ossl_capability_tls_group_is_kem;
        case 2507:
          goto ossl_capability_tls_group_max_dtls;
        case 2792:
          goto ossl_capability_tls_group_max_tls;
        case 2520:
          goto ossl_capability_tls_group_min_dtls;
        case 2804:
          goto ossl_capability_tls_group_min_tls;
        case 1833:
          goto ossl_capability_tls_group_name;
        case 76:
          goto ossl_capability_tls_group_name_internal;
        case 844:
          goto ossl_capability_tls_group_security_bits;
        }
      switch (s[0]) {
      default:
        break;
      case 't':
        switch (s[1]) {
        default:
          break;
        case 'l':
          switch (s[2]) {
          default:
            break;
          case 's':
            switch (s[3]) {
            default:
              break;
            case '-':
              switch (s[4]) {
              default:
                break;
              case 'g':
                switch (s[5]) {
                default:
                  break;
                case 'r':
                  switch (s[6]) {
                  default:
                    break;
                  case 'o':
                    switch (s[7]) {
                    default:
                      break;
                    case 'u':
                      switch (s[8]) {
                      default:
                        break;
                      case 'p':
                        switch (s[9]) {
                        default:
                          break;
                        case '-':
                          switch (s[10]) {
                          default:
                            break;
                          case 'a':
                            if (__builtin_expect(!!(strcmp("lg", s + 11) == 0), 1)) {
                              ossl_capability_tls_group_alg:
                              if (__builtin_expect(!!(r->alg != ((void *)0)), 0)) {
                                continue;
                              }
                              r->alg = (OSSL_PARAM *)p;
                            }
                          break;
                          case 'i':
                            switch (s[11]) {
                            default:
                              break;
                            case 'd':
                              switch (s[12]) {
                              default:
                                break;
                              case '\x00':
                                ossl_capability_tls_group_id:
                                if (__builtin_expect(!!(r->id != ((void *)0)), 0)) {
                                  continue;
                                }
                              r->id = (OSSL_PARAM *)p;
                              }
                            break;
                            case 's':
                              if (__builtin_expect(!!(strcmp("-kem", s + 12) == 0), 1)) {
                                ossl_capability_tls_group_is_kem:
                                if (__builtin_expect(!!(r->is_kem != ((void *)0)), 0)) {
                                  continue;
                                }
                                r->is_kem = (OSSL_PARAM *)p;
                              }
                            }
                          break;
                          case 'n':
                            switch (s[11]) {
                            default:
                              break;
                            case 'a':
                              switch (s[12]) {
                              default:
                                break;
                              case 'm':
                                switch (s[13]) {
                                default:
                                  break;
                                case 'e':
                                  switch (s[14]) {
                                  default:
                                    break;
                                  case '-':
                                    if (__builtin_expect(!!(strcmp("internal", s + 15) == 0), 1)) {
                                      ossl_capability_tls_group_name_internal:
                                      if (__builtin_expect(!!(r->internal != ((void *)0)), 0)) {
                                        continue;
                                      }
                                      r->internal = (OSSL_PARAM *)p;
                                    }
                                  break;
                                  case '\x00':
                                    ossl_capability_tls_group_name:
                                    if (__builtin_expect(!!(r->name != ((void *)0)), 0)) {
                                      continue;
                                    }
                                  r->name = (OSSL_PARAM *)p;
                                  }
                                }
                              }
                            }
                          break;
                          case 's':
                            if (__builtin_expect(!!(strcmp("ec-bits", s + 11) == 0), 1)) {
                              ossl_capability_tls_group_security_bits:
                              if (__builtin_expect(!!(r->secbits != ((void *)0)), 0)) {
                                continue;
                              }
                              r->secbits = (OSSL_PARAM *)p;
                            }
                          }
                        }
                      }
                    }
                  }
                }
              break;
              case 'm':
                switch (s[5]) {
                default:
                  break;
                case 'a':
                  switch (s[6]) {
                  default:
                    break;
                  case 'x':
                    switch (s[7]) {
                    default:
                      break;
                    case '-':
                      switch (s[8]) {
                      default:
                        break;
                      case 'd':
                        if (__builtin_expect(!!(strcmp("tls", s + 9) == 0), 1)) {
                          ossl_capability_tls_group_max_dtls:
                          if (__builtin_expect(!!(r->max_dtls != ((void *)0)), 0)) {
                            continue;
                          }
                          r->max_dtls = (OSSL_PARAM *)p;
                        }
                      break;
                      case 't':
                        if (__builtin_expect(!!(strcmp("ls", s + 9) == 0), 1)) {
                          ossl_capability_tls_group_max_tls:
                          if (__builtin_expect(!!(r->max_tls != ((void *)0)), 0)) {
                            continue;
                          }
                          r->max_tls = (OSSL_PARAM *)p;
                        }
                      }
                    }
                  }
                break;
                case 'i':
                  switch (s[6]) {
                  default:
                    break;
                  case 'n':
                    switch (s[7]) {
                    default:
                      break;
                    case '-':
                      switch (s[8]) {
                      default:
                        break;
                      case 'd':
                        if (__builtin_expect(!!(strcmp("tls", s + 9) == 0), 1)) {
                          ossl_capability_tls_group_min_dtls:
                          if (__builtin_expect(!!(r->min_dtls != ((void *)0)), 0)) {
                            continue;
                          }
                          r->min_dtls = (OSSL_PARAM *)p;
                        }
                      break;
                      case 't':
                        if (__builtin_expect(!!(strcmp("ls", s + 9) == 0), 1)) {
                          ossl_capability_tls_group_min_tls:
                          if (__builtin_expect(!!(r->min_tls != ((void *)0)), 0)) {
                            continue;
                          }
                          r->min_tls = (OSSL_PARAM *)p;
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  return 1;
}

c_struct tls_sigalg_params_st {
  OSSL_PARAM * code_point;
  OSSL_PARAM * hash_name;
  OSSL_PARAM * hash_oid;
  OSSL_PARAM * iana_name;
  OSSL_PARAM * keytype;
  OSSL_PARAM * keytype_oid;
  OSSL_PARAM * max_dtls;
  OSSL_PARAM * max_tls;
  OSSL_PARAM * min_dtls;
  OSSL_PARAM * min_tls;
  OSSL_PARAM * name;
  OSSL_PARAM * oid;
  OSSL_PARAM * secbits;
  OSSL_PARAM * sig_name;
  OSSL_PARAM * sig_oid;
};

c_pp "__attribute__((unused))"
c_fn static int tls_sigalg_params_decoder(const OSSL_PARAM * p, struct tls_sigalg_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CAPABILITY_TLS_SIGALG_code_point ? 239 : s == OSSL_CAPABILITY_TLS_SIGALG_hash_name ? 437 : s == OSSL_CAPABILITY_TLS_SIGALG_hash_oid ? 646 : s == OSSL_CAPABILITY_TLS_SIGALG_iana_name ? 458 : s == OSSL_CAPABILITY_TLS_SIGALG_keytype ? 863 : s == OSSL_CAPABILITY_TLS_SIGALG_keytype_oid ? 147 : s == OSSL_CAPABILITY_TLS_SIGALG_max_dtls ? 2507 : s == OSSL_CAPABILITY_TLS_SIGALG_max_tls ? 2792 : s == OSSL_CAPABILITY_TLS_SIGALG_min_dtls ? 2520 : s == OSSL_CAPABILITY_TLS_SIGALG_min_tls ? 2804 : s == OSSL_CAPABILITY_TLS_SIGALG_name ? 1610 : s == OSSL_CAPABILITY_TLS_SIGALG_oid ? 1848 : s == OSSL_CAPABILITY_TLS_SIGALG_security_bits ? 666 : s == OSSL_CAPABILITY_TLS_SIGALG_sig_name ? 686 : s == OSSL_CAPABILITY_TLS_SIGALG_sig_oid ? 882 : -1) {
        default:
          break;
        case 239:
          goto ossl_capability_tls_sigalg_code_point;
        case 437:
          goto ossl_capability_tls_sigalg_hash_name;
        case 646:
          goto ossl_capability_tls_sigalg_hash_oid;
        case 458:
          goto ossl_capability_tls_sigalg_iana_name;
        case 863:
          goto ossl_capability_tls_sigalg_keytype;
        case 147:
          goto ossl_capability_tls_sigalg_keytype_oid;
        case 2507:
          goto ossl_capability_tls_sigalg_max_dtls;
        case 2792:
          goto ossl_capability_tls_sigalg_max_tls;
        case 2520:
          goto ossl_capability_tls_sigalg_min_dtls;
        case 2804:
          goto ossl_capability_tls_sigalg_min_tls;
        case 1610:
          goto ossl_capability_tls_sigalg_name;
        case 1848:
          goto ossl_capability_tls_sigalg_oid;
        case 666:
          goto ossl_capability_tls_sigalg_security_bits;
        case 686:
          goto ossl_capability_tls_sigalg_sig_name;
        case 882:
          goto ossl_capability_tls_sigalg_sig_oid;
        }
      switch (s[0]) {
      default:
        break;
      case 't':
        switch (s[1]) {
        default:
          break;
        case 'l':
          switch (s[2]) {
          default:
            break;
          case 's':
            switch (s[3]) {
            default:
              break;
            case '-':
              switch (s[4]) {
              default:
                break;
              case 'm':
                switch (s[5]) {
                default:
                  break;
                case 'a':
                  switch (s[6]) {
                  default:
                    break;
                  case 'x':
                    switch (s[7]) {
                    default:
                      break;
                    case '-':
                      switch (s[8]) {
                      default:
                        break;
                      case 'd':
                        if (__builtin_expect(!!(strcmp("tls", s + 9) == 0), 1)) {
                          ossl_capability_tls_sigalg_max_dtls:
                          if (__builtin_expect(!!(r->max_dtls != ((void *)0)), 0)) {
                            continue;
                          }
                          r->max_dtls = (OSSL_PARAM *)p;
                        }
                      break;
                      case 't':
                        if (__builtin_expect(!!(strcmp("ls", s + 9) == 0), 1)) {
                          ossl_capability_tls_sigalg_max_tls:
                          if (__builtin_expect(!!(r->max_tls != ((void *)0)), 0)) {
                            continue;
                          }
                          r->max_tls = (OSSL_PARAM *)p;
                        }
                      }
                    }
                  }
                break;
                case 'i':
                  switch (s[6]) {
                  default:
                    break;
                  case 'n':
                    switch (s[7]) {
                    default:
                      break;
                    case '-':
                      switch (s[8]) {
                      default:
                        break;
                      case 'd':
                        if (__builtin_expect(!!(strcmp("tls", s + 9) == 0), 1)) {
                          ossl_capability_tls_sigalg_min_dtls:
                          if (__builtin_expect(!!(r->min_dtls != ((void *)0)), 0)) {
                            continue;
                          }
                          r->min_dtls = (OSSL_PARAM *)p;
                        }
                      break;
                      case 't':
                        if (__builtin_expect(!!(strcmp("ls", s + 9) == 0), 1)) {
                          ossl_capability_tls_sigalg_min_tls:
                          if (__builtin_expect(!!(r->min_tls != ((void *)0)), 0)) {
                            continue;
                          }
                          r->min_tls = (OSSL_PARAM *)p;
                        }
                      }
                    }
                  }
                }
              break;
              case 's':
                switch (s[5]) {
                default:
                  break;
                case 'i':
                  switch (s[6]) {
                  default:
                    break;
                  case 'g':
                    switch (s[7]) {
                    default:
                      break;
                    case 'a':
                      switch (s[8]) {
                      default:
                        break;
                      case 'l':
                        switch (s[9]) {
                        default:
                          break;
                        case 'g':
                          switch (s[10]) {
                          default:
                            break;
                          case '-':
                            switch (s[11]) {
                            default:
                              break;
                            case 'c':
                              if (__builtin_expect(!!(strcmp("ode-point", s + 12) == 0), 1)) {
                                ossl_capability_tls_sigalg_code_point:
                                if (__builtin_expect(!!(r->code_point != ((void *)0)), 0)) {
                                  continue;
                                }
                                r->code_point = (OSSL_PARAM *)p;
                              }
                            break;
                            case 'h':
                              switch (s[12]) {
                              default:
                                break;
                              case 'a':
                                switch (s[13]) {
                                default:
                                  break;
                                case 's':
                                  switch (s[14]) {
                                  default:
                                    break;
                                  case 'h':
                                    switch (s[15]) {
                                    default:
                                      break;
                                    case '-':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case 'n':
                                        if (__builtin_expect(!!(strcmp("ame", s + 17) == 0), 1)) {
                                          ossl_capability_tls_sigalg_hash_name:
                                          if (__builtin_expect(!!(r->hash_name != ((void *)0)), 0)) {
                                            continue;
                                          }
                                          r->hash_name = (OSSL_PARAM *)p;
                                        }
                                      break;
                                      case 'o':
                                        if (__builtin_expect(!!(strcmp("id", s + 17) == 0), 1)) {
                                          ossl_capability_tls_sigalg_hash_oid:
                                          if (__builtin_expect(!!(r->hash_oid != ((void *)0)), 0)) {
                                            continue;
                                          }
                                          r->hash_oid = (OSSL_PARAM *)p;
                                        }
                                      }
                                    }
                                  }
                                }
                              }
                            break;
                            case 'i':
                              if (__builtin_expect(!!(strcmp("ana-name", s + 12) == 0), 1)) {
                                ossl_capability_tls_sigalg_iana_name:
                                if (__builtin_expect(!!(r->iana_name != ((void *)0)), 0)) {
                                  continue;
                                }
                                r->iana_name = (OSSL_PARAM *)p;
                              }
                            break;
                            case 'k':
                              switch (s[12]) {
                              default:
                                break;
                              case 'e':
                                switch (s[13]) {
                                default:
                                  break;
                                case 'y':
                                  switch (s[14]) {
                                  default:
                                    break;
                                  case 't':
                                    switch (s[15]) {
                                    default:
                                      break;
                                    case 'y':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case 'p':
                                        switch (s[17]) {
                                        default:
                                          break;
                                        case 'e':
                                          switch (s[18]) {
                                          default:
                                            break;
                                          case '-':
                                            if (__builtin_expect(!!(strcmp("oid", s + 19) == 0), 1)) {
                                              ossl_capability_tls_sigalg_keytype_oid:
                                              if (__builtin_expect(!!(r->keytype_oid != ((void *)0)), 0)) {
                                                continue;
                                              }
                                              r->keytype_oid = (OSSL_PARAM *)p;
                                            }
                                          break;
                                          case '\x00':
                                            ossl_capability_tls_sigalg_keytype:
                                            if (__builtin_expect(!!(r->keytype != ((void *)0)), 0)) {
                                              continue;
                                            }
                                          r->keytype = (OSSL_PARAM *)p;
                                          }
                                        }
                                      }
                                    }
                                  }
                                }
                              }
                            break;
                            case 'n':
                              if (__builtin_expect(!!(strcmp("ame", s + 12) == 0), 1)) {
                                ossl_capability_tls_sigalg_name:
                                if (__builtin_expect(!!(r->name != ((void *)0)), 0)) {
                                  continue;
                                }
                                r->name = (OSSL_PARAM *)p;
                              }
                            break;
                            case 'o':
                              if (__builtin_expect(!!(strcmp("id", s + 12) == 0), 1)) {
                                ossl_capability_tls_sigalg_oid:
                                if (__builtin_expect(!!(r->oid != ((void *)0)), 0)) {
                                  continue;
                                }
                                r->oid = (OSSL_PARAM *)p;
                              }
                            break;
                            case 's':
                              switch (s[12]) {
                              default:
                                break;
                              case 'e':
                                if (__builtin_expect(!!(strcmp("c-bits", s + 13) == 0), 1)) {
                                  ossl_capability_tls_sigalg_security_bits:
                                  if (__builtin_expect(!!(r->secbits != ((void *)0)), 0)) {
                                    continue;
                                  }
                                  r->secbits = (OSSL_PARAM *)p;
                                }
                              break;
                              case 'i':
                                switch (s[13]) {
                                default:
                                  break;
                                case 'g':
                                  switch (s[14]) {
                                  default:
                                    break;
                                  case '-':
                                    switch (s[15]) {
                                    default:
                                      break;
                                    case 'n':
                                      if (__builtin_expect(!!(strcmp("ame", s + 16) == 0), 1)) {
                                        ossl_capability_tls_sigalg_sig_name:
                                        if (__builtin_expect(!!(r->sig_name != ((void *)0)), 0)) {
                                          continue;
                                        }
                                        r->sig_name = (OSSL_PARAM *)p;
                                      }
                                    break;
                                    case 'o':
                                      if (__builtin_expect(!!(strcmp("id", s + 16) == 0), 1)) {
                                        ossl_capability_tls_sigalg_sig_oid:
                                        if (__builtin_expect(!!(r->sig_oid != ((void *)0)), 0)) {
                                          continue;
                                        }
                                        r->sig_oid = (OSSL_PARAM *)p;
                                      }
                                    }
                                  }
                                }
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  return 1;
}

c_proto static const SIGALG_LOOKUP * find_sig_alg(SSL_CONNECTION * s, X509 * x, EVP_PKEY * pkey);

c_proto static int tls12_sigalg_allowed(const SSL_CONNECTION * s, int op, const SIGALG_LOOKUP * lu);

c_global const SSL3_ENC_METHOD TLSv1_enc_data = {
  tls1_setup_key_block, tls1_generate_master_secret, tls1_change_cipher_state, tls1_final_finish_mac, "client finished", 15, "server finished", 15,
  tls1_alert_code, tls1_export_keying_material, 0, ssl3_set_handshake_header, tls_close_construct_packet, ssl3_handshake_write
};

c_global const SSL3_ENC_METHOD TLSv1_1_enc_data = {
  tls1_setup_key_block, tls1_generate_master_secret, tls1_change_cipher_state, tls1_final_finish_mac, "client finished", 15, "server finished", 15,
  tls1_alert_code, tls1_export_keying_material, 0, ssl3_set_handshake_header, tls_close_construct_packet, ssl3_handshake_write
};

c_global const SSL3_ENC_METHOD TLSv1_2_enc_data = {
  tls1_setup_key_block, tls1_generate_master_secret, tls1_change_cipher_state, tls1_final_finish_mac, "client finished", 15, "server finished", 15,
  tls1_alert_code, tls1_export_keying_material, 2 | 4 | 16, ssl3_set_handshake_header, tls_close_construct_packet, ssl3_handshake_write
};

c_global const SSL3_ENC_METHOD TLSv1_3_enc_data = {
  tls13_setup_key_block, tls13_generate_master_secret, tls13_change_cipher_state, tls13_final_finish_mac, "client finished", 15, "server finished", 15,
  tls13_alert_code, tls13_export_keying_material, 2 | 4, ssl3_set_handshake_header, tls_close_construct_packet, ssl3_handshake_write
};

c_fn OSSL_TIME tls1_default_timeout(void) {
  return ossl_ticks2time((60 * 60 * 2) * ((uint64_t)1000000000));
}

c_fn int tls1_new(SSL * s) {
  if (!ssl3_new(s))
    return 0;
  if (!s->method->ssl_clear(s))
    return 0;
  return 1;
}

c_fn void tls1_free(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return;
  CRYPTO_free(sc->ext.session_ticket, "ssl/t1_lib.c", 125);
  ssl3_free(s);
}

c_fn int tls1_clear(SSL * s) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (!ssl3_clear(s))
    return 0;
  if (s->method->version == 65536)
    sc->version = 772;
  else
    sc->version = s->method->version;
  return 1;
}

c_struct c2lean_anon_1 {
  int nid;
  uint16_t group_id;
};

c_global static const struct c2lean_anon_1 nid_to_group[45] = {
  { 721, 1 }, { 722, 2 }, { 723, 3 }, { 724, 4 }, { 725, 5 }, { 726, 6 }, { 727, 7 }, { 728, 8 },
  { 729, 9 }, { 730, 10 }, { 731, 11 }, { 732, 12 }, { 733, 13 }, { 734, 14 }, { 708, 15 }, { 709, 16 },
  { 710, 17 }, { 711, 18 }, { 409, 19 }, { 712, 20 }, { 713, 21 }, { 714, 22 }, { 415, 23 }, { 715, 24 },
  { 716, 25 }, { 927, 26 }, { 931, 27 }, { 933, 28 }, { 1034, 29 }, { 1035, 30 }, { 1285, 31 }, { 1286, 32 },
  { 1287, 33 }, { 1148, 34 }, { 1184, 35 }, { 1185, 36 }, { 1186, 37 }, { 998, 38 }, { 999, 39 }, { 1149, 40 },
  { 1126, 256 }, { 1127, 257 }, { 1128, 258 }, { 1129, 259 }, { 1130, 260 }
};

c_global static const unsigned char ecformats_default[1] = { 0 };

c_global static const unsigned char ecformats_all[3] = { 0, 1, 2 };

c_global static const uint16_t suiteb_curves[2] = { 23, 24 };

c_global static const size_t suiteb_tuples_both[1] = { ((sizeof((suiteb_curves))) / (sizeof(((suiteb_curves)[0])))) };

c_global static const size_t suiteb_tuples_one[1] = { 1 };

c_struct provider_ctx_data_st {
  SSL_CTX * ctx;
  OSSL_PROVIDER * provider;
};

c_proto static int add_provider_groups(const OSSL_PARAM * arg0, void * arg1);

c_fn static int add_provider_groups(const OSSL_PARAM * params, void * data) {
  struct provider_ctx_data_st * pgd = data;
  struct tls_group_params_st prms;
  SSL_CTX * ctx = pgd->ctx;
  const OSSL_PARAM * p;
  TLS_GROUP_INFO * ginf = ((void *)0);
  EVP_KEYMGMT * keymgmt;
  unsigned int gid;
  unsigned int is_kem = 0;
  int ret = 0;
  if (!tls_group_params_decoder(params, &prms))
    return 0;
  if (ctx->group_list_max_len == ctx->group_list_len) {
    TLS_GROUP_INFO * tmp = ((void *)0);
    if (ctx->group_list_max_len == 0)
      tmp = CRYPTO_malloc_array(10, (sizeof(TLS_GROUP_INFO)), "ssl/t1_lib.c", 262);
    else
      tmp = CRYPTO_realloc_array(ctx->group_list, ctx->group_list_max_len + 10, (sizeof(TLS_GROUP_INFO)), "ssl/t1_lib.c", 267);
    if (tmp == ((void *)0))
      return 0;
    ctx->group_list = tmp;
    memset(tmp + ctx->group_list_max_len, 0, (sizeof(TLS_GROUP_INFO)) * 10);
    ctx->group_list_max_len += 10;
  }
  ginf = &ctx->group_list[ctx->group_list_len];
  p = prms.name;
  if (p == ((void *)0) || p->data_type != 4) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 281, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ginf->tlsname = CRYPTO_strdup(p->data, "ssl/t1_lib.c", 284);
  if (ginf->tlsname == ((void *)0))
    goto err;
  p = prms.internal;
  if (p == ((void *)0) || p->data_type != 4) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 290, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ginf->realname = CRYPTO_strdup(p->data, "ssl/t1_lib.c", 293);
  if (ginf->realname == ((void *)0))
    goto err;
  p = prms.id;
  if (p == ((void *)0) || !OSSL_PARAM_get_uint(p, &gid) || gid > (65535)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 299, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ginf->group_id = (uint16_t)gid;
  p = prms.alg;
  if (p == ((void *)0) || p->data_type != 4) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 306, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ginf->algorithm = CRYPTO_strdup(p->data, "ssl/t1_lib.c", 309);
  if (ginf->algorithm == ((void *)0))
    goto err;
  p = prms.secbits;
  if (p == ((void *)0) || !OSSL_PARAM_get_uint(p, &ginf->secbits)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 315, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  p = prms.is_kem;
  if (p != ((void *)0) && (!OSSL_PARAM_get_uint(p, &is_kem) || is_kem > 1)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 321, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ginf->is_kem = 1 & is_kem;
  p = prms.min_tls;
  if (p == ((void *)0) || !OSSL_PARAM_get_int(p, &ginf->mintls)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 328, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  p = prms.max_tls;
  if (p == ((void *)0) || !OSSL_PARAM_get_int(p, &ginf->maxtls)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 334, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  p = prms.min_dtls;
  if (p == ((void *)0) || !OSSL_PARAM_get_int(p, &ginf->mindtls)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 340, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  p = prms.max_dtls;
  if (p == ((void *)0) || !OSSL_PARAM_get_int(p, &ginf->maxdtls)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 346, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (ginf->group_id >= 256 && ginf->group_id <= 260) {
    if (ginf->mintls > 771)
      ginf->mintls = 769;
    if (((((ginf->mindtls) == 256) ? 65280 : (ginf->mindtls)) < (((65277) == 256) ? 65280 : (65277))))
      ginf->mindtls = 65279;
  }
  ret = 1;
  ERR_set_mark();
  keymgmt = EVP_KEYMGMT_fetch(ctx->libctx, ginf->algorithm, ctx->propq);
  if (keymgmt != ((void *)0)) {
    ctx->group_list_len++;
    ginf = ((void *)0);
    EVP_KEYMGMT_free(keymgmt);
  }
  ERR_pop_to_mark();
  err:
  if (ginf != ((void *)0)) {
    CRYPTO_free(ginf->tlsname, "ssl/t1_lib.c", 376);
    CRYPTO_free(ginf->realname, "ssl/t1_lib.c", 377);
    CRYPTO_free(ginf->algorithm, "ssl/t1_lib.c", 378);
    ginf->algorithm = ginf->tlsname = ginf->realname = ((void *)0);
  }
  return ret;
}

c_fn static int discover_provider_groups(OSSL_PROVIDER * provider, void * vctx) {
  struct provider_ctx_data_st pgd;
  pgd.ctx = vctx;
  pgd.provider = provider;
  return OSSL_PROVIDER_get_capabilities(provider, "TLS-GROUP", add_provider_groups, &pgd);
}

c_fn int ssl_load_groups(SSL_CTX * ctx) {
  if (!OSSL_PROVIDER_do_all(ctx->libctx, discover_provider_groups, ctx))
    return 0;
  return SSL_CTX_ctrl(ctx, 92, 0, (char *)("?*X25519MLKEM768:?SecP256r1MLKEM768:?curveSM2MLKEM768 / ?*X25519:?secp256r1 / ?X448:?secp384r1:?secp521r1 / ?curveSM2 / ?ffdhe2048:?ffdhe3072"));
}

c_fn static const char * inferred_keytype(const TLS_SIGALG_INFO * sinf) {
  return (sinf->keytype != ((void *)0) ? sinf->keytype : (sinf->sig_name != ((void *)0) ? sinf->sig_name : sinf->sigalg_name));
}

c_proto static int add_provider_sigalgs(const OSSL_PARAM * arg0, void * arg1);

c_fn static int add_provider_sigalgs(const OSSL_PARAM * params, void * data) {
  struct provider_ctx_data_st * pgd = data;
  struct tls_sigalg_params_st prms;
  SSL_CTX * ctx = pgd->ctx;
  OSSL_PROVIDER * provider = pgd->provider;
  const OSSL_PARAM * p;
  TLS_SIGALG_INFO * sinf = ((void *)0);
  EVP_KEYMGMT * keymgmt;
  const char * keytype;
  unsigned int code_point = 0;
  int ret = 0;
  if (!tls_sigalg_params_decoder(params, &prms))
    return 0;
  if (ctx->sigalg_list_max_len == ctx->sigalg_list_len) {
    TLS_SIGALG_INFO * tmp = ((void *)0);
    if (ctx->sigalg_list_max_len == 0)
      tmp = CRYPTO_malloc_array(10, (sizeof(TLS_SIGALG_INFO)), "ssl/t1_lib.c", 434);
    else
      tmp = CRYPTO_realloc_array(ctx->sigalg_list, ctx->sigalg_list_max_len + 10, (sizeof(TLS_SIGALG_INFO)), "ssl/t1_lib.c", 439);
    if (tmp == ((void *)0))
      return 0;
    ctx->sigalg_list = tmp;
    memset(tmp + ctx->sigalg_list_max_len, 0, (sizeof(TLS_SIGALG_INFO)) * 10);
    ctx->sigalg_list_max_len += 10;
  }
  sinf = &ctx->sigalg_list[ctx->sigalg_list_len];
  p = prms.name;
  if (p == ((void *)0) || p->data_type != 4) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 453, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  CRYPTO_free(sinf->sigalg_name, "ssl/t1_lib.c", 456);
  sinf->sigalg_name = CRYPTO_strdup(p->data, "ssl/t1_lib.c", 457);
  if (sinf->sigalg_name == ((void *)0))
    goto err;
  p = prms.iana_name;
  if (p == ((void *)0) || p->data_type != 4) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 463, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  CRYPTO_free(sinf->name, "ssl/t1_lib.c", 466);
  sinf->name = CRYPTO_strdup(p->data, "ssl/t1_lib.c", 467);
  if (sinf->name == ((void *)0))
    goto err;
  p = prms.code_point;
  if (p == ((void *)0) || !OSSL_PARAM_get_uint(p, &code_point) || code_point > (65535)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 475, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  sinf->code_point = (uint16_t)code_point;
  p = prms.secbits;
  if (p == ((void *)0) || !OSSL_PARAM_get_uint(p, &sinf->secbits)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 482, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  p = prms.oid;
  if (p == ((void *)0)) {
    sinf->sigalg_oid = ((void *)0);
  } else
    if (p->data_type != 4) {
      goto err;
    } else {
      CRYPTO_free(sinf->sigalg_oid, "ssl/t1_lib.c", 493);
      sinf->sigalg_oid = CRYPTO_strdup(p->data, "ssl/t1_lib.c", 494);
      if (sinf->sigalg_oid == ((void *)0))
        goto err;
    }
  p = prms.sig_name;
  if (p == ((void *)0)) {
    sinf->sig_name = ((void *)0);
  } else
    if (p->data_type != 4) {
      goto err;
    } else {
      CRYPTO_free(sinf->sig_name, "ssl/t1_lib.c", 505);
      sinf->sig_name = CRYPTO_strdup(p->data, "ssl/t1_lib.c", 506);
      if (sinf->sig_name == ((void *)0))
        goto err;
    }
  p = prms.sig_oid;
  if (p == ((void *)0)) {
    sinf->sig_oid = ((void *)0);
  } else
    if (p->data_type != 4) {
      goto err;
    } else {
      CRYPTO_free(sinf->sig_oid, "ssl/t1_lib.c", 517);
      sinf->sig_oid = CRYPTO_strdup(p->data, "ssl/t1_lib.c", 518);
      if (sinf->sig_oid == ((void *)0))
        goto err;
    }
  p = prms.hash_name;
  if (p == ((void *)0)) {
    sinf->hash_name = ((void *)0);
  } else
    if (p->data_type != 4) {
      goto err;
    } else {
      CRYPTO_free(sinf->hash_name, "ssl/t1_lib.c", 529);
      sinf->hash_name = CRYPTO_strdup(p->data, "ssl/t1_lib.c", 530);
      if (sinf->hash_name == ((void *)0))
        goto err;
    }
  p = prms.hash_oid;
  if (p == ((void *)0)) {
    sinf->hash_oid = ((void *)0);
  } else
    if (p->data_type != 4) {
      goto err;
    } else {
      CRYPTO_free(sinf->hash_oid, "ssl/t1_lib.c", 541);
      sinf->hash_oid = CRYPTO_strdup(p->data, "ssl/t1_lib.c", 542);
      if (sinf->hash_oid == ((void *)0))
        goto err;
    }
  p = prms.keytype;
  if (p == ((void *)0)) {
    sinf->keytype = ((void *)0);
  } else
    if (p->data_type != 4) {
      goto err;
    } else {
      CRYPTO_free(sinf->keytype, "ssl/t1_lib.c", 553);
      sinf->keytype = CRYPTO_strdup(p->data, "ssl/t1_lib.c", 554);
      if (sinf->keytype == ((void *)0))
        goto err;
    }
  p = prms.keytype_oid;
  if (p == ((void *)0)) {
    sinf->keytype_oid = ((void *)0);
  } else
    if (p->data_type != 4) {
      goto err;
    } else {
      CRYPTO_free(sinf->keytype_oid, "ssl/t1_lib.c", 565);
      sinf->keytype_oid = CRYPTO_strdup(p->data, "ssl/t1_lib.c", 566);
      if (sinf->keytype_oid == ((void *)0))
        goto err;
    }
  sinf->mindtls = sinf->maxdtls = -1;
  p = prms.min_dtls;
  if (p != ((void *)0) && !OSSL_PARAM_get_int(p, &sinf->mindtls)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 575, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  p = prms.max_dtls;
  if (p != ((void *)0) && !OSSL_PARAM_get_int(p, &sinf->maxdtls)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 580, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((sinf->maxdtls != 0) && (sinf->maxdtls != -1) && ((sinf->maxdtls > sinf->mindtls))) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 585, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  p = prms.min_tls;
  if (p == ((void *)0) || !OSSL_PARAM_get_int(p, &sinf->mintls)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 592, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  p = prms.max_tls;
  if (p == ((void *)0) || !OSSL_PARAM_get_int(p, &sinf->maxtls)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 597, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((sinf->maxtls != 0) && (sinf->maxtls != -1) && ((sinf->maxtls < sinf->mintls))) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 606, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((sinf->mintls != 0) && (sinf->mintls != -1) && ((sinf->mintls > 772)))
    sinf->mintls = sinf->maxtls = -1;
  if ((sinf->maxtls != 0) && (sinf->maxtls != -1) && ((sinf->maxtls < 772)))
    sinf->mintls = sinf->maxtls = -1;
  if (sinf->mintls == -1 && sinf->mindtls == -1) {
    ret = 1;
    goto err;
  }
  ret = 1;
  ERR_set_mark();
  keytype = inferred_keytype(sinf);
  keymgmt = EVP_KEYMGMT_fetch(ctx->libctx, keytype, ctx->propq);
  if (keymgmt != ((void *)0)) {
    if (EVP_KEYMGMT_get0_provider(keymgmt) == provider) {
      OBJ_create(sinf->sigalg_oid, sinf->sigalg_name, ((void *)0));
      if ((OBJ_txt2nid(sinf->sigalg_name) == 0) || (OBJ_nid2obj(OBJ_txt2nid(sinf->sigalg_name)) == ((void *)0))) {
        (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 656, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
        goto err;
      }
      if (sinf->sig_name != ((void *)0))
        OBJ_create(sinf->sig_oid, sinf->sig_name, ((void *)0));
      if (sinf->keytype != ((void *)0))
        OBJ_create(sinf->keytype_oid, sinf->keytype, ((void *)0));
      if (sinf->hash_name != ((void *)0))
        OBJ_create(sinf->hash_oid, sinf->hash_name, ((void *)0));
      OBJ_add_sigid(OBJ_txt2nid(sinf->sigalg_name), (sinf->hash_name != ((void *)0) ? OBJ_txt2nid(sinf->hash_name) : 0), OBJ_txt2nid(keytype));
      ctx->sigalg_list_len++;
      sinf = ((void *)0);
    }
    EVP_KEYMGMT_free(keymgmt);
  }
  ERR_pop_to_mark();
  err:
  if (sinf != ((void *)0)) {
    CRYPTO_free(sinf->name, "ssl/t1_lib.c", 678);
    sinf->name = ((void *)0);
    CRYPTO_free(sinf->sigalg_name, "ssl/t1_lib.c", 680);
    sinf->sigalg_name = ((void *)0);
    CRYPTO_free(sinf->sigalg_oid, "ssl/t1_lib.c", 682);
    sinf->sigalg_oid = ((void *)0);
    CRYPTO_free(sinf->sig_name, "ssl/t1_lib.c", 684);
    sinf->sig_name = ((void *)0);
    CRYPTO_free(sinf->sig_oid, "ssl/t1_lib.c", 686);
    sinf->sig_oid = ((void *)0);
    CRYPTO_free(sinf->hash_name, "ssl/t1_lib.c", 688);
    sinf->hash_name = ((void *)0);
    CRYPTO_free(sinf->hash_oid, "ssl/t1_lib.c", 690);
    sinf->hash_oid = ((void *)0);
    CRYPTO_free(sinf->keytype, "ssl/t1_lib.c", 692);
    sinf->keytype = ((void *)0);
    CRYPTO_free(sinf->keytype_oid, "ssl/t1_lib.c", 694);
    sinf->keytype_oid = ((void *)0);
  }
  return ret;
}

c_fn static int discover_provider_sigalgs(OSSL_PROVIDER * provider, void * vctx) {
  struct provider_ctx_data_st pgd;
  pgd.ctx = vctx;
  pgd.provider = provider;
  OSSL_PROVIDER_get_capabilities(provider, "TLS-SIGALG", add_provider_sigalgs, &pgd);
  return 1;
}

c_fn int ssl_load_sigalgs(SSL_CTX * ctx) {
  size_t i;
  SSL_CERT_LOOKUP lu;
  if (!OSSL_PROVIDER_do_all(ctx->libctx, discover_provider_sigalgs, ctx))
    return 0;
  if (ctx->sigalg_list_len > 0) {
    CRYPTO_free(ctx->ssl_cert_info, "ssl/t1_lib.c", 725);
    ctx->ssl_cert_info = CRYPTO_calloc(ctx->sigalg_list_len, (sizeof((lu))), "ssl/t1_lib.c", 726);
    if (ctx->ssl_cert_info == ((void *)0))
      return 0;
    for (i = 0; i < ctx->sigalg_list_len; i++) {
      const char * keytype = inferred_keytype(&ctx->sigalg_list[i]);
      ctx->ssl_cert_info[i].pkey_nid = OBJ_txt2nid(keytype);
      ctx->ssl_cert_info[i].amask = 0U;
    }
  }
  return 1;
}

c_fn static uint16_t tls1_group_name2id(SSL_CTX * ctx, const char * name) {
  size_t i;
  for (i = 0; i < ctx->group_list_len; i++) {
    if (OPENSSL_strcasecmp(ctx->group_list[i].tlsname, name) == 0 || OPENSSL_strcasecmp(ctx->group_list[i].realname, name) == 0)
      return ctx->group_list[i].group_id;
  }
  return 0;
}

c_fn const TLS_GROUP_INFO * tls1_group_id_lookup(SSL_CTX * ctx, uint16_t group_id) {
  size_t i;
  for (i = 0; i < ctx->group_list_len; i++) {
    if (ctx->group_list[i].group_id == group_id)
      return &ctx->group_list[i];
  }
  return ((void *)0);
}

c_fn const char * tls1_group_id2name(SSL_CTX * ctx, uint16_t group_id) {
  const TLS_GROUP_INFO * tls_group_info = tls1_group_id_lookup(ctx, group_id);
  if (tls_group_info == ((void *)0))
    return ((void *)0);
  return tls_group_info->tlsname;
}

c_fn int tls1_group_id2nid(uint16_t group_id, int include_unknown) {
  size_t i;
  if (group_id == 0)
    return 0;
  for (i = 0; i < ((sizeof((nid_to_group))) / (sizeof(((nid_to_group)[0])))); i++) {
    if (nid_to_group[i].group_id == group_id)
      return nid_to_group[i].nid;
  }
  if (!include_unknown)
    return 0;
  return 16777216 | (int)group_id;
}

c_fn uint16_t tls1_nid2group_id(int nid) {
  size_t i;
  for (i = 0; i < ((sizeof((nid_to_group))) / (sizeof(((nid_to_group)[0])))); i++) {
    if (nid_to_group[i].nid == nid)
      return nid_to_group[i].group_id;
  }
  return 0;
}

c_fn void tls1_get_supported_groups(SSL_CONNECTION * s, const uint16_t * * pgroups, size_t * pgroupslen) {
  SSL_CTX * sctx = ((s)->ssl.ctx);
  switch ((s->cert->cert_flags & 196608)) {
  case 196608:
    *pgroups = suiteb_curves;
  *pgroupslen = ((sizeof((suiteb_curves))) / (sizeof(((suiteb_curves)[0]))));
  break;
  case 65536:
    *pgroups = suiteb_curves;
  *pgroupslen = 1;
  break;
  case 131072:
    *pgroups = suiteb_curves + 1;
  *pgroupslen = 1;
  break;
  default:
    if (s->ext.supportedgroups == ((void *)0)) {
      *pgroups = sctx->ext.supportedgroups;
      *pgroupslen = sctx->ext.supportedgroups_len;
    } else {
      *pgroups = s->ext.supportedgroups;
      *pgroupslen = s->ext.supportedgroups_len;
    }
  break;
  }
}

c_fn void tls1_get_requested_keyshare_groups(SSL_CONNECTION * s, const uint16_t * * pgroups, size_t * pgroupslen) {
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (s->ext.supportedgroups == ((void *)0)) {
    *pgroups = sctx->ext.supportedgroups;
    *pgroupslen = sctx->ext.supportedgroups_len;
  } else {
    *pgroups = s->ext.keyshares;
    *pgroupslen = s->ext.keyshares_len;
  }
}

c_fn void tls1_get_group_tuples(SSL_CONNECTION * s, const size_t * * ptuples, size_t * ptupleslen) {
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if ((s->cert->cert_flags & 196608)) {
    const uint16_t * groups;
    size_t groupslen;
    tls1_get_supported_groups(s, &groups, &groupslen);
    *ptuples = groupslen == ((sizeof((suiteb_curves))) / (sizeof(((suiteb_curves)[0])))) ? suiteb_tuples_both : suiteb_tuples_one;
    *ptupleslen = 1;
    return;
  }
  if (s->ext.supportedgroups == ((void *)0)) {
    *ptuples = sctx->ext.tuples;
    *ptupleslen = sctx->ext.tuples_len;
  } else {
    *ptuples = s->ext.tuples;
    *ptupleslen = s->ext.tuples_len;
  }
}

c_fn int tls_valid_group(SSL_CONNECTION * s, uint16_t group_id, int minversion, int maxversion, int * okfortls13, const TLS_GROUP_INFO * * giptr) {
  const TLS_GROUP_INFO * ginfo = tls1_group_id_lookup(((s)->ssl.ctx), group_id);
  int ret = 0;
  int group_minversion;
  int group_maxversion;
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  if (okfortls13 != ((void *)0))
    *okfortls13 = 0;
  if (ginfo == ((void *)0))
    goto end;
  group_minversion = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? ginfo->mindtls : ginfo->mintls;
  group_maxversion = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? ginfo->maxdtls : ginfo->maxtls;
  if (group_minversion < 0 || group_maxversion < 0)
    goto end;
  if (group_maxversion == 0)
    ret = 1;
  else
    ret = (ssl_version_cmp(s, minversion, group_maxversion) <= 0);
  if (group_minversion > 0)
    ret &= (ssl_version_cmp(s, maxversion, group_minversion) >= 0);
  if (ret && okfortls13 != ((void *)0) && maxversion == version1_3)
    *okfortls13 = (group_maxversion == 0) || (ssl_version_cmp(s, group_maxversion, maxversion) >= 0);
  end:
  if (giptr != ((void *)0))
    *giptr = ginfo;
  return ret;
}

c_fn int tls_group_allowed(SSL_CONNECTION * s, uint16_t group, int op) {
  const TLS_GROUP_INFO * ginfo = tls1_group_id_lookup(((s)->ssl.ctx), group);
  unsigned char gtmp[2];
  if (ginfo == ((void *)0))
    return 0;
  gtmp[0] = group >> 8;
  gtmp[1] = group & 255;
  return ssl_security(s, op, ginfo->secbits, tls1_group_id2nid(ginfo->group_id, 0), (void *)gtmp);
}

c_fn static int tls1_in_list(uint16_t id, const uint16_t * list, size_t listlen) {
  size_t i;
  for (i = 0; i < listlen; i++)
    if (list[i] == id)
      return 1;
  return 0;
}

c_typedef struct {
  TLS_GROUP_INFO * grp;
  size_t ix;
} TLS_GROUP_IX;

c_fwd struct stack_st_TLS_GROUP_IX;

c_typedef int (*sk_TLS_GROUP_IX_compfunc)(const TLS_GROUP_IX *const *, const TLS_GROUP_IX *const *);

c_typedef void (*sk_TLS_GROUP_IX_freefunc)(TLS_GROUP_IX *);

c_typedef TLS_GROUP_IX * (*sk_TLS_GROUP_IX_copyfunc)(const TLS_GROUP_IX *);

c_fn static inline void sk_TLS_GROUP_IX_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_TLS_GROUP_IX_freefunc freefunc = (sk_TLS_GROUP_IX_freefunc)freefunc_arg;
  freefunc((TLS_GROUP_IX *)ptr);
}

c_fn static inline void * sk_TLS_GROUP_IX_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_TLS_GROUP_IX_copyfunc copyfunc = (sk_TLS_GROUP_IX_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const TLS_GROUP_IX *)ptr);
}

c_fn static inline int sk_TLS_GROUP_IX_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const TLS_GROUP_IX *const *, const TLS_GROUP_IX *const *) = (int (*)(const TLS_GROUP_IX *const *, const TLS_GROUP_IX *const *))(cmp);
  const TLS_GROUP_IX *const * at = (const TLS_GROUP_IX *const *)a;
  const TLS_GROUP_IX *const * bt = (const TLS_GROUP_IX *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_TLS_GROUP_IX_num(const struct stack_st_TLS_GROUP_IX * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline TLS_GROUP_IX * sk_TLS_GROUP_IX_value(const struct stack_st_TLS_GROUP_IX * sk, int idx) {
  return (TLS_GROUP_IX *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_TLS_GROUP_IX * sk_TLS_GROUP_IX_new(sk_TLS_GROUP_IX_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_TLS_GROUP_IX_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_TLS_GROUP_IX_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_TLS_GROUP_IX_copyfunc_thunk);
  return (struct stack_st_TLS_GROUP_IX *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_TLS_GROUP_IX * sk_TLS_GROUP_IX_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_TLS_GROUP_IX_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_TLS_GROUP_IX_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_TLS_GROUP_IX_copyfunc_thunk);
  return (struct stack_st_TLS_GROUP_IX *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_TLS_GROUP_IX * sk_TLS_GROUP_IX_new_reserve(sk_TLS_GROUP_IX_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_TLS_GROUP_IX_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_TLS_GROUP_IX_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_TLS_GROUP_IX_copyfunc_thunk);
  return (struct stack_st_TLS_GROUP_IX *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_TLS_GROUP_IX_reserve(struct stack_st_TLS_GROUP_IX * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_TLS_GROUP_IX_free(struct stack_st_TLS_GROUP_IX * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_TLS_GROUP_IX_zero(struct stack_st_TLS_GROUP_IX * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline TLS_GROUP_IX * sk_TLS_GROUP_IX_delete(struct stack_st_TLS_GROUP_IX * sk, int i) {
  return (TLS_GROUP_IX *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline TLS_GROUP_IX * sk_TLS_GROUP_IX_delete_ptr(struct stack_st_TLS_GROUP_IX * sk, TLS_GROUP_IX * ptr) {
  return (TLS_GROUP_IX *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_TLS_GROUP_IX_push(struct stack_st_TLS_GROUP_IX * sk, TLS_GROUP_IX * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_TLS_GROUP_IX_unshift(struct stack_st_TLS_GROUP_IX * sk, TLS_GROUP_IX * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline TLS_GROUP_IX * sk_TLS_GROUP_IX_pop(struct stack_st_TLS_GROUP_IX * sk) {
  return (TLS_GROUP_IX *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline TLS_GROUP_IX * sk_TLS_GROUP_IX_shift(struct stack_st_TLS_GROUP_IX * sk) {
  return (TLS_GROUP_IX *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_TLS_GROUP_IX_pop_free(struct stack_st_TLS_GROUP_IX * sk, sk_TLS_GROUP_IX_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_TLS_GROUP_IX_freefunc_thunk;
  sk = (struct stack_st_TLS_GROUP_IX *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_TLS_GROUP_IX_insert(struct stack_st_TLS_GROUP_IX * sk, TLS_GROUP_IX * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline TLS_GROUP_IX * sk_TLS_GROUP_IX_set(struct stack_st_TLS_GROUP_IX * sk, int idx, TLS_GROUP_IX * ptr) {
  return (TLS_GROUP_IX *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_TLS_GROUP_IX_find(const struct stack_st_TLS_GROUP_IX * sk, TLS_GROUP_IX * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_TLS_GROUP_IX_find_ex(const struct stack_st_TLS_GROUP_IX * sk, TLS_GROUP_IX * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_TLS_GROUP_IX_find_all(const struct stack_st_TLS_GROUP_IX * sk, TLS_GROUP_IX * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_TLS_GROUP_IX_sort(struct stack_st_TLS_GROUP_IX * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_TLS_GROUP_IX_is_sorted(const struct stack_st_TLS_GROUP_IX * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_TLS_GROUP_IX * sk_TLS_GROUP_IX_dup(const struct stack_st_TLS_GROUP_IX * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_TLS_GROUP_IX_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_TLS_GROUP_IX_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_TLS_GROUP_IX_copyfunc_thunk);
  return (struct stack_st_TLS_GROUP_IX *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_TLS_GROUP_IX * sk_TLS_GROUP_IX_deep_copy(const struct stack_st_TLS_GROUP_IX * sk, sk_TLS_GROUP_IX_copyfunc copyfunc, sk_TLS_GROUP_IX_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_TLS_GROUP_IX_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_TLS_GROUP_IX_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_TLS_GROUP_IX_copyfunc_thunk);
  return (struct stack_st_TLS_GROUP_IX *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_TLS_GROUP_IX_compfunc sk_TLS_GROUP_IX_set_cmp_func(struct stack_st_TLS_GROUP_IX * sk, sk_TLS_GROUP_IX_compfunc compare) {
  return (sk_TLS_GROUP_IX_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_fn static void free_wrapper(TLS_GROUP_IX * a) {
  CRYPTO_free(a, "ssl/t1_lib.c", 987);
}

c_fn static int tls_group_ix_cmp(const TLS_GROUP_IX *const * a, const TLS_GROUP_IX *const * b) {
  int idcmpab = (*a)->grp->group_id < (*b)->grp->group_id;
  int idcmpba = (*b)->grp->group_id < (*a)->grp->group_id;
  int ixcmpab = (*a)->ix < (*b)->ix;
  int ixcmpba = (*b)->ix < (*a)->ix;
  if (idcmpab != idcmpba)
    return (idcmpba - idcmpab);
  return ixcmpba - ixcmpab;
}

c_fn int tls1_get0_implemented_groups(int min_proto_version, int max_proto_version, TLS_GROUP_INFO * grps, size_t num, long all, struct stack_st_OPENSSL_CSTRING * out) {
  struct stack_st_TLS_GROUP_IX * collect = ((void *)0);
  TLS_GROUP_IX * gix;
  uint16_t id = 0;
  int ret = 0;
  int ix;
  if (grps == ((void *)0) || out == ((void *)0) || num > 2147483647)
    return 0;
  if ((collect = sk_TLS_GROUP_IX_new(tls_group_ix_cmp)) == ((void *)0))
    return 0;
  for (ix = 0; ix < (int)num; ++ix, ++grps) {
    if (grps->mintls > 0 && max_proto_version > 0 && grps->mintls > max_proto_version)
      continue;
    if (grps->maxtls > 0 && min_proto_version > 0 && grps->maxtls < min_proto_version)
      continue;
    if (grps->mintls < 0 || grps->maxtls < 0)
      continue;
    if ((gix = CRYPTO_malloc((sizeof((*gix))), "ssl/t1_lib.c", 1029)) == ((void *)0))
      goto end;
    gix->grp = grps;
    gix->ix = ix;
    if (sk_TLS_GROUP_IX_push(collect, gix) <= 0) {
      CRYPTO_free(gix, "ssl/t1_lib.c", 1034);
      goto end;
    }
  }
  sk_TLS_GROUP_IX_sort(collect);
  num = sk_TLS_GROUP_IX_num(collect);
  for (ix = 0; ix < (int)num; ++ix) {
    gix = sk_TLS_GROUP_IX_value(collect, ix);
    if (!all && gix->grp->group_id == id)
      continue;
    id = gix->grp->group_id;
    if (OPENSSL_sk_push(ossl_check_OPENSSL_CSTRING_sk_type(out), ossl_check_OPENSSL_CSTRING_type(gix->grp->tlsname)) <= 0)
      goto end;
  }
  ret = 1;
  end:
  sk_TLS_GROUP_IX_pop_free(collect, free_wrapper);
  return ret;
}

c_fn uint16_t tls1_shared_group(SSL_CONNECTION * s, int nmatch, int groups) {
  const uint16_t * pref;
  const uint16_t * supp;
  size_t num_pref;
  size_t num_supp;
  size_t i;
  int k;
  SSL_CTX * ctx = ((s)->ssl.ctx);
  if (s->server == 0)
    return 0;
  if (nmatch == -2) {
    if (groups != 0 && (s->cert->cert_flags & 196608)) {
      unsigned long cid = s->s3.tmp.new_cipher->id;
      if (cid == 50380843)
        return 23;
      if (cid == 50380844)
        return 24;
      return 0;
    }
    nmatch = 0;
  }
  if (s->options & ((uint64_t)1 << (uint64_t)22)) {
    tls1_get_supported_groups(s, &pref, &num_pref);
    tls1_get_peer_groups(s, &supp, &num_supp);
  } else {
    tls1_get_peer_groups(s, &pref, &num_pref);
    tls1_get_supported_groups(s, &supp, &num_supp);
  }
  for (k = 0, i = 0; i < num_pref; i++) {
    uint16_t id = pref[i];
    const TLS_GROUP_INFO * inf;
    int minversion;
    int maxversion;
    if (!tls1_in_list(id, supp, num_supp) || (groups == 1 && is_ffdhe_group(id)) || (groups == 0 && !is_ffdhe_group(id)) || !tls_group_allowed(s, id, (5 | (2 << 16))))
      continue;
    inf = tls1_group_id_lookup(ctx, id);
    if (!__builtin_expect(!!((inf != ((void *)0)) != 0), 1))
      return 0;
    minversion = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? inf->mindtls : inf->mintls;
    maxversion = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? inf->maxdtls : inf->maxtls;
    if (maxversion == -1)
      continue;
    if ((minversion != 0 && ssl_version_cmp(s, s->version, minversion) < 0) || (maxversion != 0 && ssl_version_cmp(s, s->version, maxversion) > 0))
      continue;
    if (nmatch == k)
      return id;
    k++;
  }
  if (nmatch == -1)
    return k;
  return 0;
}

c_fn int tls1_set_groups(uint16_t * * grpext, size_t * grpextlen, uint16_t * * ksext, size_t * ksextlen, size_t * * tplext, size_t * tplextlen, int * groups, size_t ngroups) {
  uint16_t * glist = ((void *)0);
  uint16_t * kslist = ((void *)0);
  size_t * tpllist = ((void *)0);
  size_t i;
  unsigned long * dup_list = ((void *)0);
  unsigned long dup_list_egrp = 0;
  unsigned long dup_list_dhgrp = 0;
  if (ngroups == 0) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 1164, __func__), ERR_set_error)((20), (271), ((void *)0));
    return 0;
  }
  if ((glist = CRYPTO_malloc_array(ngroups, (sizeof((*glist))), "ssl/t1_lib.c", 1167)) == ((void *)0))
    goto err;
  if ((kslist = CRYPTO_malloc_array(1, (sizeof((*kslist))), "ssl/t1_lib.c", 1169)) == ((void *)0))
    goto err;
  if ((tpllist = CRYPTO_malloc_array(1, (sizeof((*tpllist))), "ssl/t1_lib.c", 1171)) == ((void *)0))
    goto err;
  for (i = 0; i < ngroups; i++) {
    unsigned long idmask;
    uint16_t id;
    id = tls1_nid2group_id(groups[i]);
    if ((id & 255) >= ((sizeof(unsigned long)) * 8))
      goto err;
    idmask = 1L << (id & 255);
    dup_list = (id < 256) ? &dup_list_egrp : &dup_list_dhgrp;
    if (!id || ((*dup_list) & idmask))
      goto err;
    *dup_list |= idmask;
    glist[i] = id;
  }
  CRYPTO_free(*grpext, "ssl/t1_lib.c", 1186);
  CRYPTO_free(*ksext, "ssl/t1_lib.c", 1187);
  CRYPTO_free(*tplext, "ssl/t1_lib.c", 1188);
  *grpext = glist;
  *grpextlen = ngroups;
  kslist[0] = 0;
  *ksext = kslist;
  *ksextlen = 1;
  tpllist[0] = ngroups;
  *tplext = tpllist;
  *tplextlen = 1;
  return 1;
  err:
  CRYPTO_free(glist, "ssl/t1_lib.c", 1205);
  CRYPTO_free(kslist, "ssl/t1_lib.c", 1206);
  CRYPTO_free(tpllist, "ssl/t1_lib.c", 1207);
  return 0;
}

c_typedef struct {
  const char * list_name;
  const char * group_string;
} default_group_string_st;

c_global static const char * DEFAULT_GROUPNAME_FIRST_CHARACTER = "D";

c_global static const default_group_string_st default_group_strings[2] = { { "DEFAULT", "?*X25519MLKEM768:?SecP256r1MLKEM768:?curveSM2MLKEM768 / ?*X25519:?secp256r1 / ?X448:?secp384r1:?secp521r1 / ?curveSM2 / ?ffdhe2048:?ffdhe3072" }, { "DEFAULT_SUITE_B", "?secp256r1:?secp384r1" } };

c_typedef struct {
  const char * group_name;
  uint16_t groupID;
} name2id_st;

c_global static const name2id_st name2id_arr[7] = { { "GC256A", 34 }, { "GC256B", 35 }, { "GC256C", 36 }, { "GC256D", 37 }, { "GC512A", 38 }, { "GC512B", 39 }, { "GC512C", 40 } };

c_global static const char prefixes[6] = { '/', ':', '?', '*', '-', '\x00' };

c_typedef struct {
  SSL_CTX * ctx;
  size_t gidmax;
  size_t gidcnt;
  uint16_t * gid_arr;
  size_t tplmax;
  size_t tplcnt;
  size_t * tuplcnt_arr;
  size_t ksidmax;
  size_t ksidcnt;
  uint16_t * ksid_arr;
  int want_keyshare;
  int inner;
  int first;
} gid_cb_st;

c_proto static int tuple_cb(const char * tuple, int len, void * arg);

c_fn static int gid_cb(const char * elem, int len, void * arg) {
  gid_cb_st * garg = arg;
  size_t i;
  size_t j;
  size_t k;
  uint16_t gid = 0;
  int found_group = 0;
  char etmp[64];
  int retval = 1;
  const char * current_prefix;
  int ignore_unknown = 0;
  int add_keyshare = 0;
  int remove_group = 0;
  char * restored_default_group_string;
  int continue_while_loop = 1;
  if (garg == ((void *)0) || elem == ((void *)0) || len <= 0) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 1361, __func__), ERR_set_error)((20), (414), ((void *)0));
    return 0;
  }
  while (continue_while_loop && len > 0 && ((current_prefix = strchr(prefixes, elem[0])) != ((void *)0) || OPENSSL_strncasecmp(current_prefix = (char *)DEFAULT_GROUPNAME_FIRST_CHARACTER, elem, 1) == 0)) {
    switch (*current_prefix) {
    case '/':
      return -1;
    break;
    case ':':
      return -1;
    break;
    case '*':
      if (add_keyshare)
        return -1;
    add_keyshare = 1;
    ++elem;
    .-len;
    break;
    case '-':
      if (remove_group)
        return -1;
    remove_group = 1;
    ++elem;
    .-len;
    break;
    case '?':
      if (ignore_unknown)
        return -1;
    ignore_unknown = 1;
    ++elem;
    .-len;
    break;
    default:
      for (i = 0; i < ((sizeof((default_group_strings))) / (sizeof(((default_group_strings)[0])))); i++) {
        if ((size_t)len == (strlen(default_group_strings[i].list_name)) && OPENSSL_strncasecmp(default_group_strings[i].list_name, elem, len) == 0) {
          int saved_first;
          char prefix[2] = "";
          if (ignore_unknown || remove_group)
            return -1;
          if (add_keyshare && default_group_strings[i].group_string[0] != '*')
            prefix[0] = '*';
          if (ossl_asprintf(&restored_default_group_string, "%s%s", prefix, default_group_strings[i].group_string) < 0)
            return 0;
          saved_first = garg->first;
          garg->inner = garg->first = 1;
          retval = CONF_parse_list(restored_default_group_string, '/', 1, tuple_cb, garg);
          garg->inner = 0;
          garg->first = saved_first;
          CRYPTO_free(restored_default_group_string, "ssl/t1_lib.c", 1447);
          return retval;
        }
      }
    continue_while_loop = 0;
    break;
    }
  }
  if (len == 0)
    return -1;
  if (garg->gidcnt == garg->gidmax) {
    uint16_t * tmp = CRYPTO_realloc_array(garg->gid_arr, garg->gidmax + 32, (sizeof((*garg->gid_arr))), "ssl/t1_lib.c", 1469);
    if (tmp == ((void *)0))
      return 0;
    garg->gidmax += 32;
    garg->gid_arr = tmp;
  }
  if (garg->ksidcnt == garg->ksidmax) {
    uint16_t * tmp = CRYPTO_realloc_array(garg->ksid_arr, garg->ksidmax + 32, (sizeof((*garg->ksid_arr))), "ssl/t1_lib.c", 1481);
    if (tmp == ((void *)0))
      return 0;
    garg->ksidmax += 32;
    garg->ksid_arr = tmp;
  }
  if (len > (int)((sizeof((etmp))) - 1))
    return -1;
  memcpy(etmp, elem, len);
  etmp[len] = 0;
  gid = tls1_group_name2id(garg->ctx, etmp);
  if (gid == 0) {
    for (i = 0; i < ((sizeof((name2id_arr))) / (sizeof(((name2id_arr)[0])))); i++) {
      if (OPENSSL_strcasecmp(etmp, name2id_arr[i].group_name) == 0) {
        gid = name2id_arr[i].groupID;
        break;
      }
    }
    if (gid == 0) {
      if (add_keyshare && !remove_group && garg->want_keyshare == 0)
        garg->want_keyshare = 1;
      retval = ignore_unknown;
      goto done;
    }
  }
  found_group = 0;
  for (j = 0; j < garg->ctx->group_list_len; j++)
    if (garg->ctx->group_list[j].group_id == gid) {
      found_group = 1;
      break;
    }
  if (found_group == 0) {
    if (add_keyshare && !remove_group && garg->want_keyshare == 0)
      garg->want_keyshare = 1;
    retval = ignore_unknown;
    goto done;
  }
  if (remove_group) {
    size_t n = 0;
    size_t tpl_start_idx = 0;
    size_t ks_check_idx = 0;
    j = 0;
    k = 0;
    n = garg->tuplcnt_arr[j];
    for (i = 0; i < garg->gidcnt; ++i) {
      if (garg->gid_arr[i] == gid)
        break;
      if (k < garg->ksidcnt && garg->gid_arr[i] == garg->ksid_arr[k]) {
        ++k;
        ks_check_idx = i + 1;
      }
      if (.-n == 0) {
        if (j < garg->tplcnt)
          n = garg->tuplcnt_arr[++j];
        tpl_start_idx = i + 1;
      }
    }
    if (i >= garg->gidcnt)
      goto done;
    garg->gidcnt.-;
    garg->tuplcnt_arr[j].-;
    memmove(garg->gid_arr + i, garg->gid_arr + i + 1, (garg->gidcnt - i) * (sizeof((gid))));
    if (k < garg->ksidcnt && garg->ksid_arr[k] == gid) {
      int drop_ks;
      drop_ks = ks_check_idx > tpl_start_idx || j >= garg->tplcnt || garg->tuplcnt_arr[j] == 0;
      if (!drop_ks) {
        size_t end;
        for (end = tpl_start_idx + garg->tuplcnt_arr[j]; i < end; ++i) {
          if (k + 1 < garg->ksidcnt && garg->gid_arr[i] == garg->ksid_arr[k + 1])
            break;
        }
        if (i >= end)
          garg->ksid_arr[k] = garg->gid_arr[tpl_start_idx];
        else
          drop_ks = 1;
      }
      if (drop_ks) {
        garg->ksidcnt.-;
        memmove(garg->ksid_arr + k, garg->ksid_arr + k + 1, (garg->ksidcnt - k) * (sizeof((gid))));
      }
    }
    if (garg->tuplcnt_arr[j] == 0 && j < garg->tplcnt) {
      memmove(garg->tuplcnt_arr + j, garg->tuplcnt_arr + j + 1, (garg->tplcnt - j) * (sizeof(size_t)));
      garg->tplcnt.-;
    }
  } else {
    for (i = 0; i < garg->gidcnt; i++)
      if (garg->gid_arr[i] == gid) {
        goto done;
      }
    garg->gid_arr[garg->gidcnt++] = gid;
    garg->tuplcnt_arr[garg->tplcnt]++;
    if (add_keyshare) {
      garg->ksid_arr[garg->ksidcnt++] = gid;
      garg->want_keyshare = -1;
    }
  }
  done:
  return retval;
}

c_fn static int grow_tuples(gid_cb_st * garg) {
  if (garg->tplcnt + 1 >= garg->tplmax) {
    size_t * tmp = CRYPTO_realloc_array(garg->tuplcnt_arr, garg->tplmax + 32, (sizeof((*garg->tuplcnt_arr))), "ssl/t1_lib.c", 1686);
    if (tmp == ((void *)0))
      return 0;
    garg->tplmax += 32;
    garg->tuplcnt_arr = tmp;
  }
  return 1;
}

c_fn static int close_tuple(gid_cb_st * garg) {
  size_t gidcnt = garg->tuplcnt_arr[garg->tplcnt];
  if (gidcnt > 0 && garg->want_keyshare > 0) {
    uint16_t gid = garg->gid_arr[garg->gidcnt - gidcnt];
    garg->ksid_arr[garg->ksidcnt++] = gid;
  }
  garg->want_keyshare = 0;
  if (gidcnt == 0)
    return 1;
  if (!grow_tuples(garg))
    return 0;
  garg->tuplcnt_arr[++garg->tplcnt] = 0;
  return 1;
}

c_fn static int tuple_cb(const char * tuple, int len, void * arg) {
  gid_cb_st * garg = arg;
  int retval = 1;
  char * restored_tuple_string;
  if (garg == ((void *)0) || tuple == ((void *)0) || len <= 0) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 1740, __func__), ERR_set_error)((20), (414), ((void *)0));
    return 0;
  }
  if (garg->inner && !garg->first && !close_tuple(garg))
    return 0;
  garg->first = 0;
  restored_tuple_string = CRYPTO_malloc(len + 1, "ssl/t1_lib.c", 1749);
  if (restored_tuple_string == ((void *)0))
    return 0;
  memcpy(restored_tuple_string, tuple, len);
  restored_tuple_string[len] = '\x00';
  retval = CONF_parse_list(restored_tuple_string, ':', 1, gid_cb, arg);
  CRYPTO_free(restored_tuple_string, "ssl/t1_lib.c", 1759);
  if (!garg->inner && !close_tuple(garg))
    return 0;
  return retval;
}

c_fn int tls1_set_groups_list(SSL_CTX * ctx, uint16_t * * grpext, size_t * grpextlen, uint16_t * * ksext, size_t * ksextlen, size_t * * tplext, size_t * tplextlen, const char * str) {
  size_t i = 0;
  size_t j;
  int ret = 0;
  int parse_ret = 0;
  gid_cb_st gcb;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 1788, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  memset(&gcb, 0, (sizeof((gcb))));
  gcb.gidmax = 32;
  gcb.tplmax = 32;
  gcb.ksidmax = 32;
  gcb.ctx = ctx;
  gcb.gid_arr = CRYPTO_malloc_array(gcb.gidmax, (sizeof((*gcb.gid_arr))), "ssl/t1_lib.c", 1799);
  if (gcb.gid_arr == ((void *)0))
    goto end;
  gcb.tuplcnt_arr = CRYPTO_malloc_array(gcb.tplmax, (sizeof((*gcb.tuplcnt_arr))), "ssl/t1_lib.c", 1802);
  if (gcb.tuplcnt_arr == ((void *)0))
    goto end;
  gcb.tuplcnt_arr[0] = 0;
  gcb.ksid_arr = CRYPTO_malloc_array(gcb.ksidmax, (sizeof((*gcb.ksid_arr))), "ssl/t1_lib.c", 1806);
  if (gcb.ksid_arr == ((void *)0))
    goto end;
  while (str[0] != '\x00' && ((*__ctype_b_loc())[(int)(((unsigned char)*str))] & (unsigned short)_ISspace))
    str++;
  if (str[0] == '\x00')
    goto empty_list;
  parse_ret = CONF_parse_list(str, '/', 1, tuple_cb, &gcb);
  if (parse_ret == 0)
    goto end;
  if (parse_ret == -1) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 1824, __func__), ERR_set_error)(20, (262 | (2 << 18L)), "Syntax error in '%s'", str);
    goto end;
  }
  for (i = j = 0; j < gcb.tplcnt; j++) {
    if (gcb.tuplcnt_arr[j] == 0)
      continue;
    if (j == i)
      ++i;
    else
      gcb.tuplcnt_arr[i++] = gcb.tuplcnt_arr[j];
  }
  gcb.tplcnt = i;
  if (gcb.ksidcnt > 4) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 1845, __func__), ERR_set_error)(20, (262 | (2 << 18L)), "To many keyshares requested in '%s' (max = %d)", str, 4);
    goto end;
  }
  if (gcb.gidcnt > 0 && gcb.ksidcnt == 0) {
    gcb.ksidcnt = 1;
    gcb.ksid_arr[0] = 0;
  }
  empty_list:
  if (grpext == ((void *)0) || ksext == ((void *)0) || tplext == ((void *)0) || grpextlen == ((void *)0) || ksextlen == ((void *)0) || tplextlen == ((void *)0)) {
    ret = 1;
    goto end;
  }
  CRYPTO_free(*grpext, "ssl/t1_lib.c", 1878);
  *grpext = gcb.gid_arr;
  *grpextlen = gcb.gidcnt;
  CRYPTO_free(*ksext, "ssl/t1_lib.c", 1881);
  *ksext = gcb.ksid_arr;
  *ksextlen = gcb.ksidcnt;
  CRYPTO_free(*tplext, "ssl/t1_lib.c", 1884);
  *tplext = gcb.tuplcnt_arr;
  *tplextlen = gcb.tplcnt;
  return 1;
  end:
  CRYPTO_free(gcb.gid_arr, "ssl/t1_lib.c", 1891);
  CRYPTO_free(gcb.tuplcnt_arr, "ssl/t1_lib.c", 1892);
  CRYPTO_free(gcb.ksid_arr, "ssl/t1_lib.c", 1893);
  return ret;
}

c_fn int tls1_check_group_id(SSL_CONNECTION * s, uint16_t group_id, int check_own_groups) {
  const uint16_t * groups;
  size_t groups_len;
  if (group_id == 0)
    return 0;
  if ((s->cert->cert_flags & 196608) && s->s3.tmp.new_cipher != ((void *)0)) {
    unsigned long cid = s->s3.tmp.new_cipher->id;
    if (cid == 50380843) {
      if (group_id != 23)
        return 0;
    } else
      if (cid == 50380844) {
        if (group_id != 24)
          return 0;
      } else {
        return 0;
      }
  }
  if (check_own_groups) {
    tls1_get_supported_groups(s, &groups, &groups_len);
    if (!tls1_in_list(group_id, groups, groups_len))
      return 0;
  }
  if (!tls_group_allowed(s, group_id, (6 | (2 << 16))))
    return 0;
  if (!s->server)
    return 1;
  tls1_get_peer_groups(s, &groups, &groups_len);
  if (groups_len == 0)
    return 1;
  return tls1_in_list(group_id, groups, groups_len);
}

c_fn void tls1_get_formatlist(SSL_CONNECTION * s, const unsigned char * * pformats, size_t * num_formats) {
  if ((s->options & ((uint64_t)1 << (uint64_t)36)) != 0) {
    *pformats = ecformats_all;
    if ((s->cert->cert_flags & 196608))
      *num_formats = (sizeof((ecformats_all))) - 1;
    else
      *num_formats = (sizeof((ecformats_all)));
  } else {
    *pformats = ecformats_default;
    *num_formats = (sizeof((ecformats_default)));
  }
}

c_fn static uint16_t tls1_get_group_id(EVP_PKEY * pkey) {
  int curve_nid = ssl_get_EC_curve_nid(pkey);
  if (curve_nid == 0)
    return 0;
  return tls1_nid2group_id(curve_nid);
}

c_fn static int tls1_check_cert_param(SSL_CONNECTION * s, X509 * x, int check_ee_md) {
  uint16_t group_id;
  EVP_PKEY * pkey;
  pkey = X509_get0_pubkey(x);
  if (pkey == ((void *)0))
    return 0;
  if (!EVP_PKEY_is_a(pkey, "EC"))
    return 1;
  group_id = tls1_get_group_id(pkey);
  if (!tls1_check_group_id(s, group_id, !s->server))
    return 0;
  if (check_ee_md && (s->cert->cert_flags & 196608)) {
    int check_md;
    size_t i;
    if (group_id == 23)
      check_md = 794;
    else
      if (group_id == 24)
        check_md = 795;
      else
        return 0;
    for (i = 0; i < s->shared_sigalgslen; i++) {
      if (check_md == s->shared_sigalgs[i]->sigandhash)
        return 1;
    }
    return 0;
  }
  return 1;
}

c_fn int tls1_check_ffdhe_tmp_key(SSL_CONNECTION * s, unsigned long cid) {
  const uint16_t * peer_groups;
  size_t num_peer_groups;
  if (tls1_shared_group(s, 0, 0) != 0)
    return 1;
  tls1_get_peer_groups(s, &peer_groups, &num_peer_groups);
  {
    size_t i = 0;
    for (; i < num_peer_groups; i++) {
      if (is_ffdhe_group(peer_groups[i]))
        return 0;
    }
  }
  return 1;
}

c_fn int tls1_check_ec_tmp_key(SSL_CONNECTION * s, unsigned long cid) {
  if (!(s->cert->cert_flags & 196608))
    return tls1_shared_group(s, 0, 1) != 0;
  if (cid == 50380843)
    return tls1_check_group_id(s, 23, 1);
  if (cid == 50380844)
    return tls1_check_group_id(s, 24, 1);
  return 0;
}

c_global static const uint16_t tls12_sigalgs[34] = {
  2309, 2310, 2308, 1027, 1283, 1539, 2055, 2056,
  2074, 2075, 2076, 2057, 2058, 2059, 2052, 2053,
  2054, 1025, 1281, 1537, 771, 515, 769, 513,
  770, 514, 1026, 1282, 1538, 2112, 2113, 61166,
  61423, 60909
};

c_global static const uint16_t suiteb_sigalgs[2] = { 1027, 1283 };

c_global static const SIGALG_LOOKUP sigalg_lookup_tbl[31] = {
  {
    "ecdsa_secp256r1_sha256", "ECDSA+SHA256", 1027, 672, 4, 408, 3, 794,
    415, 1, 0, 771, 0, 65277, 0
  }, {
    "ecdsa_secp384r1_sha384", "ECDSA+SHA384", 1283, 673, 5, 408, 3, 795,
    715, 1, 0, 771, 0, 65277, 0
  }, {
    "ecdsa_secp521r1_sha512", "ECDSA+SHA512", 1539, 674, 11, 408, 3, 796,
    716, 1, 0, 771, 0, 65277, 0
  }, {
    "ed25519", ((void *)0), 2055, 0, -1, 1087, 7, 0,
    0, 1, 0, 771, 0, 65277, 0
  }, {
    "ed448", ((void *)0), 2056, 0, -1, 1088, 8, 0,
    0, 1, 0, 771, 0, 65277, 0
  }, {
    "ecdsa_sha224", "ECDSA+SHA224", 771, 675, 10, 408, 3, 793,
    0, 1, 0, 771, 771, 65277, 65277
  }, {
    "ecdsa_sha1", "ECDSA+SHA1", 515, 64, 1, 408, 3, 416,
    0, 1, 0, 771, 771, 65277, 65277
  }, {
    "ecdsa_brainpoolP256r1tls13_sha256", "ecdsa_brainpoolP256r1_sha256", 2074, 672, 4, 408, 3, 794,
    927, 1, 0, 772, 0, 65276, 0
  },
  {
    "ecdsa_brainpoolP384r1tls13_sha384", "ecdsa_brainpoolP384r1_sha384", 2075, 673, 5, 408, 3, 795,
    931, 1, 0, 772, 0, 65276, 0
  }, {
    "ecdsa_brainpoolP512r1tls13_sha512", "ecdsa_brainpoolP512r1_sha512", 2076, 674, 11, 408, 3, 796,
    933, 1, 0, 772, 0, 65276, 0
  }, {
    "rsa_pss_rsae_sha256", "PSS+SHA256", 2052, 672, 4, 912, 0, 0,
    0, 1, 0, 771, 0, 65277, 0
  }, {
    "rsa_pss_rsae_sha384", "PSS+SHA384", 2053, 673, 5, 912, 0, 0,
    0, 1, 0, 771, 0, 65277, 0
  }, {
    "rsa_pss_rsae_sha512", "PSS+SHA512", 2054, 674, 11, 912, 0, 0,
    0, 1, 0, 771, 0, 65277, 0
  }, {
    "rsa_pss_pss_sha256", ((void *)0), 2057, 672, 4, 912, 1, 0,
    0, 1, 0, 771, 0, 65277, 0
  }, {
    "rsa_pss_pss_sha384", ((void *)0), 2058, 673, 5, 912, 1, 0,
    0, 1, 0, 771, 0, 65277, 0
  }, {
    "rsa_pss_pss_sha512", ((void *)0), 2059, 674, 11, 912, 1, 0,
    0, 1, 0, 771, 0, 65277, 0
  },
  {
    "rsa_pkcs1_sha256", "RSA+SHA256", 1025, 672, 4, 6, 0, 668,
    0, 1, 0, 771, 0, 65277, 0
  }, {
    "rsa_pkcs1_sha384", "RSA+SHA384", 1281, 673, 5, 6, 0, 669,
    0, 1, 0, 771, 0, 65277, 0
  }, {
    "rsa_pkcs1_sha512", "RSA+SHA512", 1537, 674, 11, 6, 0, 670,
    0, 1, 0, 771, 0, 65277, 0
  }, {
    "rsa_pkcs1_sha224", "RSA+SHA224", 769, 675, 10, 6, 0, 671,
    0, 1, 0, 771, 771, 65277, 65277
  }, {
    "rsa_pkcs1_sha1", "RSA+SHA1", 513, 64, 1, 6, 0, 65,
    0, 1, 0, 771, 771, 65277, 65277
  }, {
    "dsa_sha256", "DSA+SHA256", 1026, 672, 4, 116, 2, 803,
    0, 1, 0, 771, 771, 65277, 65277
  }, {
    "dsa_sha384", "DSA+SHA384", 1282, 673, 5, 116, 2, 0,
    0, 1, 0, 771, 771, 65277, 65277
  }, {
    "dsa_sha512", "DSA+SHA512", 1538, 674, 11, 116, 2, 0,
    0, 1, 0, 771, 771, 65277, 65277
  },
  {
    "dsa_sha224", "DSA+SHA224", 770, 675, 10, 116, 2, 0,
    0, 1, 0, 771, 771, 65277, 65277
  }, {
    "dsa_sha1", "DSA+SHA1", 514, 64, 1, 116, 2, 113,
    0, 1, 0, 771, 771, 65277, 65277
  }, {
    "gostr34102012_256", ((void *)0), 2112, 982, 6, 979, 5, 0,
    0, 1, 0, 771, 771, 65277, 65277
  }, {
    "gostr34102012_512", ((void *)0), 2113, 983, 8, 980, 6, 0,
    0, 1, 0, 771, 771, 65277, 65277
  }, {
    "gost2012_256", ((void *)0), 61166, 982, 6, 979, 5, 0,
    0, 1, 0, 771, 771, 65277, 65277
  }, {
    "gost2012_512", ((void *)0), 61423, 983, 8, 980, 6, 0,
    0, 1, 0, 771, 771, 65277, 65277
  }, {
    "gost2001_gost94", ((void *)0), 60909, 809, 2, 811, 4, 0,
    0, 1, 0, 771, 771, 65277, 65277
  }
};

c_global static const SIGALG_LOOKUP legacy_rsa_sigalg = {
  "rsa_pkcs1_md5_sha1", ((void *)0), 0, 114, 9, 6, 0, 0,
  0, 1, 0, 769, 771, 65279, 65277
};

c_global static const uint16_t tls_default_sigalg[9] = {
  513, 0, 514, 515, 60909, 2112, 2113, 0,
  0
};

c_fn int ssl_setup_sigalgs(SSL_CTX * ctx) {
  size_t i;
  size_t cache_idx;
  size_t sigalgs_len;
  size_t enabled;
  const SIGALG_LOOKUP * lu;
  SIGALG_LOOKUP * cache = ((void *)0);
  uint16_t * tls12_sigalgs_list = ((void *)0);
  EVP_PKEY * tmpkey = EVP_PKEY_new();
  int ret = 0;
  if (ctx == ((void *)0))
    goto err;
  sigalgs_len = ((sizeof((sigalg_lookup_tbl))) / (sizeof(((sigalg_lookup_tbl)[0])))) + ctx->sigalg_list_len;
  cache = CRYPTO_calloc(sigalgs_len, (sizeof(const SIGALG_LOOKUP)), "ssl/t1_lib.c", 2357);
  if (cache == ((void *)0) || tmpkey == ((void *)0))
    goto err;
  tls12_sigalgs_list = CRYPTO_calloc(sigalgs_len, (sizeof(uint16_t)), "ssl/t1_lib.c", 2361);
  if (tls12_sigalgs_list == ((void *)0))
    goto err;
  ERR_set_mark();
  for (i = 0, lu = sigalg_lookup_tbl; i < ((sizeof((sigalg_lookup_tbl))) / (sizeof(((sigalg_lookup_tbl)[0])))); lu++, i++) {
    EVP_PKEY_CTX * pctx;
    cache[i] = *lu;
    if (lu->hash != 0 && ctx->ssl_digest_methods[lu->hash_idx] == ((void *)0)) {
      cache[i].available = 0;
      continue;
    }
    if (!EVP_PKEY_set_type(tmpkey, lu->sig)) {
      cache[i].available = 0;
      continue;
    }
    pctx = EVP_PKEY_CTX_new_from_pkey(ctx->libctx, tmpkey, ctx->propq);
    if (pctx == ((void *)0))
      cache[i].available = 0;
    EVP_PKEY_CTX_free(pctx);
  }
  cache_idx = ((sizeof((sigalg_lookup_tbl))) / (sizeof(((sigalg_lookup_tbl)[0]))));
  for (i = 0; i < ctx->sigalg_list_len; i++) {
    TLS_SIGALG_INFO si = ctx->sigalg_list[i];
    cache[cache_idx].name = si.name;
    cache[cache_idx].name12 = si.sigalg_name;
    cache[cache_idx].sigalg = si.code_point;
    tls12_sigalgs_list[cache_idx] = si.code_point;
    cache[cache_idx].hash = si.hash_name ? OBJ_txt2nid(si.hash_name) : 0;
    cache[cache_idx].hash_idx = ssl_get_md_idx(cache[cache_idx].hash);
    cache[cache_idx].sig = OBJ_txt2nid(si.sigalg_name);
    cache[cache_idx].sig_idx = (int)(i + 9);
    cache[cache_idx].sigandhash = OBJ_txt2nid(si.sigalg_name);
    cache[cache_idx].curve = 0;
    cache[cache_idx].mintls = 772;
    cache[cache_idx].maxtls = 772;
    cache[cache_idx].mindtls = 65276;
    cache[cache_idx].maxdtls = 65276;
    cache[cache_idx].available = 1;
    cache[cache_idx].advertise = 0;
    cache_idx++;
  }
  ERR_pop_to_mark();
  enabled = 0;
  for (i = 0; i < ((sizeof((tls12_sigalgs))) / (sizeof(((tls12_sigalgs)[0])))); ++i) {
    SIGALG_LOOKUP * ent = cache;
    size_t j;
    for (j = 0; j < sigalgs_len; ent++, j++) {
      if (ent->sigalg != tls12_sigalgs[i])
        continue;
      if (ent->available && !ent->advertise) {
        ent->advertise = 1;
        tls12_sigalgs_list[enabled++] = tls12_sigalgs[i];
      }
      break;
    }
  }
  for (i = ((sizeof((sigalg_lookup_tbl))) / (sizeof(((sigalg_lookup_tbl)[0])))); i < sigalgs_len; ++i) {
    SIGALG_LOOKUP * ent = &cache[i];
    if (ent->available && !ent->advertise)
      tls12_sigalgs_list[enabled++] = ent->sigalg;
  }
  ctx->sigalg_lookup_cache = cache;
  ctx->sigalg_lookup_cache_len = sigalgs_len;
  ctx->tls12_sigalgs = tls12_sigalgs_list;
  ctx->tls12_sigalgs_len = enabled;
  cache = ((void *)0);
  tls12_sigalgs_list = ((void *)0);
  ret = 1;
  err:
  CRYPTO_free(cache, "ssl/t1_lib.c", 2457);
  CRYPTO_free(tls12_sigalgs_list, "ssl/t1_lib.c", 2458);
  EVP_PKEY_free(tmpkey);
  return ret;
}

c_fn char * SSL_get1_builtin_sigalgs(OSSL_LIB_CTX * libctx) {
  size_t i;
  const SIGALG_LOOKUP * lu;
  EVP_PKEY * tmpkey = EVP_PKEY_new();
  char * retval = ((void *)0);
  for (i = 0, lu = sigalg_lookup_tbl; i < ((sizeof((sigalg_lookup_tbl))) / (sizeof(((sigalg_lookup_tbl)[0])))); lu++, i++) {
    EVP_PKEY_CTX * pctx;
    int enabled = 1;
    ERR_set_mark();
    if (lu->hash != 0) {
      EVP_MD * hash = EVP_MD_fetch(libctx, OBJ_nid2ln(lu->hash), ((void *)0));
      if (hash == ((void *)0)) {
        enabled = 0;
        ERR_pop_to_mark();
        continue;
      }
      EVP_MD_free(hash);
    }
    if (!EVP_PKEY_set_type(tmpkey, lu->sig)) {
      enabled = 0;
      ERR_pop_to_mark();
      continue;
    }
    pctx = EVP_PKEY_CTX_new_from_pkey(libctx, tmpkey, ((void *)0));
    if (pctx == ((void *)0))
      enabled = 0;
    ERR_pop_to_mark();
    EVP_PKEY_CTX_free(pctx);
    if (enabled) {
      const char * sa = lu->name;
      if (sa != ((void *)0)) {
        char * new;
        if (ossl_asprintf(&new, "%s%s%s", retval == ((void *)0) ? "" : retval, retval == ((void *)0) ? "" : ":", sa) < 0) {
          CRYPTO_free(retval, "ssl/t1_lib.c", 2512);
          EVP_PKEY_free(tmpkey);
          return ((void *)0);
        }
        CRYPTO_free(retval, "ssl/t1_lib.c", 2516);
        retval = new;
      } else {
        (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 2520, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      }
    }
  }
  EVP_PKEY_free(tmpkey);
  if (retval == ((void *)0))
    retval = CRYPTO_strdup("", "ssl/t1_lib.c", 2527);
  return retval;
}

c_fn static const SIGALG_LOOKUP * tls1_find_sigalg(const SSL_CTX * ctx, uint16_t sigalg) {
  const SIGALG_LOOKUP * lu = ctx->sigalg_lookup_cache;
  {
    size_t i = 0;
    for (; i < ctx->sigalg_lookup_cache_len; lu++, i++)
      if (lu->sigalg == sigalg)
        return lu;
  }
  return ((void *)0);
}

c_fn static const SIGALG_LOOKUP * tls1_lookup_sigalg(const SSL_CTX * ctx, uint16_t sigalg) {
  const SIGALG_LOOKUP * lu = tls1_find_sigalg(ctx, sigalg);
  return (lu != ((void *)0) && lu->available) ? lu : ((void *)0);
}

c_fn int tls1_lookup_md(SSL_CTX * ctx, const SIGALG_LOOKUP * lu, const EVP_MD * * pmd) {
  const EVP_MD * md;
  if (lu == ((void *)0))
    return 0;
  if (lu->hash == 0) {
    md = ((void *)0);
  } else {
    md = ssl_md(ctx, lu->hash_idx);
    if (md == ((void *)0))
      return 0;
  }
  if (pmd)
    *pmd = md;
  return 1;
}

c_fn static int rsa_pss_check_min_key_size(SSL_CTX * ctx, const EVP_PKEY * pkey, const SIGALG_LOOKUP * lu) {
  const EVP_MD * md;
  if (pkey == ((void *)0))
    return 0;
  if (!tls1_lookup_md(ctx, lu, &md) || md == ((void *)0))
    return 0;
  if (EVP_MD_get_size(md) <= 0)
    return 0;
  if (EVP_PKEY_get_size(pkey) < (2 * EVP_MD_get_size(md) + 2))
    return 0;
  return 1;
}

c_fn static const SIGALG_LOOKUP * tls1_get_legacy_sigalg(const SSL_CONNECTION * s, int idx) {
  if (idx == -1) {
    if (s->server) {
      size_t i;
      for (i = 0; i < s->ssl_pkey_num; i++) {
        const SSL_CERT_LOOKUP * clu = ssl_cert_lookup_by_idx(i, ((s)->ssl.ctx));
        if (clu == ((void *)0))
          continue;
        if (clu->amask & s->s3.tmp.new_cipher->algorithm_auth) {
          idx = (int)i;
          break;
        }
      }
      if (idx == 4 && s->s3.tmp.new_cipher->algorithm_auth != 32U) {
        int real_idx;
        for (real_idx = 6; real_idx >= 4; real_idx.-) {
          if (s->cert->pkeys[real_idx].privatekey != ((void *)0)) {
            idx = real_idx;
            break;
          }
        }
      } else
        if (idx == 5) {
          int real_idx;
          for (real_idx = 6; real_idx >= 5; real_idx.-) {
            if (s->cert->pkeys[real_idx].privatekey != ((void *)0)) {
              idx = real_idx;
              break;
            }
          }
        }
    } else {
      idx = (int)(s->cert->key - s->cert->pkeys);
    }
  }
  if (idx < 0 || idx >= (int)((sizeof((tls_default_sigalg))) / (sizeof(((tls_default_sigalg)[0])))))
    return ((void *)0);
  if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 2) || idx != 0) {
    const SIGALG_LOOKUP * lu = tls1_lookup_sigalg(((s)->ssl.ctx), tls_default_sigalg[idx]);
    if (lu == ((void *)0))
      return ((void *)0);
    if (!tls1_lookup_md(((s)->ssl.ctx), lu, ((void *)0)))
      return ((void *)0);
    if (!tls12_sigalg_allowed(s, (11 | (5 << 16)), lu))
      return ((void *)0);
    return lu;
  }
  if (!tls12_sigalg_allowed(s, (11 | (5 << 16)), &legacy_rsa_sigalg))
    return ((void *)0);
  return &legacy_rsa_sigalg;
}

c_fn int tls1_set_peer_legacy_sigalg(SSL_CONNECTION * s, const EVP_PKEY * pkey) {
  size_t idx;
  const SIGALG_LOOKUP * lu;
  if (ssl_cert_lookup_by_pkey(pkey, &idx, ((s)->ssl.ctx)) == ((void *)0))
    return 0;
  lu = tls1_get_legacy_sigalg(s, (int)idx);
  if (lu == ((void *)0))
    return 0;
  s->s3.tmp.peer_sigalg = lu;
  return 1;
}

c_fn size_t tls12_get_psigalgs(SSL_CONNECTION * s, int sent, const uint16_t * * psigs) {
  switch ((s->cert->cert_flags & 196608)) {
  case 196608:
    *psigs = suiteb_sigalgs;
  return ((sizeof((suiteb_sigalgs))) / (sizeof(((suiteb_sigalgs)[0]))));
  case 65536:
    *psigs = suiteb_sigalgs;
  return 1;
  case 131072:
    *psigs = suiteb_sigalgs + 1;
  return 1;
  }
  if ((s->server == sent) && s->cert->client_sigalgs != ((void *)0)) {
    *psigs = s->cert->client_sigalgs;
    return s->cert->client_sigalgslen;
  } else
    if (s->cert->conf_sigalgs) {
      *psigs = s->cert->conf_sigalgs;
      return s->cert->conf_sigalgslen;
    } else {
      *psigs = ((s)->ssl.ctx)->tls12_sigalgs;
      return ((s)->ssl.ctx)->tls12_sigalgs_len;
    }
}

c_fn int tls_check_sigalg_curve(const SSL_CONNECTION * s, int curve) {
  const uint16_t * sigs;
  size_t siglen;
  size_t i;
  if (s->cert->conf_sigalgs) {
    sigs = s->cert->conf_sigalgs;
    siglen = s->cert->conf_sigalgslen;
  } else {
    sigs = ((s)->ssl.ctx)->tls12_sigalgs;
    siglen = ((s)->ssl.ctx)->tls12_sigalgs_len;
  }
  for (i = 0; i < siglen; i++) {
    const SIGALG_LOOKUP * lu = tls1_lookup_sigalg(((s)->ssl.ctx), sigs[i]);
    if (lu == ((void *)0))
      continue;
    if (lu->sig == 408 && lu->curve != 0 && curve == lu->curve)
      return 1;
  }
  return 0;
}

c_fn static int sigalg_security_bits(SSL_CTX * ctx, const SIGALG_LOOKUP * lu) {
  const EVP_MD * md = ((void *)0);
  int secbits = 0;
  if (!tls1_lookup_md(ctx, lu, &md))
    return 0;
  if (md != ((void *)0)) {
    int md_type = EVP_MD_get_type(md);
    secbits = EVP_MD_get_size(md) * 4;
    if (secbits <= 0)
      return 0;
    if (md_type == 64)
      secbits = 64;
    else
      if (md_type == 114)
        secbits = 67;
      else
        if (md_type == 4)
          secbits = 39;
  } else {
    if (lu->sigalg == 2055)
      secbits = 128;
    else
      if (lu->sigalg == 2056)
        secbits = 224;
  }
  if ((secbits == 0) && (lu->sig_idx >= 9) && ((lu->sig_idx - 9) < (int)ctx->sigalg_list_len)) {
    secbits = ctx->sigalg_list[lu->sig_idx - 9].secbits;
  }
  return secbits;
}

c_fn static int tls_sigalg_compat(SSL_CONNECTION * sc, const SIGALG_LOOKUP * lu) {
  int minversion;
  int maxversion;
  int minproto;
  int maxproto;
  if (!lu->available)
    return 0;
  if (((&(sc)->ssl)->method->ssl3_enc->enc_flags & 8)) {
    if (sc->ssl.method->version == 131071) {
      minproto = sc->min_proto_version;
      maxproto = sc->max_proto_version;
    } else {
      maxproto = minproto = sc->version;
    }
    minversion = lu->mindtls;
    maxversion = lu->maxdtls;
  } else {
    if (sc->ssl.method->version == 65536) {
      minproto = sc->min_proto_version;
      maxproto = sc->max_proto_version;
    } else {
      maxproto = minproto = sc->version;
    }
    minversion = lu->mintls;
    maxversion = lu->maxtls;
  }
  if (minversion == -1 || maxversion == -1 || (minversion != 0 && maxproto != 0 && ssl_version_cmp(sc, minversion, maxproto) > 0) || (maxversion != 0 && minproto != 0 && ssl_version_cmp(sc, maxversion, minproto) < 0) || !tls12_sigalg_allowed(sc, (11 | (5 << 16)), lu))
    return 0;
  return 1;
}

c_fn int tls12_check_peer_sigalg(SSL_CONNECTION * s, uint16_t sig, EVP_PKEY * pkey) {
  const uint16_t * sent_sigs;
  const EVP_MD * md = ((void *)0);
  char sigalgstr[2];
  size_t sent_sigslen;
  size_t i;
  size_t cidx;
  int pkeyid = -1;
  const SIGALG_LOOKUP * lu;
  int secbits = 0;
  pkeyid = EVP_PKEY_get_id(pkey);
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    if (pkeyid == 116) {
      (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 2866, __func__), ossl_statem_fatal)((s), (47), (370), ((void *)0));
      return 0;
    }
    if (pkeyid == 6)
      pkeyid = 912;
  }
  lu = tls1_lookup_sigalg(((s)->ssl.ctx), sig);
  if (lu == ((void *)0) || !tls_sigalg_compat(s, lu)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 2877, __func__), ossl_statem_fatal)((s), (47), (370), ((void *)0));
    return 0;
  }
  if (pkeyid == -1) {
    const SSL_CERT_LOOKUP * scl = ssl_cert_lookup_by_pkey(pkey, ((void *)0), ((s)->ssl.ctx));
    if (scl == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 2886, __func__), ossl_statem_fatal)((s), (47), (370), ((void *)0));
      return 0;
    }
    pkeyid = scl->pkey_nid;
  }
  if (pkeyid == -1) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 2894, __func__), ossl_statem_fatal)((s), (47), (370), ((void *)0));
    return -1;
  }
  if ((((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && (lu->hash == 64 || lu->hash == 675)) || (pkeyid != lu->sig && (lu->sig != 912 || pkeyid != 6))) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 2906, __func__), ossl_statem_fatal)((s), (47), (370), ((void *)0));
    return 0;
  }
  if (!ssl_cert_lookup_by_nid((pkeyid == 912) ? EVP_PKEY_get_id(pkey) : pkeyid, &cidx, ((s)->ssl.ctx)) || lu->sig_idx != (int)cidx) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 2914, __func__), ossl_statem_fatal)((s), (47), (370), ((void *)0));
    return 0;
  }
  if (pkeyid == 408) {
    if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) || (s->cert->cert_flags & 196608)) {
      int curve = ssl_get_EC_curve_nid(pkey);
      if (lu->curve != 0 && curve != lu->curve) {
        (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 2930, __func__), ossl_statem_fatal)((s), (47), (378), ((void *)0));
        return 0;
      }
    }
    if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
      if (!tls1_check_group_id(s, tls1_get_group_id(pkey), 1)) {
        (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 2937, __func__), ossl_statem_fatal)((s), (47), (378), ((void *)0));
        return 0;
      }
      if ((s->cert->cert_flags & 196608)) {
        if (sig != 1027 && sig != 1283) {
          (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 2945, __func__), ossl_statem_fatal)((s), (40), (370), ((void *)0));
          return 0;
        }
      }
    }
  } else
    if ((s->cert->cert_flags & 196608)) {
      (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 2951, __func__), ossl_statem_fatal)((s), (40), (370), ((void *)0));
      return 0;
    }
  sent_sigslen = tls12_get_psigalgs(s, 1, &sent_sigs);
  for (i = 0; i < sent_sigslen; i++, sent_sigs++) {
    if (sig == *sent_sigs)
      break;
  }
  if (i == sent_sigslen && (lu->hash != 64 || s->cert->cert_flags & (196608 | 1U))) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 2963, __func__), ossl_statem_fatal)((s), (40), (370), ((void *)0));
    return 0;
  }
  if (!tls1_lookup_md(((s)->ssl.ctx), lu, &md)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 2967, __func__), ossl_statem_fatal)((s), (40), (368), ((void *)0));
    return 0;
  }
  sigalgstr[0] = (sig >> 8) & 255;
  sigalgstr[1] = sig & 255;
  secbits = sigalg_security_bits(((s)->ssl.ctx), lu);
  if (secbits == 0 || !ssl_security(s, (13 | (5 << 16)), secbits, md != ((void *)0) ? EVP_MD_get_type(md) : 0, (void *)sigalgstr)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 2978, __func__), ossl_statem_fatal)((s), (40), (370), ((void *)0));
    return 0;
  }
  s->s3.tmp.peer_sigalg = lu;
  return 1;
}

c_fn int SSL_get_peer_signature_type_nid(const SSL * s, int * pnid) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (sc->s3.tmp.peer_sigalg == ((void *)0))
    return 0;
  *pnid = sc->s3.tmp.peer_sigalg->sig;
  return 1;
}

c_fn int SSL_get_signature_type_nid(const SSL * s, int * pnid) {
  const SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (const SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (const SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (sc->s3.tmp.sigalg == ((void *)0))
    return 0;
  *pnid = sc->s3.tmp.sigalg->sig;
  return 1;
}

c_fn int ssl_set_client_disabled(SSL_CONNECTION * s) {
  s->s3.tmp.mask_a = 0;
  s->s3.tmp.mask_k = 0;
  ssl_set_sig_mask(&s->s3.tmp.mask_a, s, (14 | (5 << 16)));
  if (ssl_get_min_max_version(s, &s->s3.tmp.min_ver, &s->s3.tmp.max_ver, ((void *)0)) != 0)
    return 0;
  if (!s->psk_client_callback) {
    s->s3.tmp.mask_a |= 16U;
    s->s3.tmp.mask_k |= (8U | 64U | 128U | 256U);
  }
  if (!(s->srp_ctx.srp_Mask & 32U)) {
    s->s3.tmp.mask_a |= 64U;
    s->s3.tmp.mask_k |= 32U;
  }
  return 1;
}

c_fn int ssl_cipher_disabled(const SSL_CONNECTION * s, const SSL_CIPHER * c, int op) {
  int minversion = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? c->min_dtls : c->min_tls;
  int maxversion = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? c->max_dtls : c->max_tls;
  if (c->algorithm_mkey & s->s3.tmp.mask_k || c->algorithm_auth & s->s3.tmp.mask_a)
    return 1;
  if (s->s3.tmp.max_ver == 0)
    return 1;
  if ((((s)->s3.flags & 16384) != 0))
    switch (SSL_CIPHER_get_id(c)) {
    case 50336513:
    case 50336514:
    case 50336515:
      break;
    default:
      return 1;
    }
  if (ssl_version_cmp(s, minversion, s->s3.tmp.max_ver) > 0 || ssl_version_cmp(s, maxversion, s->s3.tmp.min_ver) < 0)
    return 1;
  return !ssl_security(s, op, c->strength_bits, 0, (void *)c);
}

c_fn int tls_use_ticket(SSL_CONNECTION * s) {
  if ((s->options & ((uint64_t)1 << (uint64_t)14)))
    return 0;
  return ssl_security(s, (10 | 0), 0, 0, ((void *)0));
}

c_fn int tls1_set_server_sigalgs(SSL_CONNECTION * s) {
  size_t i;
  CRYPTO_free(s->shared_sigalgs, "ssl/t1_lib.c", 3097);
  s->shared_sigalgs = ((void *)0);
  s->shared_sigalgslen = 0;
  if (s->s3.tmp.valid_flags)
    memset(s->s3.tmp.valid_flags, 0, s->ssl_pkey_num * (sizeof(uint32_t)));
  else
    s->s3.tmp.valid_flags = CRYPTO_calloc(s->ssl_pkey_num, (sizeof(uint32_t)), "ssl/t1_lib.c", 3105);
  if (s->s3.tmp.valid_flags == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 3107, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (s->s3.tmp.peer_cert_sigalgs == ((void *)0) && s->s3.tmp.peer_sigalgs == ((void *)0)) {
    const uint16_t * sent_sigs;
    size_t sent_sigslen = tls12_get_psigalgs(s, 1, &sent_sigs);
    for (i = 0; i < s->ssl_pkey_num; i++) {
      const SIGALG_LOOKUP * lu = tls1_get_legacy_sigalg(s, (int)i);
      size_t j;
      if (lu == ((void *)0))
        continue;
      for (j = 0; j < sent_sigslen; j++) {
        if (lu->sigalg == sent_sigs[j]) {
          s->s3.tmp.valid_flags[i] = 2;
          break;
        }
      }
    }
    return 1;
  }
  if (!tls1_process_sigalgs(s)) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 3137, __func__), ossl_statem_fatal)((s), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (s->shared_sigalgs != ((void *)0))
    return 1;
  (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 3145, __func__), ossl_statem_fatal)((s), (40), (376), ((void *)0));
  return 0;
}

c_fn SSL_TICKET_STATUS tls_get_ticket_from_client(SSL_CONNECTION * s, CLIENTHELLO_MSG * hello, SSL_SESSION * * ret) {
  size_t size;
  RAW_EXTENSION * ticketext;
  *ret = ((void *)0);
  s->ext.ticket_expected = 0;
  if (!tls_use_ticket(s))
    return 2;
  ticketext = &hello->pre_proc_exts[TLSEXT_IDX_session_ticket];
  if (!ticketext->present)
    return 2;
  size = PACKET_remaining(&ticketext->data);
  return tls_decrypt_ticket(s, PACKET_data(&ticketext->data), size, hello->session_id, hello->session_id_len, ret);
}

c_fn SSL_TICKET_STATUS tls_decrypt_ticket(SSL_CONNECTION * s, const unsigned char * etick, size_t eticklen, const unsigned char * sess_id, size_t sesslen, SSL_SESSION * * psess) {
  SSL_SESSION * sess = ((void *)0);
  unsigned char * sdec;
  const unsigned char * p;
  int slen;
  int ivlen;
  int renew_ticket = 0;
  int declen;
  SSL_TICKET_STATUS ret = 1;
  size_t mlen;
  unsigned char tick_hmac[64];
  SSL_HMAC hctx;
  SSL_HMAC * constructed_hctx = ((void *)0);
  EVP_CIPHER_CTX * ctx = ((void *)0);
  SSL_CTX * tctx = s->session_ctx;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (eticklen == 0) {
    ret = 3;
    goto end;
  }
  if (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && s->ext.session_secret_cb) {
    ret = 4;
    goto end;
  }
  if (eticklen < 16 + 16) {
    ret = 4;
    goto end;
  }
  if ((constructed_hctx = ssl_hmac_construct(tctx, &hctx)) == ((void *)0)) {
    ret = 0;
    goto end;
  }
  ctx = EVP_CIPHER_CTX_new();
  if (ctx == ((void *)0)) {
    ret = 0;
    goto end;
  }
  if (tctx->ext.ticket_key_evp_cb != ((void *)0) || tctx->ext.ticket_key_cb != ((void *)0)) {
    unsigned char * nctick = (unsigned char *)etick;
    int rv = 0;
    if (tctx->ext.ticket_key_evp_cb != ((void *)0))
      rv = tctx->ext.ticket_key_evp_cb(((s)->user_ssl), nctick, nctick + 16, ctx, ssl_hmac_get0_EVP_MAC_CTX(&hctx), 0);
    else
      if (tctx->ext.ticket_key_cb != ((void *)0))
        rv = tctx->ext.ticket_key_cb(((s)->user_ssl), nctick, nctick + 16, ctx, ssl_hmac_get0_HMAC_CTX(&hctx), 0);
    if (rv < 0) {
      ret = 1;
      goto end;
    }
    if (rv == 0) {
      ret = 4;
      goto end;
    }
    if (rv == 2)
      renew_ticket = 1;
  } else {
    if (memcmp(etick, tctx->ext.tick_key_name, 16) != 0) {
      ret = 4;
      goto end;
    }
    if (ssl_hmac_init(&hctx, tctx->ext.secure->tick_hmac_key, (sizeof((tctx->ext.secure->tick_hmac_key))), "SHA256") <= 0 || EVP_DecryptInit_ex(ctx, tctx->tktenc, ((void *)0), tctx->ext.secure->tick_aes_key, etick + 16) <= 0) {
      ret = 1;
      goto end;
    }
    if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)))
      renew_ticket = 1;
  }
  mlen = ssl_hmac_size(&hctx);
  if (mlen == 0) {
    ret = 1;
    goto end;
  }
  ivlen = EVP_CIPHER_CTX_get_iv_length(ctx);
  if (ivlen < 0) {
    ret = 1;
    goto end;
  }
  if (eticklen <= 16 + ivlen + mlen) {
    ret = 4;
    goto end;
  }
  eticklen -= mlen;
  if (ssl_hmac_update(&hctx, etick, eticklen) <= 0 || ssl_hmac_final(&hctx, tick_hmac, ((void *)0), (sizeof((tick_hmac)))) <= 0) {
    ret = 1;
    goto end;
  }
  if (CRYPTO_memcmp(tick_hmac, etick + eticklen, mlen)) {
    ret = 4;
    goto end;
  }
  p = etick + 16 + ivlen;
  eticklen -= 16 + ivlen;
  sdec = CRYPTO_malloc(eticklen, "ssl/t1_lib.c", 3353);
  if (sdec == ((void *)0) || EVP_DecryptUpdate(ctx, sdec, &slen, p, (int)eticklen) <= 0) {
    CRYPTO_free(sdec, "ssl/t1_lib.c", 3355);
    ret = 1;
    goto end;
  }
  if (EVP_DecryptFinal(ctx, sdec + slen, &declen) <= 0) {
    CRYPTO_free(sdec, "ssl/t1_lib.c", 3360);
    ret = 4;
    goto end;
  }
  slen += declen;
  p = sdec;
  sess = d2i_SSL_SESSION_ex(((void *)0), &p, slen, sctx->libctx, sctx->propq);
  slen -= (int)(p - sdec);
  CRYPTO_free(sdec, "ssl/t1_lib.c", 3369);
  if (sess) {
    if (slen != 0) {
      SSL_SESSION_free(sess);
      sess = ((void *)0);
      ret = 4;
      goto end;
    }
    if (sesslen) {
      memcpy(sess->session_id, sess_id, sesslen);
      sess->session_id_length = sesslen;
    }
    if (renew_ticket)
      ret = 6;
    else
      ret = 5;
    goto end;
  }
  ERR_clear_error();
  ret = 4;
  end:
  EVP_CIPHER_CTX_free(ctx);
  ssl_hmac_destruct(constructed_hctx);
  if (s->session_ctx->decrypt_ticket_cb != ((void *)0) && (ret == 3 || ret == 4 || ret == 5 || ret == 6)) {
    size_t keyname_len = eticklen;
    int retcb;
    if (keyname_len > 16)
      keyname_len = 16;
    retcb = s->session_ctx->decrypt_ticket_cb((&(s)->ssl), sess, etick, keyname_len, ret, s->session_ctx->ticket_cb_data);
    switch (retcb) {
    case 0:
      ret = 1;
    break;
    case 1:
      ret = 2;
    SSL_SESSION_free(sess);
    sess = ((void *)0);
    break;
    case 2:
      if (ret != 3 && ret != 4)
        ret = 4;
    SSL_SESSION_free(sess);
    sess = ((void *)0);
    break;
    case 3:
    case 4:
      if (ret != 5 && ret != 6)
        ret = 1;
      else
        if (retcb == 3)
          ret = 5;
        else
          ret = 6;
    break;
    default:
      ret = 1;
    }
  }
  if (s->ext.session_secret_cb == ((void *)0) || ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    switch (ret) {
    case 4:
    case 6:
    case 3:
      s->ext.ticket_expected = 1;
    }
  }
  *psess = sess;
  return ret;
}

c_fn static int tls12_sigalg_allowed(const SSL_CONNECTION * s, int op, const SIGALG_LOOKUP * lu) {
  unsigned char sigalgstr[2];
  int secbits;
  const int version1_3 = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 65276 : 772;
  if (lu == ((void *)0) || !lu->available)
    return 0;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && lu->sig == 116)
    return 0;
  if (!s->server && s->s3.tmp.min_ver != 0 && ssl_version_cmp(s, s->s3.tmp.min_ver, version1_3) >= 0 && (lu->sig == 116 || lu->hash_idx == 1 || lu->hash_idx == 0 || lu->hash_idx == 10))
    return 0;
  if (ssl_cert_is_disabled(((s)->ssl.ctx), lu->sig_idx))
    return 0;
  if (lu->sig == 979 || lu->sig == 980 || lu->sig == 811) {
    int any_version = ((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) ? 131071 : 65536;
    if (s->server && ((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)))
      return 0;
    if (!s->server && (&(s)->ssl)->method->version == any_version && s->s3.tmp.max_ver != 0 && ssl_version_cmp(s, s->s3.tmp.max_ver, version1_3) >= 0) {
      int i;
      int num;
      struct stack_st_SSL_CIPHER * sk;
      if (s->s3.tmp.min_ver != 0 && ssl_version_cmp(s, s->s3.tmp.min_ver, version1_3) >= 0)
        return 0;
      sk = SSL_get_ciphers((&(s)->ssl));
      num = sk != ((void *)0) ? OPENSSL_sk_num(ossl_check_const_SSL_CIPHER_sk_type(sk)) : 0;
      for (i = 0; i < num; i++) {
        const SSL_CIPHER * c;
        c = ((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(sk), (i)));
        if (ssl_cipher_disabled(s, c, (1 | (1 << 16))))
          continue;
        if ((c->algorithm_mkey & (16U | 512U)) != 0)
          break;
      }
      if (i == num)
        return 0;
    }
  }
  secbits = sigalg_security_bits(((s)->ssl.ctx), lu);
  sigalgstr[0] = (lu->sigalg >> 8) & 255;
  sigalgstr[1] = lu->sigalg & 255;
  return ssl_security(s, op, secbits, lu->hash, (void *)sigalgstr);
}

c_fn void ssl_set_sig_mask(uint32_t * pmask_a, SSL_CONNECTION * s, int op) {
  const uint16_t * sigalgs;
  size_t i;
  size_t sigalgslen;
  uint32_t disabled_mask = 1U | 2U | 8U;
  sigalgslen = tls12_get_psigalgs(s, 1, &sigalgs);
  for (i = 0; i < sigalgslen; i++, sigalgs++) {
    const SIGALG_LOOKUP * lu = tls1_lookup_sigalg(((s)->ssl.ctx), *sigalgs);
    const SSL_CERT_LOOKUP * clu;
    if (lu == ((void *)0))
      continue;
    clu = ssl_cert_lookup_by_idx(lu->sig_idx, ((s)->ssl.ctx));
    if (clu == ((void *)0))
      continue;
    if ((clu->amask & disabled_mask) != 0 && tls12_sigalg_allowed(s, op, lu))
      disabled_mask &= ~clu->amask;
  }
  *pmask_a |= disabled_mask;
}

c_fn int tls12_copy_sigalgs(SSL_CONNECTION * s, WPACKET * pkt, const uint16_t * psig, size_t psiglen) {
  size_t i;
  int rv = 0;
  for (i = 0; i < psiglen; i++, psig++) {
    const SIGALG_LOOKUP * lu = tls1_lookup_sigalg(((s)->ssl.ctx), *psig);
    if (lu == ((void *)0) || !tls_sigalg_compat(s, lu))
      continue;
    if (!WPACKET_put_bytes__((pkt), (*psig), 2))
      return 0;
    if (rv == 0 && (!((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) || (lu->sig != 6 && lu->hash != 64 && lu->hash != 675)))
      rv = 1;
  }
  if (rv == 0)
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 3608, __func__), ERR_set_error)((20), (118), ((void *)0));
  return rv;
}

c_fn static size_t tls12_shared_sigalgs(SSL_CONNECTION * s, const SIGALG_LOOKUP * * shsig, const uint16_t * pref, size_t preflen, const uint16_t * allow, size_t allowlen) {
  const uint16_t * ptmp;
  const uint16_t * atmp;
  size_t i;
  size_t j;
  size_t nmatch = 0;
  for (i = 0, ptmp = pref; i < preflen; i++, ptmp++) {
    const SIGALG_LOOKUP * lu = tls1_lookup_sigalg(((s)->ssl.ctx), *ptmp);
    if (lu == ((void *)0) || !tls12_sigalg_allowed(s, (12 | (5 << 16)), lu))
      continue;
    for (j = 0, atmp = allow; j < allowlen; j++, atmp++) {
      if (*ptmp == *atmp) {
        nmatch++;
        if (shsig)
          *shsig++ = lu;
        break;
      }
    }
  }
  return nmatch;
}

c_fn static int tls1_set_shared_sigalgs(SSL_CONNECTION * s) {
  const uint16_t * pref;
  const uint16_t * allow;
  const uint16_t * conf;
  size_t preflen;
  size_t allowlen;
  size_t conflen;
  size_t nmatch;
  const SIGALG_LOOKUP * * salgs = ((void *)0);
  CERT * c = s->cert;
  unsigned int is_suiteb = (s->cert->cert_flags & 196608);
  CRYPTO_free(s->shared_sigalgs, "ssl/t1_lib.c", 3649);
  s->shared_sigalgs = ((void *)0);
  s->shared_sigalgslen = 0;
  if (!s->server && c->client_sigalgs && !is_suiteb) {
    conf = c->client_sigalgs;
    conflen = c->client_sigalgslen;
  } else
    if (c->conf_sigalgs && !is_suiteb) {
      conf = c->conf_sigalgs;
      conflen = c->conf_sigalgslen;
    } else
      conflen = tls12_get_psigalgs(s, 0, &conf);
  if (s->options & ((uint64_t)1 << (uint64_t)22) || is_suiteb) {
    pref = conf;
    preflen = conflen;
    allow = s->s3.tmp.peer_sigalgs;
    allowlen = s->s3.tmp.peer_sigalgslen;
  } else {
    allow = conf;
    allowlen = conflen;
    pref = s->s3.tmp.peer_sigalgs;
    preflen = s->s3.tmp.peer_sigalgslen;
  }
  nmatch = tls12_shared_sigalgs(s, ((void *)0), pref, preflen, allow, allowlen);
  if (nmatch) {
    if ((salgs = CRYPTO_malloc_array(nmatch, (sizeof((*salgs))), "ssl/t1_lib.c", 3674)) == ((void *)0))
      return 0;
    nmatch = tls12_shared_sigalgs(s, salgs, pref, preflen, allow, allowlen);
  } else {
    salgs = ((void *)0);
  }
  s->shared_sigalgs = salgs;
  s->shared_sigalgslen = nmatch;
  return 1;
}

c_fn int tls1_save_u16(PACKET * pkt, uint16_t * * pdest, size_t * pdestlen, size_t maxnum) {
  unsigned int stmp;
  size_t size;
  size_t i;
  uint16_t * buf;
  size = PACKET_remaining(pkt);
  if (size == 0 || (size & 1) != 0)
    return 0;
  size >>= 1;
  if (size > maxnum)
    size = maxnum;
  if ((buf = CRYPTO_malloc_array(size, (sizeof((*buf))), "ssl/t1_lib.c", 3706)) == ((void *)0))
    return 0;
  for (i = 0; i < size && PACKET_get_net_2(pkt, &stmp); i++)
    buf[i] = stmp;
  if (i != size) {
    CRYPTO_free(buf, "ssl/t1_lib.c", 3712);
    return 0;
  }
  CRYPTO_free(*pdest, "ssl/t1_lib.c", 3716);
  *pdest = buf;
  *pdestlen = size;
  return 1;
}

c_fn int tls1_save_sigalgs(SSL_CONNECTION * s, PACKET * pkt, int cert) {
  if (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 2))
    return 1;
  if (s->cert == ((void *)0))
    return 0;
  if (cert)
    return tls1_save_u16(pkt, &s->s3.tmp.peer_cert_sigalgs, &s->s3.tmp.peer_cert_sigalgslen, 128);
  else
    return tls1_save_u16(pkt, &s->s3.tmp.peer_sigalgs, &s->s3.tmp.peer_sigalgslen, 128);
}

c_fn int tls1_process_sigalgs(SSL_CONNECTION * s) {
  size_t i;
  uint32_t * pvalid = s->s3.tmp.valid_flags;
  if (!tls1_set_shared_sigalgs(s))
    return 0;
  for (i = 0; i < s->ssl_pkey_num; i++)
    pvalid[i] = 0;
  for (i = 0; i < s->shared_sigalgslen; i++) {
    const SIGALG_LOOKUP * sigptr = s->shared_sigalgs[i];
    int idx = sigptr->sig_idx;
    if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && sigptr->sig == 6)
      continue;
    if (pvalid[idx] == 0 && !ssl_cert_is_disabled(((s)->ssl.ctx), idx))
      pvalid[idx] = 256 | 2;
  }
  return 1;
}

c_fn int SSL_get_sigalgs(SSL * s, int idx, int * psign, int * phash, int * psignhash, unsigned char * rsig, unsigned char * rhash) {
  uint16_t * psig;
  int numsigalgs;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  numsigalgs = (int)sc->s3.tmp.peer_sigalgslen;
  if (idx >= numsigalgs || (psig = sc->s3.tmp.peer_sigalgs) == ((void *)0))
    return 0;
  if (idx >= 0) {
    const SIGALG_LOOKUP * lu;
    psig += idx;
    if (rhash != ((void *)0))
      *rhash = (unsigned char)((*psig >> 8) & 255);
    if (rsig != ((void *)0))
      *rsig = (unsigned char)(*psig & 255);
    lu = tls1_lookup_sigalg(((sc)->ssl.ctx), *psig);
    if (psign != ((void *)0))
      *psign = lu != ((void *)0) ? lu->sig : 0;
    if (phash != ((void *)0))
      *phash = lu != ((void *)0) ? lu->hash : 0;
    if (psignhash != ((void *)0))
      *psignhash = lu != ((void *)0) ? lu->sigandhash : 0;
  }
  return (int)numsigalgs;
}

c_fn int SSL_get_shared_sigalgs(SSL * s, int idx, int * psign, int * phash, int * psignhash, unsigned char * rsig, unsigned char * rhash) {
  const SIGALG_LOOKUP * shsigalgs;
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  if (sc->shared_sigalgs == ((void *)0) || idx < 0 || idx >= (int)sc->shared_sigalgslen || sc->shared_sigalgslen > 2147483647)
    return 0;
  shsigalgs = sc->shared_sigalgs[idx];
  if (phash != ((void *)0))
    *phash = shsigalgs->hash;
  if (psign != ((void *)0))
    *psign = shsigalgs->sig;
  if (psignhash != ((void *)0))
    *psignhash = shsigalgs->sigandhash;
  if (rsig != ((void *)0))
    *rsig = (unsigned char)(shsigalgs->sigalg & 255);
  if (rhash != ((void *)0))
    *rhash = (unsigned char)((shsigalgs->sigalg >> 8) & 255);
  return (int)sc->shared_sigalgslen;
}

c_fn int SSL_get0_sigalg(SSL * s, int idx, unsigned int * codepoint, const char * * name) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  const SIGALG_LOOKUP * lu;
  uint16_t * psig;
  int numsigalgs;
  if (sc == ((void *)0))
    return 0;
  numsigalgs = (int)sc->s3.tmp.peer_sigalgslen;
  if (idx >= numsigalgs || (psig = sc->s3.tmp.peer_sigalgs) == ((void *)0))
    return 0;
  if (idx >= 0) {
    if (codepoint != ((void *)0))
      *codepoint = psig[idx];
    lu = tls1_find_sigalg(((sc)->ssl.ctx), psig[idx]);
    if (name != ((void *)0))
      *name = lu == ((void *)0) ? ((void *)0) : lu->name;
  }
  return numsigalgs;
}

c_fn int SSL_get0_shared_sigalg(SSL * s, int idx, unsigned int * codepoint, const char * * name) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  const SIGALG_LOOKUP * lu;
  int numsigalgs;
  if (sc == ((void *)0))
    return 0;
  numsigalgs = (int)sc->shared_sigalgslen;
  if (idx >= numsigalgs || sc->shared_sigalgs == ((void *)0))
    return 0;
  if (idx >= 0) {
    lu = sc->shared_sigalgs[idx];
    if (codepoint != ((void *)0))
      *codepoint = lu->sigalg;
    if (name != ((void *)0))
      *name = lu->name;
  }
  return numsigalgs;
}

c_typedef struct {
  size_t sigalgcnt;
  uint16_t sigalgs[62];
  SSL_CTX * ctx;
} sig_cb_st;

c_fn static void get_sigorhash(int * psig, int * phash, const char * str) {
  if (OPENSSL_strcasecmp(str, "RSA") == 0) {
    *psig = 6;
  } else
    if (OPENSSL_strcasecmp(str, "RSA-PSS") == 0 || OPENSSL_strcasecmp(str, "PSS") == 0) {
      *psig = 912;
    } else
      if (OPENSSL_strcasecmp(str, "DSA") == 0) {
        *psig = 116;
      } else
        if (OPENSSL_strcasecmp(str, "ECDSA") == 0) {
          *psig = 408;
        } else {
          *phash = OBJ_sn2nid(str);
          if (*phash == 0)
            *phash = OBJ_ln2nid(str);
        }
}

c_fn static int sig_cb(const char * elem, int len, void * arg) {
  sig_cb_st * sarg = arg;
  size_t i = 0;
  const SIGALG_LOOKUP * s;
  char etmp[40];
  char * p;
  const char * iana;
  const char * alias;
  int sig_alg = 0;
  int hash_alg = 0;
  int ignore_unknown = 0;
  if (elem == ((void *)0))
    return 0;
  if (elem[0] == '?') {
    ignore_unknown = 1;
    ++elem;
    .-len;
  }
  if (sarg->sigalgcnt == (((sizeof((sigalg_lookup_tbl))) / (sizeof(((sigalg_lookup_tbl)[0])))) * 2))
    return 0;
  if (len > (int)((sizeof((etmp))) - 1))
    return 0;
  memcpy(etmp, elem, len);
  etmp[len] = 0;
  p = strchr(etmp, '+');
  if (p == ((void *)0)) {
    if (sarg->ctx != ((void *)0)) {
      for (i = 0; i < sarg->ctx->sigalg_lookup_cache_len; i++) {
        iana = sarg->ctx->sigalg_lookup_cache[i].name;
        alias = sarg->ctx->sigalg_lookup_cache[i].name12;
        if ((alias != ((void *)0) && OPENSSL_strcasecmp(etmp, alias) == 0) || OPENSSL_strcasecmp(etmp, iana) == 0) {
          if (!sarg->ctx->sigalg_lookup_cache[i].available)
            return 1;
          sarg->sigalgs[sarg->sigalgcnt++] = sarg->ctx->sigalg_lookup_cache[i].sigalg;
          goto found;
        }
      }
    } else {
      for (i = 0, s = sigalg_lookup_tbl; i < ((sizeof((sigalg_lookup_tbl))) / (sizeof(((sigalg_lookup_tbl)[0])))); i++, s++) {
        iana = s->name;
        alias = s->name12;
        if ((alias != ((void *)0) && OPENSSL_strcasecmp(etmp, alias) == 0) || OPENSSL_strcasecmp(etmp, iana) == 0) {
          sarg->sigalgs[sarg->sigalgcnt++] = s->sigalg;
          goto found;
        }
      }
    }
  } else {
    *p = 0;
    p++;
    if (*p == 0)
      return 0;
    get_sigorhash(&sig_alg, &hash_alg, etmp);
    get_sigorhash(&sig_alg, &hash_alg, p);
    if (sig_alg != 0 && hash_alg != 0) {
      if (sarg->ctx != ((void *)0)) {
        for (i = 0; i < sarg->ctx->sigalg_lookup_cache_len; i++) {
          s = &sarg->ctx->sigalg_lookup_cache[i];
          if (s->hash == hash_alg && s->sig == sig_alg) {
            if (!sarg->ctx->sigalg_lookup_cache[i].available)
              return 1;
            sarg->sigalgs[sarg->sigalgcnt++] = s->sigalg;
            goto found;
          }
        }
      } else {
        for (i = 0; i < ((sizeof((sigalg_lookup_tbl))) / (sizeof(((sigalg_lookup_tbl)[0])))); i++) {
          s = &sigalg_lookup_tbl[i];
          if (s->hash == hash_alg && s->sig == sig_alg) {
            sarg->sigalgs[sarg->sigalgcnt++] = s->sigalg;
            goto found;
          }
        }
      }
    }
  }
  return ignore_unknown;
  found:
  for (i = 0; i < sarg->sigalgcnt - 1; i++) {
    if (sarg->sigalgs[i] == sarg->sigalgs[sarg->sigalgcnt - 1]) {
      sarg->sigalgcnt.-;
      return 1;
    }
  }
  return 1;
}

c_fn int tls1_set_sigalgs_list(SSL_CTX * ctx, CERT * c, const char * str, int client) {
  sig_cb_st sig;
  sig.sigalgcnt = 0;
  sig.ctx = ctx;
  if (!CONF_parse_list(str, ':', 1, sig_cb, &sig))
    return 0;
  if (sig.sigalgcnt == 0) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 4033, __func__), ERR_set_error)(20, (262 | (2 << 18L)), "No valid signature algorithms in '%s'", str);
    return 0;
  }
  if (c == ((void *)0))
    return 1;
  return tls1_set_raw_sigalgs(c, sig.sigalgs, sig.sigalgcnt, client);
}

c_fn int tls1_set_raw_sigalgs(CERT * c, const uint16_t * psigs, size_t salglen, int client) {
  uint16_t * sigalgs;
  if ((sigalgs = CRYPTO_malloc_array(salglen, (sizeof((*sigalgs))), "ssl/t1_lib.c", 4047)) == ((void *)0))
    return 0;
  memcpy(sigalgs, psigs, salglen * (sizeof((*sigalgs))));
  if (client) {
    CRYPTO_free(c->client_sigalgs, "ssl/t1_lib.c", 4052);
    c->client_sigalgs = sigalgs;
    c->client_sigalgslen = salglen;
  } else {
    CRYPTO_free(c->conf_sigalgs, "ssl/t1_lib.c", 4056);
    c->conf_sigalgs = sigalgs;
    c->conf_sigalgslen = salglen;
  }
  return 1;
}

c_fn int tls1_set_sigalgs(CERT * c, const int * psig_nids, size_t salglen, int client) {
  uint16_t * sigalgs;
  uint16_t * sptr;
  size_t i;
  if (salglen & 1)
    return 0;
  if ((sigalgs = CRYPTO_malloc_array(salglen / 2, (sizeof((*sigalgs))), "ssl/t1_lib.c", 4071)) == ((void *)0))
    return 0;
  for (i = 0, sptr = sigalgs; i < salglen; i += 2) {
    size_t j;
    const SIGALG_LOOKUP * curr;
    int md_id = *psig_nids++;
    int sig_id = *psig_nids++;
    for (j = 0, curr = sigalg_lookup_tbl; j < ((sizeof((sigalg_lookup_tbl))) / (sizeof(((sigalg_lookup_tbl)[0])))); j++, curr++) {
      if (curr->hash == md_id && curr->sig == sig_id) {
        *sptr++ = curr->sigalg;
        break;
      }
    }
    if (j == ((sizeof((sigalg_lookup_tbl))) / (sizeof(((sigalg_lookup_tbl)[0])))))
      goto err;
  }
  if (client) {
    CRYPTO_free(c->client_sigalgs, "ssl/t1_lib.c", 4092);
    c->client_sigalgs = sigalgs;
    c->client_sigalgslen = salglen / 2;
  } else {
    CRYPTO_free(c->conf_sigalgs, "ssl/t1_lib.c", 4096);
    c->conf_sigalgs = sigalgs;
    c->conf_sigalgslen = salglen / 2;
  }
  return 1;
  err:
  CRYPTO_free(sigalgs, "ssl/t1_lib.c", 4104);
  return 0;
}

c_fn static int tls1_check_sig_alg(SSL_CONNECTION * s, X509 * x, int default_nid) {
  int sig_nid;
  int use_pc_sigalgs = 0;
  size_t i;
  const SIGALG_LOOKUP * sigalg;
  size_t sigalgslen;
  if (default_nid == -1 || X509_self_signed(x, 0))
    return 1;
  sig_nid = X509_get_signature_nid(x);
  if (default_nid)
    return sig_nid == default_nid ? 1 : 0;
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536)) && s->s3.tmp.peer_cert_sigalgs != ((void *)0)) {
    sigalgslen = s->s3.tmp.peer_cert_sigalgslen;
    use_pc_sigalgs = 1;
  } else {
    sigalgslen = s->shared_sigalgslen;
  }
  for (i = 0; i < sigalgslen; i++) {
    int mdnid;
    int pknid;
    sigalg = use_pc_sigalgs ? tls1_lookup_sigalg(((s)->ssl.ctx), s->s3.tmp.peer_cert_sigalgs[i]) : s->shared_sigalgs[i];
    if (sigalg == ((void *)0))
      continue;
    if (sig_nid == sigalg->sigandhash)
      return 1;
    if (sigalg->sig != 912)
      continue;
    if (!OBJ_find_sigid_algs(sig_nid, &mdnid, &pknid))
      continue;
    if (pknid == 6 && mdnid == sigalg->hash)
      return 1;
  }
  return 0;
}

c_fn static int ssl_check_ca_name(struct stack_st_X509_NAME * names, X509 * x) {
  const X509_NAME * nm;
  int i;
  nm = X509_get_issuer_name(x);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_NAME_sk_type(names)); i++) {
    if (!X509_NAME_cmp(nm, ((X509_NAME *)OPENSSL_sk_value(ossl_check_const_X509_NAME_sk_type(names), (i)))))
      return 1;
  }
  return 0;
}

c_fn int tls1_check_chain(SSL_CONNECTION * s, X509 * x, EVP_PKEY * pk, struct stack_st_X509 * chain, int idx) {
  int i;
  int rv = 0;
  int check_flags = 0;
  int strict_mode;
  CERT_PKEY * cpk = ((void *)0);
  CERT * c = s->cert;
  uint32_t * pvalid;
  unsigned int suiteb_flags = (s->cert->cert_flags & 196608);
  if (idx != -1) {
    if (idx == -2) {
      cpk = c->key;
      idx = (int)(cpk - c->pkeys);
    } else
      cpk = c->pkeys + idx;
    pvalid = s->s3.tmp.valid_flags + idx;
    x = cpk->x509;
    pk = cpk->privatekey;
    chain = cpk->chain;
    strict_mode = c->cert_flags & (196608 | 1U);
    if (tls12_rpk_and_privkey(s, idx)) {
      *pvalid = rv = 4096;
      return rv;
    }
    if (x == ((void *)0) || pk == ((void *)0))
      goto end;
  } else {
    size_t certidx;
    if (x == ((void *)0) || pk == ((void *)0))
      return 0;
    if (ssl_cert_lookup_by_pkey(pk, &certidx, ((s)->ssl.ctx)) == ((void *)0))
      return 0;
    idx = (int)certidx;
    pvalid = s->s3.tmp.valid_flags + idx;
    if (c->cert_flags & (196608 | 1U))
      check_flags = ((16 | 64) | 32 | 128 | 512 | 1024);
    else
      check_flags = (16 | 64);
    strict_mode = 1;
  }
  if (suiteb_flags) {
    int ok;
    if (check_flags)
      check_flags |= 2048;
    ok = X509_chain_check_suiteb(((void *)0), x, chain, suiteb_flags);
    if (ok == 0)
      rv |= 2048;
    else
      if (!check_flags)
        goto end;
  }
  if (((SSL_version((&(s)->ssl)) >> 8) == 3 ? SSL_version((&(s)->ssl)) : 0) >= 771 && strict_mode) {
    int default_nid;
    int rsign = 0;
    if (s->s3.tmp.peer_cert_sigalgs != ((void *)0) || s->s3.tmp.peer_sigalgs != ((void *)0)) {
      default_nid = 0;
    } else {
      switch (idx) {
      case 0:
        rsign = 6;
      default_nid = 65;
      break;
      case 2:
        rsign = 116;
      default_nid = 113;
      break;
      case 3:
        rsign = 408;
      default_nid = 416;
      break;
      case 4:
        rsign = 811;
      default_nid = 807;
      break;
      case 5:
        rsign = 979;
      default_nid = 985;
      break;
      case 6:
        rsign = 980;
      default_nid = 986;
      break;
      default:
        default_nid = -1;
      break;
      }
    }
    if (default_nid > 0 && c->conf_sigalgs) {
      size_t j;
      const uint16_t * p = c->conf_sigalgs;
      for (j = 0; j < c->conf_sigalgslen; j++, p++) {
        const SIGALG_LOOKUP * lu = tls1_lookup_sigalg(((s)->ssl.ctx), *p);
        if (lu != ((void *)0) && lu->hash == 64 && lu->sig == rsign)
          break;
      }
      if (j == c->conf_sigalgslen) {
        if (check_flags)
          goto skip_sigs;
        else
          goto end;
      }
    }
    if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
      if (find_sig_alg(s, x, pk) != ((void *)0))
        rv |= 16;
    } else
      if (!tls1_check_sig_alg(s, x, default_nid)) {
        if (!check_flags)
          goto end;
      } else
        rv |= 16;
    rv |= 32;
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)); i++) {
      if (!tls1_check_sig_alg(s, ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (i))), default_nid)) {
        if (check_flags) {
          rv &= ~32;
          break;
        } else
          goto end;
      }
    }
  } else
    if (check_flags)
      rv |= 16 | 32;
  skip_sigs:
  if (tls1_check_cert_param(s, x, 1))
    rv |= 64;
  else
    if (!check_flags)
      goto end;
  if (!s->server)
    rv |= 128;
  else
    if (strict_mode) {
      rv |= 128;
      for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)); i++) {
        X509 * ca = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (i)));
        if (!tls1_check_cert_param(s, ca, 0)) {
          if (check_flags) {
            rv &= ~128;
            break;
          } else
            goto end;
        }
      }
    }
  if (!s->server && strict_mode) {
    struct stack_st_X509_NAME * ca_dn;
    int check_type = 0;
    if (EVP_PKEY_is_a(pk, "RSA"))
      check_type = 1;
    else
      if (EVP_PKEY_is_a(pk, "DSA"))
        check_type = 2;
      else
        if (EVP_PKEY_is_a(pk, "EC"))
          check_type = 64;
    if (check_type) {
      const uint8_t * ctypes = s->s3.tmp.ctype;
      size_t j;
      for (j = 0; j < s->s3.tmp.ctype_len; j++, ctypes++) {
        if (*ctypes == check_type) {
          rv |= 1024;
          break;
        }
      }
      if (!(rv & 1024) && !check_flags)
        goto end;
    } else {
      rv |= 1024;
    }
    ca_dn = s->s3.tmp.peer_ca_names;
    if (ca_dn == ((void *)0) || OPENSSL_sk_num(ossl_check_const_X509_NAME_sk_type(ca_dn)) == 0 || ssl_check_ca_name(ca_dn, x))
      rv |= 512;
    else
      for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(chain)); i++) {
        X509 * xtmp = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(chain), (i)));
        if (ssl_check_ca_name(ca_dn, xtmp)) {
          rv |= 512;
          break;
        }
      }
    if (!check_flags && !(rv & 512))
      goto end;
  } else
    rv |= 512 | 1024;
  if (!check_flags || (rv & check_flags) == check_flags)
    rv |= 1;
  end:
  if (((SSL_version((&(s)->ssl)) >> 8) == 3 ? SSL_version((&(s)->ssl)) : 0) >= 771)
    rv |= *pvalid & (256 | 2);
  else
    rv |= 2 | 256;
  if (!check_flags) {
    if (rv & 1) {
      *pvalid = rv;
    } else {
      *pvalid &= 256 | 2;
      return 0;
    }
  }
  return rv;
}

c_fn void tls1_set_cert_validity(SSL_CONNECTION * s) {
  tls1_check_chain(s, ((void *)0), ((void *)0), ((void *)0), 0);
  tls1_check_chain(s, ((void *)0), ((void *)0), ((void *)0), 1);
  tls1_check_chain(s, ((void *)0), ((void *)0), ((void *)0), 2);
  tls1_check_chain(s, ((void *)0), ((void *)0), ((void *)0), 3);
  tls1_check_chain(s, ((void *)0), ((void *)0), ((void *)0), 4);
  tls1_check_chain(s, ((void *)0), ((void *)0), ((void *)0), 5);
  tls1_check_chain(s, ((void *)0), ((void *)0), ((void *)0), 6);
  tls1_check_chain(s, ((void *)0), ((void *)0), ((void *)0), 7);
  tls1_check_chain(s, ((void *)0), ((void *)0), ((void *)0), 8);
}

c_fn int SSL_check_chain(SSL * s, X509 * x, EVP_PKEY * pk, struct stack_st_X509 * chain) {
  SSL_CONNECTION * sc = ((s) == ((void *)0) ? ((void *)0) : ((s)->type == 0 ? (SSL_CONNECTION *)(s) : (((((s)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(s)) : ((void *)0))));
  if (sc == ((void *)0))
    return 0;
  return tls1_check_chain(sc, x, pk, chain, -1);
}

c_fn EVP_PKEY * ssl_get_auto_dh(SSL_CONNECTION * s) {
  EVP_PKEY * dhp = ((void *)0);
  BIGNUM * p;
  int dh_secbits = 80;
  int sec_level_bits;
  EVP_PKEY_CTX * pctx = ((void *)0);
  OSSL_PARAM_BLD * tmpl = ((void *)0);
  OSSL_PARAM * params = ((void *)0);
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (s->cert->dh_tmp_auto != 2) {
    if (s->s3.tmp.new_cipher->algorithm_auth & (4U | 16U)) {
      if (s->s3.tmp.new_cipher->strength_bits == 256)
        dh_secbits = 128;
      else
        dh_secbits = 80;
    } else {
      if (s->s3.tmp.cert == ((void *)0))
        return ((void *)0);
      dh_secbits = EVP_PKEY_get_security_bits(s->s3.tmp.cert->privatekey);
    }
  }
  sec_level_bits = ssl_get_security_level_bits((&(s)->ssl), ((void *)0), ((void *)0));
  if (dh_secbits < sec_level_bits)
    dh_secbits = sec_level_bits;
  if (dh_secbits >= 192)
    p = BN_get_rfc3526_prime_8192(((void *)0));
  else
    if (dh_secbits >= 152)
      p = BN_get_rfc3526_prime_4096(((void *)0));
    else
      if (dh_secbits >= 128)
        p = BN_get_rfc3526_prime_3072(((void *)0));
      else
        if (dh_secbits >= 112)
          p = BN_get_rfc3526_prime_2048(((void *)0));
        else
          p = BN_get_rfc2409_prime_1024(((void *)0));
  if (p == ((void *)0))
    goto err;
  pctx = EVP_PKEY_CTX_new_from_name(sctx->libctx, "DH", sctx->propq);
  if (pctx == ((void *)0) || EVP_PKEY_fromdata_init(pctx) != 1)
    goto err;
  tmpl = OSSL_PARAM_BLD_new();
  if (tmpl == ((void *)0) || !OSSL_PARAM_BLD_push_BN(tmpl, OSSL_PKEY_PARAM_ffc_p, p) || !OSSL_PARAM_BLD_push_uint(tmpl, OSSL_PKEY_PARAM_ffc_g, 2))
    goto err;
  params = OSSL_PARAM_BLD_to_param(tmpl);
  if (params == ((void *)0) || EVP_PKEY_fromdata(pctx, &dhp, ((4 | 128)), params) != 1)
    goto err;
  err:
  OSSL_PARAM_free(params);
  OSSL_PARAM_BLD_free(tmpl);
  EVP_PKEY_CTX_free(pctx);
  BN_free(p);
  return dhp;
}

c_fn static int ssl_security_cert_key(SSL_CONNECTION * s, SSL_CTX * ctx, X509 * x, int op) {
  int secbits = -1;
  EVP_PKEY * pkey = X509_get0_pubkey(x);
  if (pkey) {
    secbits = EVP_PKEY_get_security_bits(pkey);
  }
  if (s != ((void *)0))
    return ssl_security(s, op, secbits, 0, x);
  else
    return ssl_ctx_security(ctx, op, secbits, 0, x);
}

c_fn int ssl_security_cert(SSL_CONNECTION * s, SSL_CTX * ctx, X509 * x, int is_ee) {
  if (is_ee) {
    if (!ssl_security_cert_key(s, ctx, x, (16 | (6 << 16))))
      return 399;
  } else {
    if (!ssl_security_cert_key(s, ctx, x, (17 | (6 << 16))))
      return 397;
  }
  return 1;
}

c_fn int ssl_security_cert_chain(SSL_CONNECTION * s, struct stack_st_X509 * sk, X509 * x) {
  int rv;
  int start_idx;
  int i;
  if (x == ((void *)0)) {
    x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(sk), (0)));
    if (x == ((void *)0))
      return (259 | ((1 << 18L) | (2 << 18L)));
    start_idx = 1;
  } else
    start_idx = 0;
  rv = ssl_security_cert(s, ((void *)0), x, 1);
  if (rv != 1)
    return rv;
  for (i = start_idx; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(sk)); i++) {
    x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(sk), (i)));
    rv = ssl_security_cert(s, ((void *)0), x, 0);
    if (rv != 1)
      return rv;
  }
  return 1;
}

c_fn static int tls12_get_cert_sigalg_idx(const SSL_CONNECTION * s, const SIGALG_LOOKUP * lu) {
  int sig_idx = lu->sig_idx;
  const SSL_CERT_LOOKUP * clu = ssl_cert_lookup_by_idx(sig_idx, ((s)->ssl.ctx));
  if (clu == ((void *)0) || (clu->amask & s->s3.tmp.new_cipher->algorithm_auth) == 0 || (clu->pkey_nid == 912 && (s->s3.tmp.new_cipher->algorithm_mkey & 1U) != 0))
    return -1;
  if (tls12_rpk_and_privkey(s, sig_idx))
    return s->s3.tmp.valid_flags[sig_idx] & 4096 ? sig_idx : -1;
  return s->s3.tmp.valid_flags[sig_idx] & 1 ? sig_idx : -1;
}

c_fn static int check_cert_usable(SSL_CONNECTION * s, const SIGALG_LOOKUP * sig, X509 * x, EVP_PKEY * pkey) {
  const SIGALG_LOOKUP * lu;
  int mdnid;
  int pknid;
  int supported;
  size_t i;
  const char * mdname = ((void *)0);
  SSL_CTX * sctx = ((s)->ssl.ctx);
  if (sig->hash != 0)
    mdname = OBJ_nid2sn(sig->hash);
  supported = EVP_PKEY_digestsign_supports_digest(pkey, sctx->libctx, mdname, sctx->propq);
  if (supported <= 0)
    return 0;
  if (2 == (s->server ? s->ext.server_cert_type : s->ext.client_cert_type))
    return 1;
  if (x == ((void *)0))
    return 0;
  if (s->s3.tmp.peer_cert_sigalgs != ((void *)0)) {
    if (!X509_get_signature_info(x, &mdnid, &pknid, ((void *)0), ((void *)0)))
      return 0;
    for (i = 0; i < s->s3.tmp.peer_cert_sigalgslen; i++) {
      lu = tls1_lookup_sigalg(((s)->ssl.ctx), s->s3.tmp.peer_cert_sigalgs[i]);
      if (lu == ((void *)0))
        continue;
      if (mdnid == lu->hash && pknid == lu->sig)
        return 1;
    }
    return 0;
  }
  return 1;
}

c_fn static int has_usable_cert(SSL_CONNECTION * s, const SIGALG_LOOKUP * sig, int idx) {
  if (idx == -1)
    idx = sig->sig_idx;
  if (!ssl_has_cert(s, idx))
    return 0;
  return check_cert_usable(s, sig, s->cert->pkeys[idx].x509, s->cert->pkeys[idx].privatekey);
}

c_fn static int is_cert_usable(SSL_CONNECTION * s, const SIGALG_LOOKUP * sig, X509 * x, EVP_PKEY * pkey) {
  size_t idx;
  if (ssl_cert_lookup_by_pkey(pkey, &idx, ((s)->ssl.ctx)) == ((void *)0))
    return 0;
  if ((int)idx != sig->sig_idx)
    return 0;
  return check_cert_usable(s, sig, x, pkey);
}

c_fn static const SIGALG_LOOKUP * find_sig_alg(SSL_CONNECTION * s, X509 * x, EVP_PKEY * pkey) {
  const SIGALG_LOOKUP * lu = ((void *)0);
  size_t i;
  int curve = -1;
  EVP_PKEY * tmppkey;
  SSL_CTX * sctx = ((s)->ssl.ctx);
  for (i = 0; i < s->shared_sigalgslen; i++) {
    lu = s->shared_sigalgs[i];
    if (lu->hash == 64 || lu->hash == 675 || lu->sig == 116 || lu->sig == 6 || !tls_sigalg_compat(s, lu))
      continue;
    if (!tls1_lookup_md(sctx, lu, ((void *)0)))
      continue;
    if ((pkey == ((void *)0) && !has_usable_cert(s, lu, -1)) || (pkey != ((void *)0) && !is_cert_usable(s, lu, x, pkey)))
      continue;
    tmppkey = (pkey != ((void *)0)) ? pkey : s->cert->pkeys[lu->sig_idx].privatekey;
    if (lu->sig == 408) {
      if (curve == -1)
        curve = ssl_get_EC_curve_nid(tmppkey);
      if (lu->curve != 0 && curve != lu->curve)
        continue;
    } else
      if (lu->sig == 912) {
        if (!rsa_pss_check_min_key_size(sctx, tmppkey, lu))
          continue;
      }
    break;
  }
  if (i == s->shared_sigalgslen)
    return ((void *)0);
  return lu;
}

c_fn int tls_choose_sigalg(SSL_CONNECTION * s, int fatalerrs) {
  const SIGALG_LOOKUP * lu = ((void *)0);
  int sig_idx = -1;
  s->s3.tmp.cert = ((void *)0);
  s->s3.tmp.sigalg = ((void *)0);
  if (((((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (((((&(s)->ssl)->method->version) == 256) ? 65280 : ((&(s)->ssl)->method->version)) <= (((65276) == 256) ? 65280 : (65276))) && (&(s)->ssl)->method->version != 131071) || (!((&(s)->ssl)->method->ssl3_enc->enc_flags & 8) && (&(s)->ssl)->method->version >= 772 && (&(s)->ssl)->method->version != 65536))) {
    lu = find_sig_alg(s, ((void *)0), ((void *)0));
    if (lu == ((void *)0)) {
      if (!fatalerrs)
        return 1;
      (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 4840, __func__), ossl_statem_fatal)((s), (40), (118), ((void *)0));
      return 0;
    }
  } else {
    if (!(s->s3.tmp.new_cipher->algorithm_auth & (1U | 2U | 8U | 32U | 128U)))
      return 1;
    if (!s->server && !ssl_has_cert(s, (int)(s->cert->key - s->cert->pkeys)))
      return 1;
    if (((&(s)->ssl)->method->ssl3_enc->enc_flags & 2)) {
      size_t i;
      if (s->s3.tmp.peer_sigalgs != ((void *)0)) {
        int curve = -1;
        SSL_CTX * sctx = ((s)->ssl.ctx);
        if ((s->cert->cert_flags & 196608))
          curve = ssl_get_EC_curve_nid(s->cert->pkeys[3].privatekey);
        for (i = 0; i < s->shared_sigalgslen; i++) {
          lu = s->shared_sigalgs[i];
          if (!tls_sigalg_compat(s, lu))
            continue;
          if (s->server) {
            if ((sig_idx = tls12_get_cert_sigalg_idx(s, lu)) == -1)
              continue;
          } else {
            int cc_idx = (int)(s->cert->key - s->cert->pkeys);
            sig_idx = lu->sig_idx;
            if (cc_idx != sig_idx)
              continue;
          }
          if (!has_usable_cert(s, lu, sig_idx))
            continue;
          if (lu->sig == 912) {
            EVP_PKEY * pkey = s->cert->pkeys[sig_idx].privatekey;
            if (!rsa_pss_check_min_key_size(sctx, pkey, lu))
              continue;
          }
          if (curve == -1 || lu->curve == curve)
            break;
        }
        if (i == s->shared_sigalgslen && (s->s3.tmp.new_cipher->algorithm_auth & (32U | 128U)) != 0) {
          if ((lu = tls1_get_legacy_sigalg(s, -1)) == ((void *)0)) {
            if (!fatalerrs)
              return 1;
            (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 4907, __func__), ossl_statem_fatal)((s), (40), (118), ((void *)0));
            return 0;
          } else {
            i = 0;
            sig_idx = lu->sig_idx;
          }
        }
        if (i == s->shared_sigalgslen) {
          if (!fatalerrs)
            return 1;
          (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 4919, __func__), ossl_statem_fatal)((s), (40), (118), ((void *)0));
          return 0;
        }
      } else {
        const uint16_t * sent_sigs;
        size_t sent_sigslen;
        if ((lu = tls1_get_legacy_sigalg(s, -1)) == ((void *)0)) {
          if (!fatalerrs)
            return 1;
          (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 4933, __func__), ossl_statem_fatal)((s), (40), (118), ((void *)0));
          return 0;
        }
        sent_sigslen = tls12_get_psigalgs(s, 1, &sent_sigs);
        for (i = 0; i < sent_sigslen; i++, sent_sigs++) {
          if (lu->sigalg == *sent_sigs && has_usable_cert(s, lu, lu->sig_idx))
            break;
        }
        if (i == sent_sigslen) {
          if (!fatalerrs)
            return 1;
          (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 4948, __func__), ossl_statem_fatal)((s), (40), (370), ((void *)0));
          return 0;
        }
      }
    } else {
      if ((lu = tls1_get_legacy_sigalg(s, -1)) == ((void *)0)) {
        if (!fatalerrs)
          return 1;
        (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 4957, __func__), ossl_statem_fatal)((s), (80), (118), ((void *)0));
        return 0;
      }
    }
  }
  if (sig_idx == -1)
    sig_idx = lu->sig_idx;
  s->s3.tmp.cert = &s->cert->pkeys[sig_idx];
  s->cert->key = s->s3.tmp.cert;
  s->s3.tmp.sigalg = lu;
  return 1;
}

c_fn int SSL_CTX_set_tlsext_max_fragment_length(SSL_CTX * ctx, uint8_t mode) {
  if (mode != 0 && !(((mode) >= 1) && ((mode) <= 4))) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 4974, __func__), ERR_set_error)((20), (232), ((void *)0));
    return 0;
  }
  ctx->ext.max_fragment_len_mode = mode;
  return 1;
}

c_fn int SSL_set_tlsext_max_fragment_length(SSL * ssl, uint8_t mode) {
  SSL_CONNECTION * sc = ((ssl) == ((void *)0) ? ((void *)0) : ((ssl)->type == 0 ? (SSL_CONNECTION *)(ssl) : (((((ssl)->type) & 128) != 0) ? (SSL_CONNECTION *)ossl_quic_obj_get0_handshake_layer((QUIC_OBJ *)(ssl)) : ((void *)0))));
  if (sc == ((void *)0) || (((ssl) != ((void *)0) && ((((ssl)->type) & 128) != 0)) && mode != 0))
    return 0;
  if (mode != 0 && !(((mode) >= 1) && ((mode) <= 4))) {
    (ERR_new(), ERR_set_debug("ssl/t1_lib.c", 4992, __func__), ERR_set_error)((20), (232), ((void *)0));
    return 0;
  }
  sc->ext.max_fragment_len_mode = mode;
  return 1;
}

c_fn uint8_t SSL_SESSION_get_max_fragment_length(const SSL_SESSION * session) {
  if (session->ext.max_fragment_len_mode == 255)
    return 0;
  return session->ext.max_fragment_len_mode;
}

c_fn SSL_HMAC * ssl_hmac_construct(const SSL_CTX * ctx, SSL_HMAC * hctx) {
  if (hctx == ((void *)0))
    return ((void *)0);
  hctx->ctx = ((void *)0);
  hctx->old_ctx = ((void *)0);
  if (ctx->ext.ticket_key_evp_cb == ((void *)0) && ctx->ext.ticket_key_cb != ((void *)0))
    return ssl_hmac_old_construct(hctx);
  hctx->ctx = EVP_MAC_CTX_new(ctx->hmac);
  return hctx->ctx != ((void *)0) ? hctx : ((void *)0);
}

c_fn void ssl_hmac_destruct(SSL_HMAC * ctx) {
  if (ctx != ((void *)0)) {
    EVP_MAC_CTX_free(ctx->ctx);
    ssl_hmac_old_destruct(ctx);
  }
}

c_fn EVP_MAC_CTX * ssl_hmac_get0_EVP_MAC_CTX(SSL_HMAC * ctx) {
  return ctx->ctx;
}

c_fn int ssl_hmac_init(SSL_HMAC * ctx, void * key, size_t len, char * md) {
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  if (ctx->ctx != ((void *)0)) {
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_MAC_PARAM_digest, md, 0);
    *p = OSSL_PARAM_construct_end();
    if (EVP_MAC_init(ctx->ctx, key, len, params))
      return 1;
  }
  if (ctx->old_ctx != ((void *)0))
    return ssl_hmac_old_init(ctx, key, len, md);
  return 0;
}

c_fn int ssl_hmac_update(SSL_HMAC * ctx, const unsigned char * data, size_t len) {
  if (ctx->ctx != ((void *)0))
    return EVP_MAC_update(ctx->ctx, data, len);
  if (ctx->old_ctx != ((void *)0))
    return ssl_hmac_old_update(ctx, data, len);
  return 0;
}

c_fn int ssl_hmac_final(SSL_HMAC * ctx, unsigned char * md, size_t * len, size_t max_size) {
  if (ctx->ctx != ((void *)0))
    return EVP_MAC_final(ctx->ctx, md, len, max_size);
  if (ctx->old_ctx != ((void *)0))
    return ssl_hmac_old_final(ctx, md, len);
  return 0;
}

c_fn size_t ssl_hmac_size(const SSL_HMAC * ctx) {
  if (ctx->ctx != ((void *)0))
    return EVP_MAC_CTX_get_mac_size(ctx->ctx);
  if (ctx->old_ctx != ((void *)0))
    return ssl_hmac_old_size(ctx);
  return 0;
}

c_fn int ssl_get_EC_curve_nid(const EVP_PKEY * pkey) {
  char gname[50];
  if (EVP_PKEY_get_group_name(pkey, gname, (sizeof((gname))), ((void *)0)) > 0)
    return OBJ_txt2nid(gname);
  return 0;
}

c_fn int tls13_set_encoded_pub_key(EVP_PKEY * pkey, const unsigned char * enckey, size_t enckeylen) {
  if (EVP_PKEY_is_a(pkey, "DH")) {
    int bits = EVP_PKEY_get_bits(pkey);
    if (bits <= 0 || enckeylen != (size_t)bits / 8)
      return 0;
  } else
    if (EVP_PKEY_is_a(pkey, "EC")) {
      if (enckeylen < 3 || enckey[0] != 4)
        return 0;
    }
  return EVP_PKEY_set1_encoded_public_key(pkey, enckey, enckeylen);
}

c_tu_end sourceTU

end OpenSSL.Ssl.T1Lib
