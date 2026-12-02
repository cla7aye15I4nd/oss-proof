import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCms.CmsSd

open C99

c_tu_begin sourceTU "crypto/cms/cms_sd.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __int32_t int32_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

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

c_typedef struct asn1_string_st ASN1_TIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_typedef int ASN1_NULL;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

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

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct evp_keyexch_st;

c_typedef struct evp_keyexch_st EVP_KEYEXCH;

c_fwd struct evp_signature_st;

c_typedef struct evp_signature_st EVP_SIGNATURE;

c_fwd struct evp_asym_cipher_st;

c_typedef struct evp_asym_cipher_st EVP_ASYM_CIPHER;

c_fwd struct evp_kem_st;

c_typedef struct evp_kem_st EVP_KEM;

c_fwd struct dh_st;

c_fwd struct dsa_st;

c_fwd struct rsa_st;

c_fwd struct ec_key_st;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct x509_crl_method_st;

c_typedef struct x509_crl_method_st X509_CRL_METHOD;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_store_st;

c_typedef struct x509_store_st X509_STORE;

c_fwd struct x509_sig_info_st;

c_typedef struct x509_sig_info_st X509_SIG_INFO;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct X509_POLICY_CACHE_st;

c_typedef struct X509_POLICY_CACHE_st X509_POLICY_CACHE;

c_fwd struct AUTHORITY_KEYID_st;

c_typedef struct AUTHORITY_KEYID_st AUTHORITY_KEYID;

c_fwd struct ISSUING_DIST_POINT_st;

c_typedef struct ISSUING_DIST_POINT_st ISSUING_DIST_POINT;

c_fwd struct NAME_CONSTRAINTS_st;

c_typedef struct NAME_CONSTRAINTS_st NAME_CONSTRAINTS;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto int BIO_eof(BIO * b);

c_proto BIO * BIO_push(BIO * b, BIO * append);

c_proto void BIO_free_all(BIO * a);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_fwd struct stack_st_X509_ALGOR;

c_typedef void (*sk_X509_ALGOR_freefunc)(X509_ALGOR *);

c_typedef X509_ALGOR * (*sk_X509_ALGOR_copyfunc)(const X509_ALGOR *);

c_fn static inline void sk_X509_ALGOR_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_ALGOR_freefunc freefunc = (sk_X509_ALGOR_freefunc)freefunc_arg;
  freefunc((X509_ALGOR *)ptr);
}

c_fn static inline void * sk_X509_ALGOR_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_ALGOR_copyfunc copyfunc = (sk_X509_ALGOR_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_ALGOR *)ptr);
}

c_fn static inline int sk_X509_ALGOR_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_ALGOR *const *, const X509_ALGOR *const *) = (int (*)(const X509_ALGOR *const *, const X509_ALGOR *const *))(cmp);
  const X509_ALGOR *const * at = (const X509_ALGOR *const *)a;
  const X509_ALGOR *const * bt = (const X509_ALGOR *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_ALGOR * ossl_check_X509_ALGOR_type(X509_ALGOR * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_ALGOR_sk_type(const struct stack_st_X509_ALGOR * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_ALGOR_sk_type(struct stack_st_X509_ALGOR * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_ALGOR_freefunc_type(sk_X509_ALGOR_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_struct ASN1_ENCODING_st {
  unsigned char * enc;
  long len;
  int modified;
};

c_typedef struct ASN1_ENCODING_st ASN1_ENCODING;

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

c_fwd struct stack_st_ASN1_OBJECT;

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto ASN1_STRING * ASN1_STRING_new(void);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_new(void);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern void ASN1_TIME_free(ASN1_TIME * a);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto int ASN1_item_verify_ex(const ASN1_ITEM * it, const X509_ALGOR * alg, const ASN1_BIT_STRING * signature, const void * data, const ASN1_OCTET_STRING * id, EVP_PKEY * pkey, OSSL_LIB_CTX * libctx, const char * propq);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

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

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_squeeze_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_digest_fn(void *, const unsigned char *, size_t, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_digest_copyctx_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_serialize_fn(void *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_digest_deserialize_fn(void *, const unsigned char *, size_t);

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_encrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_decrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_update_fn(void *, size_t, unsigned char * *, size_t *, const size_t *, const unsigned char * *, const size_t *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_final_fn(void *, size_t, unsigned char * *, size_t *, const size_t *);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto int OBJ_txt2nid(const char * s);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_proto int OBJ_find_sigid_by_algs(int * psignid, int dig_nid, int pkey_nid);

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_is_a(const EVP_MD * md, const char * name);

c_proto const EVP_MD * EVP_MD_CTX_get0_md(const EVP_MD_CTX * ctx);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto int EVP_MD_CTX_reset(EVP_MD_CTX * ctx);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto void EVP_MD_CTX_set_flags(EVP_MD_CTX * ctx, int flags);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_SignFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s, EVP_PKEY * pkey, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int EVP_DigestSignInit_ex(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const char * mdname, OSSL_LIB_CTX * libctx, const char * props, EVP_PKEY * pkey, const OSSL_PARAM * params);

c_proto int EVP_DigestSignUpdate(EVP_MD_CTX * ctx, const void * data, size_t dsize);

c_proto int EVP_DigestSignFinal(EVP_MD_CTX * ctx, unsigned char * sigret, size_t * siglen);

c_proto int EVP_DigestVerifyInit_ex(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const char * mdname, OSSL_LIB_CTX * libctx, const char * props, EVP_PKEY * pkey, const OSSL_PARAM * params);

c_proto int EVP_DigestVerifyUpdate(EVP_MD_CTX * ctx, const void * data, size_t dsize);

c_proto int EVP_DigestVerifyFinal(EVP_MD_CTX * ctx, const unsigned char * sig, size_t siglen);

c_proto const EVP_MD * EVP_get_digestbyname(const char * name);

c_proto int EVP_PKEY_is_a(const EVP_PKEY * pkey, const char * name);

c_proto int EVP_PKEY_get_id(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_get_size(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_up_ref(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_get_default_digest_nid(EVP_PKEY * pkey, int * pnid);

c_proto int EVP_PKEY_get_default_digest_name(EVP_PKEY * pkey, char * mdname, size_t mdname_sz);

c_proto int EVP_PKEY_CTX_set_signature_md(EVP_PKEY_CTX * ctx, const EVP_MD * md);

c_proto const char * EVP_PKEY_get0_type_name(const EVP_PKEY * key);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new(EVP_PKEY * pkey, ENGINE * e);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_CTX_set_signature(EVP_PKEY_CTX * pctx, const unsigned char * sig, size_t siglen);

c_proto void EVP_SIGNATURE_free(EVP_SIGNATURE * signature);

c_proto EVP_SIGNATURE * EVP_SIGNATURE_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_SIGNATURE_has_message_update(const EVP_SIGNATURE * sig);

c_proto int EVP_PKEY_sign_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_sign(EVP_PKEY_CTX * ctx, unsigned char * sig, size_t * siglen, const unsigned char * tbs, size_t tbslen);

c_proto int EVP_PKEY_sign_message_init(EVP_PKEY_CTX * ctx, EVP_SIGNATURE * algo, const OSSL_PARAM * params);

c_proto int EVP_PKEY_sign_message_update(EVP_PKEY_CTX * ctx, const unsigned char * in, size_t inlen);

c_proto int EVP_PKEY_sign_message_final(EVP_PKEY_CTX * ctx, unsigned char * sig, size_t * siglen);

c_proto int EVP_PKEY_verify_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_verify(EVP_PKEY_CTX * ctx, const unsigned char * sig, size_t siglen, const unsigned char * tbs, size_t tbslen);

c_proto int EVP_PKEY_verify_message_init(EVP_PKEY_CTX * ctx, EVP_SIGNATURE * algo, const OSSL_PARAM * params);

c_proto int EVP_PKEY_verify_message_update(EVP_PKEY_CTX * ctx, const unsigned char * in, size_t inlen);

c_proto int EVP_PKEY_verify_message_final(EVP_PKEY_CTX * ctx);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_fwd struct stack_st_X509;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_sk_type(const struct stack_st_X509 * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_sk_type(struct stack_st_X509 * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_X509_REVOKED;

c_fwd struct stack_st_X509_CRL;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_CRL_sk_type(const struct stack_st_X509_CRL * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_typedef struct stack_st_X509_ALGOR X509_ALGORS;

c_struct X509_val_st {
  ASN1_TIME * notBefore;
  ASN1_TIME * notAfter;
};

c_typedef struct X509_val_st X509_VAL;

c_fwd struct stack_st_X509_NAME_ENTRY;

c_fwd struct stack_st_X509_EXTENSION;

c_fwd struct x509_attributes_st;

c_typedef struct x509_attributes_st X509_ATTRIBUTE;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_typedef void (*sk_X509_ATTRIBUTE_freefunc)(X509_ATTRIBUTE *);

c_typedef X509_ATTRIBUTE * (*sk_X509_ATTRIBUTE_copyfunc)(const X509_ATTRIBUTE *);

c_fn static inline void sk_X509_ATTRIBUTE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_ATTRIBUTE_freefunc freefunc = (sk_X509_ATTRIBUTE_freefunc)freefunc_arg;
  freefunc((X509_ATTRIBUTE *)ptr);
}

c_fn static inline void * sk_X509_ATTRIBUTE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_ATTRIBUTE_copyfunc copyfunc = (sk_X509_ATTRIBUTE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_ATTRIBUTE *)ptr);
}

c_fn static inline int sk_X509_ATTRIBUTE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_ATTRIBUTE *const *, const X509_ATTRIBUTE *const *) = (int (*)(const X509_ATTRIBUTE *const *, const X509_ATTRIBUTE *const *))(cmp);
  const X509_ATTRIBUTE *const * at = (const X509_ATTRIBUTE *const *)a;
  const X509_ATTRIBUTE *const * bt = (const X509_ATTRIBUTE *const *)b;
  return realcmp(at, bt);
}

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_fwd struct X509_crl_info_st;

c_typedef struct X509_crl_info_st X509_CRL_INFO;

c_proto int X509_ALGOR_set0(X509_ALGOR * alg, ASN1_OBJECT * aobj, int ptype, void * pval);

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto int X509_ALGOR_set_md(X509_ALGOR * alg, const EVP_MD * md);

c_proto ASN1_TIME * X509_gmtime_adj(ASN1_TIME * s, long adj);

c_proto extern X509_ALGOR * X509_ALGOR_new(void);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto extern int i2d_X509_ALGORS(const X509_ALGORS * a, unsigned char * * out);

c_proto extern void X509_free(X509 * a);

c_proto int ASN1_item_sign_ctx(const ASN1_ITEM * it, X509_ALGOR * algor1, X509_ALGOR * algor2, ASN1_BIT_STRING * signature, const void * data, EVP_MD_CTX * ctx);

c_proto int X509_up_ref(X509 * x);

c_proto EVP_PKEY * X509_get_pubkey(const X509 * x);

c_proto int X509_check_private_key(const X509 * cert, const EVP_PKEY * pkey);

c_fwd struct stack_st_GENERAL_NAME;

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_fwd struct stack_st_GENERAL_NAMES;

c_struct DIST_POINT_NAME_st {
  int type;
  union {
    GENERAL_NAMES * fullname;
    struct stack_st_X509_NAME_ENTRY * relativename;
  } name;
  X509_NAME * dpname;
};

c_typedef struct DIST_POINT_NAME_st DIST_POINT_NAME;

c_fwd struct stack_st_DIST_POINT;

c_struct AUTHORITY_KEYID_st {
  ASN1_OCTET_STRING * keyid;
  GENERAL_NAMES * issuer;
  ASN1_INTEGER * serial;
};

c_fwd struct stack_st_POLICYINFO;

c_fwd struct stack_st_GENERAL_SUBTREE;

c_struct NAME_CONSTRAINTS_st {
  struct stack_st_GENERAL_SUBTREE * permittedSubtrees;
  struct stack_st_GENERAL_SUBTREE * excludedSubtrees;
};

c_struct ISSUING_DIST_POINT_st {
  DIST_POINT_NAME * distpoint;
  int onlyuser;
  int onlyCA;
  ASN1_BIT_STRING * onlysomereasons;
  int indirectCRL;
  int onlyattr;
};

c_proto int X509_check_purpose(const X509 * x, int id, int ca);

c_fwd struct stack_st_ASIdOrRange;

c_typedef struct stack_st_ASIdOrRange ASIdOrRanges;

c_struct ASIdentifierChoice_st {
  int type;
  union {
    ASN1_NULL * inherit;
    ASIdOrRanges * asIdsOrRanges;
  } u;
};

c_typedef struct ASIdentifierChoice_st ASIdentifierChoice;

c_struct ASIdentifiers_st {
  ASIdentifierChoice * asnum;
  ASIdentifierChoice * rdi;
};

c_fwd struct stack_st_IPAddressFamily;

c_fwd struct CMS_EnvelopedData_st;

c_typedef struct CMS_EnvelopedData_st CMS_EnvelopedData;

c_fwd struct CMS_ContentInfo_st;

c_typedef struct CMS_ContentInfo_st CMS_ContentInfo;

c_fwd struct CMS_SignerInfo_st;

c_typedef struct CMS_SignerInfo_st CMS_SignerInfo;

c_fwd struct CMS_SignedData_st;

c_typedef struct CMS_SignedData_st CMS_SignedData;

c_fwd struct CMS_CertificateChoices;

c_typedef struct CMS_CertificateChoices CMS_CertificateChoices;

c_fwd struct CMS_RevocationInfoChoice_st;

c_typedef struct CMS_RevocationInfoChoice_st CMS_RevocationInfoChoice;

c_fwd struct stack_st_CMS_SignerInfo;

c_typedef void (*sk_CMS_SignerInfo_freefunc)(CMS_SignerInfo *);

c_typedef CMS_SignerInfo * (*sk_CMS_SignerInfo_copyfunc)(const CMS_SignerInfo *);

c_fn static inline void sk_CMS_SignerInfo_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_CMS_SignerInfo_freefunc freefunc = (sk_CMS_SignerInfo_freefunc)freefunc_arg;
  freefunc((CMS_SignerInfo *)ptr);
}

c_fn static inline void * sk_CMS_SignerInfo_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_CMS_SignerInfo_copyfunc copyfunc = (sk_CMS_SignerInfo_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const CMS_SignerInfo *)ptr);
}

c_fn static inline int sk_CMS_SignerInfo_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const CMS_SignerInfo *const *, const CMS_SignerInfo *const *) = (int (*)(const CMS_SignerInfo *const *, const CMS_SignerInfo *const *))(cmp);
  const CMS_SignerInfo *const * at = (const CMS_SignerInfo *const *)a;
  const CMS_SignerInfo *const * bt = (const CMS_SignerInfo *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline CMS_SignerInfo * ossl_check_CMS_SignerInfo_type(CMS_SignerInfo * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CMS_SignerInfo_sk_type(const struct stack_st_CMS_SignerInfo * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_CMS_SignerInfo_sk_type(struct stack_st_CMS_SignerInfo * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_CMS_RecipientInfo;

c_fwd struct stack_st_CMS_RevocationInfoChoice;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CMS_RevocationInfoChoice_sk_type(const struct stack_st_CMS_RevocationInfoChoice * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto extern void CMS_ContentInfo_free(CMS_ContentInfo * a);

c_proto CMS_ContentInfo * CMS_ContentInfo_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto int CMS_verify(CMS_ContentInfo * cms, const struct stack_st_X509 * certs, X509_STORE * store, BIO * dcont, BIO * out, unsigned int flags);

c_proto int CMS_add1_cert(CMS_ContentInfo * cms, X509 * cert);

c_proto int CMS_add1_crl(CMS_ContentInfo * cms, X509_CRL * crl);

c_proto struct stack_st_CMS_SignerInfo * CMS_get0_SignerInfos(CMS_ContentInfo * cms);

c_proto void CMS_SignerInfo_set1_signer_cert(CMS_SignerInfo * si, X509 * signer);

c_proto int CMS_SignerInfo_cert_cmp(CMS_SignerInfo * si, X509 * cert);

c_proto void CMS_SignerInfo_get0_algs(CMS_SignerInfo * si, EVP_PKEY * * pk, X509 * * signer, X509_ALGOR * * pdig, X509_ALGOR * * psig);

c_proto int CMS_SignerInfo_sign(CMS_SignerInfo * si);

c_proto int CMS_SignerInfo_verify_ex(CMS_SignerInfo * si, BIO * chain, BIO * data);

c_proto int CMS_add_smimecap(CMS_SignerInfo * si, struct stack_st_X509_ALGOR * algs);

c_proto int CMS_add_simple_smimecap(struct stack_st_X509_ALGOR * * algs, int algnid, int keysize);

c_proto int CMS_add_standard_smimecap_ex(struct stack_st_X509_ALGOR * * smcap, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int CMS_signed_get_attr_count(const CMS_SignerInfo * si);

c_proto int CMS_signed_get_attr_by_NID(const CMS_SignerInfo * si, int nid, int lastpos);

c_proto int CMS_signed_add1_attr_by_NID(CMS_SignerInfo * si, int nid, int type, const void * bytes, int len);

c_proto const void * CMS_signed_get0_data_by_OBJ(const CMS_SignerInfo * si, const ASN1_OBJECT * oid, int lastpos, int type);

c_fwd struct ESS_signing_cert;

c_typedef struct ESS_signing_cert ESS_SIGNING_CERT;

c_fwd struct stack_st_ESS_CERT_ID;

c_fwd struct ESS_signing_cert_v2_st;

c_typedef struct ESS_signing_cert_v2_st ESS_SIGNING_CERT_V2;

c_fwd struct stack_st_ESS_CERT_ID_V2;

c_proto extern void ESS_SIGNING_CERT_free(ESS_SIGNING_CERT * a);

c_proto extern int i2d_ESS_SIGNING_CERT(const ESS_SIGNING_CERT * a, unsigned char * * out);

c_proto extern void ESS_SIGNING_CERT_V2_free(ESS_SIGNING_CERT_V2 * a);

c_proto extern int i2d_ESS_SIGNING_CERT_V2(const ESS_SIGNING_CERT_V2 * a, unsigned char * * out);

c_proto ESS_SIGNING_CERT * OSSL_ESS_signing_cert_new_init(const X509 * signcert, const struct stack_st_X509 * certs, int set_issuer_serial);

c_proto ESS_SIGNING_CERT_V2 * OSSL_ESS_signing_cert_v2_new_init(const EVP_MD * hash_alg, const X509 * signcert, const struct stack_st_X509 * certs, int set_issuer_serial);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct evp_pkey_asn1_method_st {
  int pkey_id;
  int pkey_base_id;
  unsigned long pkey_flags;
  char * pem_str;
  char * info;
  int (*pub_decode)(EVP_PKEY *, const X509_PUBKEY *);
  int (*pub_encode)(X509_PUBKEY *, const EVP_PKEY *);
  int (*pub_cmp)(const EVP_PKEY *, const EVP_PKEY *);
  int (*pub_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*priv_decode)(EVP_PKEY *, const PKCS8_PRIV_KEY_INFO *);
  int (*priv_encode)(PKCS8_PRIV_KEY_INFO *, const EVP_PKEY *);
  int (*priv_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*pkey_size)(const EVP_PKEY *);
  int (*pkey_bits)(const EVP_PKEY *);
  int (*pkey_security_bits)(const EVP_PKEY *);
  int (*param_decode)(EVP_PKEY *, const unsigned char * *, int);
  int (*param_encode)(const EVP_PKEY *, unsigned char * *);
  int (*param_missing)(const EVP_PKEY *);
  int (*param_copy)(EVP_PKEY *, const EVP_PKEY *);
  int (*param_cmp)(const EVP_PKEY *, const EVP_PKEY *);
  int (*param_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*sig_print)(BIO *, const X509_ALGOR *, const ASN1_STRING *, int, ASN1_PCTX *);
  void (*pkey_free)(EVP_PKEY *);
  int (*pkey_ctrl)(EVP_PKEY *, int, long, void *);
  int (*old_priv_decode)(EVP_PKEY *, const unsigned char * *, int);
  int (*old_priv_encode)(const EVP_PKEY *, unsigned char * *);
  int (*item_verify)(EVP_MD_CTX *, const ASN1_ITEM *, const void *, const X509_ALGOR *, const ASN1_BIT_STRING *, EVP_PKEY *);
  int (*item_sign)(EVP_MD_CTX *, const ASN1_ITEM *, const void *, X509_ALGOR *, X509_ALGOR *, ASN1_BIT_STRING *);
  int (*siginf_set)(X509_SIG_INFO *, const X509_ALGOR *, const ASN1_STRING *);
  int (*pkey_check)(const EVP_PKEY *);
  int (*pkey_public_check)(const EVP_PKEY *);
  int (*pkey_param_check)(const EVP_PKEY *);
  int (*set_priv_key)(EVP_PKEY *, const unsigned char *, size_t);
  int (*set_pub_key)(EVP_PKEY *, const unsigned char *, size_t);
  int (*get_priv_key)(const EVP_PKEY *, unsigned char *, size_t *);
  int (*get_pub_key)(const EVP_PKEY *, unsigned char *, size_t *);
  size_t (*dirty_cnt)(const EVP_PKEY *);
  int (*export_to)(const EVP_PKEY *, void *, OSSL_FUNC_keymgmt_import_fn *, OSSL_LIB_CTX *, const char *);
  OSSL_CALLBACK * import_from;
  int (*copy)(EVP_PKEY *, EVP_PKEY *);
  int (*priv_decode_ex)(EVP_PKEY *, const PKCS8_PRIV_KEY_INFO *, OSSL_LIB_CTX *, const char *);
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_struct asn1_pctx_st {
  unsigned long flags;
  unsigned long nm_flags;
  unsigned long cert_flags;
  unsigned long oid_flags;
  unsigned long str_flags;
};

c_proto X509_ALGOR * ossl_X509_ALGOR_from_nid(int nid, int ptype, void * pval);

c_proto int ossl_asn1_string_set1_data(ASN1_STRING * str, const uint8_t * data, size_t len);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_typedef enum { ECX_KEY_TYPE_X25519, ECX_KEY_TYPE_X448, ECX_KEY_TYPE_ED25519, ECX_KEY_TYPE_ED448 } ECX_KEY_TYPE;

c_struct ecx_key_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned int haspubkey : 1;
  unsigned char pubkey[57];
  unsigned char * privkey;
  size_t keylen;
  ECX_KEY_TYPE type;
  CRYPTO_REF_COUNT references;
};

c_struct evp_pkey_ctx_st {
  int operation;
  OSSL_LIB_CTX * libctx;
  char * propquery;
  const char * keytype;
  EVP_KEYMGMT * keymgmt;
  union {
    struct {
      void * genctx;
    } keymgmt;
    struct {
      EVP_KEYEXCH * exchange;
      void * algctx;
    } kex;
    struct {
      EVP_SIGNATURE * signature;
      void * algctx;
    } sig;
    struct {
      EVP_ASYM_CIPHER * cipher;
      void * algctx;
    } ciph;
    struct {
      EVP_KEM * kem;
      void * algctx;
    } encap;
  } op;
  struct {
    char * dist_id_name;
    void * dist_id;
    size_t dist_id_len;
    unsigned int dist_id_set : 1;
  } cached_parameters;
  void * app_data;
  EVP_PKEY_gen_cb * pkey_gencb;
  int * keygen_info;
  int keygen_info_count;
  int legacy_keytype;
  EVP_PKEY * pkey;
  EVP_PKEY * peerkey;
  void * data;
  BIGNUM * rsa_pubexp;
};

c_struct evp_md_st {
  int type;
  int pkey_type;
  int md_size;
  unsigned long flags;
  int origin;
  int block_size;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_digest_newctx_fn * newctx;
  OSSL_FUNC_digest_init_fn * dinit;
  OSSL_FUNC_digest_update_fn * dupdate;
  OSSL_FUNC_digest_final_fn * dfinal;
  OSSL_FUNC_digest_squeeze_fn * dsqueeze;
  OSSL_FUNC_digest_digest_fn * digest;
  OSSL_FUNC_digest_freectx_fn * freectx;
  OSSL_FUNC_digest_copyctx_fn * copyctx;
  OSSL_FUNC_digest_dupctx_fn * dupctx;
  OSSL_FUNC_digest_get_params_fn * get_params;
  OSSL_FUNC_digest_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_digest_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_digest_gettable_params_fn * gettable_params;
  OSSL_FUNC_digest_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_digest_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_digest_serialize_fn * serialize;
  OSSL_FUNC_digest_deserialize_fn * deserialize;
};

c_struct evp_cipher_st {
  int nid;
  int block_size;
  int key_len;
  int iv_len;
  unsigned long flags;
  int origin;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_cipher_newctx_fn * newctx;
  OSSL_FUNC_cipher_encrypt_init_fn * einit;
  OSSL_FUNC_cipher_decrypt_init_fn * dinit;
  OSSL_FUNC_cipher_update_fn * cupdate;
  OSSL_FUNC_cipher_final_fn * cfinal;
  OSSL_FUNC_cipher_cipher_fn * ccipher;
  OSSL_FUNC_cipher_pipeline_encrypt_init_fn * p_einit;
  OSSL_FUNC_cipher_pipeline_decrypt_init_fn * p_dinit;
  OSSL_FUNC_cipher_pipeline_update_fn * p_cupdate;
  OSSL_FUNC_cipher_pipeline_final_fn * p_cfinal;
  OSSL_FUNC_cipher_freectx_fn * freectx;
  OSSL_FUNC_cipher_dupctx_fn * dupctx;
  OSSL_FUNC_cipher_get_params_fn * get_params;
  OSSL_FUNC_cipher_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_cipher_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_cipher_gettable_params_fn * gettable_params;
  OSSL_FUNC_cipher_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_cipher_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_cipher_encrypt_skey_init_fn * einit_skey;
  OSSL_FUNC_cipher_decrypt_skey_init_fn * dinit_skey;
};

c_fwd struct stack_st_OP_CACHE_ELEM;

c_union legacy_pkey_st {
  void * ptr;
  struct rsa_st * rsa;
  struct dsa_st * dsa;
  struct dh_st * dh;
  struct ec_key_st * ec;
  ECX_KEY * ecx;
};

c_struct evp_pkey_st {
  int type;
  int save_type;
  const EVP_PKEY_ASN1_METHOD * ameth;
  union legacy_pkey_st pkey;
  union legacy_pkey_st legacy_cache_pkey;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  struct stack_st_X509_ATTRIBUTE * attributes;
  int save_parameters;
  CRYPTO_EX_DATA ex_data;
  EVP_KEYMGMT * keymgmt;
  void * keydata;
  size_t dirty_cnt;
  struct stack_st_OP_CACHE_ELEM * operation_cache;
  size_t dirty_cnt_copy;
  struct {
    int bits;
    int security_bits;
    int security_category;
    int size;
  } cache;
};

c_struct ESS_signing_cert {
  struct stack_st_ESS_CERT_ID * cert_ids;
  struct stack_st_POLICYINFO * policy_info;
};

c_struct ESS_signing_cert_v2_st {
  struct stack_st_ESS_CERT_ID_V2 * cert_ids;
  struct stack_st_POLICYINFO * policy_info;
};

c_struct X509_name_st {
  struct stack_st_X509_NAME_ENTRY * entries;
  int modified;
  BUF_MEM * bytes;
  unsigned char * canon_enc;
  int canon_enclen;
  uint64_t canon_hash;
};

c_struct x509_sig_info_st {
  int mdnid;
  int pknid;
  int secbits;
  uint32_t flags;
};

c_struct X509_crl_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR sig_alg;
  X509_NAME * issuer;
  ASN1_TIME * lastUpdate;
  ASN1_TIME * nextUpdate;
  struct stack_st_X509_REVOKED * revoked;
  struct stack_st_X509_EXTENSION * extensions;
  ASN1_ENCODING enc;
};

c_struct X509_crl_st {
  X509_CRL_INFO crl;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING signature;
  CRYPTO_REF_COUNT references;
  int flags;
  AUTHORITY_KEYID * akid;
  ISSUING_DIST_POINT * idp;
  int idp_flags;
  int idp_reasons;
  ASN1_INTEGER * crl_number;
  ASN1_INTEGER * base_crl_number;
  struct stack_st_GENERAL_NAMES * issuers;
  unsigned char fingerprint[8];
  const X509_CRL_METHOD * meth;
  void * meth_data;
  CRYPTO_RWLOCK * lock;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_struct x509_cert_aux_st {
  struct stack_st_ASN1_OBJECT * trust;
  struct stack_st_ASN1_OBJECT * reject;
  ASN1_UTF8STRING * alias;
  ASN1_OCTET_STRING * keyid;
  struct stack_st_X509_ALGOR * other;
};

c_struct x509_cinf_st {
  ASN1_INTEGER * version;
  ASN1_INTEGER serialNumber;
  X509_ALGOR signature;
  X509_NAME * issuer;
  X509_VAL validity;
  X509_NAME * subject;
  X509_PUBKEY * key;
  ASN1_BIT_STRING * issuerUID;
  ASN1_BIT_STRING * subjectUID;
  struct stack_st_X509_EXTENSION * extensions;
  ASN1_ENCODING enc;
};

c_struct x509_st {
  X509_CINF cert_info;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING signature;
  CRYPTO_REF_COUNT references;
  CRYPTO_EX_DATA ex_data;
  long ex_pathlen;
  long ex_pcpathlen;
  uint32_t ex_flags;
  uint32_t ex_kusage;
  uint32_t ex_xkusage;
  uint32_t ex_nscert;
  ASN1_OCTET_STRING * skid;
  AUTHORITY_KEYID * akid;
  X509_POLICY_CACHE * policy_cache;
  struct stack_st_DIST_POINT * crldp;
  struct stack_st_GENERAL_NAME * altname;
  NAME_CONSTRAINTS * nc;
  struct stack_st_IPAddressFamily * rfc3779_addr;
  struct ASIdentifiers_st * rfc3779_asid;
  unsigned char fingerprint[8];
  X509_CERT_AUX * aux;
  CRYPTO_RWLOCK * lock;
  volatile int ex_cached;
  ASN1_OCTET_STRING * distinguishing_id;
};

c_struct pkcs8_priv_key_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR * pkeyalg;
  ASN1_OCTET_STRING * pkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
  ASN1_OCTET_STRING * kpub;
};

c_proto int ossl_x509_add_cert_new(struct stack_st_X509 * * sk, const X509 * cert, int flags);

c_fwd struct CMS_IssuerAndSerialNumber_st;

c_typedef struct CMS_IssuerAndSerialNumber_st CMS_IssuerAndSerialNumber;

c_fwd struct CMS_EncapsulatedContentInfo_st;

c_typedef struct CMS_EncapsulatedContentInfo_st CMS_EncapsulatedContentInfo;

c_fwd struct CMS_SignerIdentifier_st;

c_typedef struct CMS_SignerIdentifier_st CMS_SignerIdentifier;

c_fwd struct CMS_OtherRevocationInfoFormat_st;

c_typedef struct CMS_OtherRevocationInfoFormat_st CMS_OtherRevocationInfoFormat;

c_fwd struct CMS_OriginatorInfo_st;

c_typedef struct CMS_OriginatorInfo_st CMS_OriginatorInfo;

c_fwd struct CMS_EncryptedContentInfo_st;

c_typedef struct CMS_EncryptedContentInfo_st CMS_EncryptedContentInfo;

c_fwd struct CMS_DigestedData_st;

c_typedef struct CMS_DigestedData_st CMS_DigestedData;

c_fwd struct CMS_EncryptedData_st;

c_typedef struct CMS_EncryptedData_st CMS_EncryptedData;

c_fwd struct CMS_AuthenticatedData_st;

c_typedef struct CMS_AuthenticatedData_st CMS_AuthenticatedData;

c_fwd struct CMS_AuthEnvelopedData_st;

c_typedef struct CMS_AuthEnvelopedData_st CMS_AuthEnvelopedData;

c_fwd struct CMS_CompressedData_st;

c_typedef struct CMS_CompressedData_st CMS_CompressedData;

c_fwd struct CMS_OtherCertificateFormat_st;

c_typedef struct CMS_OtherCertificateFormat_st CMS_OtherCertificateFormat;

c_fwd struct CMS_CTX_st;

c_typedef struct CMS_CTX_st CMS_CTX;

c_struct CMS_CTX_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_struct CMS_ContentInfo_st {
  ASN1_OBJECT * contentType;
  union {
    ASN1_OCTET_STRING * data;
    CMS_SignedData * signedData;
    CMS_EnvelopedData * envelopedData;
    CMS_DigestedData * digestedData;
    CMS_EncryptedData * encryptedData;
    CMS_AuthEnvelopedData * authEnvelopedData;
    CMS_AuthenticatedData * authenticatedData;
    CMS_CompressedData * compressedData;
    ASN1_TYPE * other;
    void * otherData;
  } d;
  CMS_CTX ctx;
  int contentIncomplete;
};

c_fwd struct stack_st_CMS_CertificateChoices;

c_pp "__attribute__((unused))"
c_fn static inline int sk_CMS_CertificateChoices_num(const struct stack_st_CMS_CertificateChoices * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline CMS_CertificateChoices * sk_CMS_CertificateChoices_value(const struct stack_st_CMS_CertificateChoices * sk, int idx) {
  return (CMS_CertificateChoices *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_struct CMS_SignedData_st {
  int32_t version;
  struct stack_st_X509_ALGOR * digestAlgorithms;
  CMS_EncapsulatedContentInfo * encapContentInfo;
  struct stack_st_CMS_CertificateChoices * certificates;
  struct stack_st_CMS_RevocationInfoChoice * crls;
  struct stack_st_CMS_SignerInfo * signerInfos;
};

c_struct CMS_EncapsulatedContentInfo_st {
  ASN1_OBJECT * eContentType;
  ASN1_OCTET_STRING * eContent;
  int partial;
};

c_struct CMS_SignerInfo_st {
  int32_t version;
  CMS_SignerIdentifier * sid;
  X509_ALGOR * digestAlgorithm;
  struct stack_st_X509_ATTRIBUTE * signedAttrs;
  X509_ALGOR * signatureAlgorithm;
  ASN1_OCTET_STRING * signature;
  struct stack_st_X509_ATTRIBUTE * unsignedAttrs;
  X509 * signer;
  EVP_PKEY * pkey;
  EVP_MD_CTX * mctx;
  EVP_PKEY_CTX * pctx;
  const CMS_CTX * cms_ctx;
  int omit_signing_time;
  int verify_result;
  int cert_verified;
  int attr_verified;
  int content_verified;
};

c_struct CMS_SignerIdentifier_st {
  int type;
  union {
    CMS_IssuerAndSerialNumber * issuerAndSerialNumber;
    ASN1_OCTET_STRING * subjectKeyIdentifier;
  } d;
};

c_struct CMS_EnvelopedData_st {
  int32_t version;
  CMS_OriginatorInfo * originatorInfo;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  CMS_EncryptedContentInfo * encryptedContentInfo;
  struct stack_st_X509_ATTRIBUTE * unprotectedAttrs;
};

c_struct CMS_OriginatorInfo_st {
  struct stack_st_CMS_CertificateChoices * certificates;
  struct stack_st_CMS_RevocationInfoChoice * crls;
};

c_struct CMS_EncryptedContentInfo_st {
  ASN1_OBJECT * contentType;
  X509_ALGOR * contentEncryptionAlgorithm;
  ASN1_OCTET_STRING * encryptedContent;
  const EVP_CIPHER * cipher;
  unsigned char * key;
  size_t keylen;
  unsigned char * tag;
  size_t taglen;
  int debug;
  int havenocert;
  int harderr;
};

c_struct CMS_DigestedData_st {
  int32_t version;
  X509_ALGOR * digestAlgorithm;
  CMS_EncapsulatedContentInfo * encapContentInfo;
  ASN1_OCTET_STRING * digest;
};

c_struct CMS_EncryptedData_st {
  int32_t version;
  CMS_EncryptedContentInfo * encryptedContentInfo;
  struct stack_st_X509_ATTRIBUTE * unprotectedAttrs;
};

c_struct CMS_AuthenticatedData_st {
  int32_t version;
  CMS_OriginatorInfo * originatorInfo;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  X509_ALGOR * macAlgorithm;
  X509_ALGOR * digestAlgorithm;
  CMS_EncapsulatedContentInfo * encapContentInfo;
  struct stack_st_X509_ATTRIBUTE * authAttrs;
  ASN1_OCTET_STRING * mac;
  struct stack_st_X509_ATTRIBUTE * unauthAttrs;
};

c_struct CMS_AuthEnvelopedData_st {
  int32_t version;
  CMS_OriginatorInfo * originatorInfo;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  CMS_EncryptedContentInfo * authEncryptedContentInfo;
  struct stack_st_X509_ATTRIBUTE * authAttrs;
  ASN1_OCTET_STRING * mac;
  struct stack_st_X509_ATTRIBUTE * unauthAttrs;
};

c_struct CMS_CompressedData_st {
  int32_t version;
  X509_ALGOR * compressionAlgorithm;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  CMS_EncapsulatedContentInfo * encapContentInfo;
};

c_struct CMS_RevocationInfoChoice_st {
  int type;
  union {
    X509_CRL * crl;
    CMS_OtherRevocationInfoFormat * other;
  } d;
};

c_struct CMS_OtherRevocationInfoFormat_st {
  ASN1_OBJECT * otherRevInfoFormat;
  ASN1_TYPE * otherRevInfo;
};

c_struct CMS_CertificateChoices {
  int type;
  union {
    X509 * certificate;
    ASN1_STRING * extendedCertificate;
    ASN1_STRING * v1AttrCert;
    ASN1_STRING * v2AttrCert;
    CMS_OtherCertificateFormat * other;
  } d;
};

c_struct CMS_OtherCertificateFormat_st {
  ASN1_OBJECT * otherCertFormat;
  ASN1_TYPE * otherCert;
};

c_struct CMS_IssuerAndSerialNumber_st {
  X509_NAME * issuer;
  ASN1_INTEGER * serialNumber;
};

c_proto extern const ASN1_ITEM * CMS_SignerInfo_it(void);

c_proto extern const ASN1_ITEM * CMS_Attributes_Sign_it(void);

c_proto extern const ASN1_ITEM * CMS_Attributes_Verify_it(void);

c_proto const CMS_CTX * ossl_cms_get0_cmsctx(const CMS_ContentInfo * cms);

c_proto OSSL_LIB_CTX * ossl_cms_ctx_get0_libctx(const CMS_CTX * ctx);

c_proto const char * ossl_cms_ctx_get0_propq(const CMS_CTX * ctx);

c_proto int ossl_cms_set1_SignerIdentifier(CMS_SignerIdentifier * sid, X509 * cert, int type, const CMS_CTX * ctx);

c_proto int ossl_cms_SignerIdentifier_get0_signer_id(CMS_SignerIdentifier * sid, ASN1_OCTET_STRING * * keyid, X509_NAME * * issuer, ASN1_INTEGER * * sno);

c_proto int ossl_cms_SignerIdentifier_cert_cmp(CMS_SignerIdentifier * sid, X509 * cert);

c_proto BIO * ossl_cms_DigestAlgorithm_init_bio(X509_ALGOR * digestAlgorithm, const CMS_CTX * ctx);

c_proto int ossl_cms_DigestAlgorithm_find_ctx(EVP_MD_CTX * mctx, BIO * chain, X509_ALGOR * mdalg);

c_proto int ossl_cms_ias_cert_cmp(CMS_IssuerAndSerialNumber * ias, X509 * cert);

c_proto int ossl_cms_keyid_cert_cmp(ASN1_OCTET_STRING * keyid, X509 * cert);

c_proto int ossl_cms_set1_ias(CMS_IssuerAndSerialNumber * * pias, X509 * cert);

c_proto int ossl_cms_set1_keyid(ASN1_OCTET_STRING * * pkeyid, X509 * cert);

c_proto int ossl_cms_si_check_attributes(const CMS_SignerInfo * si);

c_proto int ossl_cms_rsa_sign(CMS_SignerInfo * si, int verify);

c_proto extern const ASN1_ITEM * CMS_SignedData_it(void);

c_fn static CMS_SignedData * cms_get0_signed(CMS_ContentInfo * cms) {
  if (OBJ_obj2nid(cms->contentType) != 22) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 30, __func__), ERR_set_error)((46), (108), ((void *)0));
    return ((void *)0);
  }
  return cms->d.signedData;
}

c_fn static CMS_SignedData * cms_signed_data_init(CMS_ContentInfo * cms) {
  if (cms->d.other == ((void *)0)) {
    cms->d.signedData = (CMS_SignedData *)ASN1_item_new((CMS_SignedData_it()));
    if (!cms->d.signedData) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 41, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
    cms->d.signedData->version = 1;
    cms->d.signedData->encapContentInfo->eContentType = OBJ_nid2obj(21);
    cms->d.signedData->encapContentInfo->partial = 1;
    ASN1_OBJECT_free(cms->contentType);
    cms->contentType = OBJ_nid2obj(22);
    return cms->d.signedData;
  }
  return cms_get0_signed(cms);
}

c_fn int CMS_SignedData_init(CMS_ContentInfo * cms) {
  if (cms_signed_data_init(cms))
    return 1;
  else
    return 0;
}

c_fn static void cms_sd_set_version(CMS_SignedData * sd) {
  int i;
  CMS_CertificateChoices * cch;
  CMS_RevocationInfoChoice * rch;
  CMS_SignerInfo * si;
  for (i = 0; i < sk_CMS_CertificateChoices_num(sd->certificates); i++) {
    cch = sk_CMS_CertificateChoices_value(sd->certificates, i);
    if (cch->type == 4) {
      if (sd->version < 5)
        sd->version = 5;
    } else
      if (cch->type == 3) {
        if (sd->version < 4)
          sd->version = 4;
      } else
        if (cch->type == 2) {
          if (sd->version < 3)
            sd->version = 3;
        }
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_RevocationInfoChoice_sk_type(sd->crls)); i++) {
    rch = ((CMS_RevocationInfoChoice *)OPENSSL_sk_value(ossl_check_const_CMS_RevocationInfoChoice_sk_type(sd->crls), (i)));
    if (rch->type == 1) {
      if (sd->version < 5)
        sd->version = 5;
    }
  }
  if ((OBJ_obj2nid(sd->encapContentInfo->eContentType) != 21) && (sd->version < 3))
    sd->version = 3;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_SignerInfo_sk_type(sd->signerInfos)); i++) {
    si = ((CMS_SignerInfo *)OPENSSL_sk_value(ossl_check_const_CMS_SignerInfo_sk_type(sd->signerInfos), (i)));
    if (si->sid->type == 1) {
      if (si->version < 3)
        si->version = 3;
      if (sd->version < 3)
        sd->version = 3;
    } else
      if (si->version < 1) {
        si->version = 1;
      }
  }
  if (sd->version < 1)
    sd->version = 1;
}

c_fn static int cms_set_si_contentType_attr(CMS_ContentInfo * cms, CMS_SignerInfo * si) {
  ASN1_OBJECT * ctype = cms->d.signedData->encapContentInfo->eContentType;
  return CMS_signed_add1_attr_by_NID(si, 50, 6, ctype, -1) > 0;
}

c_fn static int cms_copy_messageDigest(CMS_ContentInfo * cms, CMS_SignerInfo * si) {
  struct stack_st_CMS_SignerInfo * sinfos;
  CMS_SignerInfo * sitmp;
  int i;
  sinfos = CMS_get0_SignerInfos(cms);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_SignerInfo_sk_type(sinfos)); i++) {
    const ASN1_OCTET_STRING * messageDigest;
    sitmp = ((CMS_SignerInfo *)OPENSSL_sk_value(ossl_check_const_CMS_SignerInfo_sk_type(sinfos), (i)));
    if (sitmp == si)
      continue;
    if (CMS_signed_get_attr_count(sitmp) < 0)
      continue;
    if (OBJ_cmp(si->digestAlgorithm->algorithm, sitmp->digestAlgorithm->algorithm))
      continue;
    messageDigest = CMS_signed_get0_data_by_OBJ(sitmp, OBJ_nid2obj(51), -3, 4);
    if (!messageDigest) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 158, __func__), ERR_set_error)((46), (114), ((void *)0));
      return 0;
    }
    if (CMS_signed_add1_attr_by_NID(si, 51, 4, messageDigest, -1))
      return 1;
    else
      return 0;
  }
  (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 169, __func__), ERR_set_error)((46), (131), ((void *)0));
  return 0;
}

c_fn int ossl_cms_set1_SignerIdentifier(CMS_SignerIdentifier * sid, X509 * cert, int type, const CMS_CTX * ctx) {
  switch (type) {
  case 0:
    if (!ossl_cms_set1_ias(&sid->d.issuerAndSerialNumber, cert))
      return 0;
  break;
  case 1:
    if (!ossl_cms_set1_keyid(&sid->d.subjectKeyIdentifier, cert))
      return 0;
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 188, __func__), ERR_set_error)((46), (150), ((void *)0));
  return 0;
  }
  sid->type = type;
  return 1;
}

c_fn int ossl_cms_SignerIdentifier_get0_signer_id(CMS_SignerIdentifier * sid, ASN1_OCTET_STRING * * keyid, X509_NAME * * issuer, ASN1_INTEGER * * sno) {
  if (sid->type == 0) {
    if (issuer)
      *issuer = sid->d.issuerAndSerialNumber->issuer;
    if (sno)
      *sno = sid->d.issuerAndSerialNumber->serialNumber;
  } else
    if (sid->type == 1) {
      if (keyid)
        *keyid = sid->d.subjectKeyIdentifier;
    } else {
      return 0;
    }
  return 1;
}

c_fn int ossl_cms_SignerIdentifier_cert_cmp(CMS_SignerIdentifier * sid, X509 * cert) {
  if (sid->type == 0)
    return ossl_cms_ias_cert_cmp(sid->d.issuerAndSerialNumber, cert);
  else
    if (sid->type == 1)
      return ossl_cms_keyid_cert_cmp(sid->d.subjectKeyIdentifier, cert);
    else
      return -1;
}

c_fn static int cms_signature_nomd(EVP_PKEY * pkey) {
  char def_md[80];
  return EVP_PKEY_get_default_digest_name(pkey, def_md, (sizeof((def_md)))) == 2 && strcmp(def_md, "UNDEF") == 0 ? 1 : 0;
}

c_fn static int cms_generic_sign(CMS_SignerInfo * si, int verify) {
  if (!__builtin_expect(!!((verify == 0 || verify == 1) != 0), 1))
    return -1;
  if (!verify) {
    EVP_PKEY * pkey = si->pkey;
    int snid;
    int hnid;
    int pknid = EVP_PKEY_get_id(pkey);
    X509_ALGOR * alg1;
    X509_ALGOR * alg2;
    CMS_SignerInfo_get0_algs(si, ((void *)0), ((void *)0), &alg1, &alg2);
    if (alg1 == ((void *)0) || alg1->algorithm == ((void *)0))
      return -1;
    hnid = OBJ_obj2nid(alg1->algorithm);
    if (hnid == 0)
      return -1;
    if (pknid <= 0) {
      const char * typename = EVP_PKEY_get0_type_name(pkey);
      if (typename != ((void *)0))
        pknid = OBJ_txt2nid(typename);
    }
    if (pknid > 0 && cms_signature_nomd(pkey))
      snid = pknid;
    else
      if (!OBJ_find_sigid_by_algs(&snid, hnid, pknid))
        return -1;
    return X509_ALGOR_set0(alg2, OBJ_nid2obj(snid), -1, ((void *)0));
  }
  return 1;
}

c_fn static int cms_sd_asn1_ctrl(CMS_SignerInfo * si, int cmd) {
  EVP_PKEY * pkey = si->pkey;
  int i;
  if (EVP_PKEY_is_a(pkey, "DSA") || EVP_PKEY_is_a(pkey, "EC"))
    return cms_generic_sign(si, cmd) > 0;
  else
    if (EVP_PKEY_is_a(pkey, "RSA") || EVP_PKEY_is_a(pkey, "RSA-PSS"))
      return ossl_cms_rsa_sign(si, cmd) > 0;
  if (pkey->ameth == ((void *)0) || pkey->ameth->pkey_ctrl == ((void *)0))
    return cms_generic_sign(si, cmd) > 0;
  i = pkey->ameth->pkey_ctrl(pkey, 5, cmd, si);
  if (i == -2) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 284, __func__), ERR_set_error)((46), (125), ((void *)0));
    return 0;
  }
  if (i <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 288, __func__), ERR_set_error)((46), (111), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int ossl_cms_add1_signing_cert(CMS_SignerInfo * si, const ESS_SIGNING_CERT * sc) {
  ASN1_STRING * seq = ((void *)0);
  unsigned char * p;
  unsigned char * pp = ((void *)0);
  int ret;
  int len = i2d_ESS_SIGNING_CERT(sc, ((void *)0));
  if (len <= 0 || (pp = CRYPTO_malloc(len, "crypto/cms/cms_sd.c", 302)) == ((void *)0))
    return 0;
  p = pp;
  i2d_ESS_SIGNING_CERT(sc, &p);
  if (!(seq = ASN1_STRING_new()) || !ossl_asn1_string_set1_data(seq, pp, len)) {
    ASN1_STRING_free(seq);
    CRYPTO_free(pp, "crypto/cms/cms_sd.c", 309);
    return 0;
  }
  CRYPTO_free(pp, "crypto/cms/cms_sd.c", 312);
  ret = CMS_signed_add1_attr_by_NID(si, 223, 16, seq, -1);
  ASN1_STRING_free(seq);
  return ret;
}

c_fn static int ossl_cms_add1_signing_cert_v2(CMS_SignerInfo * si, const ESS_SIGNING_CERT_V2 * sc) {
  ASN1_STRING * seq = ((void *)0);
  unsigned char * p;
  unsigned char * pp = ((void *)0);
  int ret;
  int len = i2d_ESS_SIGNING_CERT_V2(sc, ((void *)0));
  if (len <= 0 || (pp = CRYPTO_malloc(len, "crypto/cms/cms_sd.c", 327)) == ((void *)0))
    return 0;
  p = pp;
  i2d_ESS_SIGNING_CERT_V2(sc, &p);
  if (!(seq = ASN1_STRING_new()) || !ossl_asn1_string_set1_data(seq, pp, len)) {
    ASN1_STRING_free(seq);
    CRYPTO_free(pp, "crypto/cms/cms_sd.c", 334);
    return 0;
  }
  CRYPTO_free(pp, "crypto/cms/cms_sd.c", 337);
  ret = CMS_signed_add1_attr_by_NID(si, 1086, 16, seq, -1);
  ASN1_STRING_free(seq);
  return ret;
}

c_struct c2lean_anon_1 {
  const char * name;
  int md_nid;
  int md_a_must;
  int noattr_md_nid;
  int noattr_md_a_must;
};

c_global static const struct c2lean_anon_1 key2data[18] = {
  { "ML-DSA-44", 1101, 0, 674, 0 }, { "ML-DSA-65", 1101, 0, 674, 0 }, { "ML-DSA-87", 1101, 0, 674, 0 }, { "ED25519", 674, 1, 674, 1 }, { "ED448", 0, 1, 1101, 1 }, { "SLH-DSA-SHA2-128f", 672, 0, 672, 0 }, { "SLH-DSA-SHA2-128s", 672, 0, 672, 0 }, { "SLH-DSA-SHA2-192f", 674, 0, 674, 0 },
  { "SLH-DSA-SHA2-192s", 674, 0, 674, 0 }, { "SLH-DSA-SHA2-256f", 674, 0, 674, 0 }, { "SLH-DSA-SHA2-256s", 674, 0, 674, 0 }, { "SLH-DSA-SHAKE-128f", 1100, 0, 1100, 0 }, { "SLH-DSA-SHAKE-128s", 1100, 0, 1100, 0 }, { "SLH-DSA-SHAKE-192f", 1101, 0, 1101, 0 }, { "SLH-DSA-SHAKE-192s", 1101, 0, 1101, 0 }, { "SLH-DSA-SHAKE-256f", 1101, 0, 1101, 0 },
  { "SLH-DSA-SHAKE-256s", 1101, 0, 1101, 0 }, { ((void *)0), 0, 0, 0, 0 }
};

c_fn static const char * cms_mdless_signing(EVP_PKEY * pkey) {
  unsigned int i;
  int def_nid = 0;
  for (i = 0; key2data[i].name != ((void *)0); i++) {
    if (EVP_PKEY_is_a(pkey, key2data[i].name))
      return key2data[i].name;
  }
  if (EVP_PKEY_get_default_digest_nid(pkey, &def_nid) <= 0) {
    return EVP_PKEY_get0_type_name(pkey);
  }
  return ((void *)0);
}

c_fn static EVP_MD * ossl_cms_get_default_md(const CMS_CTX * ctx, EVP_PKEY * pk, int * md_a_must) {
  EVP_MD * md = ((void *)0);
  unsigned int i;
  int def_nid = 0;
  *md_a_must = 0;
  for (i = 0; key2data[i].name != ((void *)0); i++) {
    if (EVP_PKEY_is_a(pk, key2data[i].name)) {
      def_nid = key2data[i].md_nid;
      *md_a_must = key2data[i].md_a_must;
      break;
    }
  }
  if (def_nid == 0 && EVP_PKEY_get_default_digest_nid(pk, &def_nid) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 513, __func__), ERR_set_error)(46, 128, "pkey nid=%d", EVP_PKEY_get_id(pk));
    return ((void *)0);
  }
  md = EVP_MD_fetch(ossl_cms_ctx_get0_libctx(ctx), OBJ_nid2sn(def_nid), ossl_cms_ctx_get0_propq(ctx));
  if (md == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 519, __func__), ERR_set_error)(46, 128, "default md nid=%d", def_nid);
  return md;
}

c_fn static EVP_MD * ossl_cms_get_noattr_md(const CMS_CTX * ctx, EVP_PKEY * pk, int * noattr_md_a_must) {
  unsigned int i;
  for (i = 0; key2data[i].name != ((void *)0); i++) {
    if (EVP_PKEY_is_a(pk, key2data[i].name)) {
      *noattr_md_a_must = key2data[i].noattr_md_a_must;
      return EVP_MD_fetch(ossl_cms_ctx_get0_libctx(ctx), OBJ_nid2sn(key2data[i].noattr_md_nid), ossl_cms_ctx_get0_propq(ctx));
    }
  }
  return ((void *)0);
}

c_fn static int ossl_cms_adjust_md(const CMS_CTX * ctx, EVP_PKEY * pk, const EVP_MD * * md, EVP_MD * * fetched_md, unsigned int flags) {
  int md_a_must = 0;
  while ((flags & 256) != 0) {
    int noattr_md_a_must = 0;
    *fetched_md = ossl_cms_get_noattr_md(ctx, pk, &noattr_md_a_must);
    if (*fetched_md == ((void *)0))
      break;
    if (noattr_md_a_must)
      *md = *fetched_md;
    else
      if (*md == ((void *)0))
        *md = *fetched_md;
    return 1;
  }
  if (*md != ((void *)0))
    (void)ERR_set_mark();
  *fetched_md = ossl_cms_get_default_md(ctx, pk, &md_a_must);
  if (*md != ((void *)0))
    (void)ERR_pop_to_mark();
  if (md_a_must)
    *md = *fetched_md;
  else
    if (*md == ((void *)0))
      *md = *fetched_md;
  if (*md == ((void *)0))
    return 0;
  return 1;
}

c_fn CMS_SignerInfo * CMS_add1_signer(CMS_ContentInfo * cms, X509 * signer, EVP_PKEY * pk, const EVP_MD * md, unsigned int flags) {
  EVP_MD * local_md = ((void *)0);
  CMS_SignedData * sd;
  CMS_SignerInfo * si = ((void *)0);
  X509_ALGOR * alg;
  int i;
  int type;
  const CMS_CTX * ctx = ossl_cms_get0_cmsctx(cms);
  if (!X509_check_private_key(signer, pk)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 588, __func__), ERR_set_error)((46), (136), ((void *)0));
    return ((void *)0);
  }
  sd = cms_signed_data_init(cms);
  if (sd == ((void *)0))
    goto err;
  si = (CMS_SignerInfo *)ASN1_item_new((CMS_SignerInfo_it()));
  if (si == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 596, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  X509_check_purpose(signer, -1, -1);
  if (!X509_up_ref(signer))
    goto err;
  if (!EVP_PKEY_up_ref(pk)) {
    X509_free(signer);
    goto err;
  }
  si->cms_ctx = ctx;
  si->pkey = pk;
  si->signer = signer;
  si->mctx = EVP_MD_CTX_new();
  si->pctx = ((void *)0);
  si->omit_signing_time = 0;
  if (si->mctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 617, __func__), ERR_set_error)((46), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (flags & 65536) {
    si->version = 3;
    if (sd->version < 3)
      sd->version = 3;
    type = 1;
  } else {
    type = 0;
    si->version = 1;
  }
  if (!ossl_cms_set1_SignerIdentifier(si->sid, signer, type, ctx))
    goto err;
  if (ossl_cms_adjust_md(ctx, pk, &md, &local_md, flags) != 1)
    goto err;
  if (!X509_ALGOR_set_md(si->digestAlgorithm, md))
    goto err;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_ALGOR_sk_type(sd->digestAlgorithms)); i++) {
    const ASN1_OBJECT * aoid;
    char name[50];
    alg = ((X509_ALGOR *)OPENSSL_sk_value(ossl_check_const_X509_ALGOR_sk_type(sd->digestAlgorithms), (i)));
    X509_ALGOR_get0(&aoid, ((void *)0), ((void *)0), alg);
    OBJ_obj2txt(name, (sizeof((name))), aoid, 0);
    if (EVP_MD_is_a(md, name))
      break;
  }
  if (i == OPENSSL_sk_num(ossl_check_const_X509_ALGOR_sk_type(sd->digestAlgorithms))) {
    if ((alg = X509_ALGOR_new()) == ((void *)0) || !X509_ALGOR_set_md(alg, md) || !OPENSSL_sk_push(ossl_check_X509_ALGOR_sk_type(sd->digestAlgorithms), ossl_check_X509_ALGOR_type(alg))) {
      X509_ALGOR_free(alg);
      (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 656, __func__), ERR_set_error)((46), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  if (!(flags & 262144) && !cms_sd_asn1_ctrl(si, 0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 661, __func__), ERR_set_error)(46, 195, "pkey nid=%d", EVP_PKEY_get_id(pk));
    goto err;
  }
  if (!(flags & 256)) {
    if (!si->signedAttrs) {
      si->signedAttrs = ((struct stack_st_X509_ATTRIBUTE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_ATTRIBUTE_cmpfunc_thunk), sk_X509_ATTRIBUTE_copyfunc_thunk), sk_X509_ATTRIBUTE_freefunc_thunk));
      if (!si->signedAttrs) {
        (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 673, __func__), ERR_set_error)((46), ((15 | (2 << 18L))), ((void *)0));
        goto err;
      }
    }
    if (!(flags & 512)) {
      struct stack_st_X509_ALGOR * smcap = ((void *)0);
      i = CMS_add_standard_smimecap_ex(&smcap, ossl_cms_ctx_get0_libctx(ctx), ossl_cms_ctx_get0_propq(ctx));
      if (i)
        i = CMS_add_smimecap(si, smcap);
      OPENSSL_sk_pop_free(ossl_check_X509_ALGOR_sk_type(smcap), ossl_check_X509_ALGOR_freefunc_type(X509_ALGOR_free));
      if (!i) {
        (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 686, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
        goto err;
      }
    }
    if ((flags & 4194304) != 0) {
      si->omit_signing_time = 1;
    }
    if (flags & 1048576) {
      ESS_SIGNING_CERT * sc = ((void *)0);
      ESS_SIGNING_CERT_V2 * sc2 = ((void *)0);
      int add_sc;
      if (EVP_MD_is_a(md, "SHA1")) {
        if ((sc = OSSL_ESS_signing_cert_new_init(signer, ((void *)0), 1)) == ((void *)0))
          goto err;
        add_sc = ossl_cms_add1_signing_cert(si, sc);
        ESS_SIGNING_CERT_free(sc);
      } else {
        if ((sc2 = OSSL_ESS_signing_cert_v2_new_init(md, signer, ((void *)0), 1)) == ((void *)0))
          goto err;
        add_sc = ossl_cms_add1_signing_cert_v2(si, sc2);
        ESS_SIGNING_CERT_V2_free(sc2);
      }
      if (!add_sc)
        goto err;
    }
    if (flags & 32768) {
      if (!cms_copy_messageDigest(cms, si))
        goto err;
      if (!cms_set_si_contentType_attr(cms, si))
        goto err;
      if (!(flags & (16384 | 262144)) && !CMS_SignerInfo_sign(si))
        goto err;
    }
  }
  if (!(flags & 2)) {
    if (!CMS_add1_cert(cms, signer)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 733, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  if (flags & 262144) {
    if (flags & 256) {
      si->pctx = EVP_PKEY_CTX_new_from_pkey(ossl_cms_ctx_get0_libctx(ctx), si->pkey, ossl_cms_ctx_get0_propq(ctx));
      if (si->pctx == ((void *)0))
        goto err;
      if (EVP_PKEY_sign_init(si->pctx) <= 0)
        goto err;
      if (EVP_PKEY_CTX_set_signature_md(si->pctx, md) <= 0)
        goto err;
    } else
      if (EVP_DigestSignInit_ex(si->mctx, &si->pctx, EVP_MD_get0_name(md), ossl_cms_ctx_get0_libctx(ctx), ossl_cms_ctx_get0_propq(ctx), pk, ((void *)0)) <= 0) {
        si->pctx = ((void *)0);
        goto err;
      } else {
        EVP_MD_CTX_set_flags(si->mctx, 1024);
      }
  }
  if (sd->signerInfos == ((void *)0))
    sd->signerInfos = ((struct stack_st_CMS_SignerInfo *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_CMS_SignerInfo_cmpfunc_thunk), sk_CMS_SignerInfo_copyfunc_thunk), sk_CMS_SignerInfo_freefunc_thunk));
  if (sd->signerInfos == ((void *)0) || !OPENSSL_sk_push(ossl_check_CMS_SignerInfo_sk_type(sd->signerInfos), ossl_check_CMS_SignerInfo_type(si))) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 763, __func__), ERR_set_error)((46), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  EVP_MD_free(local_md);
  return si;
  err:
  EVP_MD_free(local_md);
  ASN1_item_free(((void *)(1 ? si : (CMS_SignerInfo *)0)), (CMS_SignerInfo_it()));
  return ((void *)0);
}

c_fn void ossl_cms_SignerInfos_set_cmsctx(CMS_ContentInfo * cms) {
  int i;
  CMS_SignerInfo * si;
  struct stack_st_CMS_SignerInfo * sinfos;
  const CMS_CTX * ctx = ossl_cms_get0_cmsctx(cms);
  ERR_set_mark();
  sinfos = CMS_get0_SignerInfos(cms);
  ERR_pop_to_mark();
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_SignerInfo_sk_type(sinfos)); i++) {
    si = ((CMS_SignerInfo *)OPENSSL_sk_value(ossl_check_const_CMS_SignerInfo_sk_type(sinfos), (i)));
    if (si != ((void *)0))
      si->cms_ctx = ctx;
  }
}

c_fn static int cms_add1_signingTime(CMS_SignerInfo * si, ASN1_TIME * t) {
  ASN1_TIME * tt;
  int r = 0;
  if (t != ((void *)0))
    tt = t;
  else
    tt = X509_gmtime_adj(((void *)0), 0);
  if (tt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 804, __func__), ERR_set_error)((46), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (CMS_signed_add1_attr_by_NID(si, 52, tt->type, tt, -1) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 811, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
    goto err;
  }
  r = 1;
  err:
  if (t == ((void *)0))
    ASN1_TIME_free(tt);
  return r;
}

c_fn EVP_PKEY_CTX * CMS_SignerInfo_get0_pkey_ctx(CMS_SignerInfo * si) {
  return si->pctx;
}

c_fn EVP_MD_CTX * CMS_SignerInfo_get0_md_ctx(CMS_SignerInfo * si) {
  return si->mctx;
}

c_fn struct stack_st_CMS_SignerInfo * CMS_get0_SignerInfos(CMS_ContentInfo * cms) {
  CMS_SignedData * sd = cms_get0_signed(cms);
  return sd != ((void *)0) ? sd->signerInfos : ((void *)0);
}

c_fn struct stack_st_X509 * CMS_get0_signers(CMS_ContentInfo * cms) {
  struct stack_st_X509 * signers = ((void *)0);
  struct stack_st_CMS_SignerInfo * sinfos;
  CMS_SignerInfo * si;
  int i;
  sinfos = CMS_get0_SignerInfos(cms);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_SignerInfo_sk_type(sinfos)); i++) {
    si = ((CMS_SignerInfo *)OPENSSL_sk_value(ossl_check_const_CMS_SignerInfo_sk_type(sinfos), (i)));
    if (si->signer != ((void *)0) && si->verify_result) {
      if (!ossl_x509_add_cert_new(&signers, si->signer, 0)) {
        OPENSSL_sk_free(ossl_check_X509_sk_type(signers));
        return ((void *)0);
      }
    }
  }
  return signers;
}

c_fn void CMS_SignerInfo_set1_signer_cert(CMS_SignerInfo * si, X509 * signer) {
  if (signer != ((void *)0)) {
    if (!X509_up_ref(signer))
      return;
    EVP_PKEY_free(si->pkey);
    si->pkey = X509_get_pubkey(signer);
  }
  X509_free(si->signer);
  si->signer = signer;
}

c_fn X509 * CMS_SignerInfo_get0_signer_cert(const CMS_SignerInfo * si) {
  return si->signer;
}

c_fn int CMS_SignerInfo_get0_signer_id(CMS_SignerInfo * si, ASN1_OCTET_STRING * * keyid, X509_NAME * * issuer, ASN1_INTEGER * * sno) {
  return ossl_cms_SignerIdentifier_get0_signer_id(si->sid, keyid, issuer, sno);
}

c_fn int CMS_SignerInfo_cert_cmp(CMS_SignerInfo * si, X509 * cert) {
  return ossl_cms_SignerIdentifier_cert_cmp(si->sid, cert);
}

c_fn int CMS_set1_signers_certs(CMS_ContentInfo * cms, const struct stack_st_X509 * scerts, unsigned int flags) {
  CMS_SignedData * sd;
  CMS_SignerInfo * si;
  CMS_CertificateChoices * cch;
  struct stack_st_CMS_CertificateChoices * certs;
  X509 * x;
  int i;
  int j;
  int ret = 0;
  sd = cms_get0_signed(cms);
  if (sd == ((void *)0))
    return -1;
  certs = sd->certificates;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_SignerInfo_sk_type(sd->signerInfos)); i++) {
    si = ((CMS_SignerInfo *)OPENSSL_sk_value(ossl_check_const_CMS_SignerInfo_sk_type(sd->signerInfos), (i)));
    if (si->signer != ((void *)0))
      continue;
    for (j = 0; j < OPENSSL_sk_num(ossl_check_const_X509_sk_type(scerts)); j++) {
      x = ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(scerts), (j)));
      if (CMS_SignerInfo_cert_cmp(si, x) == 0) {
        CMS_SignerInfo_set1_signer_cert(si, x);
        ret++;
        break;
      }
    }
    if (si->signer != ((void *)0) || (flags & 16))
      continue;
    for (j = 0; j < sk_CMS_CertificateChoices_num(certs); j++) {
      cch = sk_CMS_CertificateChoices_value(certs, j);
      if (cch->type != 0)
        continue;
      x = cch->d.certificate;
      if (CMS_SignerInfo_cert_cmp(si, x) == 0) {
        CMS_SignerInfo_set1_signer_cert(si, x);
        ret++;
        break;
      }
    }
  }
  return ret;
}

c_fn void CMS_SignerInfo_get0_algs(CMS_SignerInfo * si, EVP_PKEY * * pk, X509 * * signer, X509_ALGOR * * pdig, X509_ALGOR * * psig) {
  if (pk != ((void *)0))
    *pk = si->pkey;
  if (signer != ((void *)0))
    *signer = si->signer;
  if (pdig != ((void *)0))
    *pdig = si->digestAlgorithm;
  if (psig != ((void *)0))
    *psig = si->signatureAlgorithm;
}

c_fn ASN1_OCTET_STRING * CMS_SignerInfo_get0_signature(CMS_SignerInfo * si) {
  return si->signature;
}

c_fn static int cms_bio_read(BIO * in, unsigned char * * buffer, size_t * buffer_len) {
  unsigned char * tmp;
  size_t offset = 0;
  int n;
  if ((int)BIO_ctrl(in, 128, 0, ((void *)0)) < 0)
    return -1;
  *buffer = ((void *)0);
  *buffer_len = 0;
  do {
    *buffer_len += 10240;
    tmp = CRYPTO_realloc(*buffer, *buffer_len, "crypto/cms/cms_sd.c", 973);
    if (!tmp)
      goto err;
    *buffer = tmp;
    if ((n = BIO_read(in, &(*buffer)[offset], 10240)) <= 0)
      goto err;
    offset += n;
  } while (BIO_eof(in) != 1);
  *buffer_len = offset;
  return 1;
  err:
  CRYPTO_free(*buffer, "crypto/cms/cms_sd.c", 988);
  *buffer = ((void *)0);
  return -1;
}

c_fn static int cms_EVP_PKEY_sign(EVP_PKEY_CTX * pctx, BIO * in, unsigned char * sig, size_t * sig_len, int has_msg_update) {
  size_t buffer_len;
  int ret;
  if (!has_msg_update) {
    unsigned char * buffer = ((void *)0);
    if (cms_bio_read(in, &buffer, &buffer_len) != 1)
      return 0;
    ret = EVP_PKEY_sign(pctx, sig, sig_len, buffer, buffer_len);
    CRYPTO_free(buffer, "crypto/cms/cms_sd.c", 1006);
  } else {
    unsigned char buffer[1024];
    int n;
    if ((int)BIO_ctrl(in, 128, 0, ((void *)0)) < 0)
      return 0;
    do {
      n = BIO_read(in, buffer, (sizeof((buffer))));
      if (n <= 0)
        break;
      if (EVP_PKEY_sign_message_update(pctx, buffer, n) != 1)
        return 0;
    } while (!BIO_eof(in));
    ret = EVP_PKEY_sign_message_final(pctx, sig, sig_len);
  }
  return ret;
}

c_fn static int cms_EVP_PKEY_verify(EVP_PKEY_CTX * pctx, BIO * in, unsigned char * sig, size_t siglen, int has_msg_update) {
  size_t buffer_len;
  int ret;
  if (!has_msg_update) {
    unsigned char * buffer = ((void *)0);
    if (cms_bio_read(in, &buffer, &buffer_len) != 1)
      return 0;
    ret = EVP_PKEY_verify(pctx, sig, siglen, buffer, buffer_len);
    CRYPTO_free(buffer, "crypto/cms/cms_sd.c", 1039);
  } else {
    unsigned char buffer[1024];
    int n;
    if ((int)BIO_ctrl(in, 128, 0, ((void *)0)) < 0)
      return 0;
    do {
      n = BIO_read(in, buffer, (sizeof((buffer))));
      if (n <= 0)
        break;
      if (EVP_PKEY_verify_message_update(pctx, buffer, n) != 1)
        return 0;
    } while (!BIO_eof(in));
    if (EVP_PKEY_CTX_set_signature(pctx, sig, siglen) != 1)
      return 0;
    ret = EVP_PKEY_verify_message_final(pctx);
  }
  return ret;
}

c_fn int CMS_SignerInfo_get_verification_result(const CMS_SignerInfo * si, int type) {
  switch (type) {
  case 0:
    return si->verify_result;
  case 1:
    return si->cert_verified;
  case 2:
    return si->attr_verified;
  case 3:
    return si->content_verified;
  default:
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1077, __func__), ERR_set_error)((46), (150), ((void *)0));
  return 0;
  }
}

c_fn static int cms_SignerInfo_content_sign(CMS_ContentInfo * cms, CMS_SignerInfo * si, BIO * chain, BIO * data, const unsigned char * md, unsigned int mdlen) {
  EVP_MD_CTX * mctx = EVP_MD_CTX_new();
  int r = 0;
  EVP_PKEY_CTX * pctx = ((void *)0);
  const CMS_CTX * ctx = ossl_cms_get0_cmsctx(cms);
  EVP_SIGNATURE * sig_alg = ((void *)0);
  unsigned char * sig = ((void *)0);
  if (mctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1096, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (si->pkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1101, __func__), ERR_set_error)((46), (133), ((void *)0));
    goto err;
  }
  if (!ossl_cms_DigestAlgorithm_find_ctx(mctx, chain, si->digestAlgorithm))
    goto err;
  if (si->pctx && !cms_sd_asn1_ctrl(si, 0))
    goto err;
  if (CMS_signed_get_attr_count(si) >= 0) {
    unsigned char computed_md[64];
    if (md == ((void *)0)) {
      if (!EVP_DigestFinal_ex(mctx, computed_md, &mdlen))
        goto err;
      md = computed_md;
    }
    if (!CMS_signed_add1_attr_by_NID(si, 51, 4, md, mdlen))
      goto err;
    if (!cms_set_si_contentType_attr(cms, si))
      goto err;
    if (!CMS_SignerInfo_sign(si))
      goto err;
  } else
    if (si->pctx) {
      size_t siglen;
      unsigned char computed_md[64];
      pctx = si->pctx;
      si->pctx = ((void *)0);
      if (md == ((void *)0)) {
        if (!EVP_DigestFinal_ex(mctx, computed_md, &mdlen))
          goto err;
        md = computed_md;
      }
      siglen = EVP_PKEY_get_size(si->pkey);
      if (siglen == 0 || (sig = CRYPTO_malloc(siglen, "crypto/cms/cms_sd.c", 1143)) == ((void *)0))
        goto err;
      if (EVP_PKEY_sign(pctx, sig, &siglen, md, mdlen) <= 0)
        goto err;
      ASN1_STRING_set0(si->signature, sig, (int)siglen);
      sig = ((void *)0);
    } else {
      OSSL_LIB_CTX * libctx = ossl_cms_ctx_get0_libctx(ctx);
      const char * algorithm;
      unsigned int siglen;
      int has_msg_update;
      if (md != ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1156, __func__), ERR_set_error)((46), (182), ((void *)0));
        goto err;
      }
      siglen = EVP_PKEY_get_size(si->pkey);
      if (siglen == 0 || (sig = CRYPTO_malloc(siglen, "crypto/cms/cms_sd.c", 1160)) == ((void *)0))
        goto err;
      if ((algorithm = cms_mdless_signing(si->pkey)) != ((void *)0)) {
        size_t sig_len;
        if (!data) {
          (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1167, __func__), ERR_set_error)((46), (127), ((void *)0));
          goto err;
        }
        pctx = EVP_PKEY_CTX_new(si->pkey, ((void *)0));
        if (!pctx)
          goto err;
        sig_alg = EVP_SIGNATURE_fetch(libctx, algorithm, ((void *)0));
        if (!sig_alg)
          goto err;
        if (EVP_PKEY_sign_message_init(pctx, sig_alg, ((void *)0)) != 1)
          goto err;
        sig_len = siglen;
        has_msg_update = EVP_SIGNATURE_has_message_update(sig_alg);
        if (cms_EVP_PKEY_sign(pctx, data, sig, &sig_len, has_msg_update) != 1)
          goto err;
        siglen = (unsigned int)sig_len;
      } else {
        if (!EVP_SignFinal_ex(mctx, sig, &siglen, si->pkey, libctx, ossl_cms_ctx_get0_propq(ctx))) {
          (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1192, __func__), ERR_set_error)((46), (139), ((void *)0));
          goto err;
        }
      }
      ASN1_STRING_set0(si->signature, sig, siglen);
      sig = ((void *)0);
    }
  r = 1;
  err:
  CRYPTO_free(sig, "crypto/cms/cms_sd.c", 1203);
  EVP_MD_CTX_free(mctx);
  EVP_PKEY_CTX_free(pctx);
  EVP_SIGNATURE_free(sig_alg);
  return r;
}

c_fn int ossl_cms_SignedData_final(CMS_ContentInfo * cms, BIO * chain, BIO * data, const unsigned char * precomp_md, unsigned int precomp_mdlen) {
  struct stack_st_CMS_SignerInfo * sinfos;
  CMS_SignerInfo * si;
  int i;
  sinfos = CMS_get0_SignerInfos(cms);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_SignerInfo_sk_type(sinfos)); i++) {
    si = ((CMS_SignerInfo *)OPENSSL_sk_value(ossl_check_const_CMS_SignerInfo_sk_type(sinfos), (i)));
    if (!cms_SignerInfo_content_sign(cms, si, chain, data, precomp_md, precomp_mdlen))
      return 0;
  }
  cms->d.signedData->encapContentInfo->partial = 0;
  return 1;
}

c_fn int CMS_SignerInfo_sign(CMS_SignerInfo * si) {
  EVP_MD_CTX * mctx = si->mctx;
  EVP_PKEY_CTX * pctx = ((void *)0);
  unsigned char * abuf = ((void *)0);
  int alen;
  size_t siglen;
  const CMS_CTX * ctx = si->cms_ctx;
  char md_name_buf[50];
  char * md_name;
  if (OBJ_obj2txt(md_name_buf, (sizeof((md_name_buf))), si->digestAlgorithm->algorithm, 0) <= 0)
    return 0;
  md_name = cms_signature_nomd(si->pkey) ? ((void *)0) : md_name_buf;
  if (!si->omit_signing_time && CMS_signed_get_attr_by_NID(si, 52, -1) < 0) {
    if (!cms_add1_signingTime(si, ((void *)0)))
      goto err;
  }
  if (!ossl_cms_si_check_attributes(si))
    goto err;
  if (si->pctx) {
    pctx = si->pctx;
  } else {
    EVP_MD_CTX_reset(mctx);
    if (EVP_DigestSignInit_ex(mctx, &pctx, md_name, ossl_cms_ctx_get0_libctx(ctx), ossl_cms_ctx_get0_propq(ctx), si->pkey, ((void *)0)) <= 0)
      goto err;
    EVP_MD_CTX_set_flags(mctx, 1024);
    si->pctx = pctx;
  }
  if (md_name == ((void *)0)) {
    if (ASN1_item_sign_ctx((CMS_Attributes_Sign_it()), ((void *)0), ((void *)0), si->signature, si->signedAttrs, mctx) <= 0)
      goto err;
    return 1;
  }
  alen = ASN1_item_i2d((ASN1_VALUE *)si->signedAttrs, &abuf, (CMS_Attributes_Sign_it()));
  if (alen < 0 || abuf == ((void *)0))
    goto err;
  if (EVP_DigestSignUpdate(mctx, abuf, alen) <= 0)
    goto err;
  if (EVP_DigestSignFinal(mctx, ((void *)0), &siglen) <= 0)
    goto err;
  CRYPTO_free(abuf, "crypto/cms/cms_sd.c", 1284);
  abuf = CRYPTO_malloc(siglen, "crypto/cms/cms_sd.c", 1285);
  if (abuf == ((void *)0))
    goto err;
  if (EVP_DigestSignFinal(mctx, abuf, &siglen) <= 0)
    goto err;
  EVP_MD_CTX_reset(mctx);
  ASN1_STRING_set0(si->signature, abuf, (int)siglen);
  return 1;
  err:
  CRYPTO_free(abuf, "crypto/cms/cms_sd.c", 1298);
  EVP_MD_CTX_reset(mctx);
  return 0;
}

c_fn int CMS_SignerInfo_verify(CMS_SignerInfo * si) {
  EVP_MD_CTX * mctx = ((void *)0);
  unsigned char * abuf = ((void *)0);
  int alen;
  int r = -1;
  char name[50];
  const EVP_MD * md;
  EVP_MD * fetched_md = ((void *)0);
  const CMS_CTX * ctx = si->cms_ctx;
  OSSL_LIB_CTX * libctx = ossl_cms_ctx_get0_libctx(ctx);
  const char * propq = ossl_cms_ctx_get0_propq(ctx);
  if (si->pkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1316, __func__), ERR_set_error)((46), (134), ((void *)0));
    return -1;
  }
  if (!ossl_cms_si_check_attributes(si))
    return -1;
  if (cms_signature_nomd(si->pkey)) {
    r = ASN1_item_verify_ex((CMS_Attributes_Sign_it()), si->signatureAlgorithm, si->signature, si->signedAttrs, ((void *)0), si->pkey, libctx, propq);
    if (r <= 0)
      (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1329, __func__), ERR_set_error)((46), (158), ((void *)0));
    return r;
  }
  OBJ_obj2txt(name, (sizeof((name))), si->digestAlgorithm->algorithm, 0);
  (void)ERR_set_mark();
  fetched_md = EVP_MD_fetch(libctx, name, propq);
  if (fetched_md != ((void *)0)) {
    md = fetched_md;
  } else {
    md = EVP_get_digestbyname(OBJ_nid2sn(OBJ_obj2nid(si->digestAlgorithm->algorithm)));
    if (md != ((void *)0) && EVP_MD_get_type(md) != OBJ_obj2nid(si->digestAlgorithm->algorithm))
      md = ((void *)0);
  }
  if (md == ((void *)0)) {
    (void)ERR_clear_last_mark();
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1349, __func__), ERR_set_error)((46), (149), ((void *)0));
    return -1;
  }
  (void)ERR_pop_to_mark();
  if (si->mctx == ((void *)0) && (si->mctx = EVP_MD_CTX_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1355, __func__), ERR_set_error)((46), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  mctx = si->mctx;
  if (si->pctx != ((void *)0)) {
    EVP_PKEY_CTX_free(si->pctx);
    si->pctx = ((void *)0);
  }
  if (EVP_DigestVerifyInit_ex(mctx, &si->pctx, EVP_MD_get0_name(md), libctx, propq, si->pkey, ((void *)0)) <= 0) {
    si->pctx = ((void *)0);
    goto err;
  }
  EVP_MD_CTX_set_flags(mctx, 1024);
  if (!cms_sd_asn1_ctrl(si, 1))
    goto err;
  alen = ASN1_item_i2d((ASN1_VALUE *)si->signedAttrs, &abuf, (CMS_Attributes_Verify_it()));
  if (abuf == ((void *)0) || alen < 0)
    goto err;
  r = EVP_DigestVerifyUpdate(mctx, abuf, alen);
  CRYPTO_free(abuf, "crypto/cms/cms_sd.c", 1379);
  if (r <= 0) {
    r = -1;
    goto err;
  }
  r = EVP_DigestVerifyFinal(mctx, si->signature->data, si->signature->length);
  if (r <= 0)
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1387, __func__), ERR_set_error)((46), (158), ((void *)0));
  err:
  EVP_MD_free(fetched_md);
  EVP_MD_CTX_reset(mctx);
  return r;
}

c_fn BIO * ossl_cms_SignedData_init_bio(CMS_ContentInfo * cms) {
  int i;
  CMS_SignedData * sd;
  BIO * chain = ((void *)0);
  sd = cms_get0_signed(cms);
  if (sd == ((void *)0))
    return ((void *)0);
  if (cms->d.signedData->encapContentInfo->partial)
    cms_sd_set_version(sd);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_ALGOR_sk_type(sd->digestAlgorithms)); i++) {
    X509_ALGOR * digestAlgorithm;
    BIO * mdbio;
    digestAlgorithm = ((X509_ALGOR *)OPENSSL_sk_value(ossl_check_const_X509_ALGOR_sk_type(sd->digestAlgorithms), (i)));
    mdbio = ossl_cms_DigestAlgorithm_init_bio(digestAlgorithm, ossl_cms_get0_cmsctx(cms));
    if (mdbio == ((void *)0))
      goto err;
    if (chain != ((void *)0))
      BIO_push(chain, mdbio);
    else
      chain = mdbio;
  }
  return chain;
  err:
  BIO_free_all(chain);
  return ((void *)0);
}

c_fn int CMS_SignerInfo_verify_content(CMS_SignerInfo * si, BIO * chain) {
  return CMS_SignerInfo_verify_ex(si, chain, ((void *)0));
}

c_fn int CMS_SignerInfo_verify_ex(CMS_SignerInfo * si, BIO * chain, BIO * data) {
  const ASN1_OCTET_STRING * os = ((void *)0);
  EVP_MD_CTX * mctx = EVP_MD_CTX_new();
  EVP_PKEY_CTX * pkctx = ((void *)0);
  int r = -1;
  unsigned char mval[64];
  unsigned int mlen;
  EVP_SIGNATURE * sig_alg = ((void *)0);
  unsigned char * buffer = ((void *)0);
  if (mctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1443, __func__), ERR_set_error)((46), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (CMS_signed_get_attr_count(si) >= 0) {
    os = CMS_signed_get0_data_by_OBJ(si, OBJ_nid2obj(51), -3, 4);
    if (os == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1452, __func__), ERR_set_error)((46), (114), ((void *)0));
      goto err;
    }
  }
  if (!ossl_cms_DigestAlgorithm_find_ctx(mctx, chain, si->digestAlgorithm))
    goto err;
  if (EVP_DigestFinal_ex(mctx, mval, &mlen) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1461, __func__), ERR_set_error)((46), (147), ((void *)0));
    goto err;
  }
  if (os != ((void *)0)) {
    if (mlen != (unsigned int)os->length) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1468, __func__), ERR_set_error)((46), (120), ((void *)0));
      goto err;
    }
    if (memcmp(mval, os->data, mlen)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1473, __func__), ERR_set_error)((46), (158), ((void *)0));
      r = 0;
    } else {
      r = 1;
    }
  } else {
    const EVP_MD * md = EVP_MD_CTX_get0_md(mctx);
    const CMS_CTX * ctx = si->cms_ctx;
    OSSL_LIB_CTX * libctx = ossl_cms_ctx_get0_libctx(ctx);
    const char * algorithm;
    int has_msg_update;
    pkctx = EVP_PKEY_CTX_new_from_pkey(libctx, si->pkey, ossl_cms_ctx_get0_propq(ctx));
    if (pkctx == ((void *)0))
      goto err;
    if ((algorithm = cms_mdless_signing(si->pkey)) != ((void *)0)) {
      if (!data) {
        (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1492, __func__), ERR_set_error)((46), (127), ((void *)0));
        goto err;
      }
      sig_alg = EVP_SIGNATURE_fetch(libctx, algorithm, ((void *)0));
      if (!sig_alg)
        goto err;
      if (EVP_PKEY_verify_message_init(pkctx, sig_alg, ((void *)0)) != 1)
        goto err;
      has_msg_update = EVP_SIGNATURE_has_message_update(sig_alg);
      r = cms_EVP_PKEY_verify(pkctx, data, si->signature->data, si->signature->length, has_msg_update);
    } else {
      if (EVP_PKEY_verify_init(pkctx) <= 0)
        goto err;
      if (EVP_PKEY_CTX_set_signature_md(pkctx, md) <= 0)
        goto err;
      si->pctx = pkctx;
      if (!cms_sd_asn1_ctrl(si, 1)) {
        si->pctx = ((void *)0);
        goto err;
      }
      si->pctx = ((void *)0);
      r = EVP_PKEY_verify(pkctx, si->signature->data, si->signature->length, mval, mlen);
    }
    if (r <= 0) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1521, __func__), ERR_set_error)((46), (158), ((void *)0));
      r = 0;
    }
  }
  err:
  EVP_PKEY_CTX_free(pkctx);
  EVP_MD_CTX_free(mctx);
  EVP_SIGNATURE_free(sig_alg);
  CRYPTO_free(buffer, "crypto/cms/cms_sd.c", 1530);
  return r;
}

c_fn BIO * CMS_SignedData_verify(CMS_SignedData * sd, BIO * detached_data, const struct stack_st_X509 * scerts, X509_STORE * store, const struct stack_st_X509 * extra, const struct stack_st_X509_CRL * crls, unsigned int flags, OSSL_LIB_CTX * libctx, const char * propq) {
  CMS_ContentInfo * ci;
  BIO * bio = ((void *)0);
  int i;
  int res = 0;
  if (sd == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_sd.c", 1546, __func__), ERR_set_error)((46), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if ((ci = CMS_ContentInfo_new_ex(libctx, propq)) == ((void *)0))
    return ((void *)0);
  if ((bio = BIO_new(BIO_s_mem())) == ((void *)0))
    goto end;
  ci->contentType = OBJ_nid2obj(22);
  ci->d.signedData = sd;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_sk_type(extra)); i++)
    if (!CMS_add1_cert(ci, ((X509 *)OPENSSL_sk_value(ossl_check_const_X509_sk_type(extra), (i)))))
      goto end;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_CRL_sk_type(crls)); i++)
    if (!CMS_add1_crl(ci, ((X509_CRL *)OPENSSL_sk_value(ossl_check_const_X509_CRL_sk_type(crls), (i)))))
      goto end;
  res = CMS_verify(ci, scerts, store, detached_data, bio, flags);
  end:
  if (ci != ((void *)0))
    ci->d.signedData = ((void *)0);
  CMS_ContentInfo_free(ci);
  if (!res) {
    BIO_free(bio);
    bio = ((void *)0);
  }
  return bio;
}

c_fn int CMS_add_smimecap(CMS_SignerInfo * si, struct stack_st_X509_ALGOR * algs) {
  unsigned char * smder = ((void *)0);
  int smderlen;
  int r;
  smderlen = i2d_X509_ALGORS(algs, &smder);
  if (smderlen <= 0)
    return 0;
  r = CMS_signed_add1_attr_by_NID(si, 167, 16, smder, smderlen);
  CRYPTO_free(smder, "crypto/cms/cms_sd.c", 1586);
  return r;
}

c_fn int CMS_add_simple_smimecap(struct stack_st_X509_ALGOR * * algs, int algnid, int keysize) {
  X509_ALGOR * alg;
  ASN1_INTEGER * key = ((void *)0);
  if (keysize > 0) {
    key = ASN1_INTEGER_new();
    if (key == ((void *)0) || !ASN1_INTEGER_set(key, keysize)) {
      ASN1_INTEGER_free(key);
      return 0;
    }
  }
  alg = ossl_X509_ALGOR_from_nid(algnid, key != ((void *)0) ? 2 : -1, key);
  if (alg == ((void *)0)) {
    ASN1_INTEGER_free(key);
    return 0;
  }
  if (*algs == ((void *)0))
    *algs = ((struct stack_st_X509_ALGOR *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_ALGOR_cmpfunc_thunk), sk_X509_ALGOR_copyfunc_thunk), sk_X509_ALGOR_freefunc_thunk));
  if (*algs == ((void *)0) || !OPENSSL_sk_push(ossl_check_X509_ALGOR_sk_type(*algs), ossl_check_X509_ALGOR_type(alg))) {
    X509_ALGOR_free(alg);
    return 0;
  }
  return 1;
}

c_fn static int cms_add_cipher_smcap(struct stack_st_X509_ALGOR * * sk, int nid, int arg, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_CIPHER * cipher;
  ERR_set_mark();
  cipher = EVP_CIPHER_fetch(libctx, OBJ_nid2sn(nid), propq);
  ERR_pop_to_mark();
  if (cipher != ((void *)0)) {
    EVP_CIPHER_free(cipher);
    return CMS_add_simple_smimecap(sk, nid, arg);
  }
  return 1;
}

c_fn static int cms_add_digest_smcap(struct stack_st_X509_ALGOR * * sk, int nid, int arg, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_MD * md;
  ERR_set_mark();
  md = EVP_MD_fetch(libctx, OBJ_nid2sn(nid), propq);
  ERR_pop_to_mark();
  if (md != ((void *)0)) {
    EVP_MD_free(md);
    return CMS_add_simple_smimecap(sk, nid, arg);
  }
  return 1;
}

c_fn int CMS_add_standard_smimecap_ex(struct stack_st_X509_ALGOR * * smcap, OSSL_LIB_CTX * libctx, const char * propq) {
  if (!cms_add_cipher_smcap(smcap, 427, -1, libctx, propq) || !cms_add_digest_smcap(smcap, 982, -1, libctx, propq) || !cms_add_digest_smcap(smcap, 983, -1, libctx, propq) || !cms_add_digest_smcap(smcap, 809, -1, libctx, propq) || !cms_add_cipher_smcap(smcap, 813, -1, libctx, propq) || !cms_add_cipher_smcap(smcap, 423, -1, libctx, propq) || !cms_add_cipher_smcap(smcap, 419, -1, libctx, propq) || !cms_add_cipher_smcap(smcap, 44, -1, libctx, propq) || !cms_add_cipher_smcap(smcap, 37, 128, libctx, propq))
    return 0;
  return 1;
}

c_fn int CMS_add_standard_smimecap(struct stack_st_X509_ALGOR * * smcap) {
  return CMS_add_standard_smimecap_ex(smcap, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoCms.CmsSd
