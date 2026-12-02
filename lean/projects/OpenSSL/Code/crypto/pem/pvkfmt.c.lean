import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPem.Pvkfmt

open C99

c_tu_begin sourceTU "crypto/pem/pvkfmt.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct evp_kdf_st;

c_typedef struct evp_kdf_st EVP_KDF;

c_fwd struct evp_kdf_ctx_st;

c_typedef struct evp_kdf_ctx_st EVP_KDF_CTX;

c_fwd struct dh_st;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct ec_key_st;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned long BN_ULONG;

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto BN_CTX * BN_CTX_new(void);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_lebin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2lebinpad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_mod_exp(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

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

c_typedef_fn void * OSSL_FUNC_skeymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kdf_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_kdf_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_freectx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_reset_fn(void *);

c_typedef_fn int OSSL_FUNC_kdf_derive_fn(void *, unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_kdf_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_set_skey_fn(void *, void *, const char *);

c_typedef_fn void * OSSL_FUNC_kdf_derive_skey_fn(void *, const char *, void *, OSSL_FUNC_skeymgmt_import_fn *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_derive_multi_fn(void *, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kdf_get_skey_fn(void *, const char *, void *, OSSL_FUNC_skeymgmt_import_fn *);

c_typedef_fn int OSSL_FUNC_kdf_get_iv_fn(void *, const char *, const unsigned char * *, size_t *);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto int EVP_EncryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_EncryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_EncryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl);

c_proto int EVP_DecryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_DecryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_DecryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * outm, int * outl);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int EVP_PKEY_is_a(const EVP_PKEY * pkey, const char * name);

c_proto int EVP_PKEY_get_id(const EVP_PKEY * pkey);

c_proto extern int EVP_PKEY_set1_RSA(EVP_PKEY * pkey, struct rsa_st * key);

c_proto extern const struct rsa_st * EVP_PKEY_get0_RSA(const EVP_PKEY * pkey);

c_proto extern int EVP_PKEY_set1_DSA(EVP_PKEY * pkey, struct dsa_st * key);

c_proto extern const struct dsa_st * EVP_PKEY_get0_DSA(const EVP_PKEY * pkey);

c_proto EVP_PKEY * EVP_PKEY_new(void);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto extern RSA * RSA_new(void);

c_proto extern int RSA_bits(const RSA * rsa);

c_proto extern int RSA_size(const RSA * rsa);

c_proto extern int RSA_set0_key(RSA * r, BIGNUM * n, BIGNUM * e, BIGNUM * d);

c_proto extern int RSA_set0_factors(RSA * r, BIGNUM * p, BIGNUM * q);

c_proto extern int RSA_set0_crt_params(RSA * r, BIGNUM * dmp1, BIGNUM * dmq1, BIGNUM * iqmp);

c_proto extern void RSA_get0_key(const RSA * r, const BIGNUM * * n, const BIGNUM * * e, const BIGNUM * * d);

c_proto extern void RSA_get0_factors(const RSA * r, const BIGNUM * * p, const BIGNUM * * q);

c_proto extern void RSA_get0_crt_params(const RSA * r, const BIGNUM * * dmp1, const BIGNUM * * dmq1, const BIGNUM * * iqmp);

c_proto extern void RSA_free(RSA * r);

c_proto extern DSA * DSA_new(void);

c_proto extern void DSA_free(DSA * r);

c_proto extern void DSA_get0_pqg(const DSA * d, const BIGNUM * * p, const BIGNUM * * q, const BIGNUM * * g);

c_proto extern int DSA_set0_pqg(DSA * d, BIGNUM * p, BIGNUM * q, BIGNUM * g);

c_proto extern void DSA_get0_key(const DSA * d, const BIGNUM * * pub_key, const BIGNUM * * priv_key);

c_proto extern int DSA_set0_key(DSA * d, BIGNUM * pub_key, BIGNUM * priv_key);

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto int PEM_def_callback(char * buf, int num, int rwflag, void * userdata);

c_proto EVP_PKEY * b2i_PVK_bio_ex(BIO * in, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int i2b_PVK_bio_ex(BIO * out, const EVP_PKEY * pk, int enclevel, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto void EVP_KDF_free(EVP_KDF * kdf);

c_proto EVP_KDF * EVP_KDF_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto EVP_KDF_CTX * EVP_KDF_CTX_new(EVP_KDF * kdf);

c_proto void EVP_KDF_CTX_free(EVP_KDF_CTX * ctx);

c_proto int EVP_KDF_derive(EVP_KDF_CTX * ctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_password;

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_global extern const char *const OSSL_KDF_PARAM_salt;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_proto int ossl_do_blob_header(const unsigned char * * in, unsigned int length, unsigned int * pmagic, unsigned int * pbitlen, int * pisdss, int * pispub);

c_proto unsigned int ossl_blob_length(unsigned int bitlen, int isdss, int ispub);

c_proto int ossl_do_PVK_header(const unsigned char * * in, unsigned int length, int skip_magic, int * isdss, unsigned int * psaltlen, unsigned int * pkeylen);

c_proto DSA * ossl_b2i_DSA_after_header(const unsigned char * * in, unsigned int bitlen, int ispub);

c_proto RSA * ossl_b2i_RSA_after_header(const unsigned char * * in, unsigned int bitlen, int ispub);

c_proto EVP_PKEY * ossl_b2i(const unsigned char * * in, unsigned int length, int * ispub);

c_proto EVP_PKEY * ossl_b2i_bio(BIO * in, int * ispub);

c_proto DSA * b2i_DSA_PVK_bio_ex(BIO * in, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq);

c_proto RSA * b2i_RSA_PVK_bio_ex(BIO * in, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_struct evp_kdf_st {
  OSSL_PROVIDER * prov;
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_kdf_newctx_fn * newctx;
  OSSL_FUNC_kdf_dupctx_fn * dupctx;
  OSSL_FUNC_kdf_freectx_fn * freectx;
  OSSL_FUNC_kdf_reset_fn * reset;
  OSSL_FUNC_kdf_derive_fn * derive;
  OSSL_FUNC_kdf_gettable_params_fn * gettable_params;
  OSSL_FUNC_kdf_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_kdf_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_kdf_get_params_fn * get_params;
  OSSL_FUNC_kdf_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_kdf_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_kdf_set_skey_fn * set_skey;
  OSSL_FUNC_kdf_derive_skey_fn * derive_skey;
  OSSL_FUNC_kdf_derive_multi_fn * derive_multi;
  OSSL_FUNC_kdf_get_skey_fn * get_skey;
  OSSL_FUNC_kdf_get_iv_fn * get_iv;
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

c_fn static unsigned int read_ledword(const unsigned char * * in) {
  const unsigned char * p = *in;
  unsigned int ret;
  ret = (unsigned int)*p++;
  ret |= (unsigned int)*p++ << 8;
  ret |= (unsigned int)*p++ << 16;
  ret |= (unsigned int)*p++ << 24;
  *in = p;
  return ret;
}

c_fn static int read_lebn(const unsigned char * * in, unsigned int nbyte, BIGNUM * * r) {
  *r = BN_lebin2bn(*in, nbyte, ((void *)0));
  if (*r == ((void *)0))
    return 0;
  *in += nbyte;
  return 1;
}

c_fn static EVP_PKEY * evp_pkey_new0_key(void * key, int evp_type) {
  EVP_PKEY * pkey = ((void *)0);
  if (key == ((void *)0))
    return ((void *)0);
  if (!__builtin_expect(!!((evp_type == 6 || evp_type == 116) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 85, __func__), ERR_set_error)((9), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if ((pkey = EVP_PKEY_new()) != ((void *)0)) {
    switch (evp_type) {
    case 6:
      if (EVP_PKEY_set1_RSA(pkey, key))
        break;
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 94, __func__), ERR_set_error)((9), ((6 | (2 << 18L))), ((void *)0));
    EVP_PKEY_free(pkey);
    pkey = ((void *)0);
    break;
    case 116:
      if (EVP_PKEY_set1_DSA(pkey, key))
        break;
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 102, __func__), ERR_set_error)((9), ((6 | (2 << 18L))), ((void *)0));
    EVP_PKEY_free(pkey);
    pkey = ((void *)0);
    break;
    }
  } else {
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 109, __func__), ERR_set_error)((9), ((6 | (2 << 18L))), ((void *)0));
  }
  switch (evp_type) {
  case 6:
    RSA_free(key);
  break;
  case 116:
    DSA_free(key);
  break;
  }
  return pkey;
}

c_fn int ossl_do_blob_header(const unsigned char * * in, unsigned int length, unsigned int * pmagic, unsigned int * pbitlen, int * pisdss, int * pispub) {
  const unsigned char * p = *in;
  if (length < 16)
    return 0;
  switch (*p) {
  case 6:
    if (*pispub == 0) {
      (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 176, __func__), ERR_set_error)((9), (119), ((void *)0));
      return 0;
    }
  *pispub = 1;
  break;
  case 7:
    if (*pispub == 1) {
      (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 184, __func__), ERR_set_error)((9), (120), ((void *)0));
      return 0;
    }
  *pispub = 0;
  break;
  default:
    return 0;
  }
  p++;
  if (*p++ != 2) {
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 196, __func__), ERR_set_error)((9), (117), ((void *)0));
    return 0;
  }
  p += 6;
  *pmagic = read_ledword(&p);
  *pbitlen = read_ledword(&p);
  switch (*pmagic) {
  case 827544388L:
  case 826364754L:
    if (*pispub == 0) {
      (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 209, __func__), ERR_set_error)((9), (119), ((void *)0));
      return 0;
    }
  break;
  case 844321604L:
  case 843141970L:
    if (*pispub == 1) {
      (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 217, __func__), ERR_set_error)((9), (120), ((void *)0));
      return 0;
    }
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 223, __func__), ERR_set_error)((9), (116), ((void *)0));
  return -1;
  }
  switch (*pmagic) {
  case 827544388L:
  case 844321604L:
    if (*pisdss == 0) {
      (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 232, __func__), ERR_set_error)((9), (131), ((void *)0));
      return 0;
    }
  *pisdss = 1;
  break;
  case 826364754L:
  case 843141970L:
    if (*pisdss == 1) {
      (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 240, __func__), ERR_set_error)((9), (132), ((void *)0));
      return 0;
    }
  *pisdss = 0;
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 247, __func__), ERR_set_error)((9), (116), ((void *)0));
  return -1;
  }
  *in = p;
  return 1;
}

c_fn unsigned int ossl_blob_length(unsigned int bitlen, int isdss, int ispub) {
  unsigned int nbyte = (bitlen + 7) >> 3;
  unsigned int hnbyte = (bitlen + 15) >> 4;
  if (isdss) {
    if (ispub)
      return 44 + 3 * nbyte;
    else
      return 64 + 2 * nbyte;
  } else {
    if (ispub)
      return 4 + nbyte;
    else
      return 4 + 2 * nbyte + 5 * hnbyte;
  }
}

c_fn static void * do_b2i_key(const unsigned char * * in, unsigned int length, int * isdss, int * ispub) {
  const unsigned char * p = *in;
  unsigned int bitlen;
  unsigned int magic;
  void * key = ((void *)0);
  if (ossl_do_blob_header(&p, length, &magic, &bitlen, isdss, ispub) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 294, __func__), ERR_set_error)((9), (122), ((void *)0));
    return ((void *)0);
  }
  length -= 16;
  if (length < ossl_blob_length(bitlen, *isdss, *ispub)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 299, __func__), ERR_set_error)((9), (123), ((void *)0));
    return ((void *)0);
  }
  if (!*isdss)
    key = ossl_b2i_RSA_after_header(&p, bitlen, *ispub);
  else
    key = ossl_b2i_DSA_after_header(&p, bitlen, *ispub);
  if (key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 310, __func__), ERR_set_error)((9), (110), ((void *)0));
    return ((void *)0);
  }
  return key;
}

c_fn EVP_PKEY * ossl_b2i(const unsigned char * * in, unsigned int length, int * ispub) {
  int isdss = -1;
  void * key = do_b2i_key(in, length, &isdss, ispub);
  return evp_pkey_new0_key(key, (isdss == 0 ? 6 : isdss == 1 ? 116 : 0));
}

c_fn EVP_PKEY * ossl_b2i_bio(BIO * in, int * ispub) {
  const unsigned char * p;
  unsigned char hdr_buf[16];
  unsigned char * buf = ((void *)0);
  unsigned int bitlen;
  unsigned int magic;
  unsigned int length;
  int isdss = -1;
  void * key = ((void *)0);
  EVP_PKEY * pkey = ((void *)0);
  if (BIO_read(in, hdr_buf, 16) != 16) {
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 335, __func__), ERR_set_error)((9), (123), ((void *)0));
    return ((void *)0);
  }
  p = hdr_buf;
  if (ossl_do_blob_header(&p, 16, &magic, &bitlen, &isdss, ispub) <= 0)
    return ((void *)0);
  length = ossl_blob_length(bitlen, isdss, *ispub);
  if (length > 102400) {
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 344, __func__), ERR_set_error)((9), (128), ((void *)0));
    return ((void *)0);
  }
  buf = CRYPTO_malloc(length, "crypto/pem/pvkfmt.c", 347);
  if (buf == ((void *)0))
    goto err;
  p = buf;
  if (BIO_read(in, buf, length) != (int)length) {
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 352, __func__), ERR_set_error)((9), (123), ((void *)0));
    goto err;
  }
  if (!isdss)
    key = ossl_b2i_RSA_after_header(&p, bitlen, *ispub);
  else
    key = ossl_b2i_DSA_after_header(&p, bitlen, *ispub);
  if (key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 364, __func__), ERR_set_error)((9), (110), ((void *)0));
    goto err;
  }
  pkey = evp_pkey_new0_key(key, (isdss == 0 ? 6 : isdss == 1 ? 116 : 0));
  err:
  CRYPTO_free(buf, "crypto/pem/pvkfmt.c", 370);
  return pkey;
}

c_fn DSA * ossl_b2i_DSA_after_header(const unsigned char * * in, unsigned int bitlen, int ispub) {
  const unsigned char * p = *in;
  DSA * dsa = ((void *)0);
  BN_CTX * ctx = ((void *)0);
  BIGNUM * pbn = ((void *)0);
  BIGNUM * qbn = ((void *)0);
  BIGNUM * gbn = ((void *)0);
  BIGNUM * priv_key = ((void *)0);
  BIGNUM * pub_key = ((void *)0);
  unsigned int nbyte = (bitlen + 7) >> 3;
  dsa = DSA_new();
  if (dsa == ((void *)0))
    goto dsaerr;
  if (!read_lebn(&p, nbyte, &pbn))
    goto bnerr;
  if (!read_lebn(&p, 20, &qbn))
    goto bnerr;
  if (!read_lebn(&p, nbyte, &gbn))
    goto bnerr;
  if (ispub) {
    if (!read_lebn(&p, nbyte, &pub_key))
      goto bnerr;
  } else {
    if (!read_lebn(&p, 20, &priv_key))
      goto bnerr;
    BN_set_flags(priv_key, 4);
    pub_key = BN_new();
    if (pub_key == ((void *)0))
      goto bnerr;
    if ((ctx = BN_CTX_new()) == ((void *)0))
      goto bnerr;
    if (!BN_mod_exp(pub_key, gbn, priv_key, pbn, ctx))
      goto bnerr;
    BN_CTX_free(ctx);
    ctx = ((void *)0);
  }
  if (!DSA_set0_pqg(dsa, pbn, qbn, gbn))
    goto dsaerr;
  pbn = qbn = gbn = ((void *)0);
  if (!DSA_set0_key(dsa, pub_key, priv_key))
    goto dsaerr;
  pub_key = priv_key = ((void *)0);
  *in = p;
  return dsa;
  dsaerr:
  (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 431, __func__), ERR_set_error)((9), ((10 | (2 << 18L))), ((void *)0));
  goto err;
  bnerr:
  (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 434, __func__), ERR_set_error)((9), ((3 | (2 << 18L))), ((void *)0));
  err:
  DSA_free(dsa);
  BN_free(pbn);
  BN_free(qbn);
  BN_free(gbn);
  BN_free(pub_key);
  BN_free(priv_key);
  BN_CTX_free(ctx);
  return ((void *)0);
}

c_fn RSA * ossl_b2i_RSA_after_header(const unsigned char * * in, unsigned int bitlen, int ispub) {
  const unsigned char * pin = *in;
  BIGNUM * e = ((void *)0);
  BIGNUM * n = ((void *)0);
  BIGNUM * d = ((void *)0);
  BIGNUM * p = ((void *)0);
  BIGNUM * q = ((void *)0);
  BIGNUM * dmp1 = ((void *)0);
  BIGNUM * dmq1 = ((void *)0);
  BIGNUM * iqmp = ((void *)0);
  RSA * rsa = ((void *)0);
  unsigned int nbyte = (bitlen + 7) >> 3;
  unsigned int hnbyte = (bitlen + 15) >> 4;
  rsa = RSA_new();
  if (rsa == ((void *)0))
    goto rsaerr;
  e = BN_new();
  if (e == ((void *)0))
    goto bnerr;
  if (!BN_set_word(e, read_ledword(&pin)))
    goto bnerr;
  if (!read_lebn(&pin, nbyte, &n))
    goto bnerr;
  if (!ispub) {
    if (!read_lebn(&pin, hnbyte, &p))
      goto bnerr;
    if (!read_lebn(&pin, hnbyte, &q))
      goto bnerr;
    if (!read_lebn(&pin, hnbyte, &dmp1))
      goto bnerr;
    if (!read_lebn(&pin, hnbyte, &dmq1))
      goto bnerr;
    if (!read_lebn(&pin, hnbyte, &iqmp))
      goto bnerr;
    if (!read_lebn(&pin, nbyte, &d))
      goto bnerr;
    if (!RSA_set0_factors(rsa, p, q))
      goto rsaerr;
    p = q = ((void *)0);
    if (!RSA_set0_crt_params(rsa, dmp1, dmq1, iqmp))
      goto rsaerr;
    dmp1 = dmq1 = iqmp = ((void *)0);
  }
  if (!RSA_set0_key(rsa, n, e, d))
    goto rsaerr;
  n = e = d = ((void *)0);
  *in = pin;
  return rsa;
  rsaerr:
  (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 496, __func__), ERR_set_error)((9), ((4 | (2 << 18L))), ((void *)0));
  goto err;
  bnerr:
  (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 499, __func__), ERR_set_error)((9), ((3 | (2 << 18L))), ((void *)0));
  err:
  BN_free(e);
  BN_free(n);
  BN_free(p);
  BN_free(q);
  BN_free(dmp1);
  BN_free(dmq1);
  BN_free(iqmp);
  BN_free(d);
  RSA_free(rsa);
  return ((void *)0);
}

c_fn EVP_PKEY * b2i_PrivateKey(const unsigned char * * in, long length) {
  int ispub = 0;
  return ossl_b2i(in, length, &ispub);
}

c_fn EVP_PKEY * b2i_PublicKey(const unsigned char * * in, long length) {
  int ispub = 1;
  return ossl_b2i(in, length, &ispub);
}

c_fn EVP_PKEY * b2i_PrivateKey_bio(BIO * in) {
  int ispub = 0;
  return ossl_b2i_bio(in, &ispub);
}

c_fn EVP_PKEY * b2i_PublicKey_bio(BIO * in) {
  int ispub = 1;
  return ossl_b2i_bio(in, &ispub);
}

c_fn static void write_ledword(unsigned char * * out, unsigned int dw) {
  unsigned char * p = *out;
  *p++ = dw & 255;
  *p++ = (dw >> 8) & 255;
  *p++ = (dw >> 16) & 255;
  *p++ = (dw >> 24) & 255;
  *out = p;
}

c_fn static void write_lebn(unsigned char * * out, const BIGNUM * bn, int len) {
  BN_bn2lebinpad(bn, *out, len);
  *out += len;
}

c_proto static int check_bitlen_rsa(const RSA * rsa, int ispub, unsigned int * magic);

c_proto static void write_rsa(unsigned char * * out, const RSA * rsa, int ispub);

c_proto static int check_bitlen_dsa(const DSA * dsa, int ispub, unsigned int * magic);

c_proto static void write_dsa(unsigned char * * out, const DSA * dsa, int ispub);

c_fn static int do_i2b(unsigned char * * out, const EVP_PKEY * pk, int ispub) {
  unsigned char * p;
  unsigned int bitlen = 0;
  unsigned int magic = 0;
  unsigned int keyalg = 0;
  int outlen = -1;
  int noinc = 0;
  if (EVP_PKEY_is_a(pk, "RSA")) {
    bitlen = check_bitlen_rsa(EVP_PKEY_get0_RSA(pk), ispub, &magic);
    keyalg = 41984;
  } else
    if (EVP_PKEY_is_a(pk, "DSA")) {
      bitlen = check_bitlen_dsa(EVP_PKEY_get0_DSA(pk), ispub, &magic);
      keyalg = 8704;
    }
  if (bitlen == 0) {
    goto end;
  }
  outlen = 16 + ossl_blob_length(bitlen, keyalg == 8704 ? 1 : 0, ispub);
  if (out == ((void *)0))
    goto end;
  if (*out)
    p = *out;
  else {
    if ((p = CRYPTO_malloc(outlen, "crypto/pem/pvkfmt.c", 592)) == ((void *)0)) {
      outlen = -1;
      goto end;
    }
    *out = p;
    noinc = 1;
  }
  if (ispub)
    *p++ = 6;
  else
    *p++ = 7;
  *p++ = 2;
  *p++ = 0;
  *p++ = 0;
  write_ledword(&p, keyalg);
  write_ledword(&p, magic);
  write_ledword(&p, bitlen);
  if (keyalg == 41984)
    write_rsa(&p, EVP_PKEY_get0_RSA(pk), ispub);
  else
    write_dsa(&p, EVP_PKEY_get0_DSA(pk), ispub);
  if (!noinc)
    *out += outlen;
  end:
  return outlen;
}

c_fn static int do_i2b_bio(BIO * out, const EVP_PKEY * pk, int ispub) {
  unsigned char * tmp = ((void *)0);
  int outlen;
  int wrlen;
  outlen = do_i2b(&tmp, pk, ispub);
  if (outlen < 0)
    return -1;
  wrlen = BIO_write(out, tmp, outlen);
  CRYPTO_free(tmp, "crypto/pem/pvkfmt.c", 630);
  if (wrlen == outlen)
    return outlen;
  return -1;
}

c_fn static int check_bitlen_rsa(const RSA * rsa, int ispub, unsigned int * pmagic) {
  int nbyte;
  int hnbyte;
  int bitlen;
  const BIGNUM * e;
  RSA_get0_key(rsa, ((void *)0), &e, ((void *)0));
  if (BN_num_bits(e) > 32)
    goto badkey;
  bitlen = RSA_bits(rsa);
  nbyte = RSA_size(rsa);
  hnbyte = (bitlen + 15) >> 4;
  if (ispub) {
    *pmagic = 826364754L;
    return bitlen;
  } else {
    const BIGNUM * d;
    const BIGNUM * p;
    const BIGNUM * q;
    const BIGNUM * iqmp;
    const BIGNUM * dmp1;
    const BIGNUM * dmq1;
    *pmagic = 843141970L;
    RSA_get0_key(rsa, ((void *)0), ((void *)0), &d);
    if (((BN_num_bits(d) + 7) / 8) > nbyte)
      goto badkey;
    RSA_get0_factors(rsa, &p, &q);
    RSA_get0_crt_params(rsa, &dmp1, &dmq1, &iqmp);
    if ((((BN_num_bits(iqmp) + 7) / 8) > hnbyte) || (((BN_num_bits(p) + 7) / 8) > hnbyte) || (((BN_num_bits(q) + 7) / 8) > hnbyte) || (((BN_num_bits(dmp1) + 7) / 8) > hnbyte) || (((BN_num_bits(dmq1) + 7) / 8) > hnbyte))
      goto badkey;
  }
  return bitlen;
  badkey:
  (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 672, __func__), ERR_set_error)((9), (126), ((void *)0));
  return 0;
}

c_fn static void write_rsa(unsigned char * * out, const RSA * rsa, int ispub) {
  int nbyte;
  int hnbyte;
  const BIGNUM * n;
  const BIGNUM * d;
  const BIGNUM * e;
  const BIGNUM * p;
  const BIGNUM * q;
  const BIGNUM * iqmp;
  const BIGNUM * dmp1;
  const BIGNUM * dmq1;
  nbyte = RSA_size(rsa);
  hnbyte = (RSA_bits(rsa) + 15) >> 4;
  RSA_get0_key(rsa, &n, &e, &d);
  write_lebn(out, e, 4);
  write_lebn(out, n, nbyte);
  if (ispub)
    return;
  RSA_get0_factors(rsa, &p, &q);
  RSA_get0_crt_params(rsa, &dmp1, &dmq1, &iqmp);
  write_lebn(out, p, hnbyte);
  write_lebn(out, q, hnbyte);
  write_lebn(out, dmp1, hnbyte);
  write_lebn(out, dmq1, hnbyte);
  write_lebn(out, iqmp, hnbyte);
  write_lebn(out, d, nbyte);
}

c_fn static int check_bitlen_dsa(const DSA * dsa, int ispub, unsigned int * pmagic) {
  int bitlen;
  const BIGNUM * p = ((void *)0);
  const BIGNUM * q = ((void *)0);
  const BIGNUM * g = ((void *)0);
  const BIGNUM * pub_key = ((void *)0);
  const BIGNUM * priv_key = ((void *)0);
  DSA_get0_pqg(dsa, &p, &q, &g);
  DSA_get0_key(dsa, &pub_key, &priv_key);
  bitlen = BN_num_bits(p);
  if ((bitlen & 7) || (BN_num_bits(q) != 160) || (BN_num_bits(g) > bitlen))
    goto badkey;
  if (ispub) {
    if (BN_num_bits(pub_key) > bitlen)
      goto badkey;
    *pmagic = 827544388L;
  } else {
    if (BN_num_bits(priv_key) > 160)
      goto badkey;
    *pmagic = 844321604L;
  }
  return bitlen;
  badkey:
  (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 723, __func__), ERR_set_error)((9), (126), ((void *)0));
  return 0;
}

c_fn static void write_dsa(unsigned char * * out, const DSA * dsa, int ispub) {
  int nbyte;
  const BIGNUM * p = ((void *)0);
  const BIGNUM * q = ((void *)0);
  const BIGNUM * g = ((void *)0);
  const BIGNUM * pub_key = ((void *)0);
  const BIGNUM * priv_key = ((void *)0);
  DSA_get0_pqg(dsa, &p, &q, &g);
  DSA_get0_key(dsa, &pub_key, &priv_key);
  nbyte = ((BN_num_bits(p) + 7) / 8);
  write_lebn(out, p, nbyte);
  write_lebn(out, q, 20);
  write_lebn(out, g, nbyte);
  if (ispub)
    write_lebn(out, pub_key, nbyte);
  else
    write_lebn(out, priv_key, 20);
  memset(*out, 255, 24);
  *out += 24;
  return;
}

c_fn int i2b_PrivateKey_bio(BIO * out, const EVP_PKEY * pk) {
  return do_i2b_bio(out, pk, 0);
}

c_fn int i2b_PublicKey_bio(BIO * out, const EVP_PKEY * pk) {
  return do_i2b_bio(out, pk, 1);
}

c_fn int ossl_do_PVK_header(const unsigned char * * in, unsigned int length, int skip_magic, int * isdss, unsigned int * psaltlen, unsigned int * pkeylen) {
  const unsigned char * p = *in;
  unsigned int pvk_magic;
  unsigned int is_encrypted;
  if (skip_magic) {
    if (length < 20) {
      (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 769, __func__), ERR_set_error)((9), (125), ((void *)0));
      return 0;
    }
  } else {
    if (length < 24) {
      (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 774, __func__), ERR_set_error)((9), (125), ((void *)0));
      return 0;
    }
    pvk_magic = read_ledword(&p);
    if (pvk_magic != 2964713758L) {
      (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 779, __func__), ERR_set_error)((9), (116), ((void *)0));
      return 0;
    }
  }
  p += 4;
  switch (read_ledword(&p)) {
  case 1:
    if (*isdss == 1) {
      (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 789, __func__), ERR_set_error)((9), (132), ((void *)0));
      return 0;
    }
  *isdss = 0;
  break;
  case 2:
    if (*isdss == 0) {
      (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 796, __func__), ERR_set_error)((9), (131), ((void *)0));
      return 0;
    }
  *isdss = 1;
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 802, __func__), ERR_set_error)((9), (133), ((void *)0));
  return 0;
  }
  is_encrypted = read_ledword(&p);
  *psaltlen = read_ledword(&p);
  *pkeylen = read_ledword(&p);
  if (*pkeylen > 102400 || *psaltlen > 10240)
    return 0;
  if (is_encrypted && *psaltlen == 0) {
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 813, __func__), ERR_set_error)((9), (121), ((void *)0));
    return 0;
  }
  *in = p;
  return 1;
}

c_fn static int derive_pvk_key(unsigned char * key, size_t keylen, const unsigned char * salt, unsigned int saltlen, const unsigned char * pass, int passlen, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_KDF * kdf;
  EVP_KDF_CTX * ctx;
  OSSL_PARAM params[5];
  OSSL_PARAM * p = params;
  int rv;
  if ((kdf = EVP_KDF_fetch(libctx, "PVKKDF", propq)) == ((void *)0))
    return 0;
  ctx = EVP_KDF_CTX_new(kdf);
  EVP_KDF_free(kdf);
  if (ctx == ((void *)0))
    return 0;
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_salt, (void *)salt, saltlen);
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_password, (void *)pass, passlen);
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_digest, "SHA1", 0);
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_properties, (char *)propq, 0);
  *p = OSSL_PARAM_construct_end();
  rv = EVP_KDF_derive(ctx, key, keylen, params);
  EVP_KDF_CTX_free(ctx);
  return rv;
}

c_fn static void * do_PVK_body_key(const unsigned char * * in, unsigned int saltlen, unsigned int keylen, pem_password_cb * cb, void * u, int * isdss, int * ispub, OSSL_LIB_CTX * libctx, const char * propq) {
  const unsigned char * p = *in;
  unsigned char * enctmp = ((void *)0);
  unsigned char keybuf[20];
  void * key = ((void *)0);
  EVP_CIPHER * rc4 = ((void *)0);
  EVP_CIPHER_CTX * cctx = EVP_CIPHER_CTX_new();
  if (cctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 870, __func__), ERR_set_error)((9), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (saltlen) {
    unsigned int magic;
    char psbuf[1024];
    int enctmplen;
    int inlen;
    unsigned char * q;
    if (cb)
      inlen = cb(psbuf, 1024, 0, u);
    else
      inlen = PEM_def_callback(psbuf, 1024, 0, u);
    if (inlen < 0) {
      (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 886, __func__), ERR_set_error)((9), (104), ((void *)0));
      goto err;
    }
    enctmp = CRYPTO_malloc(keylen + 8, "crypto/pem/pvkfmt.c", 889);
    if (enctmp == ((void *)0))
      goto err;
    if (!derive_pvk_key(keybuf, (sizeof((keybuf))), p, saltlen, (unsigned char *)psbuf, inlen, libctx, propq))
      goto err;
    p += saltlen;
    if (keylen < 8) {
      (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 897, __func__), ERR_set_error)((9), (125), ((void *)0));
      goto err;
    }
    memcpy(enctmp, p, 8);
    p += 8;
    inlen = keylen - 8;
    q = enctmp + 8;
    if ((rc4 = EVP_CIPHER_fetch(libctx, "RC4", propq)) == ((void *)0))
      goto err;
    if (!EVP_DecryptInit_ex(cctx, rc4, ((void *)0), keybuf, ((void *)0)))
      goto err;
    if (!EVP_DecryptUpdate(cctx, q, &enctmplen, p, inlen))
      goto err;
    if (!EVP_DecryptFinal_ex(cctx, q + enctmplen, &enctmplen))
      goto err;
    magic = read_ledword((const unsigned char * *)&q);
    if (magic != 843141970L && magic != 844321604L) {
      q = enctmp + 8;
      memset(keybuf + 5, 0, 11);
      if (!EVP_DecryptInit_ex(cctx, rc4, ((void *)0), keybuf, ((void *)0)))
        goto err;
      if (!EVP_DecryptUpdate(cctx, q, &enctmplen, p, inlen))
        goto err;
      if (!EVP_DecryptFinal_ex(cctx, q + enctmplen, &enctmplen))
        goto err;
      magic = read_ledword((const unsigned char * *)&q);
      if (magic != 843141970L && magic != 844321604L) {
        (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 925, __func__), ERR_set_error)((9), (101), ((void *)0));
        goto err;
      }
    }
    p = enctmp;
  }
  key = do_b2i_key(&p, keylen, isdss, ispub);
  err:
  EVP_CIPHER_CTX_free(cctx);
  EVP_CIPHER_free(rc4);
  if (enctmp != ((void *)0)) {
    OPENSSL_cleanse(keybuf, (sizeof((keybuf))));
    CRYPTO_free(enctmp, "crypto/pem/pvkfmt.c", 944);
  }
  return key;
}

c_fn static void * do_PVK_key_bio(BIO * in, pem_password_cb * cb, void * u, int * isdss, int * ispub, OSSL_LIB_CTX * libctx, const char * propq) {
  unsigned char pvk_hdr[24];
  unsigned char * buf = ((void *)0);
  const unsigned char * p;
  int buflen;
  void * key = ((void *)0);
  unsigned int saltlen;
  unsigned int keylen;
  if (BIO_read(in, pvk_hdr, 24) != 24) {
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 960, __func__), ERR_set_error)((9), (124), ((void *)0));
    return ((void *)0);
  }
  p = pvk_hdr;
  if (!ossl_do_PVK_header(&p, 24, 0, isdss, &saltlen, &keylen))
    return 0;
  buflen = (int)keylen + saltlen;
  buf = CRYPTO_malloc(buflen, "crypto/pem/pvkfmt.c", 968);
  if (buf == ((void *)0))
    return 0;
  p = buf;
  if (BIO_read(in, buf, buflen) != buflen) {
    (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 973, __func__), ERR_set_error)((9), (124), ((void *)0));
    goto err;
  }
  key = do_PVK_body_key(&p, saltlen, keylen, cb, u, isdss, ispub, libctx, propq);
  err:
  CRYPTO_clear_free(buf, buflen, "crypto/pem/pvkfmt.c", 979);
  return key;
}

c_fn DSA * b2i_DSA_PVK_bio_ex(BIO * in, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq) {
  int isdss = 1;
  int ispub = 0;
  return do_PVK_key_bio(in, cb, u, &isdss, &ispub, libctx, propq);
}

c_fn DSA * b2i_DSA_PVK_bio(BIO * in, pem_password_cb * cb, void * u) {
  return b2i_DSA_PVK_bio_ex(in, cb, u, ((void *)0), ((void *)0));
}

c_fn RSA * b2i_RSA_PVK_bio_ex(BIO * in, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq) {
  int isdss = 0;
  int ispub = 0;
  return do_PVK_key_bio(in, cb, u, &isdss, &ispub, libctx, propq);
}

c_fn RSA * b2i_RSA_PVK_bio(BIO * in, pem_password_cb * cb, void * u) {
  return b2i_RSA_PVK_bio_ex(in, cb, u, ((void *)0), ((void *)0));
}

c_fn EVP_PKEY * b2i_PVK_bio_ex(BIO * in, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq) {
  int isdss = -1;
  int ispub = -1;
  void * key = do_PVK_key_bio(in, cb, u, &isdss, &ispub, ((void *)0), ((void *)0));
  return evp_pkey_new0_key(key, (isdss == 0 ? 6 : isdss == 1 ? 116 : 0));
}

c_fn EVP_PKEY * b2i_PVK_bio(BIO * in, pem_password_cb * cb, void * u) {
  return b2i_PVK_bio_ex(in, cb, u, ((void *)0), ((void *)0));
}

c_fn static int i2b_PVK(unsigned char * * out, const EVP_PKEY * pk, int enclevel, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq) {
  int ret = -1;
  int outlen = 24;
  int pklen;
  unsigned char * p = ((void *)0);
  unsigned char * start = ((void *)0);
  EVP_CIPHER_CTX * cctx = ((void *)0);
  unsigned char * salt = ((void *)0);
  EVP_CIPHER * rc4 = ((void *)0);
  if (enclevel)
    outlen += 16;
  pklen = do_i2b(((void *)0), pk, 0);
  if (pklen < 0)
    return -1;
  outlen += pklen;
  if (out == ((void *)0))
    return outlen;
  if (*out != ((void *)0)) {
    p = *out;
  } else {
    start = p = CRYPTO_malloc(outlen, "crypto/pem/pvkfmt.c", 1052);
    if (p == ((void *)0))
      return -1;
  }
  cctx = EVP_CIPHER_CTX_new();
  if (cctx == ((void *)0))
    goto error;
  write_ledword(&p, 2964713758L);
  write_ledword(&p, 0);
  if (EVP_PKEY_get_id(pk) == 6)
    write_ledword(&p, 1);
  else
    write_ledword(&p, 2);
  write_ledword(&p, enclevel ? 1 : 0);
  write_ledword(&p, enclevel ? 16 : 0);
  write_ledword(&p, pklen);
  if (enclevel) {
    if (RAND_bytes_ex(libctx, p, 16, 0) <= 0)
      goto error;
    salt = p;
    p += 16;
  }
  do_i2b(&p, pk, 0);
  if (enclevel != 0) {
    char psbuf[1024];
    unsigned char keybuf[20];
    int enctmplen;
    int inlen;
    if (cb)
      inlen = cb(psbuf, 1024, 1, u);
    else
      inlen = PEM_def_callback(psbuf, 1024, 1, u);
    if (inlen <= 0) {
      (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 1091, __func__), ERR_set_error)((9), (104), ((void *)0));
      goto error;
    }
    if (!derive_pvk_key(keybuf, (sizeof((keybuf))), salt, 16, (unsigned char *)psbuf, inlen, libctx, propq))
      goto error;
    if ((rc4 = EVP_CIPHER_fetch(libctx, "RC4", propq)) == ((void *)0))
      goto error;
    if (enclevel == 1)
      memset(keybuf + 5, 0, 11);
    p = salt + 16 + 8;
    if (!EVP_EncryptInit_ex(cctx, rc4, ((void *)0), keybuf, ((void *)0)))
      goto error;
    OPENSSL_cleanse(keybuf, 20);
    if (!EVP_EncryptUpdate(cctx, p, &enctmplen, p, pklen - 8))
      goto error;
    if (!EVP_EncryptFinal_ex(cctx, p + enctmplen, &enctmplen))
      goto error;
  }
  if (*out == ((void *)0))
    *out = start;
  ret = outlen;
  error:
  EVP_CIPHER_CTX_free(cctx);
  EVP_CIPHER_free(rc4);
  if (*out == ((void *)0))
    CRYPTO_free(start, "crypto/pem/pvkfmt.c", 1124);
  return ret;
}

c_fn int i2b_PVK_bio_ex(BIO * out, const EVP_PKEY * pk, int enclevel, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq) {
  unsigned char * tmp = ((void *)0);
  int outlen;
  int wrlen;
  outlen = i2b_PVK(&tmp, pk, enclevel, cb, u, libctx, propq);
  if (outlen < 0)
    return -1;
  wrlen = BIO_write(out, tmp, outlen);
  CRYPTO_free(tmp, "crypto/pem/pvkfmt.c", 1140);
  if (wrlen == outlen) {
    return outlen;
  }
  (ERR_new(), ERR_set_debug("crypto/pem/pvkfmt.c", 1144, __func__), ERR_set_error)((9), (118), ((void *)0));
  return -1;
}

c_fn int i2b_PVK_bio(BIO * out, const EVP_PKEY * pk, int enclevel, pem_password_cb * cb, void * u) {
  return i2b_PVK_bio_ex(out, pk, enclevel, cb, u, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoPem.Pvkfmt
