import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKdfs.Tls1Prf

open C99

c_tu_begin sourceTU "providers/implementations/kdfs/tls1_prf.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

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

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void * CRYPTO_clear_realloc(void * addr, size_t old_num, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_get_utf8_string_ptr(const OSSL_PARAM * p, const char * * val);

c_proto int OSSL_PARAM_get_octet_string_ptr(const OSSL_PARAM * p, const void * * val, size_t * used_len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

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

c_typedef_fn void * OSSL_FUNC_skeymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kdf_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_kdf_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_freectx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_reset_fn(void *);

c_typedef_fn int OSSL_FUNC_kdf_derive_fn(void *, unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_kdf_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_derive_multi_fn(void *, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kdf_get_skey_fn(void *, const char *, void *, OSSL_FUNC_skeymgmt_import_fn *);

c_typedef_fn int OSSL_FUNC_kdf_get_iv_fn(void *, const char *, const unsigned char * *, size_t *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int EVP_MD_xof(const EVP_MD * md);

c_proto const char * EVP_CIPHER_get0_name(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_key_length(const EVP_CIPHER * cipher);

c_proto void EVP_MAC_CTX_free(EVP_MAC_CTX * ctx);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_dup(const EVP_MAC_CTX * src);

c_proto size_t EVP_MAC_CTX_get_mac_size(EVP_MAC_CTX * ctx);

c_proto int EVP_MAC_init(EVP_MAC_CTX * ctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto int EVP_MAC_update(EVP_MAC_CTX * ctx, const unsigned char * data, size_t datalen);

c_proto int EVP_MAC_final(EVP_MAC_CTX * ctx, unsigned char * out, size_t * outl, size_t outsize);

c_global extern const char *const OSSL_KDF_PARAM_cipher;

c_global extern const char *const OSSL_KDF_PARAM_cipher_key_len;

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_iv_len;

c_global extern const char *const OSSL_KDF_PARAM_mac;

c_global extern const char *const OSSL_KDF_PARAM_mac_key_len;

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_global extern const char *const OSSL_KDF_PARAM_secret;

c_global extern const char *const OSSL_KDF_PARAM_seed;

c_global extern const char *const OSSL_KDF_PARAM_size;

c_global extern const char *const OSSL_KDF_PURPOSE_client_cipher_key;

c_global extern const char *const OSSL_KDF_PURPOSE_client_mac_key;

c_global extern const char *const OSSL_KDF_PURPOSE_server_cipher_key;

c_global extern const char *const OSSL_KDF_PURPOSE_server_mac_key;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto int ossl_prov_is_running(void);

c_typedef struct {
  const EVP_CIPHER * cipher;
  EVP_CIPHER * alloc_cipher;
} PROV_CIPHER;

c_typedef struct {
  const EVP_MD * md;
  EVP_MD * alloc_md;
} PROV_DIGEST;

c_proto int ossl_prov_cipher_load(PROV_CIPHER * pc, const OSSL_PARAM * cipher, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx);

c_proto void ossl_prov_cipher_reset(PROV_CIPHER * pc);

c_proto const EVP_CIPHER * ossl_prov_cipher_cipher(const PROV_CIPHER * pc);

c_proto const char * ossl_prov_cipher_skey_type(const char * cipher_name);

c_proto int ossl_prov_digest_load(PROV_DIGEST * pd, const OSSL_PARAM * digest, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx);

c_proto void ossl_prov_digest_reset(PROV_DIGEST * pd);

c_proto const EVP_MD * ossl_prov_digest_md(const PROV_DIGEST * pd);

c_proto int ossl_prov_macctx_load(EVP_MAC_CTX * * macctx, const OSSL_PARAM * pmac, const OSSL_PARAM * pcipher, const OSSL_PARAM * pdigest, const OSSL_PARAM * propq, const char * macname, const char * ciphername, const char * mdname, OSSL_LIB_CTX * libctx);

c_proto int ossl_prov_memdup(const void * src, size_t src_len, unsigned char * * dest, size_t * dest_len);

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_add_size_t(size_t a, size_t b, int * err) {
  size_t r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a + b;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_sub_size_t(size_t a, size_t b, int * err) {
  if (b > a)
    *err |= 1;
  return a - b;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_mul_size_t(size_t a, size_t b, int * err) {
  size_t r;
  if (!__builtin_mul_overflow(a, b, &r))
    return r;
  *err |= 1;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_div_size_t(size_t a, size_t b, int * err) {
  if (b != 0)
    return a / b;
  *err |= 1;
  return ((size_t)~(size_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_mod_size_t(size_t a, size_t b, int * err) {
  if (b != 0)
    return a % b;
  *err |= 1;
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_div_round_up_size_t(size_t a, size_t b, int * errp) {
  size_t x;
  int * err;
  int err_local = 0;
  err = errp != ((void *)0) ? errp : &err_local;
  if (b > 0 && a > 0) {
    if (a < ((size_t)~(size_t)0) - b)
      return (a + b - 1) / b;
    return a / b + (a % b != 0);
  }
  if (b == 0) {
    *err |= 1;
    return a == 0 ? 0 : ((size_t)~(size_t)0);
  }
  if (a == 0)
    return 0;
  x = safe_mod_size_t(a, b, err);
  return safe_add_size_t(safe_div_size_t(a, b, err), x != 0, err);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_muldiv_size_t(size_t a, size_t b, size_t c, int * err) {
  int e2 = 0;
  size_t q;
  size_t r;
  size_t x;
  size_t y;
  if (c == 0) {
    *err |= 1;
    return a == 0 || b == 0 ? 0 : ((size_t)~(size_t)0);
  }
  x = safe_mul_size_t(a, b, &e2);
  if (!e2)
    return x / c;
  x = a / c;
  y = a % c;
  q = r = 0;
  e2 = 0;
  while (b != 0) {
    if (b % 2 != 0) {
      q = safe_add_size_t(q, x, &e2);
      if (r >= c - y) {
        r -= c - y;
        q = safe_add_size_t(q, 1, &e2);
      } else {
        r += y;
      }
      if (e2)
        goto overflow;
    }
    b /= 2;
    if (b == 0)
      break;
    x = safe_add_size_t(x, x, &e2);
    if (y >= c - y) {
      y -= c - y;
      x = safe_add_size_t(x, 1, &e2);
    } else {
      y += y;
    }
    if (e2)
      goto overflow;
  }
  return q;
  overflow:
  *err |= 1;
  return ((size_t)~(size_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_neg_size_t(size_t a, int * err) {
  if (a == 0)
    return a;
  *err |= 1;
  return 1 + ~a;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_abs_size_t(size_t a, int * err) {
  return a;
}

c_proto static void * kdf_tls1_prf_new(void * arg0);

c_proto static void * kdf_tls1_prf_dup(void * arg0);

c_proto static void kdf_tls1_prf_free(void * arg0);

c_proto static void kdf_tls1_prf_reset(void * arg0);

c_proto static int kdf_tls1_prf_derive(void * arg0, unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static const OSSL_PARAM * kdf_tls1_prf_settable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_tls1_prf_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * kdf_tls1_prf_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_tls1_prf_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int kdf_tls1_prf_derive_multi(void * arg0, const OSSL_PARAM * arg1);

c_proto static void * kdf_tls1_prf_get_skey(void * arg0, const char * arg1, void * arg2, OSSL_FUNC_skeymgmt_import_fn * arg3);

c_proto static int kdf_tls1_prf_get_iv(void * arg0, const char * arg1, const unsigned char * * arg2, size_t * arg3);

c_fwd struct tls1_prf_st;

c_typedef struct tls1_prf_st TLS1_PRF;

c_proto static void tls1_prf_multi_cleanup(TLS1_PRF * ctx);

c_proto static int tls1_prf_purpose_to_offset(const TLS1_PRF * ctx, const char * purpose, size_t * offset, size_t * len);

c_proto static int tls1_prf_alg(EVP_MAC_CTX * mdctx, EVP_MAC_CTX * sha1ctx, const unsigned char * sec, size_t slen, const unsigned char * seed, size_t seed_len, unsigned char * out, size_t olen);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM tls1prf_set_ctx_params_list[10] = {
  { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("secret")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("mac_key_len")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("cipher_key_len")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("iv_len")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("cipher")), (4), ((((void *)0))), (0), ((size_t)-1) },
  { (("mac")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_struct tls1prf_set_ctx_params_st {
  OSSL_PARAM * cipher;
  OSSL_PARAM * cipher_key_len;
  OSSL_PARAM * digest;
  OSSL_PARAM * iv_len;
  OSSL_PARAM * mac;
  OSSL_PARAM * mac_key_len;
  OSSL_PARAM * propq;
  OSSL_PARAM * secret;
  OSSL_PARAM * seed[6];
  int num_seed;
};

c_pp "__attribute__((unused))"
c_fn static int tls1prf_set_ctx_params_decoder(const OSSL_PARAM * p, struct tls1prf_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_cipher ? 3802 : s == OSSL_KDF_PARAM_cipher_key_len ? 1923 : s == OSSL_KDF_PARAM_digest ? 1366 : s == OSSL_KDF_PARAM_iv_len ? 3620 : s == OSSL_KDF_PARAM_mac ? 1284 : s == OSSL_KDF_PARAM_mac_key_len ? 2900 : s == OSSL_KDF_PARAM_properties ? 1599 : s == OSSL_KDF_PARAM_secret ? 3872 : s == OSSL_KDF_PARAM_seed ? 953 : -1) {
        default:
          break;
        case 3802:
          goto ossl_kdf_param_cipher;
        case 1923:
          goto ossl_kdf_param_cipher_key_len;
        case 1366:
          goto ossl_kdf_param_digest;
        case 3620:
          goto ossl_kdf_param_iv_len;
        case 1284:
          goto ossl_kdf_param_mac;
        case 2900:
          goto ossl_kdf_param_mac_key_len;
        case 1599:
          goto ossl_kdf_param_properties;
        case 3872:
          goto ossl_kdf_param_secret;
        case 953:
          goto ossl_kdf_param_seed;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        switch (s[1]) {
        default:
          break;
        case 'i':
          switch (s[2]) {
          default:
            break;
          case 'p':
            switch (s[3]) {
            default:
              break;
            case 'h':
              switch (s[4]) {
              default:
                break;
              case 'e':
                switch (s[5]) {
                default:
                  break;
                case 'r':
                  switch (s[6]) {
                  default:
                    break;
                  case '_':
                    if (__builtin_expect(!!(strcmp("key_len", s + 7) == 0), 1)) {
                      ossl_kdf_param_cipher_key_len:
                      if (__builtin_expect(!!(r->cipher_key_len != ((void *)0)), 0)) {
                        (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/tls1_prf.inc", 163, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                        return 0;
                      }
                      r->cipher_key_len = (OSSL_PARAM *)p;
                    }
                  break;
                  case '\x00':
                    ossl_kdf_param_cipher:
                    if (__builtin_expect(!!(r->cipher != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/tls1_prf.inc", 174, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                  r->cipher = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      break;
      case 'd':
        switch (s[1]) {
        default:
          break;
        case 'i':
          switch (s[2]) {
          default:
            break;
          case 'g':
            switch (s[3]) {
            default:
              break;
            case 'e':
              switch (s[4]) {
              default:
                break;
              case 's':
                switch (s[5]) {
                default:
                  break;
                case 't':
                  switch (s[6]) {
                  default:
                    break;
                  case '-':
                    break;
                  case '\x00':
                    ossl_kdf_param_digest:
                    if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/tls1_prf.inc", 228, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                  r->digest = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      break;
      case 'e':
        break;
      case 'i':
        if (__builtin_expect(!!(strcmp("v_len", s + 1) == 0), 1)) {
          ossl_kdf_param_iv_len:
          if (__builtin_expect(!!(r->iv_len != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/tls1_prf.inc", 259, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->iv_len = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        break;
      case 'm':
        switch (s[1]) {
        default:
          break;
        case 'a':
          switch (s[2]) {
          default:
            break;
          case 'c':
            switch (s[3]) {
            default:
              break;
            case '_':
              if (__builtin_expect(!!(strcmp("key_len", s + 4) == 0), 1)) {
                ossl_kdf_param_mac_key_len:
                if (__builtin_expect(!!(r->mac_key_len != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/tls1_prf.inc", 297, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->mac_key_len = (OSSL_PARAM *)p;
              }
            break;
            case '\x00':
              ossl_kdf_param_mac:
              if (__builtin_expect(!!(r->mac != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/tls1_prf.inc", 308, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->mac = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_kdf_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/tls1_prf.inc", 322, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 'c':
            if (__builtin_expect(!!(strcmp("ret", s + 3) == 0), 1)) {
              ossl_kdf_param_secret:
              if (__builtin_expect(!!(r->secret != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/tls1_prf.inc", 342, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->secret = (OSSL_PARAM *)p;
            }
          break;
          case 'e':
            if (__builtin_expect(!!(strcmp("d", s + 3) == 0), 1)) {
              ossl_kdf_param_seed:
              if (__builtin_expect(!!(r->num_seed >= 6), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/tls1_prf.inc", 354, __func__), ERR_set_error)(57, 126, "param %s present >%d times", s, 6);
                return 0;
              }
              r->seed[r->num_seed++] = (OSSL_PARAM *)p;
            }
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM tls1prf_get_ctx_params_list[6] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("client_MAC_key")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("server_MAC_key")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("client_cipher_key")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("server_cipher_key")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct tls1prf_get_ctx_params_st {
  OSSL_PARAM * client_cipher_type;
  OSSL_PARAM * client_mac_type;
  OSSL_PARAM * server_cipher_type;
  OSSL_PARAM * server_mac_type;
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int tls1prf_get_ctx_params_decoder(const OSSL_PARAM * p, struct tls1prf_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_size ? 2294 : s == OSSL_KDF_PURPOSE_client_cipher_key ? 1128 : s == OSSL_KDF_PURPOSE_client_mac_key ? 1938 : s == OSSL_KDF_PURPOSE_server_cipher_key ? 1146 : s == OSSL_KDF_PURPOSE_server_mac_key ? 1953 : -1) {
        default:
          break;
        case 2294:
          goto ossl_kdf_param_size;
        case 1128:
          goto ossl_kdf_purpose_client_cipher_key;
        case 1938:
          goto ossl_kdf_purpose_client_mac_key;
        case 1146:
          goto ossl_kdf_purpose_server_cipher_key;
        case 1953:
          goto ossl_kdf_purpose_server_mac_key;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        switch (s[1]) {
        default:
          break;
        case 'l':
          switch (s[2]) {
          default:
            break;
          case 'i':
            switch (s[3]) {
            default:
              break;
            case 'e':
              switch (s[4]) {
              default:
                break;
              case 'n':
                switch (s[5]) {
                default:
                  break;
                case 't':
                  switch (s[6]) {
                  default:
                    break;
                  case '_':
                    switch (s[7]) {
                    default:
                      break;
                    case 'M':
                      if (__builtin_expect(!!(strcmp("AC_key", s + 8) == 0), 1)) {
                        ossl_kdf_purpose_client_mac_key:
                        if (__builtin_expect(!!(r->client_mac_type != ((void *)0)), 0)) {
                          (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/tls1_prf.inc", 469, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                          return 0;
                        }
                        r->client_mac_type = (OSSL_PARAM *)p;
                      }
                    break;
                    case 'c':
                      if (__builtin_expect(!!(strcmp("ipher_key", s + 8) == 0), 1)) {
                        ossl_kdf_purpose_client_cipher_key:
                        if (__builtin_expect(!!(r->client_cipher_type != ((void *)0)), 0)) {
                          (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/tls1_prf.inc", 481, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                          return 0;
                        }
                        r->client_cipher_type = (OSSL_PARAM *)p;
                      }
                    }
                  }
                }
              }
            }
          }
        }
      break;
      case 'f':
        break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 'r':
            switch (s[3]) {
            default:
              break;
            case 'v':
              switch (s[4]) {
              default:
                break;
              case 'e':
                switch (s[5]) {
                default:
                  break;
                case 'r':
                  switch (s[6]) {
                  default:
                    break;
                  case '_':
                    switch (s[7]) {
                    default:
                      break;
                    case 'M':
                      if (__builtin_expect(!!(strcmp("AC_key", s + 8) == 0), 1)) {
                        ossl_kdf_purpose_server_mac_key:
                        if (__builtin_expect(!!(r->server_mac_type != ((void *)0)), 0)) {
                          (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/tls1_prf.inc", 542, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                          return 0;
                        }
                        r->server_mac_type = (OSSL_PARAM *)p;
                      }
                    break;
                    case 'c':
                      if (__builtin_expect(!!(strcmp("ipher_key", s + 8) == 0), 1)) {
                        ossl_kdf_purpose_server_cipher_key:
                        if (__builtin_expect(!!(r->server_cipher_type != ((void *)0)), 0)) {
                          (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/tls1_prf.inc", 554, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                          return 0;
                        }
                        r->server_cipher_type = (OSSL_PARAM *)p;
                      }
                    }
                  }
                }
              }
            }
          }
        break;
        case 'i':
          if (__builtin_expect(!!(strcmp("ze", s + 2) == 0), 1)) {
            ossl_kdf_param_size:
            if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/tls1_prf.inc", 572, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->size = (OSSL_PARAM *)p;
          }
        }
      }
    }
  return 1;
}

c_global static const char *const tls1_prf_key_purposes[4] = { "client_MAC_key", "server_MAC_key", "client_cipher_key", "server_cipher_key" };

c_global static const int tls1_prf_purpose_keytype[4] = { 0, 0, 1, 1 };

c_struct tls1_prf_st {
  void * provctx;
  EVP_MAC_CTX * P_hash;
  EVP_MAC_CTX * P_sha1;
  unsigned char * sec;
  size_t seclen;
  unsigned char * seed;
  size_t seedlen;
  size_t mac_key_len;
  size_t cipher_key_len;
  size_t iv_len;
  char * cipher_name;
  size_t cipher_keylen;
  struct {
    unsigned char * key_block;
    size_t key_block_len;
    size_t mac_key_len;
    size_t cipher_key_len;
    size_t iv_len;
    char * keytype[2];
  } multi;
};

c_fn static void * kdf_tls1_prf_new(void * provctx) {
  TLS1_PRF * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kdfs/tls1_prf.c", 201)) != ((void *)0)) {
    ctx->provctx = provctx;
  }
  return ctx;
}

c_fn static void kdf_tls1_prf_free(void * vctx) {
  TLS1_PRF * ctx = (TLS1_PRF *)vctx;
  if (ctx != ((void *)0)) {
    kdf_tls1_prf_reset(ctx);
    CRYPTO_free(ctx, "providers/implementations/kdfs/tls1_prf.c", 214);
  }
}

c_fn static void kdf_tls1_prf_reset(void * vctx) {
  TLS1_PRF * ctx = (TLS1_PRF *)vctx;
  void * provctx = ctx->provctx;
  EVP_MAC_CTX_free(ctx->P_hash);
  EVP_MAC_CTX_free(ctx->P_sha1);
  CRYPTO_clear_free(ctx->sec, ctx->seclen, "providers/implementations/kdfs/tls1_prf.c", 225);
  CRYPTO_clear_free(ctx->seed, ctx->seedlen, "providers/implementations/kdfs/tls1_prf.c", 226);
  CRYPTO_free(ctx->cipher_name, "providers/implementations/kdfs/tls1_prf.c", 227);
  tls1_prf_multi_cleanup(ctx);
  memset(ctx, 0, (sizeof((*ctx))));
  ctx->provctx = provctx;
}

c_fn static void * kdf_tls1_prf_dup(void * vctx) {
  const TLS1_PRF * src = (const TLS1_PRF *)vctx;
  TLS1_PRF * dest;
  int i;
  dest = kdf_tls1_prf_new(src->provctx);
  if (dest != ((void *)0)) {
    if (src->P_hash != ((void *)0) && (dest->P_hash = EVP_MAC_CTX_dup(src->P_hash)) == ((void *)0))
      goto err;
    if (src->P_sha1 != ((void *)0) && (dest->P_sha1 = EVP_MAC_CTX_dup(src->P_sha1)) == ((void *)0))
      goto err;
    if (!ossl_prov_memdup(src->sec, src->seclen, &dest->sec, &dest->seclen))
      goto err;
    if (!ossl_prov_memdup(src->seed, src->seedlen, &dest->seed, &dest->seedlen))
      goto err;
    if (src->cipher_name != ((void *)0) && (dest->cipher_name = CRYPTO_strdup(src->cipher_name, "providers/implementations/kdfs/tls1_prf.c", 253)) == ((void *)0))
      goto err;
    dest->cipher_keylen = src->cipher_keylen;
    if (!ossl_prov_memdup(src->multi.key_block, src->multi.key_block_len, &dest->multi.key_block, &dest->multi.key_block_len))
      goto err;
    for (i = 0; i < 2; i++)
      if (src->multi.keytype[i] != ((void *)0) && (dest->multi.keytype[i] = CRYPTO_strdup(src->multi.keytype[i], "providers/implementations/kdfs/tls1_prf.c", 261)) == ((void *)0))
        goto err;
    dest->multi.mac_key_len = src->multi.mac_key_len;
    dest->multi.cipher_key_len = src->multi.cipher_key_len;
    dest->multi.iv_len = src->multi.iv_len;
    dest->mac_key_len = src->mac_key_len;
    dest->cipher_key_len = src->cipher_key_len;
    dest->iv_len = src->iv_len;
  }
  return dest;
  err:
  kdf_tls1_prf_free(dest);
  return ((void *)0);
}

c_fn static int kdf_tls1_prf_derive(void * vctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  TLS1_PRF * ctx = (TLS1_PRF *)vctx;
  if (!ossl_prov_is_running() || !kdf_tls1_prf_set_ctx_params(ctx, params))
    return 0;
  if (ctx->P_hash == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/tls1_prf.c", 358, __func__), ERR_set_error)((57), (129), ((void *)0));
    return 0;
  }
  if (ctx->sec == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/tls1_prf.c", 362, __func__), ERR_set_error)((57), (132), ((void *)0));
    return 0;
  }
  if (ctx->seedlen == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/tls1_prf.c", 366, __func__), ERR_set_error)((57), (140), ((void *)0));
    return 0;
  }
  if (keylen == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/tls1_prf.c", 370, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  return tls1_prf_alg(ctx->P_hash, ctx->P_sha1, ctx->sec, ctx->seclen, ctx->seed, ctx->seedlen, key, keylen);
}

c_fn static int kdf_tls1_prf_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct tls1prf_set_ctx_params_st p;
  TLS1_PRF * ctx = vctx;
  OSSL_LIB_CTX * libctx;
  if (ctx == ((void *)0) || !tls1prf_set_ctx_params_decoder(params, &p))
    return 0;
  libctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  if (!1)
    return 0;
  if (!1)
    return 0;
  if (!1)
    return 0;
  if (p.digest != ((void *)0)) {
    PROV_DIGEST digest;
    const EVP_MD * md = ((void *)0);
    const char * dgst;
    if (!OSSL_PARAM_get_utf8_string_ptr(p.digest, &dgst))
      return 0;
    if (OPENSSL_strcasecmp(dgst, "MD5-SHA1") == 0) {
      if (!ossl_prov_macctx_load(&ctx->P_hash, ((void *)0), ((void *)0), ((void *)0), p.propq, "HMAC", ((void *)0), "MD5", libctx))
        return 0;
      if (!ossl_prov_macctx_load(&ctx->P_sha1, ((void *)0), ((void *)0), ((void *)0), p.propq, "HMAC", ((void *)0), "SHA1", libctx))
        return 0;
    } else {
      EVP_MAC_CTX_free(ctx->P_sha1);
      ctx->P_sha1 = ((void *)0);
      if (!ossl_prov_macctx_load(&ctx->P_hash, ((void *)0), ((void *)0), p.digest, p.propq, "HMAC", ((void *)0), ((void *)0), libctx))
        return 0;
    }
    memset(&digest, 0, (sizeof((digest))));
    if (!ossl_prov_digest_load(&digest, p.digest, p.propq, libctx))
      return 0;
    md = ossl_prov_digest_md(&digest);
    if (EVP_MD_xof(md)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/tls1_prf.c", 437, __func__), ERR_set_error)((57), (183), ((void *)0));
      ossl_prov_digest_reset(&digest);
      return 0;
    }
    ossl_prov_digest_reset(&digest);
  }
  if (p.secret != ((void *)0)) {
    CRYPTO_clear_free(ctx->sec, ctx->seclen, "providers/implementations/kdfs/tls1_prf.c", 453);
    ctx->sec = ((void *)0);
    if (!OSSL_PARAM_get_octet_string(p.secret, (void * *)&ctx->sec, 0, &ctx->seclen))
      return 0;
  }
  if (p.num_seed > 0) {
    const void * vals[6];
    size_t sizes[6];
    size_t seedlen = ctx->seedlen;
    int i;
    int n = 0;
    for (i = 0; i < p.num_seed; i++) {
      sizes[i] = 0;
      vals[i] = ((void *)0);
      if (p.seed[i]->data_size != 0 && p.seed[i]->data != ((void *)0)) {
        int err = 0;
        if (!OSSL_PARAM_get_octet_string_ptr(p.seed[i], vals + n, sizes + n))
          return 0;
        seedlen = safe_add_size_t(seedlen, sizes[n], &err);
        if (err)
          return 0;
        n++;
      }
    }
    if (seedlen != ctx->seedlen) {
      unsigned char * seed = CRYPTO_clear_realloc(ctx->seed, ctx->seedlen, seedlen, "providers/implementations/kdfs/tls1_prf.c", 494);
      if (seed == ((void *)0))
        return 0;
      ctx->seed = seed;
      for (i = 0; i < n; i++) {
        memcpy(ctx->seed + ctx->seedlen, vals[i], sizes[i]);
        ctx->seedlen += sizes[i];
      }
    }
  }
  if (p.cipher != ((void *)0)) {
    PROV_CIPHER pc = { 0 };
    const EVP_CIPHER * ciph;
    int clen;
    if (!ossl_prov_cipher_load(&pc, p.cipher, p.propq, ossl_prov_ctx_get0_libctx((ctx->provctx))))
      return 0;
    ciph = ossl_prov_cipher_cipher(&pc);
    clen = ciph != ((void *)0) ? EVP_CIPHER_get_key_length(ciph) : -1;
    if (clen < 0) {
      ossl_prov_cipher_reset(&pc);
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/tls1_prf.c", 520, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
    CRYPTO_free(ctx->cipher_name, "providers/implementations/kdfs/tls1_prf.c", 523);
    ctx->cipher_name = CRYPTO_strdup(EVP_CIPHER_get0_name(ciph), "providers/implementations/kdfs/tls1_prf.c", 524);
    ctx->cipher_keylen = (size_t)clen;
    ossl_prov_cipher_reset(&pc);
    if (ctx->cipher_name == ((void *)0))
      return 0;
  }
  if (p.mac_key_len != ((void *)0) && !OSSL_PARAM_get_size_t(p.mac_key_len, &ctx->mac_key_len))
    return 0;
  if (p.cipher_key_len != ((void *)0) && !OSSL_PARAM_get_size_t(p.cipher_key_len, &ctx->cipher_key_len))
    return 0;
  if (p.iv_len != ((void *)0) && !OSSL_PARAM_get_size_t(p.iv_len, &ctx->iv_len))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * kdf_tls1_prf_settable_ctx_params(void * ctx, void * provctx) {
  return tls1prf_set_ctx_params_list;
}

c_fn static int kdf_tls1_prf_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  struct tls1prf_get_ctx_params_st p;
  TLS1_PRF * ctx = (TLS1_PRF *)vctx;
  if (ctx == ((void *)0) || !tls1prf_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, (18446744073709551615UL)))
    return 0;
  {
    OSSL_PARAM *const out[4] = { p.client_mac_type, p.server_mac_type, p.client_cipher_type, p.server_cipher_type };
    int i;
    for (i = 0; i < 4; i++) {
      size_t offset;
      size_t len;
      if (out[i] == ((void *)0))
        continue;
      if (ctx->multi.key_block == ((void *)0) || !tls1_prf_purpose_to_offset(ctx, tls1_prf_key_purposes[i], &offset, &len) || len == 0)
        continue;
      if (!OSSL_PARAM_set_utf8_string(out[i], ctx->multi.keytype[tls1_prf_purpose_keytype[i]]))
        return 0;
    }
  }
  if (!1)
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * kdf_tls1_prf_gettable_ctx_params(void * ctx, void * provctx) {
  return tls1prf_get_ctx_params_list;
}

c_fn static void tls1_prf_multi_cleanup(TLS1_PRF * ctx) {
  int i;
  CRYPTO_clear_free(ctx->multi.key_block, ctx->multi.key_block_len, "providers/implementations/kdfs/tls1_prf.c", 606);
  for (i = 0; i < 2; i++)
    CRYPTO_free(ctx->multi.keytype[i], "providers/implementations/kdfs/tls1_prf.c", 608);
  memset(&ctx->multi, 0, (sizeof((ctx->multi))));
}

c_fn static int kdf_tls1_prf_derive_multi(void * vctx, const OSSL_PARAM * params) {
  TLS1_PRF * ctx = (TLS1_PRF *)vctx;
  size_t total;
  size_t cipher_key_len;
  int err = 0;
  tls1_prf_multi_cleanup(ctx);
  if (!ossl_prov_is_running() || !kdf_tls1_prf_set_ctx_params(ctx, params))
    return 0;
  if (ctx->P_hash == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/tls1_prf.c", 625, __func__), ERR_set_error)((57), (129), ((void *)0));
    return 0;
  }
  if (ctx->sec == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/tls1_prf.c", 629, __func__), ERR_set_error)((57), (132), ((void *)0));
    return 0;
  }
  if (ctx->seedlen == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/tls1_prf.c", 633, __func__), ERR_set_error)((57), (140), ((void *)0));
    return 0;
  }
  cipher_key_len = ctx->cipher_key_len;
  if (ctx->cipher_keylen != 0) {
    if (cipher_key_len == 0) {
      cipher_key_len = ctx->cipher_keylen;
    } else
      if (cipher_key_len != ctx->cipher_keylen) {
        (ERR_new(), ERR_set_debug("providers/implementations/kdfs/tls1_prf.c", 650, __func__), ERR_set_error)(57, 105, "%s needs a %zu byte key, not %zu", ctx->cipher_name, ctx->cipher_keylen, cipher_key_len);
        return 0;
      }
  }
  total = safe_add_size_t(ctx->mac_key_len, cipher_key_len, &err);
  total = safe_add_size_t(total, ctx->iv_len, &err);
  total = safe_mul_size_t(total, 2, &err);
  if (err || total == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/tls1_prf.c", 662, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  ctx->multi.mac_key_len = ctx->mac_key_len;
  ctx->multi.cipher_key_len = cipher_key_len;
  ctx->multi.iv_len = ctx->iv_len;
  ctx->multi.keytype[1] = CRYPTO_strdup(ossl_prov_cipher_skey_type(ctx->cipher_name), "providers/implementations/kdfs/tls1_prf.c", 680);
  ctx->multi.keytype[0] = CRYPTO_strdup("GENERIC-SECRET", "providers/implementations/kdfs/tls1_prf.c", 686);
  if (ctx->multi.keytype[1] == ((void *)0) || ctx->multi.keytype[0] == ((void *)0))
    goto err;
  ctx->multi.key_block = CRYPTO_zalloc(total, "providers/implementations/kdfs/tls1_prf.c", 691);
  if (ctx->multi.key_block == ((void *)0))
    goto err;
  ctx->multi.key_block_len = total;
  if (!tls1_prf_alg(ctx->P_hash, ctx->P_sha1, ctx->sec, ctx->seclen, ctx->seed, ctx->seedlen, ctx->multi.key_block, ctx->multi.key_block_len))
    goto err;
  return 1;
  err:
  tls1_prf_multi_cleanup(ctx);
  return 0;
}

c_fn static int tls1_prf_purpose_to_offset(const TLS1_PRF * ctx, const char * purpose, size_t * offset, size_t * len) {
  size_t mac2 = 2 * ctx->multi.mac_key_len;
  size_t key2 = 2 * ctx->multi.cipher_key_len;
  if (strcmp(purpose, "client_MAC_key") == 0) {
    *offset = 0;
    *len = ctx->multi.mac_key_len;
  } else
    if (strcmp(purpose, "server_MAC_key") == 0) {
      *offset = ctx->multi.mac_key_len;
      *len = ctx->multi.mac_key_len;
    } else
      if (strcmp(purpose, "client_cipher_key") == 0) {
        *offset = mac2;
        *len = ctx->multi.cipher_key_len;
      } else
        if (strcmp(purpose, "server_cipher_key") == 0) {
          *offset = mac2 + ctx->multi.cipher_key_len;
          *len = ctx->multi.cipher_key_len;
        } else
          if (strcmp(purpose, "client_iv") == 0) {
            *offset = mac2 + key2;
            *len = ctx->multi.iv_len;
          } else
            if (strcmp(purpose, "server_iv") == 0) {
              *offset = mac2 + key2 + ctx->multi.iv_len;
              *len = ctx->multi.iv_len;
            } else {
              return 0;
            }
  return 1;
}

c_fn static void * kdf_tls1_prf_get_skey(void * vctx, const char * purpose, void * provctx, OSSL_FUNC_skeymgmt_import_fn * import) {
  TLS1_PRF * ctx = (TLS1_PRF *)vctx;
  size_t offset;
  size_t len;
  OSSL_PARAM import_params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  if (ctx->multi.key_block == ((void *)0) || (strcmp(purpose, "client_MAC_key") != 0 && strcmp(purpose, "server_MAC_key") != 0 && strcmp(purpose, "client_cipher_key") != 0 && strcmp(purpose, "server_cipher_key") != 0) || !tls1_prf_purpose_to_offset(ctx, purpose, &offset, &len) || len == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/tls1_prf.c", 758, __func__), ERR_set_error)((57), (115), ((void *)0));
    return ((void *)0);
  }
  import_params[0] = OSSL_PARAM_construct_octet_string("raw-bytes", ctx->multi.key_block + offset, len);
  return import(provctx, 2, import_params);
}

c_fn static int kdf_tls1_prf_get_iv(void * vctx, const char * purpose, const unsigned char * * pIV, size_t * pIVlen) {
  TLS1_PRF * ctx = (TLS1_PRF *)vctx;
  size_t offset;
  size_t len;
  if (!ossl_prov_is_running())
    return 0;
  if (ctx->multi.key_block == ((void *)0) || (strcmp(purpose, "client_iv") != 0 && strcmp(purpose, "server_iv") != 0) || !tls1_prf_purpose_to_offset(ctx, purpose, &offset, &len) || len == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/tls1_prf.c", 782, __func__), ERR_set_error)((57), (115), ((void *)0));
    return 0;
  }
  *pIV = ctx->multi.key_block + offset;
  *pIVlen = len;
  return 1;
}

c_global const OSSL_DISPATCH ossl_kdf_tls1_prf_functions[13] = {
  { 1, (void (*)(void))kdf_tls1_prf_new }, { 2, (void (*)(void))kdf_tls1_prf_dup }, { 3, (void (*)(void))kdf_tls1_prf_free }, { 4, (void (*)(void))kdf_tls1_prf_reset }, { 5, (void (*)(void))kdf_tls1_prf_derive }, { 8, (void (*)(void))kdf_tls1_prf_settable_ctx_params }, { 11, (void (*)(void))kdf_tls1_prf_set_ctx_params }, { 7, (void (*)(void))kdf_tls1_prf_gettable_ctx_params },
  { 10, (void (*)(void))kdf_tls1_prf_get_ctx_params }, { 14, (void (*)(void))kdf_tls1_prf_derive_multi }, { 15, (void (*)(void))kdf_tls1_prf_get_skey }, { 16, (void (*)(void))kdf_tls1_prf_get_iv }, { 0, ((void *)0) }
};

c_fn static int tls1_prf_P_hash(EVP_MAC_CTX * ctx_init, const unsigned char * sec, size_t sec_len, const unsigned char * seed, size_t seed_len, unsigned char * out, size_t olen) {
  size_t chunk;
  EVP_MAC_CTX * ctx = ((void *)0);
  EVP_MAC_CTX * ctx_Ai = ((void *)0);
  unsigned char Ai[64];
  size_t Ai_len;
  int ret = 0;
  if (!EVP_MAC_init(ctx_init, sec, sec_len, ((void *)0)))
    goto err;
  chunk = EVP_MAC_CTX_get_mac_size(ctx_init);
  if (chunk == 0)
    goto err;
  ctx_Ai = EVP_MAC_CTX_dup(ctx_init);
  if (ctx_Ai == ((void *)0))
    goto err;
  if (seed != ((void *)0) && !EVP_MAC_update(ctx_Ai, seed, seed_len))
    goto err;
  for (; ; ) {
    if (!EVP_MAC_final(ctx_Ai, Ai, &Ai_len, (sizeof((Ai)))))
      goto err;
    EVP_MAC_CTX_free(ctx_Ai);
    ctx_Ai = ((void *)0);
    ctx = EVP_MAC_CTX_dup(ctx_init);
    if (ctx == ((void *)0))
      goto err;
    if (!EVP_MAC_update(ctx, Ai, Ai_len))
      goto err;
    if (olen > chunk) {
      ctx_Ai = EVP_MAC_CTX_dup(ctx);
      if (ctx_Ai == ((void *)0))
        goto err;
    }
    if (seed != ((void *)0) && !EVP_MAC_update(ctx, seed, seed_len))
      goto err;
    if (olen <= chunk) {
      if (!EVP_MAC_final(ctx, Ai, &Ai_len, (sizeof((Ai)))))
        goto err;
      memcpy(out, Ai, olen);
      break;
    }
    if (!EVP_MAC_final(ctx, out, ((void *)0), olen))
      goto err;
    EVP_MAC_CTX_free(ctx);
    ctx = ((void *)0);
    out += chunk;
    olen -= chunk;
  }
  ret = 1;
  err:
  EVP_MAC_CTX_free(ctx);
  EVP_MAC_CTX_free(ctx_Ai);
  OPENSSL_cleanse(Ai, (sizeof((Ai))));
  return ret;
}

c_fn static int tls1_prf_alg(EVP_MAC_CTX * mdctx, EVP_MAC_CTX * sha1ctx, const unsigned char * sec, size_t slen, const unsigned char * seed, size_t seed_len, unsigned char * out, size_t olen) {
  if (sha1ctx != ((void *)0)) {
    size_t i;
    unsigned char * tmp;
    size_t L_S1 = (slen + 1) / 2;
    size_t L_S2 = L_S1;
    if (!tls1_prf_P_hash(mdctx, sec, L_S1, seed, seed_len, out, olen))
      return 0;
    if ((tmp = CRYPTO_malloc(olen, "providers/implementations/kdfs/tls1_prf.c", 937)) == ((void *)0))
      return 0;
    if (!tls1_prf_P_hash(sha1ctx, sec + slen - L_S2, L_S2, seed, seed_len, tmp, olen)) {
      CRYPTO_clear_free(tmp, olen, "providers/implementations/kdfs/tls1_prf.c", 942);
      return 0;
    }
    for (i = 0; i < olen; i++)
      out[i] ^= tmp[i];
    CRYPTO_clear_free(tmp, olen, "providers/implementations/kdfs/tls1_prf.c", 947);
    return 1;
  }
  if (!tls1_prf_P_hash(mdctx, sec, slen, seed, seed_len, out, olen))
    return 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKdfs.Tls1Prf
