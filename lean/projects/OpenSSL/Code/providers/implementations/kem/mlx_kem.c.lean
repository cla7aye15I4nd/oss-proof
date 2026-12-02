import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKem.MlxKem

open C99

c_tu_begin sourceTU "providers/implementations/kem/mlx_kem.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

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

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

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

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_typedef void (*OSSL_FUNC)(void);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kem_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_kem_encapsulate_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_encapsulate_fn(void *, unsigned char *, size_t *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_kem_decapsulate_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_decapsulate_fn(void *, unsigned char *, size_t *, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_kem_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_kem_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kem_settable_ctx_params_fn(void *, void *);

c_global extern const char *const OSSL_PKEY_PARAM_encoded_public_key;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto EVP_PKEY * EVP_PKEY_new(void);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_copy_parameters(EVP_PKEY * to, const EVP_PKEY * from);

c_proto int EVP_PKEY_set1_encoded_public_key(EVP_PKEY * pkey, const unsigned char * pub, size_t publen);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_derive_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_derive_set_peer(EVP_PKEY_CTX * ctx, EVP_PKEY * peer);

c_proto int EVP_PKEY_derive(EVP_PKEY_CTX * ctx, unsigned char * key, size_t * keylen);

c_proto int EVP_PKEY_encapsulate_init(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params);

c_proto int EVP_PKEY_encapsulate(EVP_PKEY_CTX * ctx, unsigned char * wrappedkey, size_t * wrappedkeylen, unsigned char * genkey, size_t * genkeylen);

c_proto int EVP_PKEY_decapsulate_init(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params);

c_proto int EVP_PKEY_decapsulate(EVP_PKEY_CTX * ctx, unsigned char * unwrapped, size_t * unwrappedlen, const unsigned char * wrapped, size_t wrappedlen);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_proto int EVP_PKEY_get_octet_string_param(const EVP_PKEY * pkey, const char * key_name, unsigned char * buf, size_t max_buf_sz, size_t * out_sz);

c_proto int EVP_PKEY_keygen_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_keygen(EVP_PKEY_CTX * ctx, EVP_PKEY * * ppkey);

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

c_fwd struct stack_st_OP_CACHE_ELEM;

c_union legacy_pkey_st {
  void * ptr;
  struct rsa_st * rsa;
  struct dsa_st * dsa;
  struct dh_st * dh;
  struct ec_key_st * ec;
  ECX_KEY * ecx;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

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

c_typedef struct {
  const char * algorithm_name;
  size_t prvkey_bytes;
  size_t prvalloc;
  size_t pubkey_bytes;
  size_t puballoc;
  size_t ctext_bytes;
  size_t vector_bytes;
  size_t u_vector_bytes;
  int evp_type;
  int bits;
  int rank;
  int du;
  int dv;
  int secbits;
  int security_category;
} ML_KEM_VINFO;

c_struct ecdh_vinfo_st {
  const char * algorithm_name;
  const char * group_name;
  size_t pubkey_bytes;
  size_t prvkey_bytes;
  size_t shsec_bytes;
  int ml_kem_slot;
  int ml_kem_variant;
};

c_typedef struct ecdh_vinfo_st ECDH_VINFO;

c_struct mlx_key_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  const ML_KEM_VINFO * minfo;
  const ECDH_VINFO * xinfo;
  EVP_PKEY * mkey;
  EVP_PKEY * xkey;
  unsigned int state;
};

c_typedef struct mlx_key_st MLX_KEY;

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto int ossl_prov_is_running(void);

c_proto static void * mlx_kem_newctx(void * arg0);

c_proto static void mlx_kem_freectx(void * arg0);

c_proto static int mlx_kem_encapsulate_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int mlx_kem_encapsulate(void * arg0, unsigned char * arg1, size_t * arg2, unsigned char * arg3, size_t * arg4);

c_proto static int mlx_kem_decapsulate_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int mlx_kem_decapsulate(void * arg0, unsigned char * arg1, size_t * arg2, const unsigned char * arg3, size_t arg4);

c_proto static int mlx_kem_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * mlx_kem_settable_ctx_params(void * arg0, void * arg1);

c_typedef struct {
  OSSL_LIB_CTX * libctx;
  MLX_KEY * key;
  int op;
} PROV_MLX_KEM_CTX;

c_fn static void * mlx_kem_newctx(void * provctx) {
  PROV_MLX_KEM_CTX * ctx;
  if ((ctx = CRYPTO_malloc((sizeof((*ctx))), "providers/implementations/kem/mlx_kem.c", 50)) == ((void *)0))
    return ((void *)0);
  ctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  ctx->key = ((void *)0);
  ctx->op = 0;
  return ctx;
}

c_fn static void mlx_kem_freectx(void * vctx) {
  CRYPTO_free(vctx, "providers/implementations/kem/mlx_kem.c", 61);
}

c_fn static int mlx_kem_init(void * vctx, int op, void * key, const OSSL_PARAM * params) {
  PROV_MLX_KEM_CTX * ctx = vctx;
  if (!ossl_prov_is_running())
    return 0;
  ctx->key = key;
  ctx->op = op;
  return 1;
}

c_fn static int mlx_kem_encapsulate_init(void * vctx, void * vkey, const OSSL_PARAM * params) {
  MLX_KEY * key = vkey;
  if (!((key)->state > 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/mlx_kem.c", 82, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  return mlx_kem_init(vctx, (1 << 12), key, params);
}

c_fn static int mlx_kem_decapsulate_init(void * vctx, void * vkey, const OSSL_PARAM * params) {
  MLX_KEY * key = vkey;
  if (!((key)->state > 1)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/mlx_kem.c", 94, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  return mlx_kem_init(vctx, (1 << 13), key, params);
}

c_fn static const OSSL_PARAM * mlx_kem_settable_ctx_params(void * vctx, void * provctx) {
  static const OSSL_PARAM params[1] = { { ((void *)0), 0, ((void *)0), 0, 0 } };
  return params;
}

c_fn static int mlx_kem_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  return 1;
}

c_fn static int mlx_kem_encapsulate(void * vctx, unsigned char * ctext, size_t * clen, unsigned char * shsec, size_t * slen) {
  MLX_KEY * key = ((PROV_MLX_KEM_CTX *)vctx)->key;
  EVP_PKEY_CTX * ctx = ((void *)0);
  EVP_PKEY * xkey = ((void *)0);
  size_t encap_clen;
  size_t encap_slen;
  uint8_t * cbuf;
  uint8_t * sbuf;
  int ml_kem_slot = key->xinfo->ml_kem_slot;
  int ret = 0;
  if (!((key)->state > 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/mlx_kem.c", 155, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  encap_clen = key->minfo->ctext_bytes + key->xinfo->pubkey_bytes;
  encap_slen = 32 + key->xinfo->shsec_bytes;
  if (ctext == ((void *)0)) {
    if (clen == ((void *)0) && slen == ((void *)0))
      return 0;
    if (clen != ((void *)0))
      *clen = encap_clen;
    if (slen != ((void *)0))
      *slen = encap_slen;
    return 1;
  }
  if (shsec == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/mlx_kem.c", 171, __func__), ERR_set_error)(57, 248, "null shared-secret output buffer");
    return 0;
  }
  if (clen == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/mlx_kem.c", 177, __func__), ERR_set_error)(57, 247, "null ciphertext input/output length pointer");
    return 0;
  } else
    if (*clen < encap_clen) {
      (ERR_new(), ERR_set_debug("providers/implementations/kem/mlx_kem.c", 181, __func__), ERR_set_error)(57, 106, "ciphertext buffer too small");
      return 0;
    } else {
      *clen = encap_clen;
    }
  if (slen == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/mlx_kem.c", 189, __func__), ERR_set_error)(57, 247, "null shared secret input/output length pointer");
    return 0;
  } else
    if (*slen < encap_slen) {
      (ERR_new(), ERR_set_debug("providers/implementations/kem/mlx_kem.c", 193, __func__), ERR_set_error)(57, 106, "shared-secret buffer too small");
      return 0;
    } else {
      *slen = encap_slen;
    }
  encap_clen = key->minfo->ctext_bytes;
  encap_slen = 32;
  cbuf = ctext + ml_kem_slot * key->xinfo->pubkey_bytes;
  sbuf = shsec + ml_kem_slot * key->xinfo->shsec_bytes;
  ctx = EVP_PKEY_CTX_new_from_pkey(key->libctx, key->mkey, key->propq);
  ;
  if (ctx == ((void *)0) || EVP_PKEY_encapsulate_init(ctx, ((void *)0)) <= 0 || EVP_PKEY_encapsulate(ctx, cbuf, &encap_clen, sbuf, &encap_slen) <= 0)
    goto end;
  if (encap_clen != key->minfo->ctext_bytes) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/mlx_kem.c", 212, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "unexpected %s ciphertext output size: %lu", key->minfo->algorithm_name, (unsigned long)encap_clen);
    goto end;
  }
  if (encap_slen != 32) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/mlx_kem.c", 218, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "unexpected %s shared secret output size: %lu", key->minfo->algorithm_name, (unsigned long)encap_slen);
    goto end;
  }
  ;
  EVP_PKEY_CTX_free(ctx);
  cbuf = ctext + (1 - ml_kem_slot) * key->minfo->ctext_bytes;
  encap_clen = key->xinfo->pubkey_bytes;
  ctx = EVP_PKEY_CTX_new_from_pkey(key->libctx, key->xkey, key->propq);
  ;
  if (ctx == ((void *)0) || EVP_PKEY_keygen_init(ctx) <= 0 || EVP_PKEY_keygen(ctx, &xkey) <= 0 || EVP_PKEY_get_octet_string_param(xkey, OSSL_PKEY_PARAM_encoded_public_key, cbuf, encap_clen, &encap_clen) <= 0)
    goto end;
  if (encap_clen != key->xinfo->pubkey_bytes) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/mlx_kem.c", 252, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "unexpected %s public key output size: %lu", key->xinfo->algorithm_name, (unsigned long)encap_clen);
    goto end;
  }
  ;
  EVP_PKEY_CTX_free(ctx);
  encap_slen = key->xinfo->shsec_bytes;
  sbuf = shsec + (1 - ml_kem_slot) * 32;
  ctx = EVP_PKEY_CTX_new_from_pkey(key->libctx, xkey, key->propq);
  ;
  if (ctx == ((void *)0) || EVP_PKEY_derive_init(ctx) <= 0 || EVP_PKEY_derive_set_peer(ctx, key->xkey) <= 0 || EVP_PKEY_derive(ctx, sbuf, &encap_slen) <= 0)
    goto end;
  if (encap_slen != key->xinfo->shsec_bytes) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/mlx_kem.c", 271, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "unexpected %s shared secret output size: %lu", key->xinfo->algorithm_name, (unsigned long)encap_slen);
    goto end;
  }
  ret = 1;
  end:
  if (ret == 0)
    OPENSSL_cleanse(shsec, 32 + key->xinfo->shsec_bytes);
  EVP_PKEY_free(xkey);
  ;
  EVP_PKEY_CTX_free(ctx);
  return ret;
}

c_fn static int mlx_kem_decapsulate(void * vctx, uint8_t * shsec, size_t * slen, const uint8_t * ctext, size_t clen) {
  MLX_KEY * key = ((PROV_MLX_KEM_CTX *)vctx)->key;
  EVP_PKEY_CTX * ctx = ((void *)0);
  EVP_PKEY * xkey = ((void *)0);
  const uint8_t * cbuf;
  uint8_t * sbuf;
  size_t decap_slen = 32 + key->xinfo->shsec_bytes;
  size_t decap_clen = key->minfo->ctext_bytes + key->xinfo->pubkey_bytes;
  int ml_kem_slot = key->xinfo->ml_kem_slot;
  int ret = 0;
  if (!((key)->state > 1)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/mlx_kem.c", 303, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  if (shsec == ((void *)0)) {
    if (slen == ((void *)0))
      return 0;
    *slen = decap_slen;
    return 1;
  }
  if (slen == ((void *)0)) {
    slen = &decap_slen;
  } else
    if (*slen < decap_slen) {
      (ERR_new(), ERR_set_debug("providers/implementations/kem/mlx_kem.c", 318, __func__), ERR_set_error)(57, 106, "shared-secret buffer too small");
      return 0;
    } else {
      *slen = decap_slen;
    }
  if (clen != decap_clen) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/mlx_kem.c", 325, __func__), ERR_set_error)(57, 251, "wrong decapsulation input ciphertext size: %lu", (unsigned long)clen);
    return 0;
  }
  decap_clen = key->minfo->ctext_bytes;
  decap_slen = 32;
  cbuf = ctext + ml_kem_slot * key->xinfo->pubkey_bytes;
  sbuf = shsec + ml_kem_slot * key->xinfo->shsec_bytes;
  ctx = EVP_PKEY_CTX_new_from_pkey(key->libctx, key->mkey, key->propq);
  ;
  if (ctx == ((void *)0) || EVP_PKEY_decapsulate_init(ctx, ((void *)0)) <= 0 || EVP_PKEY_decapsulate(ctx, sbuf, &decap_slen, cbuf, decap_clen) <= 0)
    goto end;
  if (decap_slen != 32) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/mlx_kem.c", 343, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "unexpected %s shared secret output size: %lu", key->minfo->algorithm_name, (unsigned long)decap_slen);
    goto end;
  }
  ;
  EVP_PKEY_CTX_free(ctx);
  decap_clen = key->xinfo->pubkey_bytes;
  decap_slen = key->xinfo->shsec_bytes;
  cbuf = ctext + (1 - ml_kem_slot) * key->minfo->ctext_bytes;
  sbuf = shsec + (1 - ml_kem_slot) * 32;
  ctx = EVP_PKEY_CTX_new_from_pkey(key->libctx, key->xkey, key->propq);
  ;
  if (ctx == ((void *)0) || (xkey = EVP_PKEY_new()) == ((void *)0) || EVP_PKEY_copy_parameters(xkey, key->xkey) <= 0 || EVP_PKEY_set1_encoded_public_key(xkey, cbuf, decap_clen) <= 0 || EVP_PKEY_derive_init(ctx) <= 0 || EVP_PKEY_derive_set_peer(ctx, xkey) <= 0 || EVP_PKEY_derive(ctx, sbuf, &decap_slen) <= 0)
    goto end;
  if (decap_slen != key->xinfo->shsec_bytes) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/mlx_kem.c", 367, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "unexpected %s shared secret output size: %lu", key->xinfo->algorithm_name, (unsigned long)decap_slen);
    goto end;
  }
  ret = 1;
  end:
  if (ret == 0)
    OPENSSL_cleanse(shsec, 32 + key->xinfo->shsec_bytes);
  ;
  EVP_PKEY_CTX_free(ctx);
  EVP_PKEY_free(xkey);
  return ret;
}

c_global const OSSL_DISPATCH ossl_mlx_kem_asym_kem_functions[9] = {
  { 1, (OSSL_FUNC)mlx_kem_newctx }, { 2, (OSSL_FUNC)mlx_kem_encapsulate_init }, { 3, (OSSL_FUNC)mlx_kem_encapsulate }, { 4, (OSSL_FUNC)mlx_kem_decapsulate_init }, { 5, (OSSL_FUNC)mlx_kem_decapsulate }, { 6, (OSSL_FUNC)mlx_kem_freectx }, { 10, (OSSL_FUNC)mlx_kem_set_ctx_params }, { 11, (OSSL_FUNC)mlx_kem_settable_ctx_params },
  { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKem.MlxKem
