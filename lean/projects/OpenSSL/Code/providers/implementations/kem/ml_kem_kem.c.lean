import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKem.MlKemKem

open C99

c_tu_begin sourceTU "providers/implementations/kem/ml_kem_kem.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_typedef void (*OSSL_FUNC)(void);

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

c_typedef_fn void * OSSL_FUNC_kem_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_kem_encapsulate_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_encapsulate_fn(void *, unsigned char *, size_t *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_kem_decapsulate_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_decapsulate_fn(void *, unsigned char *, size_t *, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_kem_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_kem_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kem_settable_ctx_params_fn(void *, void *);

c_global extern const char *const OSSL_KEM_PARAM_ikme;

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

c_struct ossl_ml_kem_scalar_st {
  uint16_t c[256];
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

c_struct ossl_ml_kem_key_st {
  const ML_KEM_VINFO * vinfo;
  OSSL_LIB_CTX * libctx;
  EVP_MD * shake128_md;
  EVP_MD * shake256_md;
  EVP_MD * sha3_256_md;
  EVP_MD * sha3_512_md;
  uint8_t * rho;
  uint8_t * pkhash;
  struct ossl_ml_kem_scalar_st * t;
  struct ossl_ml_kem_scalar_st * m;
  struct ossl_ml_kem_scalar_st * s;
  uint8_t * z;
  uint8_t * d;
  int prov_flags;
  uint8_t rho_pkhash[64];
  uint8_t * seedbuf;
  uint8_t * encoded_dk;
};

c_typedef struct ossl_ml_kem_key_st ML_KEM_KEY;

c_proto int ossl_ml_kem_encap_seed(uint8_t * ctext, size_t clen, uint8_t * shared_secret, size_t slen, const uint8_t * entropy, size_t elen, const ML_KEM_KEY * key);

c_proto int ossl_ml_kem_encap_rand(uint8_t * ctext, size_t clen, uint8_t * shared_secret, size_t slen, const ML_KEM_KEY * key);

c_proto int ossl_ml_kem_decap(uint8_t * shared_secret, size_t slen, const uint8_t * ctext, size_t clen, const ML_KEM_KEY * key);

c_proto int ossl_prov_is_running(void);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ml_kem_set_ctx_params_list[2] = { { (("ikme")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ml_kem_set_ctx_params_st {
  OSSL_PARAM * ikme;
};

c_pp "__attribute__((unused))"
c_fn static int ml_kem_set_ctx_params_decoder(const OSSL_PARAM * p, struct ml_kem_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KEM_PARAM_ikme ? 4037 : -1) {
        default:
          break;
        case 4037:
          goto ossl_kem_param_ikme;
        }
      if (__builtin_expect(!!(strcmp("ikme", s + 0) == 0), 1)) {
        ossl_kem_param_ikme:
        if (__builtin_expect(!!(r->ikme != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/kem/ml_kem_kem.inc", 55, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->ikme = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_proto static void * ml_kem_newctx(void * arg0);

c_proto static void ml_kem_freectx(void * arg0);

c_proto static int ml_kem_encapsulate_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ml_kem_encapsulate(void * arg0, unsigned char * arg1, size_t * arg2, unsigned char * arg3, size_t * arg4);

c_proto static int ml_kem_decapsulate_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ml_kem_decapsulate(void * arg0, unsigned char * arg1, size_t * arg2, const unsigned char * arg3, size_t arg4);

c_proto static int ml_kem_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ml_kem_settable_ctx_params(void * arg0, void * arg1);

c_typedef struct {
  ML_KEM_KEY * key;
  uint8_t entropy_buf[32];
  uint8_t * entropy;
  int op;
  int test_entropy_used;
} PROV_ML_KEM_CTX;

c_fn static void * ml_kem_newctx(void * provctx) {
  PROV_ML_KEM_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  return CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kem/ml_kem_kem.c", 62);
}

c_fn static void ml_kem_freectx(void * vctx) {
  PROV_ML_KEM_CTX * ctx = vctx;
  if (ctx->entropy != ((void *)0))
    OPENSSL_cleanse(ctx->entropy, 32);
  CRYPTO_free(ctx, "providers/implementations/kem/ml_kem_kem.c", 71);
}

c_fn static int ml_kem_init(void * vctx, int op, void * key, const OSSL_PARAM * params) {
  PROV_ML_KEM_CTX * ctx = vctx;
  if (!ossl_prov_is_running())
    return 0;
  ctx->key = key;
  ctx->op = op;
  ctx->test_entropy_used = 0;
  if (ctx->entropy != ((void *)0)) {
    OPENSSL_cleanse(ctx->entropy, 32);
    ctx->entropy = ((void *)0);
  }
  return ml_kem_set_ctx_params(vctx, params);
}

c_fn static int ml_kem_encapsulate_init(void * vctx, void * vkey, const OSSL_PARAM * params) {
  ML_KEM_KEY * key = vkey;
  if (!((key)->t != ((void *)0))) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ml_kem_kem.c", 118, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  if (!ml_kem_init(vctx, (1 << 12), key, params))
    return 0;
  ;
  return 1;
}

c_fn static int ml_kem_decapsulate_init(void * vctx, void * vkey, const OSSL_PARAM * params) {
  ML_KEM_KEY * key = vkey;
  if (!((key)->s != ((void *)0))) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ml_kem_kem.c", 135, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  if (!ml_kem_init(vctx, (1 << 13), key, params))
    return 0;
  ;
  return 1;
}

c_fn static int ml_kem_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_ML_KEM_CTX * ctx = vctx;
  struct ml_kem_set_ctx_params_st p;
  if (ctx == ((void *)0) || !ml_kem_set_ctx_params_decoder(params, &p))
    return 0;
  if (ctx->op == (1 << 12) && p.ikme != ((void *)0)) {
    size_t len = 32;
    ctx->entropy = ctx->entropy_buf;
    if (OSSL_PARAM_get_octet_string(p.ikme, (void * *)&ctx->entropy, len, &len) && len == 32) {
      ctx->test_entropy_used = 1;
      return 1;
    }
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ml_kem_kem.c", 167, __func__), ERR_set_error)((57), (154), ((void *)0));
    OPENSSL_cleanse((void *)ctx->entropy_buf, (sizeof((ctx->entropy_buf))));
    ctx->entropy = ((void *)0);
    return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * ml_kem_settable_ctx_params(void * vctx, void * provctx) {
  return ml_kem_set_ctx_params_list;
}

c_fn static int ml_kem_encapsulate(void * vctx, unsigned char * ctext, size_t * clen, unsigned char * shsec, size_t * slen) {
  PROV_ML_KEM_CTX * ctx = vctx;
  ML_KEM_KEY * key = ctx->key;
  const ML_KEM_VINFO * v;
  size_t encap_clen;
  size_t encap_slen;
  int ret = 0;
  if (!((key)->t != ((void *)0))) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ml_kem_kem.c", 193, __func__), ERR_set_error)((57), (128), ((void *)0));
    goto end;
  }
  v = ((key)->vinfo);
  encap_clen = v->ctext_bytes;
  encap_slen = 32;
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
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ml_kem_kem.c", 210, __func__), ERR_set_error)(57, 248, "NULL shared-secret buffer");
    goto end;
  }
  if (clen == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ml_kem_kem.c", 216, __func__), ERR_set_error)(57, 247, "null ciphertext input/output length pointer");
    goto end;
  } else
    if (*clen < encap_clen) {
      (ERR_new(), ERR_set_debug("providers/implementations/kem/ml_kem_kem.c", 220, __func__), ERR_set_error)(57, 106, "ciphertext buffer too small");
      goto end;
    } else {
      *clen = encap_clen;
    }
  if (slen == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ml_kem_kem.c", 228, __func__), ERR_set_error)(57, 247, "null shared secret input/output length pointer");
    goto end;
  } else
    if (*slen < encap_slen) {
      (ERR_new(), ERR_set_debug("providers/implementations/kem/ml_kem_kem.c", 232, __func__), ERR_set_error)(57, 106, "shared-secret buffer too small");
      goto end;
    } else {
      *slen = encap_slen;
    }
  if (ctx->entropy != ((void *)0))
    ret = ossl_ml_kem_encap_seed(ctext, encap_clen, shsec, encap_slen, ctx->entropy, 32, key);
  else
    ret = ossl_ml_kem_encap_rand(ctext, encap_clen, shsec, encap_slen, key);
  end:
  if (ctx->entropy != ((void *)0)) {
    OPENSSL_cleanse(ctx->entropy, 32);
    ctx->entropy = ((void *)0);
  }
  return ret;
}

c_fn static int ml_kem_decapsulate(void * vctx, uint8_t * shsec, size_t * slen, const uint8_t * ctext, size_t clen) {
  PROV_ML_KEM_CTX * ctx = vctx;
  ML_KEM_KEY * key = ctx->key;
  size_t decap_slen = 32;
  if (!((key)->s != ((void *)0))) {
    (ERR_new(), ERR_set_debug("providers/implementations/kem/ml_kem_kem.c", 268, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  if (shsec == ((void *)0)) {
    if (slen == ((void *)0))
      return 0;
    *slen = 32;
    return 1;
  }
  if (slen == ((void *)0)) {
    slen = &decap_slen;
  } else
    if (*slen < decap_slen) {
      (ERR_new(), ERR_set_debug("providers/implementations/kem/ml_kem_kem.c", 283, __func__), ERR_set_error)(57, 106, "shared-secret buffer too small");
      return 0;
    } else {
      *slen = decap_slen;
    }
  return ossl_ml_kem_decap(shsec, decap_slen, ctext, clen, key);
}

c_global const OSSL_DISPATCH ossl_ml_kem_asym_kem_functions[9] = {
  { 1, (OSSL_FUNC)ml_kem_newctx }, { 2, (OSSL_FUNC)ml_kem_encapsulate_init }, { 3, (OSSL_FUNC)ml_kem_encapsulate }, { 4, (OSSL_FUNC)ml_kem_decapsulate_init }, { 5, (OSSL_FUNC)ml_kem_decapsulate }, { 6, (OSSL_FUNC)ml_kem_freectx }, { 10, (OSSL_FUNC)ml_kem_set_ctx_params }, { 11, (OSSL_FUNC)ml_kem_settable_ctx_params },
  { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKem.MlKemKem
