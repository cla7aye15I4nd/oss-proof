import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAriaGcm

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aria_gcm.c"


c_typedef union {
  unsigned char c[16];
  unsigned int u[4];
} ARIA_u128;

c_struct aria_key_st {
  ARIA_u128 rd_key[17];
  unsigned int rounds;
};

c_typedef struct aria_key_st ARIA_KEY;

c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __uintmax_t uintmax_t;

c_typedef uintmax_t ossl_uintmax_t;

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

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

c_fwd struct gcm128_context;

c_typedef struct gcm128_context GCM128_CONTEXT;

c_typedef struct {
  uint64_t hi;
  uint64_t lo;
} u128;

c_typedef void (*gcm_init_fn)(u128 *, const uint64_t *);

c_typedef void (*gcm_ghash_fn)(uint64_t *, const u128 *, const uint8_t *, size_t);

c_typedef void (*gcm_gmult_fn)(uint64_t *, const u128 *);

c_struct gcm_funcs_st {
  gcm_init_fn ginit;
  gcm_ghash_fn ghash;
  gcm_gmult_fn gmult;
};

c_struct gcm128_context {
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } Yi;
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } EKi;
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } EK0;
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } len;
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } Xi;
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } H;
  u128 Htable[16];
  struct gcm_funcs_st funcs;
  unsigned int mres;
  unsigned int ares;
  block128_f block;
  void * key;
  unsigned char Xn[48];
};

c_proto const OSSL_PARAM * ossl_cipher_generic_gettable_params(void * arg0);

c_proto int ossl_cipher_generic_get_params(OSSL_PARAM * params, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits);

c_fwd struct prov_gcm_hw_st;

c_typedef struct prov_gcm_hw_st PROV_GCM_HW;

c_struct prov_gcm_ctx_st {
  unsigned int mode;
  size_t keylen;
  size_t ivlen;
  size_t taglen;
  size_t tls_aad_pad_sz;
  size_t tls_aad_len;
  uint64_t tls_enc_records;
  size_t num;
  size_t bufsz;
  uint64_t flags;
  unsigned int iv_state;
  unsigned int enc : 1;
  unsigned int pad : 1;
  unsigned int key_set : 1;
  unsigned int iv_gen_rand : 1;
  unsigned int iv_gen : 1;
  unsigned char iv[128];
  unsigned char buf[16];
  OSSL_LIB_CTX * libctx;
  const PROV_GCM_HW * hw;
  GCM128_CONTEXT gcm;
  ctr128_f ctr;
};

c_typedef struct prov_gcm_ctx_st PROV_GCM_CTX;

c_typedef int (*OSSL_GCM_setkey_fn)(PROV_GCM_CTX *, const unsigned char *, size_t);

c_typedef int (*OSSL_GCM_setiv_fn)(PROV_GCM_CTX *, const unsigned char *, size_t);

c_typedef int (*OSSL_GCM_aadupdate_fn)(PROV_GCM_CTX *, const unsigned char *, size_t);

c_typedef int (*OSSL_GCM_cipherupdate_fn)(PROV_GCM_CTX *, const unsigned char *, size_t, unsigned char *);

c_typedef int (*OSSL_GCM_cipherfinal_fn)(PROV_GCM_CTX *, unsigned char *);

c_typedef int (*OSSL_GCM_oneshot_fn)(PROV_GCM_CTX *, unsigned char *, size_t, const unsigned char *, size_t, unsigned char *, unsigned char *, size_t);

c_struct prov_gcm_hw_st {
  OSSL_GCM_setkey_fn setkey;
  OSSL_GCM_setiv_fn setiv;
  OSSL_GCM_aadupdate_fn aadupdate;
  OSSL_GCM_cipherupdate_fn cipherupdate;
  OSSL_GCM_cipherfinal_fn cipherfinal;
  OSSL_GCM_oneshot_fn oneshot;
};

c_proto int ossl_gcm_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto int ossl_gcm_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto int ossl_gcm_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto int ossl_gcm_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto int ossl_gcm_cipher(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto int ossl_gcm_stream_update(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto int ossl_gcm_stream_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto const OSSL_PARAM * ossl_gcm_gettable_ctx_params(void * arg0, void * arg1);

c_proto const OSSL_PARAM * ossl_gcm_settable_ctx_params(void * arg0, void * arg1);

c_proto void ossl_gcm_initctx(void * provctx, PROV_GCM_CTX * ctx, size_t keybits, const PROV_GCM_HW * hw);

c_struct prov_aria_gcm_ctx_st {
  PROV_GCM_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    ARIA_KEY ks;
  } ks;
};

c_typedef struct prov_aria_gcm_ctx_st PROV_ARIA_GCM_CTX;

c_proto const PROV_GCM_HW * ossl_prov_aria_hw_gcm(size_t keybits);

c_proto int ossl_prov_is_running(void);

c_fn static void * aria_gcm_newctx(void * provctx, size_t keybits) {
  PROV_ARIA_GCM_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria_gcm.c", 23);
  if (ctx != ((void *)0))
    ossl_gcm_initctx(provctx, &ctx->base, keybits, ossl_prov_aria_hw_gcm(keybits));
  return ctx;
}

c_fn static void * aria_gcm_dupctx(void * provctx) {
  PROV_ARIA_GCM_CTX * ctx = provctx;
  PROV_ARIA_GCM_CTX * dctx = ((void *)0);
  if (ctx == ((void *)0))
    return ((void *)0);
  dctx = CRYPTO_memdup((ctx), (sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria_gcm.c", 38);
  if (dctx != ((void *)0) && dctx->base.gcm.key != ((void *)0))
    dctx->base.gcm.key = &dctx->ks.ks;
  return dctx;
}

c_proto static void aria_gcm_freectx(void * arg0);

c_fn static void aria_gcm_freectx(void * vctx) {
  PROV_ARIA_GCM_CTX * ctx = (PROV_ARIA_GCM_CTX *)vctx;
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria_gcm.c", 50);
}

c_proto static int aria_128_gcm_get_params(OSSL_PARAM * arg0);

c_fn static int aria_128_gcm_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 6, (1 | 2), 128, 8, 96);
}

c_proto static void * aria128gcm_newctx(void * arg0);

c_fn static void * aria128gcm_newctx(void * provctx) {
  return aria_gcm_newctx(provctx, 128);
}

c_fn static void * aria128gcm_dupctx(void * src) {
  return aria_gcm_dupctx(src);
}

c_global const OSSL_DISPATCH ossl_aria128gcm_functions[15] = {
  { 1, (void (*)(void))aria128gcm_newctx }, { 7, (void (*)(void))aria_gcm_freectx }, { 8, (void (*)(void))aria128gcm_dupctx }, { 2, (void (*)(void))ossl_gcm_einit }, { 3, (void (*)(void))ossl_gcm_dinit }, { 4, (void (*)(void))ossl_gcm_stream_update }, { 5, (void (*)(void))ossl_gcm_stream_final }, { 6, (void (*)(void))ossl_gcm_cipher },
  { 9, (void (*)(void))aria_128_gcm_get_params }, { 10, (void (*)(void))ossl_gcm_get_ctx_params }, { 11, (void (*)(void))ossl_gcm_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_gcm_gettable_ctx_params }, { 14, (void (*)(void))ossl_gcm_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int aria_192_gcm_get_params(OSSL_PARAM * arg0);

c_fn static int aria_192_gcm_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 6, (1 | 2), 192, 8, 96);
}

c_proto static void * aria192gcm_newctx(void * arg0);

c_fn static void * aria192gcm_newctx(void * provctx) {
  return aria_gcm_newctx(provctx, 192);
}

c_fn static void * aria192gcm_dupctx(void * src) {
  return aria_gcm_dupctx(src);
}

c_global const OSSL_DISPATCH ossl_aria192gcm_functions[15] = {
  { 1, (void (*)(void))aria192gcm_newctx }, { 7, (void (*)(void))aria_gcm_freectx }, { 8, (void (*)(void))aria192gcm_dupctx }, { 2, (void (*)(void))ossl_gcm_einit }, { 3, (void (*)(void))ossl_gcm_dinit }, { 4, (void (*)(void))ossl_gcm_stream_update }, { 5, (void (*)(void))ossl_gcm_stream_final }, { 6, (void (*)(void))ossl_gcm_cipher },
  { 9, (void (*)(void))aria_192_gcm_get_params }, { 10, (void (*)(void))ossl_gcm_get_ctx_params }, { 11, (void (*)(void))ossl_gcm_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_gcm_gettable_ctx_params }, { 14, (void (*)(void))ossl_gcm_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int aria_256_gcm_get_params(OSSL_PARAM * arg0);

c_fn static int aria_256_gcm_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 6, (1 | 2), 256, 8, 96);
}

c_proto static void * aria256gcm_newctx(void * arg0);

c_fn static void * aria256gcm_newctx(void * provctx) {
  return aria_gcm_newctx(provctx, 256);
}

c_fn static void * aria256gcm_dupctx(void * src) {
  return aria_gcm_dupctx(src);
}

c_global const OSSL_DISPATCH ossl_aria256gcm_functions[15] = {
  { 1, (void (*)(void))aria256gcm_newctx }, { 7, (void (*)(void))aria_gcm_freectx }, { 8, (void (*)(void))aria256gcm_dupctx }, { 2, (void (*)(void))ossl_gcm_einit }, { 3, (void (*)(void))ossl_gcm_dinit }, { 4, (void (*)(void))ossl_gcm_stream_update }, { 5, (void (*)(void))ossl_gcm_stream_final }, { 6, (void (*)(void))ossl_gcm_cipher },
  { 9, (void (*)(void))aria_256_gcm_get_params }, { 10, (void (*)(void))ossl_gcm_get_ctx_params }, { 11, (void (*)(void))ossl_gcm_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_gcm_gettable_ctx_params }, { 14, (void (*)(void))ossl_gcm_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAriaGcm
