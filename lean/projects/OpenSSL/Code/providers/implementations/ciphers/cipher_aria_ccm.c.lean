import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAriaCcm

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aria_ccm.c"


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

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef __uintmax_t uintmax_t;

c_typedef uintmax_t ossl_uintmax_t;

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

c_typedef void (*ccm128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *, unsigned char *);

c_fwd struct ccm128_context;

c_typedef struct ccm128_context CCM128_CONTEXT;

c_struct ccm128_context {
  union {
    uint64_t u[2];
    uint8_t c[16];
  } nonce;
  union {
    uint64_t u[2];
    uint8_t c[16];
  } cmac;
  uint64_t blocks;
  block128_f block;
  void * key;
};

c_proto const OSSL_PARAM * ossl_cipher_generic_gettable_params(void * arg0);

c_proto int ossl_cipher_generic_get_params(OSSL_PARAM * params, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits);

c_fwd struct prov_ccm_hw_st;

c_typedef struct prov_ccm_hw_st PROV_CCM_HW;

c_struct prov_ccm_st {
  unsigned int enc : 1;
  unsigned int key_set : 1;
  unsigned int iv_set : 1;
  unsigned int tag_set : 1;
  unsigned int len_set : 1;
  size_t l;
  size_t m;
  size_t keylen;
  size_t tls_aad_len;
  size_t tls_aad_pad_sz;
  unsigned char iv[16];
  unsigned char buf[16];
  CCM128_CONTEXT ccm_ctx;
  ccm128_f str;
  const PROV_CCM_HW * hw;
};

c_typedef struct prov_ccm_st PROV_CCM_CTX;

c_typedef int (*OSSL_CCM_setkey_fn)(PROV_CCM_CTX *, const unsigned char *, size_t);

c_typedef int (*OSSL_CCM_setiv_fn)(PROV_CCM_CTX *, const unsigned char *, size_t, size_t);

c_typedef int (*OSSL_CCM_setaad_fn)(PROV_CCM_CTX *, const unsigned char *, size_t);

c_typedef int (*OSSL_CCM_auth_encrypt_fn)(PROV_CCM_CTX *, const unsigned char *, unsigned char *, size_t, unsigned char *, size_t);

c_typedef int (*OSSL_CCM_auth_decrypt_fn)(PROV_CCM_CTX *, const unsigned char *, unsigned char *, size_t, unsigned char *, size_t);

c_typedef int (*OSSL_CCM_gettag_fn)(PROV_CCM_CTX *, unsigned char *, size_t);

c_struct prov_ccm_hw_st {
  OSSL_CCM_setkey_fn setkey;
  OSSL_CCM_setiv_fn setiv;
  OSSL_CCM_setaad_fn setaad;
  OSSL_CCM_auth_encrypt_fn auth_encrypt;
  OSSL_CCM_auth_decrypt_fn auth_decrypt;
  OSSL_CCM_gettag_fn gettag;
};

c_proto int ossl_ccm_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto int ossl_ccm_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto int ossl_ccm_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto int ossl_ccm_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto int ossl_ccm_stream_update(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto int ossl_ccm_stream_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto int ossl_ccm_cipher(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto const OSSL_PARAM * ossl_ccm_gettable_ctx_params(void * arg0, void * arg1);

c_proto const OSSL_PARAM * ossl_ccm_settable_ctx_params(void * arg0, void * arg1);

c_proto void ossl_ccm_initctx(PROV_CCM_CTX * ctx, size_t keybits, const PROV_CCM_HW * hw);

c_struct prov_aria_ccm_ctx_st {
  PROV_CCM_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    ARIA_KEY ks;
  } ks;
};

c_typedef struct prov_aria_ccm_ctx_st PROV_ARIA_CCM_CTX;

c_proto const PROV_CCM_HW * ossl_prov_aria_hw_ccm(size_t keylen);

c_proto int ossl_prov_is_running(void);

c_proto static void aria_ccm_freectx(void * arg0);

c_fn static void * aria_ccm_newctx(void * provctx, size_t keybits) {
  PROV_ARIA_CCM_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria_ccm.c", 25);
  if (ctx != ((void *)0))
    ossl_ccm_initctx(&ctx->base, keybits, ossl_prov_aria_hw_ccm(keybits));
  return ctx;
}

c_fn static void * aria_ccm_dupctx(void * provctx) {
  PROV_ARIA_CCM_CTX * ctx = provctx;
  PROV_ARIA_CCM_CTX * dctx = ((void *)0);
  if (ctx == ((void *)0))
    return ((void *)0);
  dctx = CRYPTO_memdup((ctx), (sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria_ccm.c", 39);
  if (dctx != ((void *)0) && dctx->base.ccm_ctx.key != ((void *)0))
    dctx->base.ccm_ctx.key = &dctx->ks.ks;
  return dctx;
}

c_fn static void aria_ccm_freectx(void * vctx) {
  PROV_ARIA_CCM_CTX * ctx = (PROV_ARIA_CCM_CTX *)vctx;
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria_ccm.c", 50);
}

c_proto static int aria_128_ccm_get_params(OSSL_PARAM * arg0);

c_fn static int aria_128_ccm_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 7, (1 | 2), 128, 8, 96);
}

c_proto static void * aria128ccm_newctx(void * arg0);

c_fn static void * aria128ccm_newctx(void * provctx) {
  return aria_ccm_newctx(provctx, 128);
}

c_fn static void * aria128ccm_dupctx(void * src) {
  return aria_ccm_dupctx(src);
}

c_global const OSSL_DISPATCH ossl_aria128ccm_functions[15] = {
  { 1, (void (*)(void))aria128ccm_newctx }, { 7, (void (*)(void))aria_ccm_freectx }, { 8, (void (*)(void))aria128ccm_dupctx }, { 2, (void (*)(void))ossl_ccm_einit }, { 3, (void (*)(void))ossl_ccm_dinit }, { 4, (void (*)(void))ossl_ccm_stream_update }, { 5, (void (*)(void))ossl_ccm_stream_final }, { 6, (void (*)(void))ossl_ccm_cipher },
  { 9, (void (*)(void))aria_128_ccm_get_params }, { 10, (void (*)(void))ossl_ccm_get_ctx_params }, { 11, (void (*)(void))ossl_ccm_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_ccm_gettable_ctx_params }, { 14, (void (*)(void))ossl_ccm_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int aria_192_ccm_get_params(OSSL_PARAM * arg0);

c_fn static int aria_192_ccm_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 7, (1 | 2), 192, 8, 96);
}

c_proto static void * aria192ccm_newctx(void * arg0);

c_fn static void * aria192ccm_newctx(void * provctx) {
  return aria_ccm_newctx(provctx, 192);
}

c_fn static void * aria192ccm_dupctx(void * src) {
  return aria_ccm_dupctx(src);
}

c_global const OSSL_DISPATCH ossl_aria192ccm_functions[15] = {
  { 1, (void (*)(void))aria192ccm_newctx }, { 7, (void (*)(void))aria_ccm_freectx }, { 8, (void (*)(void))aria192ccm_dupctx }, { 2, (void (*)(void))ossl_ccm_einit }, { 3, (void (*)(void))ossl_ccm_dinit }, { 4, (void (*)(void))ossl_ccm_stream_update }, { 5, (void (*)(void))ossl_ccm_stream_final }, { 6, (void (*)(void))ossl_ccm_cipher },
  { 9, (void (*)(void))aria_192_ccm_get_params }, { 10, (void (*)(void))ossl_ccm_get_ctx_params }, { 11, (void (*)(void))ossl_ccm_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_ccm_gettable_ctx_params }, { 14, (void (*)(void))ossl_ccm_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int aria_256_ccm_get_params(OSSL_PARAM * arg0);

c_fn static int aria_256_ccm_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 7, (1 | 2), 256, 8, 96);
}

c_proto static void * aria256ccm_newctx(void * arg0);

c_fn static void * aria256ccm_newctx(void * provctx) {
  return aria_ccm_newctx(provctx, 256);
}

c_fn static void * aria256ccm_dupctx(void * src) {
  return aria_ccm_dupctx(src);
}

c_global const OSSL_DISPATCH ossl_aria256ccm_functions[15] = {
  { 1, (void (*)(void))aria256ccm_newctx }, { 7, (void (*)(void))aria_ccm_freectx }, { 8, (void (*)(void))aria256ccm_dupctx }, { 2, (void (*)(void))ossl_ccm_einit }, { 3, (void (*)(void))ossl_ccm_dinit }, { 4, (void (*)(void))ossl_ccm_stream_update }, { 5, (void (*)(void))ossl_ccm_stream_final }, { 6, (void (*)(void))ossl_ccm_cipher },
  { 9, (void (*)(void))aria_256_ccm_get_params }, { 10, (void (*)(void))ossl_ccm_get_ctx_params }, { 11, (void (*)(void))ossl_ccm_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_ccm_gettable_ctx_params }, { 14, (void (*)(void))ossl_ccm_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAriaCcm
