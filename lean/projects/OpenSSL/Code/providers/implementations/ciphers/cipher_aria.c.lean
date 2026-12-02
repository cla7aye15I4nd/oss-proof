import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAria

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aria.c"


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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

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

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*cbc128_f)(const unsigned char *, unsigned char *, size_t, const void *, unsigned char *, int);

c_typedef void (*ecb128_f)(const unsigned char *, unsigned char *, size_t, const void *, int);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

c_fwd struct prov_cipher_hw_st;

c_typedef struct prov_cipher_hw_st PROV_CIPHER_HW;

c_fwd struct prov_cipher_ctx_st;

c_typedef struct prov_cipher_ctx_st PROV_CIPHER_CTX;

c_typedef_fn int PROV_CIPHER_HW_FN(PROV_CIPHER_CTX *, unsigned char *, const unsigned char *, size_t);

c_struct prov_cipher_ctx_st {
  unsigned char oiv[16];
  unsigned char buf[16];
  unsigned char iv[16];
  block128_f block;
  union {
    cbc128_f cbc;
    ctr128_f ctr;
    ecb128_f ecb;
  } stream;
  unsigned int mode;
  size_t keylen;
  size_t ivlen;
  size_t blocksize;
  size_t bufsz;
  unsigned int cts_mode;
  unsigned int pad : 1;
  unsigned int enc : 1;
  unsigned int iv_set : 1;
  unsigned int key_set : 1;
  unsigned int updated : 1;
  unsigned int variable_keylength : 1;
  unsigned int inverse_cipher : 1;
  unsigned int use_bits : 1;
  unsigned int tlsversion;
  unsigned char * tlsmac;
  int alloced;
  size_t tlsmacsize;
  int removetlspad;
  size_t removetlsfixed;
  unsigned int num;
  const PROV_CIPHER_HW * hw;
  const void * ks;
  OSSL_LIB_CTX * libctx;
};

c_struct prov_cipher_hw_st {
  int (*init)(PROV_CIPHER_CTX *, const uint8_t *, size_t);
  PROV_CIPHER_HW_FN * cipher;
  void (*copyctx)(PROV_CIPHER_CTX *, const PROV_CIPHER_CTX *);
};

c_proto void ossl_cipher_generic_reset_ctx(PROV_CIPHER_CTX * ctx);

c_proto int ossl_cipher_generic_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto int ossl_cipher_generic_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto int ossl_cipher_generic_block_update(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto int ossl_cipher_generic_block_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto int ossl_cipher_generic_stream_update(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto int ossl_cipher_generic_stream_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto int ossl_cipher_generic_cipher(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto int ossl_cipher_generic_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto int ossl_cipher_generic_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto const OSSL_PARAM * ossl_cipher_generic_gettable_params(void * arg0);

c_proto const OSSL_PARAM * ossl_cipher_generic_gettable_ctx_params(void * arg0, void * arg1);

c_proto const OSSL_PARAM * ossl_cipher_generic_settable_ctx_params(void * arg0, void * arg1);

c_proto int ossl_cipher_generic_skey_einit(void * arg0, void * arg1, const unsigned char * arg2, size_t arg3, const OSSL_PARAM * arg4);

c_proto int ossl_cipher_generic_skey_dinit(void * arg0, void * arg1, const unsigned char * arg2, size_t arg3, const OSSL_PARAM * arg4);

c_proto int ossl_cipher_generic_get_params(OSSL_PARAM * params, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits);

c_proto void ossl_cipher_generic_initkey(void * vctx, size_t kbits, size_t blkbits, size_t ivbits, unsigned int mode, uint64_t flags, const PROV_CIPHER_HW * hw, void * provctx);

c_struct prov_aria_ctx_st {
  PROV_CIPHER_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    ARIA_KEY ks;
  } ks;
};

c_typedef struct prov_aria_ctx_st PROV_ARIA_CTX;

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_aria_ecb(size_t keybits);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_aria_cbc(size_t keybits);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_aria_ofb128(size_t keybits);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_aria_cfb128(size_t keybits);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_aria_cfb1(size_t keybits);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_aria_cfb8(size_t keybits);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_aria_ctr(size_t keybits);

c_proto int ossl_prov_is_running(void);

c_proto static void aria_freectx(void * arg0);

c_proto static void * aria_dupctx(void * arg0);

c_fn static void aria_freectx(void * vctx) {
  PROV_ARIA_CTX * ctx = (PROV_ARIA_CTX *)vctx;
  ossl_cipher_generic_reset_ctx((PROV_CIPHER_CTX *)vctx);
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 24);
}

c_fn static void * aria_dupctx(void * ctx) {
  PROV_ARIA_CTX * in = (PROV_ARIA_CTX *)ctx;
  PROV_ARIA_CTX * ret;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ret = CRYPTO_malloc((sizeof((*ret))), "providers/implementations/ciphers/cipher_aria.c", 35);
  if (ret == ((void *)0))
    return ((void *)0);
  in->base.hw->copyctx(&ret->base, &in->base);
  return ret;
}

c_proto static int aria_256_ecb_get_params(OSSL_PARAM * arg0);

c_fn static int aria_256_ecb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 1, 0, 256, 128, 0);
}

c_proto static void * aria_256_ecb_newctx(void * arg0);

c_fn static void * aria_256_ecb_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 44);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 256, 128, 0, 1, 0, ossl_prov_cipher_hw_aria_ecb(256), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria256ecb_functions[17] = {
  { 1, (void (*)(void))aria_256_ecb_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_block_update }, { 5, (void (*)(void))ossl_cipher_generic_block_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_256_ecb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_192_ecb_get_params(OSSL_PARAM * arg0);

c_fn static int aria_192_ecb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 1, 0, 192, 128, 0);
}

c_proto static void * aria_192_ecb_newctx(void * arg0);

c_fn static void * aria_192_ecb_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 46);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 192, 128, 0, 1, 0, ossl_prov_cipher_hw_aria_ecb(192), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria192ecb_functions[17] = {
  { 1, (void (*)(void))aria_192_ecb_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_block_update }, { 5, (void (*)(void))ossl_cipher_generic_block_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_192_ecb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_128_ecb_get_params(OSSL_PARAM * arg0);

c_fn static int aria_128_ecb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 1, 0, 128, 128, 0);
}

c_proto static void * aria_128_ecb_newctx(void * arg0);

c_fn static void * aria_128_ecb_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 48);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 128, 128, 0, 1, 0, ossl_prov_cipher_hw_aria_ecb(128), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria128ecb_functions[17] = {
  { 1, (void (*)(void))aria_128_ecb_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_block_update }, { 5, (void (*)(void))ossl_cipher_generic_block_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_128_ecb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_256_cbc_get_params(OSSL_PARAM * arg0);

c_fn static int aria_256_cbc_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 2, 0, 256, 128, 128);
}

c_proto static void * aria_256_cbc_newctx(void * arg0);

c_fn static void * aria_256_cbc_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 50);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 256, 128, 128, 2, 0, ossl_prov_cipher_hw_aria_cbc(256), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria256cbc_functions[17] = {
  { 1, (void (*)(void))aria_256_cbc_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_block_update }, { 5, (void (*)(void))ossl_cipher_generic_block_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_256_cbc_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_192_cbc_get_params(OSSL_PARAM * arg0);

c_fn static int aria_192_cbc_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 2, 0, 192, 128, 128);
}

c_proto static void * aria_192_cbc_newctx(void * arg0);

c_fn static void * aria_192_cbc_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 52);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 192, 128, 128, 2, 0, ossl_prov_cipher_hw_aria_cbc(192), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria192cbc_functions[17] = {
  { 1, (void (*)(void))aria_192_cbc_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_block_update }, { 5, (void (*)(void))ossl_cipher_generic_block_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_192_cbc_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_128_cbc_get_params(OSSL_PARAM * arg0);

c_fn static int aria_128_cbc_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 2, 0, 128, 128, 128);
}

c_proto static void * aria_128_cbc_newctx(void * arg0);

c_fn static void * aria_128_cbc_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 54);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 128, 128, 128, 2, 0, ossl_prov_cipher_hw_aria_cbc(128), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria128cbc_functions[17] = {
  { 1, (void (*)(void))aria_128_cbc_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_block_update }, { 5, (void (*)(void))ossl_cipher_generic_block_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_128_cbc_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_256_ofb_get_params(OSSL_PARAM * arg0);

c_fn static int aria_256_ofb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 4, 0, 256, 8, 128);
}

c_proto static void * aria_256_ofb_newctx(void * arg0);

c_fn static void * aria_256_ofb_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 56);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 256, 8, 128, 4, 0, ossl_prov_cipher_hw_aria_ofb128(256), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria256ofb_functions[17] = {
  { 1, (void (*)(void))aria_256_ofb_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_256_ofb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_192_ofb_get_params(OSSL_PARAM * arg0);

c_fn static int aria_192_ofb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 4, 0, 192, 8, 128);
}

c_proto static void * aria_192_ofb_newctx(void * arg0);

c_fn static void * aria_192_ofb_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 58);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 192, 8, 128, 4, 0, ossl_prov_cipher_hw_aria_ofb128(192), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria192ofb_functions[17] = {
  { 1, (void (*)(void))aria_192_ofb_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_192_ofb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_128_ofb_get_params(OSSL_PARAM * arg0);

c_fn static int aria_128_ofb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 4, 0, 128, 8, 128);
}

c_proto static void * aria_128_ofb_newctx(void * arg0);

c_fn static void * aria_128_ofb_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 60);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 128, 8, 128, 4, 0, ossl_prov_cipher_hw_aria_ofb128(128), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria128ofb_functions[17] = {
  { 1, (void (*)(void))aria_128_ofb_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_128_ofb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_256_cfb_get_params(OSSL_PARAM * arg0);

c_fn static int aria_256_cfb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 256, 8, 128);
}

c_proto static void * aria_256_cfb_newctx(void * arg0);

c_fn static void * aria_256_cfb_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 62);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 256, 8, 128, 3, 0, ossl_prov_cipher_hw_aria_cfb128(256), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria256cfb_functions[17] = {
  { 1, (void (*)(void))aria_256_cfb_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_256_cfb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_192_cfb_get_params(OSSL_PARAM * arg0);

c_fn static int aria_192_cfb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 192, 8, 128);
}

c_proto static void * aria_192_cfb_newctx(void * arg0);

c_fn static void * aria_192_cfb_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 64);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 192, 8, 128, 3, 0, ossl_prov_cipher_hw_aria_cfb128(192), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria192cfb_functions[17] = {
  { 1, (void (*)(void))aria_192_cfb_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_192_cfb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_128_cfb_get_params(OSSL_PARAM * arg0);

c_fn static int aria_128_cfb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 128, 8, 128);
}

c_proto static void * aria_128_cfb_newctx(void * arg0);

c_fn static void * aria_128_cfb_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 66);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 128, 8, 128, 3, 0, ossl_prov_cipher_hw_aria_cfb128(128), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria128cfb_functions[17] = {
  { 1, (void (*)(void))aria_128_cfb_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_128_cfb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_256_cfb1_get_params(OSSL_PARAM * arg0);

c_fn static int aria_256_cfb1_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 256, 8, 128);
}

c_proto static void * aria_256_cfb1_newctx(void * arg0);

c_fn static void * aria_256_cfb1_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 68);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 256, 8, 128, 3, 0, ossl_prov_cipher_hw_aria_cfb1(256), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria256cfb1_functions[17] = {
  { 1, (void (*)(void))aria_256_cfb1_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_256_cfb1_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_192_cfb1_get_params(OSSL_PARAM * arg0);

c_fn static int aria_192_cfb1_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 192, 8, 128);
}

c_proto static void * aria_192_cfb1_newctx(void * arg0);

c_fn static void * aria_192_cfb1_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 70);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 192, 8, 128, 3, 0, ossl_prov_cipher_hw_aria_cfb1(192), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria192cfb1_functions[17] = {
  { 1, (void (*)(void))aria_192_cfb1_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_192_cfb1_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_128_cfb1_get_params(OSSL_PARAM * arg0);

c_fn static int aria_128_cfb1_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 128, 8, 128);
}

c_proto static void * aria_128_cfb1_newctx(void * arg0);

c_fn static void * aria_128_cfb1_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 72);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 128, 8, 128, 3, 0, ossl_prov_cipher_hw_aria_cfb1(128), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria128cfb1_functions[17] = {
  { 1, (void (*)(void))aria_128_cfb1_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_128_cfb1_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_256_cfb8_get_params(OSSL_PARAM * arg0);

c_fn static int aria_256_cfb8_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 256, 8, 128);
}

c_proto static void * aria_256_cfb8_newctx(void * arg0);

c_fn static void * aria_256_cfb8_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 74);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 256, 8, 128, 3, 0, ossl_prov_cipher_hw_aria_cfb8(256), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria256cfb8_functions[17] = {
  { 1, (void (*)(void))aria_256_cfb8_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_256_cfb8_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_192_cfb8_get_params(OSSL_PARAM * arg0);

c_fn static int aria_192_cfb8_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 192, 8, 128);
}

c_proto static void * aria_192_cfb8_newctx(void * arg0);

c_fn static void * aria_192_cfb8_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 76);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 192, 8, 128, 3, 0, ossl_prov_cipher_hw_aria_cfb8(192), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria192cfb8_functions[17] = {
  { 1, (void (*)(void))aria_192_cfb8_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_192_cfb8_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_128_cfb8_get_params(OSSL_PARAM * arg0);

c_fn static int aria_128_cfb8_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 128, 8, 128);
}

c_proto static void * aria_128_cfb8_newctx(void * arg0);

c_fn static void * aria_128_cfb8_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 78);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 128, 8, 128, 3, 0, ossl_prov_cipher_hw_aria_cfb8(128), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria128cfb8_functions[17] = {
  { 1, (void (*)(void))aria_128_cfb8_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_128_cfb8_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_256_ctr_get_params(OSSL_PARAM * arg0);

c_fn static int aria_256_ctr_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 5, 0, 256, 8, 128);
}

c_proto static void * aria_256_ctr_newctx(void * arg0);

c_fn static void * aria_256_ctr_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 80);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 256, 8, 128, 5, 0, ossl_prov_cipher_hw_aria_ctr(256), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria256ctr_functions[17] = {
  { 1, (void (*)(void))aria_256_ctr_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_256_ctr_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_192_ctr_get_params(OSSL_PARAM * arg0);

c_fn static int aria_192_ctr_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 5, 0, 192, 8, 128);
}

c_proto static void * aria_192_ctr_newctx(void * arg0);

c_fn static void * aria_192_ctr_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 82);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 192, 8, 128, 5, 0, ossl_prov_cipher_hw_aria_ctr(192), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria192ctr_functions[17] = {
  { 1, (void (*)(void))aria_192_ctr_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_192_ctr_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int aria_128_ctr_get_params(OSSL_PARAM * arg0);

c_fn static int aria_128_ctr_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 5, 0, 128, 8, 128);
}

c_proto static void * aria_128_ctr_newctx(void * arg0);

c_fn static void * aria_128_ctr_newctx(void * provctx) {
  PROV_ARIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aria.c", 84);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 128, 8, 128, 5, 0, ossl_prov_cipher_hw_aria_ctr(128), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_aria128ctr_functions[17] = {
  { 1, (void (*)(void))aria_128_ctr_newctx }, { 7, (void (*)(void))aria_freectx }, { 8, (void (*)(void))aria_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aria_128_ctr_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAria
