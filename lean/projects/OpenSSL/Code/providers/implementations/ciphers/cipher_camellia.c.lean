import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherCamellia

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_camellia.c"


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

c_proto int ossl_cipher_cbc_cts_block_update(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto int ossl_cipher_cbc_cts_block_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto int ossl_cipher_cbc_cts_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto int ossl_cipher_cbc_cts_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto const OSSL_PARAM * ossl_cipher_cbc_cts_gettable_ctx_params(void * arg0, void * arg1);

c_proto const OSSL_PARAM * ossl_cipher_cbc_cts_settable_ctx_params(void * arg0, void * arg1);

c_typedef unsigned int KEY_TABLE_TYPE[68];

c_struct camellia_key_st {
  union {
    double d;
    KEY_TABLE_TYPE rd_key;
  } u;
  int grand_rounds;
};

c_typedef struct camellia_key_st CAMELLIA_KEY;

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

c_struct prov_camellia_ctx_st {
  PROV_CIPHER_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    CAMELLIA_KEY ks;
  } ks;
};

c_typedef struct prov_camellia_ctx_st PROV_CAMELLIA_CTX;

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_camellia_ecb(size_t keybits);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_camellia_cbc(size_t keybits);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_camellia_ofb128(size_t keybits);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_camellia_cfb128(size_t keybits);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_camellia_cfb1(size_t keybits);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_camellia_cfb8(size_t keybits);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_camellia_ctr(size_t keybits);

c_proto int ossl_prov_is_running(void);

c_proto static void camellia_freectx(void * arg0);

c_proto static void * camellia_dupctx(void * arg0);

c_proto static int camellia_cbc_cts_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static int camellia_cbc_cts_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_fn static void camellia_freectx(void * vctx) {
  PROV_CAMELLIA_CTX * ctx = (PROV_CAMELLIA_CTX *)vctx;
  ossl_cipher_generic_reset_ctx((PROV_CIPHER_CTX *)vctx);
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 33);
}

c_fn static void * camellia_dupctx(void * ctx) {
  PROV_CAMELLIA_CTX * in = (PROV_CAMELLIA_CTX *)ctx;
  PROV_CAMELLIA_CTX * ret;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ret = CRYPTO_malloc((sizeof((*ret))), "providers/implementations/ciphers/cipher_camellia.c", 44);
  if (ret == ((void *)0))
    return ((void *)0);
  in->base.hw->copyctx(&ret->base, &in->base);
  return ret;
}

c_fn static int camellia_cbc_cts_einit(void * ctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  if (!ossl_cipher_generic_einit(ctx, key, keylen, iv, ivlen, ((void *)0)))
    return 0;
  return ossl_cipher_cbc_cts_set_ctx_params(ctx, params);
}

c_fn static int camellia_cbc_cts_dinit(void * ctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  if (!ossl_cipher_generic_dinit(ctx, key, keylen, iv, ivlen, ((void *)0)))
    return 0;
  return ossl_cipher_cbc_cts_set_ctx_params(ctx, params);
}

c_proto static int camellia_256_ecb_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_256_ecb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 1, 0, 256, 128, 0);
}

c_proto static void * camellia_256_ecb_newctx(void * arg0);

c_fn static void * camellia_256_ecb_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 71);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 256, 128, 0, 1, 0, ossl_prov_cipher_hw_camellia_ecb(256), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia256ecb_functions[17] = {
  { 1, (void (*)(void))camellia_256_ecb_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_block_update }, { 5, (void (*)(void))ossl_cipher_generic_block_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_256_ecb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_192_ecb_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_192_ecb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 1, 0, 192, 128, 0);
}

c_proto static void * camellia_192_ecb_newctx(void * arg0);

c_fn static void * camellia_192_ecb_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 73);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 192, 128, 0, 1, 0, ossl_prov_cipher_hw_camellia_ecb(192), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia192ecb_functions[17] = {
  { 1, (void (*)(void))camellia_192_ecb_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_block_update }, { 5, (void (*)(void))ossl_cipher_generic_block_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_192_ecb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_128_ecb_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_128_ecb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 1, 0, 128, 128, 0);
}

c_proto static void * camellia_128_ecb_newctx(void * arg0);

c_fn static void * camellia_128_ecb_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 75);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 128, 128, 0, 1, 0, ossl_prov_cipher_hw_camellia_ecb(128), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia128ecb_functions[17] = {
  { 1, (void (*)(void))camellia_128_ecb_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_block_update }, { 5, (void (*)(void))ossl_cipher_generic_block_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_128_ecb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_256_cbc_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_256_cbc_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 2, 0, 256, 128, 128);
}

c_proto static void * camellia_256_cbc_newctx(void * arg0);

c_fn static void * camellia_256_cbc_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 77);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 256, 128, 128, 2, 0, ossl_prov_cipher_hw_camellia_cbc(256), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia256cbc_functions[17] = {
  { 1, (void (*)(void))camellia_256_cbc_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_block_update }, { 5, (void (*)(void))ossl_cipher_generic_block_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_256_cbc_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_192_cbc_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_192_cbc_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 2, 0, 192, 128, 128);
}

c_proto static void * camellia_192_cbc_newctx(void * arg0);

c_fn static void * camellia_192_cbc_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 79);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 192, 128, 128, 2, 0, ossl_prov_cipher_hw_camellia_cbc(192), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia192cbc_functions[17] = {
  { 1, (void (*)(void))camellia_192_cbc_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_block_update }, { 5, (void (*)(void))ossl_cipher_generic_block_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_192_cbc_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_128_cbc_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_128_cbc_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 2, 0, 128, 128, 128);
}

c_proto static void * camellia_128_cbc_newctx(void * arg0);

c_fn static void * camellia_128_cbc_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 81);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 128, 128, 128, 2, 0, ossl_prov_cipher_hw_camellia_cbc(128), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia128cbc_functions[17] = {
  { 1, (void (*)(void))camellia_128_cbc_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_block_update }, { 5, (void (*)(void))ossl_cipher_generic_block_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_128_cbc_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_256_ofb_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_256_ofb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 4, 0, 256, 8, 128);
}

c_proto static void * camellia_256_ofb_newctx(void * arg0);

c_fn static void * camellia_256_ofb_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 83);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 256, 8, 128, 4, 0, ossl_prov_cipher_hw_camellia_ofb128(256), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia256ofb_functions[17] = {
  { 1, (void (*)(void))camellia_256_ofb_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_256_ofb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_192_ofb_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_192_ofb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 4, 0, 192, 8, 128);
}

c_proto static void * camellia_192_ofb_newctx(void * arg0);

c_fn static void * camellia_192_ofb_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 85);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 192, 8, 128, 4, 0, ossl_prov_cipher_hw_camellia_ofb128(192), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia192ofb_functions[17] = {
  { 1, (void (*)(void))camellia_192_ofb_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_192_ofb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_128_ofb_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_128_ofb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 4, 0, 128, 8, 128);
}

c_proto static void * camellia_128_ofb_newctx(void * arg0);

c_fn static void * camellia_128_ofb_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 87);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 128, 8, 128, 4, 0, ossl_prov_cipher_hw_camellia_ofb128(128), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia128ofb_functions[17] = {
  { 1, (void (*)(void))camellia_128_ofb_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_128_ofb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_256_cfb_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_256_cfb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 256, 8, 128);
}

c_proto static void * camellia_256_cfb_newctx(void * arg0);

c_fn static void * camellia_256_cfb_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 89);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 256, 8, 128, 3, 0, ossl_prov_cipher_hw_camellia_cfb128(256), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia256cfb_functions[17] = {
  { 1, (void (*)(void))camellia_256_cfb_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_256_cfb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_192_cfb_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_192_cfb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 192, 8, 128);
}

c_proto static void * camellia_192_cfb_newctx(void * arg0);

c_fn static void * camellia_192_cfb_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 91);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 192, 8, 128, 3, 0, ossl_prov_cipher_hw_camellia_cfb128(192), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia192cfb_functions[17] = {
  { 1, (void (*)(void))camellia_192_cfb_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_192_cfb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_128_cfb_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_128_cfb_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 128, 8, 128);
}

c_proto static void * camellia_128_cfb_newctx(void * arg0);

c_fn static void * camellia_128_cfb_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 93);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 128, 8, 128, 3, 0, ossl_prov_cipher_hw_camellia_cfb128(128), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia128cfb_functions[17] = {
  { 1, (void (*)(void))camellia_128_cfb_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_128_cfb_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_256_cfb1_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_256_cfb1_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 256, 8, 128);
}

c_proto static void * camellia_256_cfb1_newctx(void * arg0);

c_fn static void * camellia_256_cfb1_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 95);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 256, 8, 128, 3, 0, ossl_prov_cipher_hw_camellia_cfb1(256), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia256cfb1_functions[17] = {
  { 1, (void (*)(void))camellia_256_cfb1_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_256_cfb1_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_192_cfb1_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_192_cfb1_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 192, 8, 128);
}

c_proto static void * camellia_192_cfb1_newctx(void * arg0);

c_fn static void * camellia_192_cfb1_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 97);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 192, 8, 128, 3, 0, ossl_prov_cipher_hw_camellia_cfb1(192), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia192cfb1_functions[17] = {
  { 1, (void (*)(void))camellia_192_cfb1_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_192_cfb1_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_128_cfb1_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_128_cfb1_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 128, 8, 128);
}

c_proto static void * camellia_128_cfb1_newctx(void * arg0);

c_fn static void * camellia_128_cfb1_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 99);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 128, 8, 128, 3, 0, ossl_prov_cipher_hw_camellia_cfb1(128), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia128cfb1_functions[17] = {
  { 1, (void (*)(void))camellia_128_cfb1_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_128_cfb1_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_256_cfb8_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_256_cfb8_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 256, 8, 128);
}

c_proto static void * camellia_256_cfb8_newctx(void * arg0);

c_fn static void * camellia_256_cfb8_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 101);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 256, 8, 128, 3, 0, ossl_prov_cipher_hw_camellia_cfb8(256), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia256cfb8_functions[17] = {
  { 1, (void (*)(void))camellia_256_cfb8_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_256_cfb8_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_192_cfb8_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_192_cfb8_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 192, 8, 128);
}

c_proto static void * camellia_192_cfb8_newctx(void * arg0);

c_fn static void * camellia_192_cfb8_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 103);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 192, 8, 128, 3, 0, ossl_prov_cipher_hw_camellia_cfb8(192), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia192cfb8_functions[17] = {
  { 1, (void (*)(void))camellia_192_cfb8_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_192_cfb8_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_128_cfb8_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_128_cfb8_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 3, 0, 128, 8, 128);
}

c_proto static void * camellia_128_cfb8_newctx(void * arg0);

c_fn static void * camellia_128_cfb8_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 105);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 128, 8, 128, 3, 0, ossl_prov_cipher_hw_camellia_cfb8(128), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia128cfb8_functions[17] = {
  { 1, (void (*)(void))camellia_128_cfb8_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_128_cfb8_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_256_ctr_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_256_ctr_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 5, 0, 256, 8, 128);
}

c_proto static void * camellia_256_ctr_newctx(void * arg0);

c_fn static void * camellia_256_ctr_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 107);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 256, 8, 128, 5, 0, ossl_prov_cipher_hw_camellia_ctr(256), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia256ctr_functions[17] = {
  { 1, (void (*)(void))camellia_256_ctr_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_256_ctr_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_192_ctr_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_192_ctr_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 5, 0, 192, 8, 128);
}

c_proto static void * camellia_192_ctr_newctx(void * arg0);

c_fn static void * camellia_192_ctr_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 109);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 192, 8, 128, 5, 0, ossl_prov_cipher_hw_camellia_ctr(192), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia192ctr_functions[17] = {
  { 1, (void (*)(void))camellia_192_ctr_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_192_ctr_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_proto static int camellia_128_ctr_get_params(OSSL_PARAM * arg0);

c_fn static int camellia_128_ctr_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 5, 0, 128, 8, 128);
}

c_proto static void * camellia_128_ctr_newctx(void * arg0);

c_fn static void * camellia_128_ctr_newctx(void * provctx) {
  PROV_CAMELLIA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_camellia.c", 111);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(ctx, 128, 8, 128, 5, 0, ossl_prov_cipher_hw_camellia_ctr(128), provctx);
  }
  return ctx;
}

c_global const OSSL_DISPATCH ossl_camellia128ctr_functions[17] = {
  { 1, (void (*)(void))camellia_128_ctr_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))ossl_cipher_generic_einit }, { 3, (void (*)(void))ossl_cipher_generic_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_128_ctr_get_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 19, (void (*)(void))ossl_cipher_generic_skey_einit }, { 20, (void (*)(void))ossl_cipher_generic_skey_dinit },
  { 0, ((void *)0) }
};

c_fn static int camellia_cts_256_cbc_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 2, 4, 256, 128, 128);
}

c_global const OSSL_DISPATCH ossl_camellia256cbc_cts_functions[15] = {
  { 1, (void (*)(void))camellia_256_cbc_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))camellia_cbc_cts_einit }, { 3, (void (*)(void))camellia_cbc_cts_dinit }, { 4, (void (*)(void))ossl_cipher_cbc_cts_block_update }, { 5, (void (*)(void))ossl_cipher_cbc_cts_block_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_cts_256_cbc_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_cipher_cbc_cts_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_cbc_cts_set_ctx_params }, { 13, (void (*)(void))ossl_cipher_cbc_cts_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_cbc_cts_settable_ctx_params }, { 0, ((void *)0) }
};

c_fn static int camellia_cts_192_cbc_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 2, 4, 192, 128, 128);
}

c_global const OSSL_DISPATCH ossl_camellia192cbc_cts_functions[15] = {
  { 1, (void (*)(void))camellia_192_cbc_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))camellia_cbc_cts_einit }, { 3, (void (*)(void))camellia_cbc_cts_dinit }, { 4, (void (*)(void))ossl_cipher_cbc_cts_block_update }, { 5, (void (*)(void))ossl_cipher_cbc_cts_block_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_cts_192_cbc_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_cipher_cbc_cts_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_cbc_cts_set_ctx_params }, { 13, (void (*)(void))ossl_cipher_cbc_cts_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_cbc_cts_settable_ctx_params }, { 0, ((void *)0) }
};

c_fn static int camellia_cts_128_cbc_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 2, 4, 128, 128, 128);
}

c_global const OSSL_DISPATCH ossl_camellia128cbc_cts_functions[15] = {
  { 1, (void (*)(void))camellia_128_cbc_newctx }, { 7, (void (*)(void))camellia_freectx }, { 8, (void (*)(void))camellia_dupctx }, { 2, (void (*)(void))camellia_cbc_cts_einit }, { 3, (void (*)(void))camellia_cbc_cts_dinit }, { 4, (void (*)(void))ossl_cipher_cbc_cts_block_update }, { 5, (void (*)(void))ossl_cipher_cbc_cts_block_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))camellia_cts_128_cbc_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_cipher_cbc_cts_get_ctx_params }, { 11, (void (*)(void))ossl_cipher_cbc_cts_set_ctx_params }, { 13, (void (*)(void))ossl_cipher_cbc_cts_gettable_ctx_params }, { 14, (void (*)(void))ossl_cipher_cbc_cts_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherCamellia
