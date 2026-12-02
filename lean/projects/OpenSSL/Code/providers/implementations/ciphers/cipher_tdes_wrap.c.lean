import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherTdesWrap

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_tdes_wrap.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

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

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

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

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto void BUF_reverse(unsigned char * out, const unsigned char * in, size_t siz);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_proto int ossl_cipher_generic_stream_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto int ossl_cipher_generic_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto const OSSL_PARAM * ossl_cipher_generic_gettable_params(void * arg0);

c_proto const OSSL_PARAM * ossl_cipher_generic_settable_ctx_params(void * arg0, void * arg1);

c_proto int ossl_cipher_generic_get_params(OSSL_PARAM * params, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits);

c_proto void * ossl_tdes_newctx(void * provctx, int mode, size_t kbits, size_t blkbits, size_t ivbits, uint64_t flags, const PROV_CIPHER_HW * hw);

c_proto void ossl_tdes_freectx(void * arg0);

c_proto int ossl_tdes_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto int ossl_tdes_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto int ossl_tdes_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto const OSSL_PARAM * ossl_tdes_gettable_ctx_params(void * arg0, void * arg1);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_wrap_cbc(void);

c_proto unsigned char * ossl_sha1(const unsigned char * d, size_t n, unsigned char * md);

c_proto int ossl_prov_is_running(void);

c_proto static int tdes_wrap_update(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int tdes_wrap_cipher(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_global static const unsigned char wrap_iv[8] = { 74, 221, 162, 44, 121, 232, 33, 5 };

c_fn static int des_ede3_unwrap(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t inl) {
  unsigned char icv[8];
  unsigned char iv[8];
  unsigned char sha1tmp[20];
  int rv = -1;
  if (inl < 24)
    return -1;
  if (out == ((void *)0))
    return (int)(inl - 16);
  memcpy(ctx->iv, wrap_iv, 8);
  ctx->hw->cipher(ctx, icv, in, 8);
  if (out == in) {
    memmove(out, out + 8, inl - 8);
    in -= 8;
  }
  ctx->hw->cipher(ctx, out, in + 8, inl - 16);
  ctx->hw->cipher(ctx, iv, in + inl - 8, 8);
  BUF_reverse(icv, ((void *)0), 8);
  BUF_reverse(out, ((void *)0), inl - 16);
  BUF_reverse(ctx->iv, iv, 8);
  ctx->hw->cipher(ctx, out, out, inl - 16);
  ctx->hw->cipher(ctx, icv, icv, 8);
  if (ossl_sha1(out, inl - 16, sha1tmp) && CRYPTO_memcmp(sha1tmp, icv, 8) == 0)
    rv = (int)(inl - 16);
  OPENSSL_cleanse(icv, 8);
  OPENSSL_cleanse(sha1tmp, 20);
  OPENSSL_cleanse(iv, 8);
  OPENSSL_cleanse(ctx->iv, (sizeof((ctx->iv))));
  if (rv == -1)
    OPENSSL_cleanse(out, inl - 16);
  return rv;
}

c_fn static int des_ede3_wrap(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t inl) {
  unsigned char sha1tmp[20];
  size_t ivlen = 8;
  size_t icvlen = 8;
  size_t len = inl + ivlen + icvlen;
  if (len > 2147483647)
    return 0;
  if (out == ((void *)0))
    return (int)len;
  memmove(out + ivlen, in, inl);
  if (!ossl_sha1(in, inl, sha1tmp))
    return 0;
  memcpy(out + inl + ivlen, sha1tmp, icvlen);
  OPENSSL_cleanse(sha1tmp, 20);
  if (RAND_bytes_ex(ctx->libctx, ctx->iv, ivlen, 0) <= 0)
    return 0;
  memcpy(out, ctx->iv, ivlen);
  ctx->hw->cipher(ctx, out + ivlen, out + ivlen, inl + ivlen);
  BUF_reverse(out, ((void *)0), len);
  memcpy(ctx->iv, wrap_iv, ivlen);
  ctx->hw->cipher(ctx, out, out, len);
  return (int)len;
}

c_fn static int tdes_wrap_cipher_internal(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t inl) {
  if (inl >= ((size_t)1 << 30) || inl % 8)
    return -1;
  if (ctx->enc)
    return des_ede3_wrap(ctx, out, in, inl);
  else
    return des_ede3_unwrap(ctx, out, in, inl);
}

c_fn static int tdes_wrap_cipher(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  int ret;
  *outl = 0;
  if (!ossl_prov_is_running())
    return 0;
  if (outsize < inl) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_tdes_wrap.c", 140, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  ret = tdes_wrap_cipher_internal(ctx, out, in, inl);
  if (ret <= 0)
    return 0;
  *outl = ret;
  return 1;
}

c_fn static int tdes_wrap_update(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  *outl = 0;
  if (inl == 0)
    return 1;
  if (outsize < inl) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_tdes_wrap.c", 160, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (!tdes_wrap_cipher(vctx, out, outl, outsize, in, inl)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_tdes_wrap.c", 165, __func__), ERR_set_error)((57), (102), ((void *)0));
    return 0;
  }
  return 1;
}

c_proto static void * tdes_wrap_newctx(void * arg0);

c_fn static void * tdes_wrap_newctx(void * provctx) {
  return ossl_tdes_newctx(provctx, 65538, 64 * 3, 64, 0, 2 | 16, ossl_prov_cipher_hw_tdes_wrap_cbc());
}

c_proto static int tdes_wrap_get_params(OSSL_PARAM * arg0);

c_fn static int tdes_wrap_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65538, 2 | 16, 64 * 3, 64, 0);
}

c_global const OSSL_DISPATCH ossl_tdes_wrap_cbc_functions[14] = {
  { 2, (void (*)(void))ossl_tdes_einit }, { 3, (void (*)(void))ossl_tdes_dinit }, { 6, (void (*)(void))tdes_wrap_cipher }, { 1, (void (*)(void))tdes_wrap_newctx }, { 7, (void (*)(void))ossl_tdes_freectx }, { 4, (void (*)(void))tdes_wrap_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 9, (void (*)(void))tdes_wrap_get_params },
  { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_tdes_get_ctx_params }, { 13, (void (*)(void))ossl_tdes_gettable_ctx_params }, { 11, (void (*)(void))ossl_cipher_generic_set_ctx_params }, { 14, (void (*)(void))ossl_cipher_generic_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherTdesWrap
