import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAesSivHw

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aes_siv_hw.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_mac_st;

c_typedef struct evp_mac_st EVP_MAC;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_CIPHER_up_ref(EVP_CIPHER * cipher);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_union siv_block_u {
  uint64_t word[2];
  unsigned char byte[16];
};

c_typedef union siv_block_u SIV_BLOCK;

c_struct siv128_context {
  SIV_BLOCK d;
  SIV_BLOCK tag;
  EVP_CIPHER_CTX * cipher_ctx;
  EVP_MAC * mac;
  EVP_MAC_CTX * mac_ctx_init;
  int final_ret;
  int crypto_ok;
};

c_typedef struct siv128_context SIV128_CONTEXT;

c_proto int ossl_siv128_init(SIV128_CONTEXT * ctx, const unsigned char * key, int klen, const EVP_CIPHER * cbc, const EVP_CIPHER * ctr, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_siv128_copy_ctx(SIV128_CONTEXT * dest, SIV128_CONTEXT * src);

c_proto int ossl_siv128_aad(SIV128_CONTEXT * ctx, const unsigned char * aad, size_t len);

c_proto int ossl_siv128_encrypt(SIV128_CONTEXT * ctx, const unsigned char * in, unsigned char * out, size_t len);

c_proto int ossl_siv128_decrypt(SIV128_CONTEXT * ctx, const unsigned char * in, unsigned char * out, size_t len);

c_proto int ossl_siv128_finish(SIV128_CONTEXT * ctx);

c_proto int ossl_siv128_set_tag(SIV128_CONTEXT * ctx, const unsigned char * tag, size_t len);

c_proto int ossl_siv128_cleanup(SIV128_CONTEXT * ctx);

c_proto int ossl_siv128_speed(SIV128_CONTEXT * ctx, int arg);

c_struct prov_cipher_hw_aes_siv_st {
  int (*initkey)(void *, const uint8_t *, size_t);
  int (*cipher)(void *, unsigned char *, const unsigned char *, size_t);
  void (*setspeed)(void *, int);
  int (*settag)(void *, const unsigned char *, size_t);
  void (*cleanup)(void *);
  int (*dupctx)(void *, void *);
};

c_typedef struct prov_cipher_hw_aes_siv_st PROV_CIPHER_HW_AES_SIV;

c_struct prov_siv_ctx_st {
  unsigned int mode;
  unsigned int enc : 1;
  size_t keylen;
  size_t taglen;
  SIV128_CONTEXT siv;
  EVP_CIPHER * ctr;
  EVP_CIPHER * cbc;
  const PROV_CIPHER_HW_AES_SIV * hw;
  OSSL_LIB_CTX * libctx;
};

c_typedef struct prov_siv_ctx_st PROV_AES_SIV_CTX;

c_proto static void aes_siv_cleanup(void * vctx);

c_fn static int aes_siv_initkey(void * vctx, const unsigned char * key, size_t keylen) {
  PROV_AES_SIV_CTX * ctx = (PROV_AES_SIV_CTX *)vctx;
  SIV128_CONTEXT * sctx = &ctx->siv;
  size_t klen = keylen / 2;
  OSSL_LIB_CTX * libctx = ctx->libctx;
  const char * propq = ((void *)0);
  if (key == ((void *)0))
    return ossl_siv128_init(sctx, ((void *)0), 0, ((void *)0), ((void *)0), libctx, propq);
  EVP_CIPHER_free(ctx->cbc);
  EVP_CIPHER_free(ctx->ctr);
  ctx->cbc = ((void *)0);
  ctx->ctr = ((void *)0);
  switch (klen) {
  case 16:
    ctx->cbc = EVP_CIPHER_fetch(libctx, "AES-128-CBC", propq);
  ctx->ctr = EVP_CIPHER_fetch(libctx, "AES-128-CTR", propq);
  break;
  case 24:
    ctx->cbc = EVP_CIPHER_fetch(libctx, "AES-192-CBC", propq);
  ctx->ctr = EVP_CIPHER_fetch(libctx, "AES-192-CTR", propq);
  break;
  case 32:
    ctx->cbc = EVP_CIPHER_fetch(libctx, "AES-256-CBC", propq);
  ctx->ctr = EVP_CIPHER_fetch(libctx, "AES-256-CTR", propq);
  break;
  default:
    break;
  }
  if (ctx->cbc == ((void *)0) || ctx->ctr == ((void *)0))
    return 0;
  return ossl_siv128_init(sctx, key, (int)klen, ctx->cbc, ctx->ctr, libctx, propq);
}

c_fn static int aes_siv_dupctx(void * in_vctx, void * out_vctx) {
  PROV_AES_SIV_CTX * in = (PROV_AES_SIV_CTX *)in_vctx;
  PROV_AES_SIV_CTX * out = (PROV_AES_SIV_CTX *)out_vctx;
  if (in->cbc != ((void *)0) && !EVP_CIPHER_up_ref(in->cbc))
    return 0;
  if (in->ctr != ((void *)0) && !EVP_CIPHER_up_ref(in->ctr)) {
    EVP_CIPHER_free(in->cbc);
    return 0;
  }
  *out = *in;
  out->siv.cipher_ctx = ((void *)0);
  out->siv.mac_ctx_init = ((void *)0);
  out->siv.mac = ((void *)0);
  if (!ossl_siv128_copy_ctx(&out->siv, &in->siv))
    return 0;
  return 1;
}

c_fn static int aes_siv_settag(void * vctx, const unsigned char * tag, size_t tagl) {
  PROV_AES_SIV_CTX * ctx = (PROV_AES_SIV_CTX *)vctx;
  SIV128_CONTEXT * sctx = &ctx->siv;
  return ossl_siv128_set_tag(sctx, tag, tagl);
}

c_fn static void aes_siv_setspeed(void * vctx, int speed) {
  PROV_AES_SIV_CTX * ctx = (PROV_AES_SIV_CTX *)vctx;
  SIV128_CONTEXT * sctx = &ctx->siv;
  ossl_siv128_speed(sctx, (int)speed);
}

c_fn static void aes_siv_cleanup(void * vctx) {
  PROV_AES_SIV_CTX * ctx = (PROV_AES_SIV_CTX *)vctx;
  SIV128_CONTEXT * sctx = &ctx->siv;
  ossl_siv128_cleanup(sctx);
  EVP_CIPHER_free(ctx->cbc);
  EVP_CIPHER_free(ctx->ctr);
}

c_fn static int aes_siv_cipher(void * vctx, unsigned char * out, const unsigned char * in, size_t len) {
  PROV_AES_SIV_CTX * ctx = (PROV_AES_SIV_CTX *)vctx;
  SIV128_CONTEXT * sctx = &ctx->siv;
  if (in == ((void *)0)) {
    if (sctx->final_ret == -1 && sctx->crypto_ok == 1) {
      if (ctx->enc)
        ossl_siv128_encrypt(sctx, ((void *)0), out, 0);
      else
        ossl_siv128_decrypt(sctx, ((void *)0), out, 0);
    }
    return ossl_siv128_finish(sctx) == 0;
  }
  if (out == ((void *)0)) {
    if (sctx->final_ret == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_siv_hw.c", 136, __func__), ERR_set_error)((57), (240), ((void *)0));
      return 0;
    }
    return ossl_siv128_aad(sctx, in, len) == 1;
  }
  if (ctx->enc)
    return ossl_siv128_encrypt(sctx, in, out, len) > 0;
  return ossl_siv128_decrypt(sctx, in, out, len) > 0;
}

c_global static const PROV_CIPHER_HW_AES_SIV aes_siv_hw = { aes_siv_initkey, aes_siv_cipher, aes_siv_setspeed, aes_siv_settag, aes_siv_cleanup, aes_siv_dupctx };

c_fn const PROV_CIPHER_HW_AES_SIV * ossl_prov_cipher_hw_aes_siv(size_t keybits) {
  return &aes_siv_hw;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAesSivHw
