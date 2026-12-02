import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherChacha20Poly1305Hw

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_chacha20_poly1305_hw.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef __uintmax_t uintmax_t;

c_typedef unsigned long size_t;

c_typedef uintmax_t ossl_uintmax_t;

c_fwd struct poly1305_context;

c_typedef struct poly1305_context POLY1305;

c_typedef void (*poly1305_blocks_f)(void *, const unsigned char *, size_t, unsigned int);

c_typedef void (*poly1305_emit_f)(void *, unsigned char *, const unsigned int *);

c_struct poly1305_context {
  double opaque[24];
  unsigned int nonce[4];
  unsigned char data[16];
  size_t num;
  struct {
    poly1305_blocks_f blocks;
    poly1305_emit_f emit;
  } func;
};

c_proto void Poly1305_Init(POLY1305 * ctx, const unsigned char * key);

c_proto void Poly1305_Update(POLY1305 * ctx, const unsigned char * inp, size_t len);

c_proto void Poly1305_Final(POLY1305 * ctx, unsigned char * mac);

c_proto void ChaCha20_ctr32(unsigned char * out, const unsigned char * inp, size_t len, const unsigned int * key, const unsigned int * counter);

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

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

c_typedef struct {
  PROV_CIPHER_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    unsigned int d[8];
  } key;
  unsigned int counter[4];
  unsigned char buf[64];
  unsigned int partial_len;
} PROV_CHACHA20_CTX;

c_proto int ossl_chacha20_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto int ossl_chacha20_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_typedef struct {
  PROV_CIPHER_CTX base;
  PROV_CHACHA20_CTX chacha;
  POLY1305 poly1305;
  unsigned int nonce[3];
  unsigned char tag[16];
  unsigned char tls_aad[16];
  struct {
    uint64_t aad;
    uint64_t text;
  } len;
  unsigned int aad : 1;
  unsigned int mac_inited : 1;
  size_t tag_len;
  size_t tls_payload_length;
  size_t tls_aad_pad_sz;
  unsigned int iv_state;
} PROV_CHACHA20_POLY1305_CTX;

c_struct prov_cipher_hw_chacha_aead_st {
  PROV_CIPHER_HW base;
  int (*aead_cipher)(PROV_CIPHER_CTX *, unsigned char *, size_t *, const unsigned char *, size_t);
  int (*initiv)(PROV_CIPHER_CTX *);
  int (*tls_init)(PROV_CIPHER_CTX *, unsigned char *, size_t);
  int (*tls_iv_set_fixed)(PROV_CIPHER_CTX *, unsigned char *, size_t);
};

c_typedef struct prov_cipher_hw_chacha_aead_st PROV_CIPHER_HW_CHACHA20_POLY1305;

c_fn static int chacha_poly1305_tls_init(PROV_CIPHER_CTX * bctx, unsigned char * aad, size_t alen) {
  unsigned int len;
  PROV_CHACHA20_POLY1305_CTX * ctx = (PROV_CHACHA20_POLY1305_CTX *)bctx;
  if (alen != 13)
    return 0;
  memcpy(ctx->tls_aad, aad, 13);
  len = aad[13 - 2] << 8 | aad[13 - 1];
  aad = ctx->tls_aad;
  if (!bctx->enc) {
    if (len < 16)
      return 0;
    len -= 16;
    aad[13 - 2] = (unsigned char)(len >> 8);
    aad[13 - 1] = (unsigned char)len;
  }
  ctx->tls_payload_length = len;
  ctx->chacha.counter[1] = ctx->nonce[0];
  ctx->chacha.counter[2] = ctx->nonce[1] ^ (((unsigned int)(aad)[0]) | ((unsigned int)(aad)[1] << 8) | ((unsigned int)(aad)[2] << 16) | ((unsigned int)(aad)[3] << 24));
  ctx->chacha.counter[3] = ctx->nonce[2] ^ (((unsigned int)(aad + 4)[0]) | ((unsigned int)(aad + 4)[1] << 8) | ((unsigned int)(aad + 4)[2] << 16) | ((unsigned int)(aad + 4)[3] << 24));
  ctx->mac_inited = 0;
  return 16;
}

c_fn static int chacha_poly1305_tls_iv_set_fixed(PROV_CIPHER_CTX * bctx, unsigned char * fixed, size_t flen) {
  PROV_CHACHA20_POLY1305_CTX * ctx = (PROV_CHACHA20_POLY1305_CTX *)bctx;
  if (flen != 12)
    return 0;
  ctx->nonce[0] = ctx->chacha.counter[1] = (((unsigned int)(fixed)[0]) | ((unsigned int)(fixed)[1] << 8) | ((unsigned int)(fixed)[2] << 16) | ((unsigned int)(fixed)[3] << 24));
  ctx->nonce[1] = ctx->chacha.counter[2] = (((unsigned int)(fixed + 4)[0]) | ((unsigned int)(fixed + 4)[1] << 8) | ((unsigned int)(fixed + 4)[2] << 16) | ((unsigned int)(fixed + 4)[3] << 24));
  ctx->nonce[2] = ctx->chacha.counter[3] = (((unsigned int)(fixed + 8)[0]) | ((unsigned int)(fixed + 8)[1] << 8) | ((unsigned int)(fixed + 8)[2] << 16) | ((unsigned int)(fixed + 8)[3] << 24));
  return 1;
}

c_fn static int chacha20_poly1305_initkey(PROV_CIPHER_CTX * bctx, const unsigned char * key, size_t keylen) {
  PROV_CHACHA20_POLY1305_CTX * ctx = (PROV_CHACHA20_POLY1305_CTX *)bctx;
  ctx->len.aad = 0;
  ctx->len.text = 0;
  ctx->aad = 0;
  ctx->mac_inited = 0;
  ctx->tls_payload_length = ((size_t)-1);
  if (bctx->enc)
    return ossl_chacha20_einit(&ctx->chacha, key, keylen, ((void *)0), 0, ((void *)0));
  else
    return ossl_chacha20_dinit(&ctx->chacha, key, keylen, ((void *)0), 0, ((void *)0));
}

c_fn static int chacha20_poly1305_initiv(PROV_CIPHER_CTX * bctx) {
  PROV_CHACHA20_POLY1305_CTX * ctx = (PROV_CHACHA20_POLY1305_CTX *)bctx;
  unsigned char tempiv[16] = { 0 };
  int ret = 1;
  size_t noncelen = 12;
  ctx->len.aad = 0;
  ctx->len.text = 0;
  ctx->aad = 0;
  ctx->mac_inited = 0;
  ctx->tls_payload_length = ((size_t)-1);
  memcpy(tempiv + 16 - noncelen, bctx->oiv, noncelen);
  if (bctx->enc)
    ret = ossl_chacha20_einit(&ctx->chacha, ((void *)0), 0, tempiv, (sizeof((tempiv))), ((void *)0));
  else
    ret = ossl_chacha20_dinit(&ctx->chacha, ((void *)0), 0, tempiv, (sizeof((tempiv))), ((void *)0));
  ctx->nonce[0] = ctx->chacha.counter[1];
  ctx->nonce[1] = ctx->chacha.counter[2];
  ctx->nonce[2] = ctx->chacha.counter[3];
  bctx->iv_set = 1;
  return ret;
}

c_proto void * xor128_encrypt_n_pad(void * out, const void * inp, void * otp, size_t len);

c_proto void * xor128_decrypt_n_pad(void * out, const void * inp, void * otp, size_t len);

c_global static const unsigned char zero[256] = { 0 };

c_fn static int chacha20_poly1305_tls_cipher(PROV_CIPHER_CTX * bctx, unsigned char * out, size_t * out_padlen, const unsigned char * in, size_t len) {
  PROV_CHACHA20_POLY1305_CTX * ctx = (PROV_CHACHA20_POLY1305_CTX *)bctx;
  POLY1305 * poly = &ctx->poly1305;
  size_t tail;
  size_t tohash_len;
  size_t buf_len;
  size_t plen = ctx->tls_payload_length;
  unsigned char * buf;
  unsigned char * tohash;
  unsigned char * ctr;
  unsigned char storage[288];
  const int ossl_is_little_endian = 1234 == 1234;
  buf = storage + ((0 - (size_t)storage) & 15);
  ctr = buf + 64;
  tohash = buf + 64 - 16;
  if (plen <= 3 * 64) {
    ctx->chacha.counter[0] = 0;
    buf_len = (plen + 2 * 64 - 1) & (0 - 64);
    ChaCha20_ctr32(buf, zero, buf_len, ctx->chacha.key.d, ctx->chacha.counter);
    Poly1305_Init(poly, buf);
    ctx->chacha.partial_len = 0;
    memcpy(tohash, ctx->tls_aad, 16);
    tohash_len = 16;
    ctx->len.aad = 13;
    ctx->len.text = plen;
    if (plen) {
      if (bctx->enc)
        ctr = xor128_encrypt_n_pad(out, in, ctr, plen);
      else
        ctr = xor128_decrypt_n_pad(out, in, ctr, plen);
      in += plen;
      out += plen;
      tohash_len = (size_t)(ctr - tohash);
    }
  } else {
    ctx->chacha.counter[0] = 0;
    ChaCha20_ctr32(buf, zero, (buf_len = 64), ctx->chacha.key.d, ctx->chacha.counter);
    Poly1305_Init(poly, buf);
    ctx->chacha.counter[0] = 1;
    ctx->chacha.partial_len = 0;
    Poly1305_Update(poly, ctx->tls_aad, 16);
    tohash = ctr;
    tohash_len = 0;
    ctx->len.aad = 13;
    ctx->len.text = plen;
    if (bctx->enc) {
      ChaCha20_ctr32(out, in, plen, ctx->chacha.key.d, ctx->chacha.counter);
      Poly1305_Update(poly, out, plen);
    } else {
      Poly1305_Update(poly, in, plen);
      ChaCha20_ctr32(out, in, plen, ctx->chacha.key.d, ctx->chacha.counter);
    }
    in += plen;
    out += plen;
    tail = (0 - plen) & (16 - 1);
    Poly1305_Update(poly, zero, tail);
  }
  if ((ossl_is_little_endian)) {
    memcpy(ctr, (unsigned char *)&ctx->len, 16);
  } else {
    ctr[0] = (unsigned char)(ctx->len.aad);
    ctr[1] = (unsigned char)(ctx->len.aad >> 8);
    ctr[2] = (unsigned char)(ctx->len.aad >> 16);
    ctr[3] = (unsigned char)(ctx->len.aad >> 24);
    ctr[4] = (unsigned char)(ctx->len.aad >> 32);
    ctr[5] = (unsigned char)(ctx->len.aad >> 40);
    ctr[6] = (unsigned char)(ctx->len.aad >> 48);
    ctr[7] = (unsigned char)(ctx->len.aad >> 56);
    ctr[8] = (unsigned char)(ctx->len.text);
    ctr[9] = (unsigned char)(ctx->len.text >> 8);
    ctr[10] = (unsigned char)(ctx->len.text >> 16);
    ctr[11] = (unsigned char)(ctx->len.text >> 24);
    ctr[12] = (unsigned char)(ctx->len.text >> 32);
    ctr[13] = (unsigned char)(ctx->len.text >> 40);
    ctr[14] = (unsigned char)(ctx->len.text >> 48);
    ctr[15] = (unsigned char)(ctx->len.text >> 56);
  }
  tohash_len += 16;
  Poly1305_Update(poly, tohash, tohash_len);
  OPENSSL_cleanse(buf, buf_len);
  Poly1305_Final(poly, bctx->enc ? ctx->tag : tohash);
  ctx->tls_payload_length = ((size_t)-1);
  if (bctx->enc) {
    memcpy(out, ctx->tag, 16);
  } else {
    if (CRYPTO_memcmp(tohash, in, 16)) {
      if (len > 16)
        memset(out - (len - 16), 0, len - 16);
      return 0;
    }
    len -= 16;
  }
  *out_padlen = len;
  return 1;
}

c_fn static int chacha20_poly1305_aead_cipher(PROV_CIPHER_CTX * bctx, unsigned char * out, size_t * outl, const unsigned char * in, size_t inl) {
  PROV_CHACHA20_POLY1305_CTX * ctx = (PROV_CHACHA20_POLY1305_CTX *)bctx;
  POLY1305 * poly = &ctx->poly1305;
  size_t rem;
  size_t plen = ctx->tls_payload_length;
  size_t olen = 0;
  int rv = 0;
  const int ossl_is_little_endian = 1234 == 1234;
  if (!ctx->mac_inited) {
    if (plen != ((size_t)-1) && out != ((void *)0)) {
      if (inl != plen + 16)
        return 0;
      return chacha20_poly1305_tls_cipher(bctx, out, outl, in, inl);
    }
    ctx->chacha.counter[0] = 0;
    ChaCha20_ctr32(ctx->chacha.buf, zero, 64, ctx->chacha.key.d, ctx->chacha.counter);
    Poly1305_Init(poly, ctx->chacha.buf);
    ctx->chacha.counter[0] = 1;
    ctx->chacha.partial_len = 0;
    ctx->len.aad = ctx->len.text = 0;
    ctx->mac_inited = 1;
    if (plen != ((size_t)-1)) {
      Poly1305_Update(poly, ctx->tls_aad, 13);
      ctx->len.aad = 13;
      ctx->aad = 1;
    }
  }
  if (in != ((void *)0)) {
    if (out == ((void *)0)) {
      if (ctx->len.text != 0) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305_hw.c", 307, __func__), ERR_set_error)((57), (240), ((void *)0));
        goto err;
      }
      Poly1305_Update(poly, in, inl);
      ctx->len.aad += inl;
      ctx->aad = 1;
      goto finish;
    } else {
      if (ctx->aad) {
        if ((rem = (size_t)ctx->len.aad % 16))
          Poly1305_Update(poly, zero, 16 - rem);
        ctx->aad = 0;
      }
      ctx->tls_payload_length = ((size_t)-1);
      if (plen == ((size_t)-1))
        plen = inl;
      else
        if (inl != plen + 16)
          goto err;
      if (bctx->enc) {
        ctx->chacha.base.hw->cipher(&ctx->chacha.base, out, in, plen);
        Poly1305_Update(poly, out, plen);
        in += plen;
        out += plen;
        ctx->len.text += plen;
      } else {
        Poly1305_Update(poly, in, plen);
        ctx->chacha.base.hw->cipher(&ctx->chacha.base, out, in, plen);
        in += plen;
        out += plen;
        ctx->len.text += plen;
      }
    }
  }
  if (in == ((void *)0) || inl != plen) {
    unsigned char temp[16];
    if (ctx->aad) {
      if ((rem = (size_t)ctx->len.aad % 16))
        Poly1305_Update(poly, zero, 16 - rem);
      ctx->aad = 0;
    }
    if ((rem = (size_t)ctx->len.text % 16))
      Poly1305_Update(poly, zero, 16 - rem);
    if ((ossl_is_little_endian)) {
      Poly1305_Update(poly, (unsigned char *)&ctx->len, 16);
    } else {
      temp[0] = (unsigned char)(ctx->len.aad);
      temp[1] = (unsigned char)(ctx->len.aad >> 8);
      temp[2] = (unsigned char)(ctx->len.aad >> 16);
      temp[3] = (unsigned char)(ctx->len.aad >> 24);
      temp[4] = (unsigned char)(ctx->len.aad >> 32);
      temp[5] = (unsigned char)(ctx->len.aad >> 40);
      temp[6] = (unsigned char)(ctx->len.aad >> 48);
      temp[7] = (unsigned char)(ctx->len.aad >> 56);
      temp[8] = (unsigned char)(ctx->len.text);
      temp[9] = (unsigned char)(ctx->len.text >> 8);
      temp[10] = (unsigned char)(ctx->len.text >> 16);
      temp[11] = (unsigned char)(ctx->len.text >> 24);
      temp[12] = (unsigned char)(ctx->len.text >> 32);
      temp[13] = (unsigned char)(ctx->len.text >> 40);
      temp[14] = (unsigned char)(ctx->len.text >> 48);
      temp[15] = (unsigned char)(ctx->len.text >> 56);
      Poly1305_Update(poly, temp, 16);
    }
    Poly1305_Final(poly, bctx->enc ? ctx->tag : temp);
    ctx->mac_inited = 0;
    if (in != ((void *)0) && inl != plen) {
      if (bctx->enc) {
        memcpy(out, ctx->tag, 16);
      } else {
        if (CRYPTO_memcmp(temp, in, 16)) {
          memset(out - plen, 0, plen);
          goto err;
        }
        inl -= 16;
      }
    } else
      if (!bctx->enc) {
        if (CRYPTO_memcmp(temp, ctx->tag, ctx->tag_len) != 0) {
          (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20_poly1305_hw.c", 395, __func__), ERR_set_error)((57), (100), ((void *)0));
          goto err;
        }
      }
  }
  finish:
  olen = inl;
  rv = 1;
  err:
  *outl = olen;
  return rv;
}

c_global static const PROV_CIPHER_HW_CHACHA20_POLY1305 chacha20poly1305_hw = { { chacha20_poly1305_initkey, ((void *)0) }, chacha20_poly1305_aead_cipher, chacha20_poly1305_initiv, chacha_poly1305_tls_init, chacha_poly1305_tls_iv_set_fixed };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_chacha20_poly1305(size_t keybits) {
  return (const PROV_CIPHER_HW *)&chacha20poly1305_hw;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherChacha20Poly1305Hw
