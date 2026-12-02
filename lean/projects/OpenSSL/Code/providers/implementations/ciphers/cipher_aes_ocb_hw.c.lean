import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAesOcbHw

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aes_ocb_hw.c"


c_typedef unsigned long size_t;

c_struct aes_key_st {
  unsigned int rd_key[60];
  int rounds;
};

c_typedef struct aes_key_st AES_KEY;

c_proto extern int AES_set_encrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto extern int AES_set_decrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto extern void AES_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto extern void AES_decrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef __uintmax_t uintmax_t;

c_typedef uintmax_t ossl_uintmax_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_global extern unsigned int OPENSSL_ia32cap_P[];

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*cbc128_f)(const unsigned char *, unsigned char *, size_t, const void *, unsigned char *, int);

c_typedef void (*ecb128_f)(const unsigned char *, unsigned char *, size_t, const void *, int);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

c_fwd struct ocb128_context;

c_typedef struct ocb128_context OCB128_CONTEXT;

c_typedef const unsigned char c2lean_arr_1[16];

c_typedef void (*ocb128_f)(const unsigned char *, unsigned char *, size_t, const void *, size_t, unsigned char *, c2lean_arr_1 *, unsigned char *);

c_proto int CRYPTO_ocb128_init(OCB128_CONTEXT * ctx, void * keyenc, void * keydec, block128_f encrypt, block128_f decrypt, ocb128_f stream);

c_proto void CRYPTO_ocb128_cleanup(OCB128_CONTEXT * ctx);

c_typedef union {
  uint64_t a[2];
  unsigned char c[16];
} OCB_BLOCK;

c_struct ocb128_context {
  block128_f encrypt;
  block128_f decrypt;
  void * keyenc;
  void * keydec;
  ocb128_f stream;
  size_t l_index;
  size_t max_l_index;
  OCB_BLOCK l_star;
  OCB_BLOCK l_dollar;
  OCB_BLOCK * l;
  struct {
    uint64_t blocks_hashed;
    uint64_t blocks_processed;
    OCB_BLOCK offset_aad;
    OCB_BLOCK sum;
    OCB_BLOCK offset;
    OCB_BLOCK checksum;
  } sess;
};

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

c_proto int vpaes_set_encrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto int vpaes_set_decrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto void vpaes_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto void vpaes_decrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto int aesni_set_encrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto int aesni_set_decrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto void aesni_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto void aesni_decrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto void aesni_ocb_encrypt(const unsigned char * in, unsigned char * out, size_t blocks, const void * key, size_t start_block_num, unsigned char * offset_i, c2lean_arr_1 *L_, unsigned char * checksum);

c_proto void aesni_ocb_decrypt(const unsigned char * in, unsigned char * out, size_t blocks, const void * key, size_t start_block_num, unsigned char * offset_i, c2lean_arr_1 *L_, unsigned char * checksum);

c_struct prov_aes_ocb_ctx_st {
  PROV_CIPHER_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    AES_KEY ks;
  } ksenc;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    AES_KEY ks;
  } ksdec;
  OCB128_CONTEXT ocb;
  unsigned int iv_state;
  unsigned int key_set : 1;
  size_t taglen;
  size_t data_buf_len;
  size_t aad_buf_len;
  unsigned char tag[16];
  unsigned char data_buf[16];
  unsigned char aad_buf[16];
};

c_typedef struct prov_aes_ocb_ctx_st PROV_AES_OCB_CTX;

c_fn static int cipher_hw_aes_ocb_generic_initkey(PROV_CIPHER_CTX * vctx, const unsigned char * key, size_t keylen) {
  PROV_AES_OCB_CTX * ctx = (PROV_AES_OCB_CTX *)vctx;
  if ((OPENSSL_ia32cap_P[1] & (1 << (41 - 32)))) {
    CRYPTO_ocb128_cleanup(&ctx->ocb);
    vpaes_set_encrypt_key(key, (int)(keylen * 8), &ctx->ksenc.ks);
    vpaes_set_decrypt_key(key, (int)(keylen * 8), &ctx->ksdec.ks);
    if (!CRYPTO_ocb128_init(&ctx->ocb, &ctx->ksenc.ks, &ctx->ksdec.ks, (block128_f)vpaes_encrypt, (block128_f)vpaes_decrypt, ctx->base.enc ? (ocb128_f)((void *)0) : (ocb128_f)((void *)0)))
      return 0;
    ctx->key_set = 1;
  } else {
    CRYPTO_ocb128_cleanup(&ctx->ocb);
    AES_set_encrypt_key(key, (int)(keylen * 8), &ctx->ksenc.ks);
    AES_set_decrypt_key(key, (int)(keylen * 8), &ctx->ksdec.ks);
    if (!CRYPTO_ocb128_init(&ctx->ocb, &ctx->ksenc.ks, &ctx->ksdec.ks, (block128_f)AES_encrypt, (block128_f)AES_decrypt, ctx->base.enc ? (ocb128_f)((void *)0) : (ocb128_f)((void *)0)))
      return 0;
    ctx->key_set = 1;
  }
  return 1;
}

c_fn static int cipher_hw_aes_ocb_aesni_initkey(PROV_CIPHER_CTX * vctx, const unsigned char * key, size_t keylen) {
  PROV_AES_OCB_CTX * ctx = (PROV_AES_OCB_CTX *)vctx;
  CRYPTO_ocb128_cleanup(&ctx->ocb);
  aesni_set_encrypt_key(key, (int)(keylen * 8), &ctx->ksenc.ks);
  aesni_set_decrypt_key(key, (int)(keylen * 8), &ctx->ksdec.ks);
  if (!CRYPTO_ocb128_init(&ctx->ocb, &ctx->ksenc.ks, &ctx->ksdec.ks, (block128_f)aesni_encrypt, (block128_f)aesni_decrypt, ctx->base.enc ? (ocb128_f)aesni_ocb_encrypt : (ocb128_f)aesni_ocb_decrypt))
    return 0;
  ctx->key_set = 1;
  return 1;
}

c_global static const PROV_CIPHER_HW aes_generic_ocb = { cipher_hw_aes_ocb_generic_initkey, ((void *)0) };

c_global static const PROV_CIPHER_HW aesni_ocb = { cipher_hw_aes_ocb_aesni_initkey, ((void *)0) };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aes_ocb(size_t keybits) {
  if ((OPENSSL_ia32cap_P[1] & (1 << (57 - 32))))
    return &aesni_ocb;
  return &aes_generic_ocb;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAesOcbHw
