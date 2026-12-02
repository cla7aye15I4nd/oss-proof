import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAriaHw

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aria_hw.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

c_typedef __uintmax_t uintmax_t;

c_typedef unsigned long size_t;

c_typedef uintmax_t ossl_uintmax_t;

c_typedef union {
  unsigned char c[16];
  unsigned int u[4];
} ARIA_u128;

c_struct aria_key_st {
  ARIA_u128 rd_key[17];
  unsigned int rounds;
};

c_typedef struct aria_key_st ARIA_KEY;

c_proto int ossl_aria_set_encrypt_key(const unsigned char * userKey, const int bits, ARIA_KEY * key);

c_proto int ossl_aria_set_decrypt_key(const unsigned char * userKey, const int bits, ARIA_KEY * key);

c_proto void ossl_aria_encrypt(const unsigned char * in, unsigned char * out, const ARIA_KEY * key);

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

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

c_proto int ossl_cipher_hw_generic_ecb(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_generic_cfb1(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_generic_ctr(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_chunked_cbc(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_chunked_cfb8(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_chunked_cfb128(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_chunked_ofb128(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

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

c_fn static int cipher_hw_aria_initkey(PROV_CIPHER_CTX * dat, const unsigned char * key, size_t keylen) {
  int ret;
  int mode = dat->mode;
  PROV_ARIA_CTX * adat = (PROV_ARIA_CTX *)dat;
  ARIA_KEY * ks = &adat->ks.ks;
  if (dat->enc || (mode != 1 && mode != 2))
    ret = ossl_aria_set_encrypt_key(key, (int)(keylen * 8), ks);
  else
    ret = ossl_aria_set_decrypt_key(key, (int)(keylen * 8), ks);
  if (ret < 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aria_hw.c", 25, __func__), ERR_set_error)((57), (101), ((void *)0));
    return 0;
  }
  dat->ks = ks;
  dat->block = (block128_f)ossl_aria_encrypt;
  return 1;
}

c_fn static void cipher_hw_aria_copyctx(PROV_CIPHER_CTX * dst, const PROV_CIPHER_CTX * src) {
  PROV_ARIA_CTX * sctx = (PROV_ARIA_CTX *)src;
  PROV_ARIA_CTX * dctx = (PROV_ARIA_CTX *)dst;
  *dctx = *sctx;
  dst->ks = &dctx->ks.ks;
}

c_global static const PROV_CIPHER_HW aria_cbc = { cipher_hw_aria_initkey, ossl_cipher_hw_chunked_cbc, cipher_hw_aria_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aria_cbc(size_t keybits) {
  return &aria_cbc;
}

c_global static const PROV_CIPHER_HW aria_ecb = { cipher_hw_aria_initkey, ossl_cipher_hw_generic_ecb, cipher_hw_aria_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aria_ecb(size_t keybits) {
  return &aria_ecb;
}

c_global static const PROV_CIPHER_HW aria_ofb128 = { cipher_hw_aria_initkey, ossl_cipher_hw_chunked_ofb128, cipher_hw_aria_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aria_ofb128(size_t keybits) {
  return &aria_ofb128;
}

c_global static const PROV_CIPHER_HW aria_cfb128 = { cipher_hw_aria_initkey, ossl_cipher_hw_chunked_cfb128, cipher_hw_aria_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aria_cfb128(size_t keybits) {
  return &aria_cfb128;
}

c_global static const PROV_CIPHER_HW aria_cfb1 = { cipher_hw_aria_initkey, ossl_cipher_hw_generic_cfb1, cipher_hw_aria_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aria_cfb1(size_t keybits) {
  return &aria_cfb1;
}

c_global static const PROV_CIPHER_HW aria_cfb8 = { cipher_hw_aria_initkey, ossl_cipher_hw_chunked_cfb8, cipher_hw_aria_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aria_cfb8(size_t keybits) {
  return &aria_cfb8;
}

c_global static const PROV_CIPHER_HW aria_ctr = { cipher_hw_aria_initkey, ossl_cipher_hw_generic_ctr, cipher_hw_aria_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aria_ctr(size_t keybits) {
  return &aria_ctr;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAriaHw
