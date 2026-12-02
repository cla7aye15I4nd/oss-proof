import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.DeterministicNonce

open C99

c_tu_begin sourceTU "crypto/deterministic_nonce.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct evp_kdf_st;

c_typedef struct evp_kdf_st EVP_KDF;

c_fwd struct evp_kdf_ctx_st;

c_typedef struct evp_kdf_ctx_st EVP_KDF_CTX;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_typedef unsigned long BN_ULONG;

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2binpad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_usub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_rshift(BIGNUM * r, const BIGNUM * a, int n);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_hmacdrbg_entropy;

c_global extern const char *const OSSL_KDF_PARAM_hmacdrbg_nonce;

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_proto void EVP_KDF_free(EVP_KDF * kdf);

c_proto EVP_KDF * EVP_KDF_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto EVP_KDF_CTX * EVP_KDF_CTX_new(EVP_KDF * kdf);

c_proto void EVP_KDF_CTX_free(EVP_KDF_CTX * ctx);

c_proto int EVP_KDF_derive(EVP_KDF_CTX * ctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto int EVP_KDF_CTX_set_params(EVP_KDF_CTX * ctx, const OSSL_PARAM * params);

c_proto int bn_rshift_fixed_top(BIGNUM * r, const BIGNUM * a, int n);

c_proto int ossl_bn_mask_bits_fixed_top(BIGNUM * a, int n);

c_proto int ossl_bn_is_word_fixed_top(const BIGNUM * a, const BN_ULONG w);

c_fn static int bits2int(BIGNUM * out, int qlen_bits, const unsigned char * in, size_t inlen) {
  int blen_bits = (int)(inlen * 8);
  int shift;
  if (BN_bin2bn(in, (int)inlen, out) == ((void *)0))
    return 0;
  shift = blen_bits - qlen_bits;
  if (shift > 0)
    return BN_rshift(out, out, shift);
  return 1;
}

c_fn static int bits2int_consttime(BIGNUM * out, int qlen_bits, const unsigned char * in, size_t inlen) {
  int blen_bits = (int)((inlen - (sizeof(BN_ULONG))) * 8);
  int shift;
  if (BN_bin2bn(in, (int)inlen, out) == ((void *)0))
    return 0;
  BN_set_flags(out, 4);
  ossl_bn_mask_bits_fixed_top(out, blen_bits);
  shift = blen_bits - qlen_bits;
  if (shift > 0)
    return bn_rshift_fixed_top(out, out, shift);
  return 1;
}

c_fn static int int2octets(unsigned char * out, const BIGNUM * num, int rlen) {
  return BN_bn2binpad(num, out, rlen) >= 0;
}

c_fn static int bits2octets(unsigned char * out, const BIGNUM * q, int qlen_bits, int rlen, const unsigned char * in, size_t inlen) {
  int ret = 0;
  BIGNUM * z = BN_new();
  if (z == ((void *)0) || !bits2int(z, qlen_bits, in, inlen))
    goto err;
  if (BN_cmp(z, q) >= 0 && !BN_usub(z, z, q))
    goto err;
  ret = int2octets(out, z, rlen);
  err:
  BN_free(z);
  return ret;
}

c_fn static EVP_KDF_CTX * kdf_setup(const char * digestname, const unsigned char * entropy, size_t entropylen, const unsigned char * nonce, size_t noncelen, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_KDF_CTX * ctx = ((void *)0);
  EVP_KDF * kdf = ((void *)0);
  OSSL_PARAM params[5];
  OSSL_PARAM * p;
  kdf = EVP_KDF_fetch(libctx, "HMAC-DRBG-KDF", propq);
  ctx = EVP_KDF_CTX_new(kdf);
  EVP_KDF_free(kdf);
  if (ctx == ((void *)0))
    goto err;
  p = params;
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_digest, (char *)digestname, 0);
  if (propq != ((void *)0))
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_properties, (char *)propq, 0);
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_hmacdrbg_entropy, (void *)entropy, entropylen);
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_hmacdrbg_nonce, (void *)nonce, noncelen);
  *p = OSSL_PARAM_construct_end();
  if (EVP_KDF_CTX_set_params(ctx, params) <= 0)
    goto err;
  return ctx;
  err:
  EVP_KDF_CTX_free(ctx);
  return ((void *)0);
}

c_fn int ossl_gen_deterministic_nonce_rfc6979(BIGNUM * out, const BIGNUM * q, const BIGNUM * priv, const unsigned char * hm, size_t hmlen, const char * digestname, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_KDF_CTX * kdfctx = ((void *)0);
  int ret = 0;
  int rlen = 0;
  int qlen_bits = 0;
  unsigned char * entropyx = ((void *)0);
  unsigned char * nonceh = ((void *)0);
  unsigned char * rbits = ((void *)0);
  unsigned char * T = ((void *)0);
  size_t allocsz = 0;
  const size_t prefsz = (sizeof(BN_ULONG));
  if (out == ((void *)0))
    return 0;
  qlen_bits = BN_num_bits(q);
  if (qlen_bits == 0)
    return 0;
  rlen = (qlen_bits + 7) / 8;
  allocsz = prefsz + 3 * rlen;
  T = (unsigned char *)CRYPTO_zalloc(allocsz, "crypto/deterministic_nonce.c", 206);
  if (T == ((void *)0))
    return 0;
  rbits = T + prefsz;
  nonceh = rbits + rlen;
  entropyx = nonceh + rlen;
  memset(T, 255, prefsz);
  if (!int2octets(entropyx, priv, rlen) || !bits2octets(nonceh, q, qlen_bits, rlen, hm, hmlen))
    goto end;
  kdfctx = kdf_setup(digestname, entropyx, rlen, nonceh, rlen, libctx, propq);
  if (kdfctx == ((void *)0))
    goto end;
  do {
    if (!EVP_KDF_derive(kdfctx, rbits, rlen, ((void *)0)) || !bits2int_consttime(out, qlen_bits, T, rlen + prefsz))
      goto end;
  } while (ossl_bn_is_word_fixed_top(out, 0) || ossl_bn_is_word_fixed_top(out, 1) || BN_ucmp(out, q) >= 0);
  ret = 1;
  end:
  EVP_KDF_CTX_free(kdfctx);
  CRYPTO_clear_free(T, allocsz, "crypto/deterministic_nonce.c", 238);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.Crypto.DeterministicNonce
