import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnRand

open C99

c_tu_begin sourceTU "crypto/bn/bn_rand.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_typedef unsigned long BN_ULONG;

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto void BN_zero_ex(BIGNUM * a);

c_proto int BN_rand(BIGNUM * rnd, int bits, int top, int bottom);

c_proto int BN_rand_range(BIGNUM * rnd, const BIGNUM * range);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2binpad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto int BN_is_bit_set(const BIGNUM * a, int n);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto void bn_correct_top(BIGNUM * a);

c_proto int ossl_bn_mask_bits_fixed_top(BIGNUM * a, int n);

c_proto int ossl_bn_gen_dsa_nonce_fixed_top(BIGNUM * out, const BIGNUM * range, const BIGNUM * priv, const unsigned char * message, size_t message_len, BN_CTX * ctx);

c_proto OSSL_LIB_CTX * ossl_bn_get_libctx(BN_CTX * ctx);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_enum bnrand_flag_e { NORMAL, TESTING, PRIVATE };

c_typedef enum bnrand_flag_e BNRAND_FLAG;

c_fn static int bnrand(BNRAND_FLAG flag, BIGNUM * rnd, int bits, int top, int bottom, unsigned int strength, BN_CTX * ctx) {
  unsigned char * buf = ((void *)0);
  int b;
  int ret = 0;
  int bit;
  int bytes;
  int mask;
  OSSL_LIB_CTX * libctx = ossl_bn_get_libctx(ctx);
  if (bits == 0) {
    if (top != -1 || bottom != 0)
      goto toosmall;
    BN_zero_ex(rnd);
    return 1;
  }
  if (bits < 0 || (bits == 1 && top > 0))
    goto toosmall;
  bytes = (bits + 7) / 8;
  bit = (bits - 1) % 8;
  mask = 255 << (bit + 1);
  buf = CRYPTO_malloc(bytes, "crypto/bn/bn_rand.c", 45);
  if (buf == ((void *)0))
    goto err;
  b = flag == NORMAL ? RAND_bytes_ex(libctx, buf, bytes, strength) : RAND_priv_bytes_ex(libctx, buf, bytes, strength);
  if (b <= 0)
    goto err;
  if (flag == TESTING) {
    int i;
    unsigned char c;
    for (i = 0; i < bytes; i++) {
      if (RAND_bytes_ex(libctx, &c, 1, strength) <= 0)
        goto err;
      if (c >= 128 && i > 0)
        buf[i] = buf[i - 1];
      else
        if (c < 42)
          buf[i] = 0;
        else
          if (c < 84)
            buf[i] = 255;
    }
  }
  if (top >= 0) {
    if (top) {
      if (bit == 0) {
        buf[0] = 1;
        buf[1] |= 128;
      } else {
        buf[0] |= (3 << (bit - 1));
      }
    } else {
      buf[0] |= (1 << bit);
    }
  }
  buf[0] &= ~mask;
  if (bottom)
    buf[bytes - 1] |= 1;
  if (!BN_bin2bn(buf, bytes, rnd))
    goto err;
  ret = 1;
  err:
  CRYPTO_clear_free(buf, bytes, "crypto/bn/bn_rand.c", 93);
  ;
  return ret;
  toosmall:
  (ERR_new(), ERR_set_debug("crypto/bn/bn_rand.c", 98, __func__), ERR_set_error)((3), (118), ((void *)0));
  return 0;
}

c_fn int BN_rand_ex(BIGNUM * rnd, int bits, int top, int bottom, unsigned int strength, BN_CTX * ctx) {
  return bnrand(NORMAL, rnd, bits, top, bottom, strength, ctx);
}

c_fn int BN_rand(BIGNUM * rnd, int bits, int top, int bottom) {
  return bnrand(NORMAL, rnd, bits, top, bottom, 0, ((void *)0));
}

c_fn int BN_bntest_rand(BIGNUM * rnd, int bits, int top, int bottom) {
  return bnrand(TESTING, rnd, bits, top, bottom, 0, ((void *)0));
}

c_fn int BN_priv_rand_ex(BIGNUM * rnd, int bits, int top, int bottom, unsigned int strength, BN_CTX * ctx) {
  return bnrand(PRIVATE, rnd, bits, top, bottom, strength, ctx);
}

c_fn int BN_priv_rand(BIGNUM * rnd, int bits, int top, int bottom) {
  return bnrand(PRIVATE, rnd, bits, top, bottom, 0, ((void *)0));
}

c_fn static int bnrand_range(BNRAND_FLAG flag, BIGNUM * r, const BIGNUM * range, unsigned int strength, BN_CTX * ctx) {
  int n;
  int count = 100;
  if (r == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_rand.c", 140, __func__), ERR_set_error)((3), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (range->neg || BN_is_zero(range)) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_rand.c", 145, __func__), ERR_set_error)((3), (115), ((void *)0));
    return 0;
  }
  n = BN_num_bits(range);
  if (n == 1)
    BN_zero_ex(r);
  else
    if (!BN_is_bit_set(range, n - 2) && !BN_is_bit_set(range, n - 3)) {
      do {
        if (!bnrand(flag, r, n + 1, -1, 0, strength, ctx))
          return 0;
        if (BN_cmp(r, range) >= 0) {
          if (!BN_sub(r, r, range))
            return 0;
          if (BN_cmp(r, range) >= 0)
            if (!BN_sub(r, r, range))
              return 0;
        }
        if (!.-count) {
          (ERR_new(), ERR_set_debug("crypto/bn/bn_rand.c", 180, __func__), ERR_set_error)((3), (113), ((void *)0));
          return 0;
        }
      } while (BN_cmp(r, range) >= 0);
    } else {
      do {
        if (!bnrand(flag, r, n, -1, 0, strength, ctx))
          return 0;
        if (!.-count) {
          (ERR_new(), ERR_set_debug("crypto/bn/bn_rand.c", 193, __func__), ERR_set_error)((3), (113), ((void *)0));
          return 0;
        }
      } while (BN_cmp(r, range) >= 0);
    }
  ;
  return 1;
}

c_fn int BN_rand_range_ex(BIGNUM * r, const BIGNUM * range, unsigned int strength, BN_CTX * ctx) {
  return bnrand_range(NORMAL, r, range, strength, ctx);
}

c_fn int BN_rand_range(BIGNUM * r, const BIGNUM * range) {
  return bnrand_range(NORMAL, r, range, 0, ((void *)0));
}

c_fn int BN_priv_rand_range_ex(BIGNUM * r, const BIGNUM * range, unsigned int strength, BN_CTX * ctx) {
  return bnrand_range(PRIVATE, r, range, strength, ctx);
}

c_fn int BN_priv_rand_range(BIGNUM * r, const BIGNUM * range) {
  return bnrand_range(PRIVATE, r, range, 0, ((void *)0));
}

c_fn int BN_pseudo_rand(BIGNUM * rnd, int bits, int top, int bottom) {
  return BN_rand(rnd, bits, top, bottom);
}

c_fn int BN_pseudo_rand_range(BIGNUM * r, const BIGNUM * range) {
  return BN_rand_range(r, range);
}

c_fn int ossl_bn_priv_rand_range_fixed_top(BIGNUM * r, const BIGNUM * range, unsigned int strength, BN_CTX * ctx) {
  int n;
  int count = 100;
  if (r == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_rand.c", 248, __func__), ERR_set_error)((3), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (range->neg || BN_is_zero(range)) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_rand.c", 253, __func__), ERR_set_error)((3), (115), ((void *)0));
    return 0;
  }
  n = BN_num_bits(range);
  if (n == 1) {
    BN_zero_ex(r);
  } else {
    BN_set_flags(r, 4);
    do {
      if (!bnrand(PRIVATE, r, n + 1, 0, 0, strength, ctx))
        return 0;
      if (!.-count) {
        (ERR_new(), ERR_set_debug("crypto/bn/bn_rand.c", 271, __func__), ERR_set_error)((3), (113), ((void *)0));
        return 0;
      }
      ossl_bn_mask_bits_fixed_top(r, n);
    } while (BN_ucmp(r, range) >= 0);
  }
  return 1;
}

c_fn int ossl_bn_gen_dsa_nonce_fixed_top(BIGNUM * out, const BIGNUM * range, const BIGNUM * priv, const unsigned char * message, size_t message_len, BN_CTX * ctx) {
  EVP_MD_CTX * mdctx = EVP_MD_CTX_new();
  unsigned char random_bytes[64];
  unsigned char digest[64];
  unsigned int done;
  unsigned int todo;
  const unsigned int num_k_bytes = ((BN_num_bits(range) + 7) / 8) + 1;
  unsigned char private_bytes[96];
  unsigned char * k_bytes = ((void *)0);
  const int max_n = 64;
  int n;
  int ret = 0;
  EVP_MD * md = ((void *)0);
  OSSL_LIB_CTX * libctx = ossl_bn_get_libctx(ctx);
  if (mdctx == ((void *)0))
    goto end;
  k_bytes = CRYPTO_malloc(num_k_bytes, "crypto/bn/bn_rand.c", 319);
  if (k_bytes == ((void *)0))
    goto end;
  k_bytes[0] = 255;
  if (BN_bn2binpad(priv, private_bytes, (sizeof((private_bytes)))) < 0) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_rand.c", 332, __func__), ERR_set_error)((3), (117), ((void *)0));
    goto end;
  }
  md = EVP_MD_fetch(libctx, "SHA512", ((void *)0));
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_rand.c", 338, __func__), ERR_set_error)((3), (120), ((void *)0));
    goto end;
  }
  for (n = 0; n < max_n; n++) {
    unsigned char i = 0;
    for (done = 1; done < num_k_bytes; ) {
      if (RAND_priv_bytes_ex(libctx, random_bytes, (sizeof((random_bytes))), 0) <= 0)
        goto end;
      if (!EVP_DigestInit_ex(mdctx, md, ((void *)0)) || !EVP_DigestUpdate(mdctx, &i, (sizeof((i)))) || !EVP_DigestUpdate(mdctx, private_bytes, (sizeof((private_bytes)))) || !EVP_DigestUpdate(mdctx, message, message_len) || !EVP_DigestUpdate(mdctx, random_bytes, (sizeof((random_bytes)))) || !EVP_DigestFinal_ex(mdctx, digest, ((void *)0)))
        goto end;
      todo = num_k_bytes - done;
      if (todo > 64)
        todo = 64;
      memcpy(k_bytes + done, digest, todo);
      done += todo;
      ++i;
    }
    if (!BN_bin2bn(k_bytes, num_k_bytes, out))
      goto end;
    BN_set_flags(out, 4);
    ossl_bn_mask_bits_fixed_top(out, BN_num_bits(range));
    if (BN_ucmp(out, range) < 0) {
      ret = 1;
      goto end;
    }
  }
  (ERR_new(), ERR_set_debug("crypto/bn/bn_rand.c", 385, __func__), ERR_set_error)((3), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  end:
  EVP_MD_CTX_free(mdctx);
  EVP_MD_free(md);
  CRYPTO_clear_free(k_bytes, num_k_bytes, "crypto/bn/bn_rand.c", 390);
  OPENSSL_cleanse(digest, (sizeof((digest))));
  OPENSSL_cleanse(random_bytes, (sizeof((random_bytes))));
  OPENSSL_cleanse(private_bytes, (sizeof((private_bytes))));
  return ret;
}

c_fn int BN_generate_dsa_nonce(BIGNUM * out, const BIGNUM * range, const BIGNUM * priv, const unsigned char * message, size_t message_len, BN_CTX * ctx) {
  int ret;
  ret = ossl_bn_gen_dsa_nonce_fixed_top(out, range, priv, message, message_len, ctx);
  bn_correct_top(out);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnRand
