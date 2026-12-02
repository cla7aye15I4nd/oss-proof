import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSm2.Sm2Sign

open C99

c_tu_begin sourceTU "crypto/sm2/sm2_sign.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef unsigned long size_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_typedef unsigned long BN_ULONG;

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_priv_rand_range_ex(BIGNUM * r, const BIGNUM * range, unsigned int strength, BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2binpad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_mod_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_mod_mul_montgomery(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_MONT_CTX * mont, BN_CTX * ctx);

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto const EC_POINT * EC_GROUP_get0_generator(const EC_GROUP * group);

c_proto BN_MONT_CTX * EC_GROUP_get_mont_data(const EC_GROUP * group);

c_proto const BIGNUM * EC_GROUP_get0_order(const EC_GROUP * group);

c_proto int EC_GROUP_get_curve(const EC_GROUP * group, BIGNUM * p, BIGNUM * a, BIGNUM * b, BN_CTX * ctx);

c_proto EC_POINT * EC_POINT_new(const EC_GROUP * group);

c_proto void EC_POINT_free(EC_POINT * point);

c_proto int EC_POINT_get_affine_coordinates(const EC_GROUP * group, const EC_POINT * p, BIGNUM * x, BIGNUM * y, BN_CTX * ctx);

c_proto int EC_POINT_mul(const EC_GROUP * group, EC_POINT * r, const BIGNUM * n, const EC_POINT * q, const BIGNUM * m, BN_CTX * ctx);

c_proto extern const EC_GROUP * EC_KEY_get0_group(const EC_KEY * key);

c_proto extern const BIGNUM * EC_KEY_get0_private_key(const EC_KEY * key);

c_proto extern const EC_POINT * EC_KEY_get0_public_key(const EC_KEY * key);

c_fwd struct ECDSA_SIG_st;

c_typedef struct ECDSA_SIG_st ECDSA_SIG;

c_proto ECDSA_SIG * ECDSA_SIG_new(void);

c_proto void ECDSA_SIG_free(ECDSA_SIG * sig);

c_proto extern ECDSA_SIG * d2i_ECDSA_SIG(ECDSA_SIG * * a, const unsigned char * * in, long len);

c_proto extern int i2d_ECDSA_SIG(const ECDSA_SIG * a, unsigned char * * out);

c_proto void ECDSA_SIG_get0(const ECDSA_SIG * sig, const BIGNUM * * pr, const BIGNUM * * ps);

c_proto int ECDSA_SIG_set0(ECDSA_SIG * sig, BIGNUM * r, BIGNUM * s);

c_proto int ossl_sm2_compute_z_digest(uint8_t * out, const EVP_MD * digest, const uint8_t * id, const size_t id_len, const EC_KEY * key);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestInit(EVP_MD_CTX * ctx, const EVP_MD * type);

c_proto int EVP_DigestFinal(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int ossl_ec_group_do_inverse_ord(const EC_GROUP * group, BIGNUM * res, const BIGNUM * x, BN_CTX * ctx);

c_proto OSSL_LIB_CTX * ossl_ec_key_get_libctx(const EC_KEY * eckey);

c_proto const char * ossl_ec_key_get0_propq(const EC_KEY * eckey);

c_proto int bn_set_top_fixed(BIGNUM * a, int words);

c_proto int bn_get_top(const BIGNUM * a);

c_proto BN_ULONG * bn_get_words(const BIGNUM * a);

c_proto int bn_mul_mont_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int bn_to_mont_fixed_top(BIGNUM * r, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int bn_mod_sub_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_global static const uint8_t default_sm2_id[16] = {
  49, 50, 51, 52, 53, 54, 55, 56,
  49, 50, 51, 52, 53, 54, 55, 56
};

c_fn int ossl_sm2_compute_z_digest(uint8_t * out, const EVP_MD * digest, const uint8_t * id, size_t id_len, const EC_KEY * key) {
  int rc = 0;
  const EC_GROUP * group = EC_KEY_get0_group(key);
  const EC_POINT * pubkey = EC_KEY_get0_public_key(key);
  BN_CTX * ctx = ((void *)0);
  EVP_MD_CTX * hash = ((void *)0);
  BIGNUM * p = ((void *)0);
  BIGNUM * a = ((void *)0);
  BIGNUM * b = ((void *)0);
  BIGNUM * xG = ((void *)0);
  BIGNUM * yG = ((void *)0);
  BIGNUM * xA = ((void *)0);
  BIGNUM * yA = ((void *)0);
  int p_bytes = 0;
  uint8_t * buf = ((void *)0);
  uint16_t entl = 0;
  uint8_t e_byte = 0;
  if (pubkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 64, __func__), ERR_set_error)((53), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto done;
  }
  hash = EVP_MD_CTX_new();
  if (hash == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 70, __func__), ERR_set_error)((53), ((6 | (2 << 18L))), ((void *)0));
    goto done;
  }
  ctx = BN_CTX_new_ex(ossl_ec_key_get_libctx(key));
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 75, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
    goto done;
  }
  BN_CTX_start(ctx);
  p = BN_CTX_get(ctx);
  a = BN_CTX_get(ctx);
  b = BN_CTX_get(ctx);
  xG = BN_CTX_get(ctx);
  yG = BN_CTX_get(ctx);
  xA = BN_CTX_get(ctx);
  yA = BN_CTX_get(ctx);
  if (yA == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 89, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
    goto done;
  }
  if (!EVP_DigestInit(hash, digest)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 94, __func__), ERR_set_error)((53), ((6 | (2 << 18L))), ((void *)0));
    goto done;
  }
  if (id == ((void *)0)) {
    id = default_sm2_id;
    id_len = (sizeof((default_sm2_id)));
  }
  if (id_len >= ((65535) / 8)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 107, __func__), ERR_set_error)((53), (111), ((void *)0));
    goto done;
  }
  entl = (uint16_t)(8 * id_len);
  e_byte = entl >> 8;
  if (!EVP_DigestUpdate(hash, &e_byte, 1)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 115, __func__), ERR_set_error)((53), ((6 | (2 << 18L))), ((void *)0));
    goto done;
  }
  e_byte = entl & 255;
  if (!EVP_DigestUpdate(hash, &e_byte, 1)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 120, __func__), ERR_set_error)((53), ((6 | (2 << 18L))), ((void *)0));
    goto done;
  }
  if (id_len > 0 && !EVP_DigestUpdate(hash, id, id_len)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 125, __func__), ERR_set_error)((53), ((6 | (2 << 18L))), ((void *)0));
    goto done;
  }
  if (!EC_GROUP_get_curve(group, p, a, b, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 130, __func__), ERR_set_error)((53), ((16 | (2 << 18L))), ((void *)0));
    goto done;
  }
  p_bytes = ((BN_num_bits(p) + 7) / 8);
  buf = CRYPTO_zalloc(p_bytes, "crypto/sm2/sm2_sign.c", 135);
  if (buf == ((void *)0))
    goto done;
  if (BN_bn2binpad(a, buf, p_bytes) < 0 || !EVP_DigestUpdate(hash, buf, p_bytes) || BN_bn2binpad(b, buf, p_bytes) < 0 || !EVP_DigestUpdate(hash, buf, p_bytes) || !EC_POINT_get_affine_coordinates(group, EC_GROUP_get0_generator(group), xG, yG, ctx) || BN_bn2binpad(xG, buf, p_bytes) < 0 || !EVP_DigestUpdate(hash, buf, p_bytes) || BN_bn2binpad(yG, buf, p_bytes) < 0 || !EVP_DigestUpdate(hash, buf, p_bytes) || !EC_POINT_get_affine_coordinates(group, pubkey, xA, yA, ctx) || BN_bn2binpad(xA, buf, p_bytes) < 0 || !EVP_DigestUpdate(hash, buf, p_bytes) || BN_bn2binpad(yA, buf, p_bytes) < 0 || !EVP_DigestUpdate(hash, buf, p_bytes) || !EVP_DigestFinal(hash, out, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 158, __func__), ERR_set_error)((53), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto done;
  }
  rc = 1;
  done:
  CRYPTO_free(buf, "crypto/sm2/sm2_sign.c", 165);
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  EVP_MD_CTX_free(hash);
  return rc;
}

c_fn static BIGNUM * sm2_compute_msg_hash(const EVP_MD * digest, const EC_KEY * key, const uint8_t * id, const size_t id_len, const uint8_t * msg, size_t msg_len) {
  EVP_MD_CTX * hash = EVP_MD_CTX_new();
  const int md_size = EVP_MD_get_size(digest);
  uint8_t * z = ((void *)0);
  BIGNUM * e = ((void *)0);
  EVP_MD * fetched_digest = ((void *)0);
  OSSL_LIB_CTX * libctx = ossl_ec_key_get_libctx(key);
  const char * propq = ossl_ec_key_get0_propq(key);
  if (md_size <= 0) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 187, __func__), ERR_set_error)((53), (102), ((void *)0));
    goto done;
  }
  if (hash == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 191, __func__), ERR_set_error)((53), ((6 | (2 << 18L))), ((void *)0));
    goto done;
  }
  z = CRYPTO_zalloc(md_size, "crypto/sm2/sm2_sign.c", 195);
  if (z == ((void *)0))
    goto done;
  fetched_digest = EVP_MD_fetch(libctx, EVP_MD_get0_name(digest), propq);
  if (fetched_digest == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 201, __func__), ERR_set_error)((53), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto done;
  }
  if (!ossl_sm2_compute_z_digest(z, fetched_digest, id, id_len, key)) {
    goto done;
  }
  if (!EVP_DigestInit(hash, fetched_digest) || !EVP_DigestUpdate(hash, z, md_size) || !EVP_DigestUpdate(hash, msg, msg_len) || !EVP_DigestFinal(hash, z, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 215, __func__), ERR_set_error)((53), ((6 | (2 << 18L))), ((void *)0));
    goto done;
  }
  e = BN_bin2bn(z, md_size, ((void *)0));
  if (e == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 221, __func__), ERR_set_error)((53), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  done:
  EVP_MD_free(fetched_digest);
  CRYPTO_free(z, "crypto/sm2/sm2_sign.c", 225);
  EVP_MD_CTX_free(hash);
  return e;
}

c_fn static ECDSA_SIG * sm2_sig_gen(const EC_KEY * key, const BIGNUM * e) {
  const BIGNUM * dA = EC_KEY_get0_private_key(key);
  const EC_GROUP * group = EC_KEY_get0_group(key);
  const BIGNUM * order = EC_GROUP_get0_order(group);
  ECDSA_SIG * sig = ((void *)0);
  EC_POINT * kG = ((void *)0);
  BN_CTX * ctx = ((void *)0);
  BIGNUM * k = ((void *)0);
  BIGNUM * r = ((void *)0);
  BIGNUM * s = ((void *)0);
  BIGNUM * x1 = ((void *)0);
  BIGNUM * tmp = ((void *)0);
  BN_MONT_CTX * mont = EC_GROUP_get_mont_data(group);
  OSSL_LIB_CTX * libctx = ossl_ec_key_get_libctx(key);
  if (dA == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 247, __func__), ERR_set_error)((53), (113), ((void *)0));
    goto done;
  }
  if (mont == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 252, __func__), ERR_set_error)((53), ((16 | (2 << 18L))), ((void *)0));
    goto done;
  }
  kG = EC_POINT_new(group);
  if (kG == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 257, __func__), ERR_set_error)((53), ((16 | (2 << 18L))), ((void *)0));
    goto done;
  }
  ctx = BN_CTX_new_ex(libctx);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 262, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
    goto done;
  }
  BN_CTX_start(ctx);
  k = BN_CTX_get(ctx);
  x1 = BN_CTX_get(ctx);
  tmp = BN_CTX_get(ctx);
  if (tmp == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 271, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
    goto done;
  }
  r = BN_new();
  s = BN_new();
  if (r == ((void *)0) || s == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 283, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
    goto done;
  }
  for (; ; ) {
    if (!BN_priv_rand_range_ex(k, order, 0, ctx)) {
      (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 298, __func__), ERR_set_error)((53), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto done;
    }
    BN_set_flags(k, 4);
    if (!bn_set_top_fixed(k, bn_get_top(order))) {
      (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 310, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
      goto done;
    }
    if (!EC_POINT_mul(group, kG, k, ((void *)0), ((void *)0), ctx) || !EC_POINT_get_affine_coordinates(group, kG, x1, ((void *)0), ctx) || !BN_mod_add(r, e, x1, order, ctx)) {
      (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 318, __func__), ERR_set_error)((53), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto done;
    }
    if (BN_is_zero(r))
      continue;
    if (!BN_sub(tmp, order, r) || !bn_set_top_fixed(tmp, bn_get_top(order))) {
      (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 336, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
      goto done;
    }
    if (CRYPTO_memcmp(bn_get_words(k), bn_get_words(tmp), bn_get_top(order) * (sizeof(BN_ULONG))) == 0)
      continue;
    if (!BN_add(s, dA, BN_value_one()) || !ossl_ec_group_do_inverse_ord(group, s, s, ctx) || !bn_to_mont_fixed_top(tmp, r, mont, ctx) || !bn_mul_mont_fixed_top(tmp, tmp, dA, mont, ctx) || !bn_mod_sub_fixed_top(tmp, k, tmp, order) || !bn_to_mont_fixed_top(tmp, tmp, mont, ctx) || !BN_mod_mul_montgomery(s, tmp, s, mont, ctx)) {
      (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 365, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
      goto done;
    }
    if (BN_is_zero(s))
      continue;
    sig = ECDSA_SIG_new();
    if (sig == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 375, __func__), ERR_set_error)((53), ((42 | (2 << 18L))), ((void *)0));
      goto done;
    }
    ECDSA_SIG_set0(sig, r, s);
    break;
  }
  done:
  if (sig == ((void *)0)) {
    BN_free(r);
    BN_free(s);
  }
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  EC_POINT_free(kG);
  return sig;
}

c_fn static int sm2_sig_verify(const EC_KEY * key, const ECDSA_SIG * sig, const BIGNUM * e) {
  int ret = 0;
  const EC_GROUP * group = EC_KEY_get0_group(key);
  const BIGNUM * order = EC_GROUP_get0_order(group);
  BN_CTX * ctx = ((void *)0);
  EC_POINT * pt = ((void *)0);
  BIGNUM * t = ((void *)0);
  BIGNUM * x1 = ((void *)0);
  const BIGNUM * r = ((void *)0);
  const BIGNUM * s = ((void *)0);
  OSSL_LIB_CTX * libctx = ossl_ec_key_get_libctx(key);
  ctx = BN_CTX_new_ex(libctx);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 412, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
    goto done;
  }
  BN_CTX_start(ctx);
  t = BN_CTX_get(ctx);
  x1 = BN_CTX_get(ctx);
  if (x1 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 419, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
    goto done;
  }
  pt = EC_POINT_new(group);
  if (pt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 425, __func__), ERR_set_error)((53), ((16 | (2 << 18L))), ((void *)0));
    goto done;
  }
  ECDSA_SIG_get0(sig, &r, &s);
  if (BN_cmp(r, BN_value_one()) < 0 || BN_cmp(s, BN_value_one()) < 0 || BN_cmp(order, r) <= 0 || BN_cmp(order, s) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 445, __func__), ERR_set_error)((53), (101), ((void *)0));
    goto done;
  }
  if (!BN_mod_add(t, r, s, order, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 450, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
    goto done;
  }
  if (BN_is_zero(t)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 455, __func__), ERR_set_error)((53), (101), ((void *)0));
    goto done;
  }
  if (!EC_POINT_mul(group, pt, s, EC_KEY_get0_public_key(key), t, ctx) || !EC_POINT_get_affine_coordinates(group, pt, x1, ((void *)0), ctx)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 461, __func__), ERR_set_error)((53), ((16 | (2 << 18L))), ((void *)0));
    goto done;
  }
  if (!BN_mod_add(t, e, x1, order, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 466, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
    goto done;
  }
  if (BN_cmp(r, t) == 0)
    ret = 1;
  done:
  EC_POINT_free(pt);
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  return ret;
}

c_fn ECDSA_SIG * ossl_sm2_do_sign(const EC_KEY * key, const EVP_MD * digest, const uint8_t * id, const size_t id_len, const uint8_t * msg, size_t msg_len) {
  BIGNUM * e = ((void *)0);
  ECDSA_SIG * sig = ((void *)0);
  e = sm2_compute_msg_hash(digest, key, id, id_len, msg, msg_len);
  if (e == ((void *)0)) {
    goto done;
  }
  sig = sm2_sig_gen(key, e);
  done:
  BN_free(e);
  return sig;
}

c_fn int ossl_sm2_do_verify(const EC_KEY * key, const EVP_MD * digest, const ECDSA_SIG * sig, const uint8_t * id, const size_t id_len, const uint8_t * msg, size_t msg_len) {
  BIGNUM * e = ((void *)0);
  int ret = 0;
  e = sm2_compute_msg_hash(digest, key, id, id_len, msg, msg_len);
  if (e == ((void *)0)) {
    goto done;
  }
  ret = sm2_sig_verify(key, sig, e);
  done:
  BN_free(e);
  return ret;
}

c_fn int ossl_sm2_internal_sign(const unsigned char * dgst, int dgstlen, unsigned char * sig, unsigned int * siglen, EC_KEY * eckey) {
  BIGNUM * e = ((void *)0);
  ECDSA_SIG * s = ((void *)0);
  int sigleni;
  int ret = -1;
  if (sig == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 535, __func__), ERR_set_error)((53), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto done;
  }
  e = BN_bin2bn(dgst, dgstlen, ((void *)0));
  if (e == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 541, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
    goto done;
  }
  s = sm2_sig_gen(eckey, e);
  if (s == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 547, __func__), ERR_set_error)((53), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto done;
  }
  sigleni = i2d_ECDSA_SIG(s, &sig);
  if (sigleni < 0) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 553, __func__), ERR_set_error)((53), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto done;
  }
  *siglen = (unsigned int)sigleni;
  ret = 1;
  done:
  ECDSA_SIG_free(s);
  BN_free(e);
  return ret;
}

c_fn int ossl_sm2_internal_verify(const unsigned char * dgst, int dgstlen, const unsigned char * sig, int sig_len, EC_KEY * eckey) {
  ECDSA_SIG * s = ((void *)0);
  BIGNUM * e = ((void *)0);
  const unsigned char * p = sig;
  unsigned char * der = ((void *)0);
  int derlen = -1;
  int ret = -1;
  s = ECDSA_SIG_new();
  if (s == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 579, __func__), ERR_set_error)((53), ((42 | (2 << 18L))), ((void *)0));
    goto done;
  }
  if (d2i_ECDSA_SIG(&s, &p, sig_len) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 583, __func__), ERR_set_error)((53), (104), ((void *)0));
    goto done;
  }
  derlen = i2d_ECDSA_SIG(s, &der);
  if (derlen != sig_len || memcmp(sig, der, derlen) != 0) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 589, __func__), ERR_set_error)((53), (104), ((void *)0));
    goto done;
  }
  e = BN_bin2bn(dgst, dgstlen, ((void *)0));
  if (e == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/sm2/sm2_sign.c", 595, __func__), ERR_set_error)((53), ((3 | (2 << 18L))), ((void *)0));
    goto done;
  }
  ret = sm2_sig_verify(eckey, s, e);
  done:
  CRYPTO_free(der, "crypto/sm2/sm2_sign.c", 602);
  BN_free(e);
  ECDSA_SIG_free(s);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoSm2.Sm2Sign
