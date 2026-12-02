import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSrp.SrpLib

open C99

c_tu_begin sourceTU "crypto/srp/srp_lib.c"


c_typedef unsigned long size_t;

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto void BN_with_flags(BIGNUM * dest, const BIGNUM * b, int flags);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto BN_CTX * BN_CTX_new(void);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2bin(const BIGNUM * a, unsigned char * to);

c_proto int BN_bn2binpad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto int BN_nnmod(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mod_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mod_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mod_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_mod_exp(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_struct SRP_gN_st {
  char * id;
  const BIGNUM * g;
  const BIGNUM * N;
};

c_typedef struct SRP_gN_st SRP_gN;

c_proto extern BIGNUM * SRP_Calc_B_ex(const BIGNUM * b, const BIGNUM * N, const BIGNUM * g, const BIGNUM * v, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern BIGNUM * SRP_Calc_x_ex(const BIGNUM * s, const char * user, const char * pass, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern BIGNUM * SRP_Calc_client_key_ex(const BIGNUM * N, const BIGNUM * B, const BIGNUM * g, const BIGNUM * x, const BIGNUM * a, const BIGNUM * u, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern int SRP_Verify_B_mod_N(const BIGNUM * B, const BIGNUM * N);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto int EVP_Digest(const void * data, size_t count, unsigned char * md, unsigned int * size, const EVP_MD * type, ENGINE * impl);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_global extern const BIGNUM ossl_bn_group_1024;

c_global extern const BIGNUM ossl_bn_group_1536;

c_global extern const BIGNUM ossl_bn_group_2048;

c_global extern const BIGNUM ossl_bn_group_3072;

c_global extern const BIGNUM ossl_bn_group_4096;

c_global extern const BIGNUM ossl_bn_group_6144;

c_global extern const BIGNUM ossl_bn_group_8192;

c_global extern const BIGNUM ossl_bn_generator_19;

c_global extern const BIGNUM ossl_bn_generator_5;

c_global extern const BIGNUM ossl_bn_generator_2;

c_fn static BIGNUM * srp_Calc_xy(const BIGNUM * x, const BIGNUM * y, const BIGNUM * N, OSSL_LIB_CTX * libctx, const char * propq) {
  unsigned char digest[20];
  unsigned char * tmp = ((void *)0);
  int numN = ((BN_num_bits(N) + 7) / 8);
  BIGNUM * res = ((void *)0);
  EVP_MD * sha1 = EVP_MD_fetch(libctx, "SHA1", propq);
  if (sha1 == ((void *)0))
    return ((void *)0);
  if (x != N && BN_ucmp(x, N) >= 0)
    goto err;
  if (y != N && BN_ucmp(y, N) >= 0)
    goto err;
  if ((tmp = CRYPTO_malloc_array(numN, 2, "crypto/srp/srp_lib.c", 42)) == ((void *)0))
    goto err;
  if (BN_bn2binpad(x, tmp, numN) < 0 || BN_bn2binpad(y, tmp + numN, numN) < 0 || !EVP_Digest(tmp, numN * 2, digest, ((void *)0), sha1, ((void *)0)))
    goto err;
  res = BN_bin2bn(digest, (sizeof((digest))), ((void *)0));
  err:
  EVP_MD_free(sha1);
  CRYPTO_free(tmp, "crypto/srp/srp_lib.c", 51);
  return res;
}

c_fn static BIGNUM * srp_Calc_k(const BIGNUM * N, const BIGNUM * g, OSSL_LIB_CTX * libctx, const char * propq) {
  return srp_Calc_xy(N, g, N, libctx, propq);
}

c_fn BIGNUM * SRP_Calc_u_ex(const BIGNUM * A, const BIGNUM * B, const BIGNUM * N, OSSL_LIB_CTX * libctx, const char * propq) {
  return srp_Calc_xy(A, B, N, libctx, propq);
}

c_fn BIGNUM * SRP_Calc_u(const BIGNUM * A, const BIGNUM * B, const BIGNUM * N) {
  return srp_Calc_xy(A, B, N, ((void *)0), ((void *)0));
}

c_fn BIGNUM * SRP_Calc_server_key(const BIGNUM * A, const BIGNUM * v, const BIGNUM * u, const BIGNUM * b, const BIGNUM * N) {
  BIGNUM * tmp = ((void *)0);
  BIGNUM * S = ((void *)0);
  BN_CTX * bn_ctx;
  if (u == ((void *)0) || A == ((void *)0) || v == ((void *)0) || b == ((void *)0) || N == ((void *)0))
    return ((void *)0);
  if ((bn_ctx = BN_CTX_new()) == ((void *)0) || (tmp = BN_new()) == ((void *)0))
    goto err;
  if (!BN_mod_exp(tmp, v, u, N, bn_ctx))
    goto err;
  if (!BN_mod_mul(tmp, A, tmp, N, bn_ctx))
    goto err;
  S = BN_new();
  if (S != ((void *)0) && !BN_mod_exp(S, tmp, b, N, bn_ctx)) {
    BN_free(S);
    S = ((void *)0);
  }
  err:
  BN_CTX_free(bn_ctx);
  BN_clear_free(tmp);
  return S;
}

c_fn BIGNUM * SRP_Calc_B_ex(const BIGNUM * b, const BIGNUM * N, const BIGNUM * g, const BIGNUM * v, OSSL_LIB_CTX * libctx, const char * propq) {
  BIGNUM * kv = ((void *)0);
  BIGNUM * gb = ((void *)0);
  BIGNUM * B = ((void *)0);
  BIGNUM * k = ((void *)0);
  BN_CTX * bn_ctx;
  if (b == ((void *)0) || N == ((void *)0) || g == ((void *)0) || v == ((void *)0) || (bn_ctx = BN_CTX_new_ex(libctx)) == ((void *)0))
    return ((void *)0);
  if ((kv = BN_new()) == ((void *)0) || (gb = BN_new()) == ((void *)0) || (B = BN_new()) == ((void *)0))
    goto err;
  if (!BN_mod_exp(gb, g, b, N, bn_ctx) || (k = srp_Calc_k(N, g, libctx, propq)) == ((void *)0) || !BN_mod_mul(kv, v, k, N, bn_ctx) || !BN_mod_add(B, gb, kv, N, bn_ctx)) {
    BN_free(B);
    B = ((void *)0);
  }
  err:
  BN_CTX_free(bn_ctx);
  BN_clear_free(kv);
  BN_clear_free(gb);
  BN_free(k);
  return B;
}

c_fn BIGNUM * SRP_Calc_B(const BIGNUM * b, const BIGNUM * N, const BIGNUM * g, const BIGNUM * v) {
  return SRP_Calc_B_ex(b, N, g, v, ((void *)0), ((void *)0));
}

c_fn BIGNUM * SRP_Calc_x_ex(const BIGNUM * s, const char * user, const char * pass, OSSL_LIB_CTX * libctx, const char * propq) {
  unsigned char dig[20];
  EVP_MD_CTX * ctxt;
  unsigned char * cs = ((void *)0);
  BIGNUM * res = ((void *)0);
  EVP_MD * sha1 = ((void *)0);
  if ((s == ((void *)0)) || (user == ((void *)0)) || (pass == ((void *)0)))
    return ((void *)0);
  ctxt = EVP_MD_CTX_new();
  if (ctxt == ((void *)0))
    return ((void *)0);
  if ((cs = CRYPTO_malloc(((BN_num_bits(s) + 7) / 8), "crypto/srp/srp_lib.c", 157)) == ((void *)0))
    goto err;
  sha1 = EVP_MD_fetch(libctx, "SHA1", propq);
  if (sha1 == ((void *)0))
    goto err;
  if (!EVP_DigestInit_ex(ctxt, sha1, ((void *)0)) || !EVP_DigestUpdate(ctxt, user, strlen(user)) || !EVP_DigestUpdate(ctxt, ":", 1) || !EVP_DigestUpdate(ctxt, pass, strlen(pass)) || !EVP_DigestFinal_ex(ctxt, dig, ((void *)0)) || !EVP_DigestInit_ex(ctxt, sha1, ((void *)0)))
    goto err;
  if (BN_bn2bin(s, cs) < 0)
    goto err;
  if (!EVP_DigestUpdate(ctxt, cs, ((BN_num_bits(s) + 7) / 8)))
    goto err;
  if (!EVP_DigestUpdate(ctxt, dig, (sizeof((dig)))) || !EVP_DigestFinal_ex(ctxt, dig, ((void *)0)))
    goto err;
  res = BN_bin2bn(dig, (sizeof((dig))), ((void *)0));
  err:
  EVP_MD_free(sha1);
  CRYPTO_free(cs, "crypto/srp/srp_lib.c", 184);
  EVP_MD_CTX_free(ctxt);
  return res;
}

c_fn BIGNUM * SRP_Calc_x(const BIGNUM * s, const char * user, const char * pass) {
  return SRP_Calc_x_ex(s, user, pass, ((void *)0), ((void *)0));
}

c_fn BIGNUM * SRP_Calc_A(const BIGNUM * a, const BIGNUM * N, const BIGNUM * g) {
  BN_CTX * bn_ctx;
  BIGNUM * A = ((void *)0);
  if (a == ((void *)0) || N == ((void *)0) || g == ((void *)0) || (bn_ctx = BN_CTX_new()) == ((void *)0))
    return ((void *)0);
  if ((A = BN_new()) != ((void *)0) && !BN_mod_exp(A, g, a, N, bn_ctx)) {
    BN_free(A);
    A = ((void *)0);
  }
  BN_CTX_free(bn_ctx);
  return A;
}

c_fn BIGNUM * SRP_Calc_client_key_ex(const BIGNUM * N, const BIGNUM * B, const BIGNUM * g, const BIGNUM * x, const BIGNUM * a, const BIGNUM * u, OSSL_LIB_CTX * libctx, const char * propq) {
  BIGNUM * tmp = ((void *)0);
  BIGNUM * tmp2 = ((void *)0);
  BIGNUM * tmp3 = ((void *)0);
  BIGNUM * k = ((void *)0);
  BIGNUM * K = ((void *)0);
  BIGNUM * xtmp = ((void *)0);
  BN_CTX * bn_ctx;
  if (u == ((void *)0) || B == ((void *)0) || N == ((void *)0) || g == ((void *)0) || x == ((void *)0) || a == ((void *)0) || (bn_ctx = BN_CTX_new_ex(libctx)) == ((void *)0))
    return ((void *)0);
  if ((tmp = BN_new()) == ((void *)0) || (tmp2 = BN_new()) == ((void *)0) || (tmp3 = BN_new()) == ((void *)0) || (xtmp = BN_new()) == ((void *)0))
    goto err;
  BN_with_flags(xtmp, x, 4);
  BN_set_flags(tmp, 4);
  if (!BN_mod_exp(tmp, g, xtmp, N, bn_ctx))
    goto err;
  if ((k = srp_Calc_k(N, g, libctx, propq)) == ((void *)0))
    goto err;
  if (!BN_mod_mul(tmp2, tmp, k, N, bn_ctx))
    goto err;
  if (!BN_mod_sub(tmp, B, tmp2, N, bn_ctx))
    goto err;
  if (!BN_mul(tmp3, u, xtmp, bn_ctx))
    goto err;
  if (!BN_add(tmp2, a, tmp3))
    goto err;
  K = BN_new();
  if (K != ((void *)0) && !BN_mod_exp(K, tmp, tmp2, N, bn_ctx)) {
    BN_free(K);
    K = ((void *)0);
  }
  err:
  BN_CTX_free(bn_ctx);
  BN_free(xtmp);
  BN_clear_free(tmp);
  BN_clear_free(tmp2);
  BN_clear_free(tmp3);
  BN_free(k);
  return K;
}

c_fn BIGNUM * SRP_Calc_client_key(const BIGNUM * N, const BIGNUM * B, const BIGNUM * g, const BIGNUM * x, const BIGNUM * a, const BIGNUM * u) {
  return SRP_Calc_client_key_ex(N, B, g, x, a, u, ((void *)0), ((void *)0));
}

c_fn int SRP_Verify_B_mod_N(const BIGNUM * B, const BIGNUM * N) {
  BIGNUM * r;
  BN_CTX * bn_ctx;
  int ret = 0;
  if (B == ((void *)0) || N == ((void *)0) || (bn_ctx = BN_CTX_new()) == ((void *)0))
    return 0;
  if ((r = BN_new()) == ((void *)0))
    goto err;
  if (!BN_nnmod(r, B, N, bn_ctx))
    goto err;
  ret = !BN_is_zero(r);
  err:
  BN_CTX_free(bn_ctx);
  BN_free(r);
  return ret;
}

c_fn int SRP_Verify_A_mod_N(const BIGNUM * A, const BIGNUM * N) {
  return SRP_Verify_B_mod_N(A, N);
}

c_global static SRP_gN knowngN[7] = { { "8192", &ossl_bn_generator_19, &ossl_bn_group_8192 }, { "6144", &ossl_bn_generator_5, &ossl_bn_group_6144 }, { "4096", &ossl_bn_generator_5, &ossl_bn_group_4096 }, { "3072", &ossl_bn_generator_5, &ossl_bn_group_3072 }, { "2048", &ossl_bn_generator_2, &ossl_bn_group_2048 }, { "1536", &ossl_bn_generator_2, &ossl_bn_group_1536 }, { "1024", &ossl_bn_generator_2, &ossl_bn_group_1024 } };

c_fn char * SRP_check_known_gN_param(const BIGNUM * g, const BIGNUM * N) {
  size_t i;
  if ((g == ((void *)0)) || (N == ((void *)0)))
    return ((void *)0);
  for (i = 0; i < (sizeof((knowngN))) / (sizeof(SRP_gN)); i++) {
    if (BN_cmp(knowngN[i].g, g) == 0 && BN_cmp(knowngN[i].N, N) == 0)
      return knowngN[i].id;
  }
  return ((void *)0);
}

c_fn SRP_gN * SRP_get_default_gN(const char * id) {
  size_t i;
  if (id == ((void *)0))
    return knowngN;
  for (i = 0; i < (sizeof((knowngN))) / (sizeof(SRP_gN)); i++) {
    if (strcmp(knowngN[i].id, id) == 0)
      return knowngN + i;
  }
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoSrp.SrpLib
