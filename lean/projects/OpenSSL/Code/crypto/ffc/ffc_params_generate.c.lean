import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoFfc.FfcParamsGenerate

open C99

c_tu_begin sourceTU "crypto/ffc/ffc_params_generate.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef unsigned long BN_ULONG;

c_proto int BN_GENCB_call(BN_GENCB * cb, int a, int b);

c_proto void BN_zero_ex(BIGNUM * a);

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_div(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto int BN_add_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_lshift(BIGNUM * r, const BIGNUM * a, int n);

c_proto int BN_lshift1(BIGNUM * r, const BIGNUM * a);

c_proto int BN_mod_exp_mont(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * m_ctx);

c_proto int BN_mask_bits(BIGNUM * a, int n);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_proto int BN_check_prime(const BIGNUM * p, BN_CTX * ctx, BN_GENCB * cb);

c_proto BN_MONT_CTX * BN_MONT_CTX_new(void);

c_proto void BN_MONT_CTX_free(BN_MONT_CTX * mont);

c_proto int BN_MONT_CTX_set(BN_MONT_CTX * mont, const BIGNUM * mod, BN_CTX * ctx);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto int EVP_Digest(const void * data, size_t count, unsigned char * md, unsigned int * size, const EVP_MD * type, ENGINE * impl);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto OSSL_LIB_CTX * ossl_bn_get_libctx(BN_CTX * ctx);

c_struct ffc_params_st {
  BIGNUM * p;
  BIGNUM * q;
  BIGNUM * g;
  BIGNUM * j;
  unsigned char * seed;
  size_t seedlen;
  int pcounter;
  int nid;
  int gindex;
  int h;
  unsigned int flags;
  const char * mdname;
  const char * mdprops;
  int keylength;
};

c_typedef struct ffc_params_st FFC_PARAMS;

c_proto void ossl_ffc_params_enable_flags(FFC_PARAMS * params, unsigned int flags, int enable);

c_proto int ossl_ffc_params_set_validate_params(FFC_PARAMS * params, const unsigned char * seed, size_t seedlen, int counter);

c_proto int ossl_ffc_params_FIPS186_4_gen_verify(OSSL_LIB_CTX * libctx, FFC_PARAMS * params, int mode, int type, size_t L, size_t N, int * res, BN_GENCB * cb);

c_proto int ossl_ffc_params_FIPS186_2_gen_verify(OSSL_LIB_CTX * libctx, FFC_PARAMS * params, int mode, int type, size_t L, size_t N, int * res, BN_GENCB * cb);

c_proto int ossl_ffc_params_validate_unverifiable_g(BN_CTX * ctx, BN_MONT_CTX * mont, const BIGNUM * p, const BIGNUM * q, const BIGNUM * g, BIGNUM * tmp, int * ret);

c_fn static int ffc_validate_LN(size_t L, size_t N, int type, int verify) {
  if (type == 1) {
    if (L == 1024 && N == 160)
      return 80;
    if (L == 2048 && (N == 224 || N == 256))
      return 112;
    (ERR_new(), ERR_set_debug("crypto/ffc/ffc_params_generate.c", 81, __func__), ERR_set_error)(5, 127, "(L, N)=(%zu, %zu) should be (1024, 160), (2048, 224), or (2048, 256)", L, N);
  } else
    if (type == 0) {
      if (N > 512) {
        (ERR_new(), ERR_set_debug("crypto/ffc/ffc_params_generate.c", 89, __func__), ERR_set_error)(10, 114, "N is %zu, but the maximum supported N is 512", N);
        return 0;
      }
      if (L >= 3072 && N >= 256)
        return 128;
      if (L >= 2048 && N >= 224)
        return 112;
      if (L >= 1024 && N >= 160)
        return 80;
      (ERR_new(), ERR_set_debug("crypto/ffc/ffc_params_generate.c", 101, __func__), ERR_set_error)(10, 114, "(L, N)=(%zu, %zu) should be at least (1024, 160)", L, N);
    }
  return 0;
}

c_fn static int generate_unverifiable_g(BN_CTX * ctx, BN_MONT_CTX * mont, BIGNUM * g, BIGNUM * hbn, const BIGNUM * p, const BIGNUM * e, const BIGNUM * pm1, int * hret) {
  int h = 2;
  if (!BN_set_word(hbn, h))
    return 0;
  for (; ; ) {
    if (!BN_mod_exp_mont(g, hbn, e, p, ctx, mont))
      return 0;
    if (BN_cmp(g, BN_value_one()) > 0)
      break;
    if (!BN_add_word(hbn, 1) || BN_cmp(hbn, pm1) >= 0)
      return 0;
    ++h;
  }
  *hret = h;
  return 1;
}

c_fn static int generate_canonical_g(BN_CTX * ctx, BN_MONT_CTX * mont, const EVP_MD * evpmd, BIGNUM * g, BIGNUM * tmp, const BIGNUM * p, const BIGNUM * e, int gindex, unsigned char * seed, size_t seedlen) {
  int ret = 0;
  int counter = 1;
  unsigned char md[64];
  EVP_MD_CTX * mctx = ((void *)0);
  int mdsize;
  mdsize = EVP_MD_get_size(evpmd);
  if (mdsize <= 0)
    return 0;
  mctx = EVP_MD_CTX_new();
  if (mctx == ((void *)0))
    return 0;
  for (counter = 1; counter <= 65535; ++counter) {
    static const unsigned char ggen[4] = { 103, 103, 101, 110 };
    md[0] = (unsigned char)(gindex & 255);
    md[1] = (unsigned char)((counter >> 8) & 255);
    md[2] = (unsigned char)(counter & 255);
    if (!EVP_DigestInit_ex(mctx, evpmd, ((void *)0)) || !EVP_DigestUpdate(mctx, seed, seedlen) || !EVP_DigestUpdate(mctx, ggen, (sizeof((ggen)))) || !EVP_DigestUpdate(mctx, md, 3) || !EVP_DigestFinal_ex(mctx, md, ((void *)0)) || (BN_bin2bn(md, mdsize, tmp) == ((void *)0)) || !BN_mod_exp_mont(g, tmp, e, p, ctx, mont))
      break;
    if (BN_cmp(g, BN_value_one()) > 0) {
      ret = 1;
      break;
    }
  }
  EVP_MD_CTX_free(mctx);
  return ret;
}

c_fn static int generate_p(BN_CTX * ctx, const EVP_MD * evpmd, int max_counter, int n, unsigned char * buf, size_t buf_len, const BIGNUM * q, BIGNUM * p, int L, BN_GENCB * cb, int * counter, int * res) {
  int ret = -1;
  int i;
  int j;
  int k;
  int r;
  unsigned char md[64];
  int mdsize;
  BIGNUM * W;
  BIGNUM * X;
  BIGNUM * tmp;
  BIGNUM * c;
  BIGNUM * test;
  BN_CTX_start(ctx);
  W = BN_CTX_get(ctx);
  X = BN_CTX_get(ctx);
  c = BN_CTX_get(ctx);
  test = BN_CTX_get(ctx);
  tmp = BN_CTX_get(ctx);
  if (tmp == ((void *)0))
    goto err;
  if (!BN_lshift(test, BN_value_one(), L - 1))
    goto err;
  mdsize = EVP_MD_get_size(evpmd);
  if (mdsize <= 0)
    goto err;
  for (i = 0; i <= max_counter; i++) {
    if ((i != 0) && !BN_GENCB_call(cb, 0, i))
      goto err;
    BN_zero_ex(W);
    for (j = 0; j <= n; j++) {
      for (k = (int)buf_len - 1; k >= 0; k.-) {
        buf[k]++;
        if (buf[k] != 0)
          break;
      }
      if (!EVP_Digest(buf, buf_len, md, ((void *)0), evpmd, ((void *)0)) || (BN_bin2bn(md, mdsize, tmp) == ((void *)0)) || !BN_lshift(tmp, tmp, (mdsize << 3) * j) || !BN_add(W, W, tmp))
        goto err;
    }
    if (!BN_mask_bits(W, L - 1) || BN_copy(X, W) == ((void *)0) || !BN_add(X, X, test) || !BN_lshift1(tmp, q) || !BN_div(((void *)0), (c), (X), (tmp), (ctx)) || !BN_sub(tmp, c, BN_value_one()) || !BN_sub(p, X, tmp))
      goto err;
    if (BN_cmp(p, test) >= 0) {
      r = BN_check_prime(p, ctx, cb);
      if (r > 0) {
        *counter = i;
        ret = 1;
        goto err;
      }
      if (r != 0)
        goto err;
    }
  }
  ret = 0;
  *res |= 1;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn static int generate_q_fips186_4(BN_CTX * ctx, BIGNUM * q, const EVP_MD * evpmd, int qsize, unsigned char * seed, size_t seedlen, int generate_seed, int * retm, int * res, BN_GENCB * cb) {
  int ret = 0;
  int r;
  int m = *retm;
  unsigned char md[64];
  int mdsize = EVP_MD_get_size(evpmd);
  unsigned char * pmd;
  OSSL_LIB_CTX * libctx = ossl_bn_get_libctx(ctx);
  if (mdsize <= 0)
    goto err;
  for (; ; ) {
    if (!BN_GENCB_call(cb, 0, m++))
      goto err;
    if (generate_seed && RAND_bytes_ex(libctx, seed, seedlen, 0) <= 0)
      goto err;
    if (!EVP_Digest(seed, seedlen, md, ((void *)0), evpmd, ((void *)0)))
      goto err;
    if (mdsize > qsize)
      pmd = md + mdsize - qsize;
    else
      pmd = md;
    if (mdsize < qsize)
      memset(md + mdsize, 0, qsize - mdsize);
    pmd[0] |= 128;
    pmd[qsize - 1] |= 1;
    if (!BN_bin2bn(pmd, qsize, q))
      goto err;
    r = BN_check_prime(q, ctx, cb);
    if (r > 0) {
      ret = 1;
      goto err;
    }
    if (!generate_seed) {
      *res |= 16;
      goto err;
    }
    if (r != 0)
      goto err;
  }
  err:
  *retm = m;
  return ret;
}

c_fn static int generate_q_fips186_2(BN_CTX * ctx, BIGNUM * q, const EVP_MD * evpmd, unsigned char * buf, unsigned char * seed, size_t qsize, int generate_seed, int * retm, int * res, BN_GENCB * cb) {
  unsigned char buf2[64];
  unsigned char md[64];
  int i;
  int r;
  int ret = 0;
  int m = *retm;
  OSSL_LIB_CTX * libctx = ossl_bn_get_libctx(ctx);
  for (; ; ) {
    if (!BN_GENCB_call(cb, 0, m++))
      goto err;
    if (generate_seed && RAND_bytes_ex(libctx, seed, qsize, 0) <= 0)
      goto err;
    memcpy(buf, seed, qsize);
    memcpy(buf2, seed, qsize);
    for (i = (int)qsize - 1; i >= 0; i.-) {
      buf[i]++;
      if (buf[i] != 0)
        break;
    }
    if (!EVP_Digest(seed, qsize, md, ((void *)0), evpmd, ((void *)0)))
      goto err;
    if (!EVP_Digest(buf, qsize, buf2, ((void *)0), evpmd, ((void *)0)))
      goto err;
    for (i = 0; i < (int)qsize; i++)
      md[i] ^= buf2[i];
    md[0] |= 128;
    md[qsize - 1] |= 1;
    if (!BN_bin2bn(md, (int)qsize, q))
      goto err;
    r = BN_check_prime(q, ctx, cb);
    if (r > 0) {
      ret = 1;
      goto err;
    }
    if (r != 0)
      goto err;
    generate_seed = 1;
  }
  err:
  *retm = m;
  return ret;
}

c_fn static const char * default_mdname(size_t N) {
  if (N == 160)
    return "SHA1";
  else
    if (N == 224)
      return "SHA-224";
    else
      if (N == 256)
        return "SHA-256";
  return ((void *)0);
}

c_fn int ossl_ffc_params_FIPS186_4_gen_verify(OSSL_LIB_CTX * libctx, FFC_PARAMS * params, int mode, int type, size_t L, size_t N, int * res, BN_GENCB * cb) {
  int ok = 0;
  unsigned char * seed = ((void *)0);
  unsigned char * seed_tmp = ((void *)0);
  int mdsize;
  int counter = 0;
  int pcounter = 0;
  int r = 0;
  size_t seedlen = 0;
  BIGNUM * tmp;
  BIGNUM * pm1;
  BIGNUM * e;
  BIGNUM * test;
  BIGNUM * g = ((void *)0);
  BIGNUM * q = ((void *)0);
  BIGNUM * p = ((void *)0);
  BN_MONT_CTX * mont = ((void *)0);
  int n = 0;
  int m = 0;
  int qsize;
  int canonical_g = 0;
  int hret = 0;
  BN_CTX * ctx = ((void *)0);
  EVP_MD_CTX * mctx = ((void *)0);
  EVP_MD * md = ((void *)0);
  int verify = (mode == 0);
  unsigned int flags = verify ? params->flags : 0;
  const char * def_name;
  *res = 0;
  if (params->mdname != ((void *)0)) {
    md = EVP_MD_fetch(libctx, params->mdname, params->mdprops);
  } else {
    if (N == 0)
      N = (L >= 2048 ? 32 : 20) * 8;
    def_name = default_mdname(N);
    if (def_name == ((void *)0)) {
      *res = 32;
      goto err;
    }
    md = EVP_MD_fetch(libctx, def_name, params->mdprops);
  }
  if (md == ((void *)0))
    goto err;
  mdsize = EVP_MD_get_size(md);
  if (mdsize <= 0)
    goto err;
  if (N == 0)
    N = mdsize * 8;
  qsize = (int)(N >> 3);
  if (L <= N || !ffc_validate_LN(L, N, type, verify)) {
    *res = 131072;
    goto err;
  }
  mctx = EVP_MD_CTX_new();
  if (mctx == ((void *)0))
    goto err;
  if ((ctx = BN_CTX_new_ex(libctx)) == ((void *)0))
    goto err;
  BN_CTX_start(ctx);
  g = BN_CTX_get(ctx);
  pm1 = BN_CTX_get(ctx);
  e = BN_CTX_get(ctx);
  test = BN_CTX_get(ctx);
  tmp = BN_CTX_get(ctx);
  if (tmp == ((void *)0))
    goto err;
  seedlen = params->seedlen;
  if (seedlen == 0)
    seedlen = (size_t)mdsize;
  if (params->seed != ((void *)0))
    seed = params->seed;
  if (!verify) {
    if ((params->p == ((void *)0)) != (params->q == ((void *)0))) {
      *res = 2048;
      goto err;
    }
  } else {
    if ((flags & 1) != 0) {
      if (seed == ((void *)0) || params->pcounter < 0) {
        *res = 512;
        goto err;
      }
    }
    if ((flags & 2) != 0) {
      if (params->g == ((void *)0)) {
        *res = 1024;
        goto err;
      }
    }
  }
  if (params->p != ((void *)0) && ((flags & 1) == 0)) {
    p = params->p;
    q = params->q;
    goto g_only;
  }
  p = BN_CTX_get(ctx);
  q = BN_CTX_get(ctx);
  if (q == ((void *)0))
    goto err;
  if ((seedlen * 8) < N) {
    *res = 262144;
    goto err;
  }
  seed_tmp = CRYPTO_malloc(seedlen, "crypto/ffc/ffc_params_generate.c", 661);
  if (seed_tmp == ((void *)0))
    goto err;
  if (seed == ((void *)0)) {
    if (verify) {
      *res = 512;
      goto err;
    }
    seed = CRYPTO_malloc(seedlen, "crypto/ffc/ffc_params_generate.c", 672);
    if (seed == ((void *)0))
      goto err;
  }
  counter = (int)(4 * L - 1);
  if (verify) {
    if (params->pcounter > counter) {
      *res = 4096;
      goto err;
    }
    counter = params->pcounter;
  }
  n = (int)((L - 1) / (mdsize << 3));
  if (!BN_lshift(test, BN_value_one(), (int)(L - 1)))
    goto err;
  for (; ; ) {
    if (!generate_q_fips186_4(ctx, q, md, qsize, seed, seedlen, seed != params->seed, &m, res, cb))
      goto err;
    if (verify && (BN_cmp(q, params->q) != 0)) {
      *res = 16384;
      goto err;
    }
    if (!BN_GENCB_call(cb, 2, 0))
      goto err;
    if (!BN_GENCB_call(cb, 3, 0))
      goto err;
    memcpy(seed_tmp, seed, seedlen);
    r = generate_p(ctx, md, counter, n, seed_tmp, seedlen, q, p, (int)L, cb, &pcounter, res);
    if (r > 0)
      break;
    if (r < 0)
      goto err;
    if (seed == params->seed) {
      *res = 1;
      goto err;
    }
  }
  if (!BN_GENCB_call(cb, 2, 1))
    goto err;
  if (verify && (pcounter != counter || (BN_cmp(p, params->p) != 0)))
    goto err;
  if ((flags & (1 | 2)) == 1)
    goto pass;
  g_only:
  if ((mont = BN_MONT_CTX_new()) == ((void *)0))
    goto err;
  if (!BN_MONT_CTX_set(mont, p, ctx))
    goto err;
  if (((flags & 2) != 0) && !ossl_ffc_params_validate_unverifiable_g(ctx, mont, p, q, params->g, tmp, res))
    goto err;
  if (!(BN_sub(pm1, p, BN_value_one()) && BN_div(e, ((void *)0), pm1, q, ctx)))
    goto err;
  if ((seed != ((void *)0)) && (params->gindex != -1)) {
    canonical_g = 1;
    if (!generate_canonical_g(ctx, mont, md, g, tmp, p, e, params->gindex, seed, seedlen)) {
      *res = 1024;
      goto err;
    }
    if (verify && BN_cmp(g, params->g) != 0) {
      *res = 32768;
      goto err;
    }
  } else
    if (!verify) {
      if (!generate_unverifiable_g(ctx, mont, g, tmp, p, e, pm1, &hret))
        goto err;
    }
  if (!BN_GENCB_call(cb, 3, 1))
    goto err;
  if (!verify) {
    if (p != params->p) {
      BN_free(params->p);
      params->p = BN_dup(p);
    }
    if (q != params->q) {
      BN_free(params->q);
      params->q = BN_dup(q);
    }
    if (g != params->g) {
      BN_free(params->g);
      params->g = BN_dup(g);
    }
    if (params->p == ((void *)0) || params->q == ((void *)0) || params->g == ((void *)0))
      goto err;
    if (!ossl_ffc_params_set_validate_params(params, seed, seedlen, pcounter))
      goto err;
    params->h = hret;
  }
  pass:
  if ((flags & 2) != 0 && (canonical_g == 0))
    ok = 2;
  else
    ok = 1;
  err:
  if (seed != params->seed)
    CRYPTO_free(seed, "crypto/ffc/ffc_params_generate.c", 812);
  CRYPTO_free(seed_tmp, "crypto/ffc/ffc_params_generate.c", 813);
  if (ctx != ((void *)0))
    BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  BN_MONT_CTX_free(mont);
  EVP_MD_CTX_free(mctx);
  EVP_MD_free(md);
  return ok;
}

c_fn int ossl_ffc_params_FIPS186_2_gen_verify(OSSL_LIB_CTX * libctx, FFC_PARAMS * params, int mode, int type, size_t L, size_t N, int * res, BN_GENCB * cb) {
  int ok = 0;
  unsigned char seed[32];
  unsigned char buf[32];
  BIGNUM * r0;
  BIGNUM * test;
  BIGNUM * tmp;
  BIGNUM * g = ((void *)0);
  BIGNUM * q = ((void *)0);
  BIGNUM * p = ((void *)0);
  BN_MONT_CTX * mont = ((void *)0);
  EVP_MD * md = ((void *)0);
  int md_size;
  size_t qsize;
  int n = 0;
  int m = 0;
  int counter = 0;
  int pcounter = 0;
  int use_random_seed;
  int rv;
  BN_CTX * ctx = ((void *)0);
  int hret = -1;
  unsigned char * seed_in = params->seed;
  size_t seed_len = params->seedlen;
  int verify = (mode == 0);
  unsigned int flags = verify ? params->flags : 0;
  const char * def_name;
  *res = 0;
  if (params->mdname != ((void *)0)) {
    md = EVP_MD_fetch(libctx, params->mdname, params->mdprops);
  } else {
    if (N == 0)
      N = (L >= 2048 ? 32 : 20) * 8;
    def_name = default_mdname(N);
    if (def_name == ((void *)0)) {
      *res = 32;
      goto err;
    }
    md = EVP_MD_fetch(libctx, def_name, params->mdprops);
  }
  if (md == ((void *)0))
    goto err;
  md_size = EVP_MD_get_size(md);
  if (md_size <= 0)
    goto err;
  if (N == 0)
    N = md_size * 8;
  qsize = N >> 3;
  if (L < 512) {
    *res = 131072;
    goto err;
  }
  if (qsize != 20 && qsize != 28 && qsize != 32) {
    *res = 32;
    goto err;
  }
  L = (L + 63) / 64 * 64;
  if (seed_in != ((void *)0)) {
    if (seed_len < qsize) {
      *res = 262144;
      goto err;
    }
    if (seed_len > qsize)
      seed_len = qsize;
    memcpy(seed, seed_in, seed_len);
  }
  ctx = BN_CTX_new_ex(libctx);
  if (ctx == ((void *)0))
    goto err;
  BN_CTX_start(ctx);
  r0 = BN_CTX_get(ctx);
  g = BN_CTX_get(ctx);
  q = BN_CTX_get(ctx);
  p = BN_CTX_get(ctx);
  tmp = BN_CTX_get(ctx);
  test = BN_CTX_get(ctx);
  if (test == ((void *)0))
    goto err;
  if (!BN_lshift(test, BN_value_one(), (int)(L - 1)))
    goto err;
  if (!verify) {
    if ((params->p != ((void *)0)) != (params->q != ((void *)0))) {
      *res = 2048;
      goto err;
    }
  } else {
    if ((flags & 1) != 0) {
      if (seed_in == ((void *)0) || params->pcounter < 0) {
        *res = 512;
        goto err;
      }
    }
    if ((flags & 2) != 0) {
      if (params->g == ((void *)0)) {
        *res = 1024;
        goto err;
      }
    }
  }
  if (params->p != ((void *)0) && ((flags & 1) == 0)) {
    p = params->p;
    q = params->q;
    goto g_only;
  }
  use_random_seed = (seed_in == ((void *)0));
  for (; ; ) {
    if (!generate_q_fips186_2(ctx, q, md, buf, seed, qsize, use_random_seed, &m, res, cb))
      goto err;
    if (!BN_GENCB_call(cb, 2, 0))
      goto err;
    if (!BN_GENCB_call(cb, 3, 0))
      goto err;
    n = (int)((L - 1) / 160);
    counter = (int)(4 * L - 1);
    if (verify) {
      if (params->pcounter > counter) {
        *res = 4096;
        goto err;
      }
      counter = params->pcounter;
    }
    rv = generate_p(ctx, md, counter, n, buf, qsize, q, p, (int)L, cb, &pcounter, res);
    if (rv > 0)
      break;
    if (rv == -1)
      goto err;
    use_random_seed = 1;
  }
  if (!BN_GENCB_call(cb, 2, 1))
    goto err;
  if (verify) {
    if (pcounter != counter) {
      *res = 65536;
      goto err;
    }
    if (BN_cmp(p, params->p) != 0) {
      *res = 8192;
      goto err;
    }
  }
  if ((flags & (1 | 2)) == 1)
    goto pass;
  g_only:
  if ((mont = BN_MONT_CTX_new()) == ((void *)0))
    goto err;
  if (!BN_MONT_CTX_set(mont, p, ctx))
    goto err;
  if (!verify) {
    if (!BN_sub(test, p, BN_value_one()))
      goto err;
    if (!BN_div(r0, ((void *)0), test, q, ctx))
      goto err;
    if (!generate_unverifiable_g(ctx, mont, g, tmp, p, r0, test, &hret))
      goto err;
  } else
    if (((flags & 2) != 0) && !ossl_ffc_params_validate_unverifiable_g(ctx, mont, p, q, params->g, tmp, res)) {
      goto err;
    }
  if (!BN_GENCB_call(cb, 3, 1))
    goto err;
  if (!verify) {
    if (p != params->p) {
      BN_free(params->p);
      params->p = BN_dup(p);
    }
    if (q != params->q) {
      BN_free(params->q);
      params->q = BN_dup(q);
    }
    if (g != params->g) {
      BN_free(params->g);
      params->g = BN_dup(g);
    }
    if (params->p == ((void *)0) || params->q == ((void *)0) || params->g == ((void *)0))
      goto err;
    if (!ossl_ffc_params_set_validate_params(params, seed, qsize, pcounter))
      goto err;
    params->h = hret;
  }
  pass:
  if ((flags & 2) != 0)
    ok = 2;
  else
    ok = 1;
  err:
  if (ctx != ((void *)0))
    BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  BN_MONT_CTX_free(mont);
  EVP_MD_free(md);
  return ok;
}

c_fn int ossl_ffc_params_FIPS186_4_generate(OSSL_LIB_CTX * libctx, FFC_PARAMS * params, int type, size_t L, size_t N, int * res, BN_GENCB * cb) {
  return ossl_ffc_params_FIPS186_4_gen_verify(libctx, params, 1, type, L, N, res, cb);
}

c_fn int ossl_ffc_params_FIPS186_2_generate(OSSL_LIB_CTX * libctx, FFC_PARAMS * params, int type, size_t L, size_t N, int * res, BN_GENCB * cb) {
  if (!ossl_ffc_params_FIPS186_2_gen_verify(libctx, params, 1, type, L, N, res, cb))
    return 0;
  ossl_ffc_params_enable_flags(params, 4, 1);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoFfc.FfcParamsGenerate
