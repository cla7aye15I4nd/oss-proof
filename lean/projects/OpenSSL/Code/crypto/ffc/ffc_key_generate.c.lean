import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoFfc.FfcKeyGenerate

open C99

c_tu_begin sourceTU "crypto/ffc/ffc_key_generate.c"


c_typedef unsigned long size_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_typedef unsigned long BN_ULONG;

c_proto const BIGNUM * BN_value_one(void);

c_proto int BN_priv_rand_range_ex(BIGNUM * r, const BIGNUM * range, unsigned int strength, BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto int BN_add_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_lshift(BIGNUM * r, const BIGNUM * a, int n);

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

c_fn int ossl_ffc_generate_private_key(BN_CTX * ctx, const FFC_PARAMS * params, int N, int s, BIGNUM * priv) {
  int ret = 0;
  int qbits = BN_num_bits(params->q);
  BIGNUM * m;
  BIGNUM * two_powN = ((void *)0);
  if (s == 0)
    goto err;
  if (N == 0)
    N = params->keylength ? params->keylength : 2 * s;
  if (N < 2 * s || N > qbits)
    return 0;
  two_powN = BN_new();
  if (two_powN == ((void *)0) || !BN_lshift(two_powN, BN_value_one(), N))
    goto err;
  m = (BN_cmp(two_powN, params->q) > 0) ? params->q : two_powN;
  do {
    if (!BN_priv_rand_range_ex(priv, two_powN, 0, ctx) || !BN_add_word(priv, 1))
      goto err;
    if (BN_cmp(priv, m) < 0)
      break;
  } while (1);
  ret = 1;
  err:
  BN_free(two_powN);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoFfc.FfcKeyGenerate
