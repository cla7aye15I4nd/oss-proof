import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSlhDsa.SlhParams

open C99

c_tu_begin sourceTU "crypto/slh_dsa/slh_params.c"


c_typedef unsigned long size_t;

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_struct slh_dsa_params_st {
  const char * alg;
  int type;
  int is_shake;
  uint32_t n;
  uint32_t h;
  uint32_t d;
  uint32_t hm;
  uint32_t a;
  uint32_t k;
  uint32_t m;
  uint32_t security_category;
  uint32_t pk_len;
  uint32_t sig_len;
  size_t sha2_h_and_t_bound;
};

c_typedef struct slh_dsa_params_st SLH_DSA_PARAMS;

c_global static const SLH_DSA_PARAMS slh_dsa_params[13] = {
  {
    "SLH-DSA-SHA2-128s", 1460, 0, 16, (7 * 9), 7, 9, 12,
    14, 30, 1, 32, 7856, 64
  }, {
    "SLH-DSA-SHAKE-128s", 1466, 1, 16, (7 * 9), 7, 9, 12,
    14, 30, 1, 32, 7856
  }, {
    "SLH-DSA-SHA2-128f", 1461, 0, 16, (22 * 3), 22, 3, 6,
    33, 34, 1, 32, 17088, 64
  }, {
    "SLH-DSA-SHAKE-128f", 1467, 1, 16, (22 * 3), 22, 3, 6,
    33, 34, 1, 32, 17088
  }, {
    "SLH-DSA-SHA2-192s", 1462, 0, 24, (7 * 9), 7, 9, 14,
    17, 39, 3, 48, 16224, 128
  }, {
    "SLH-DSA-SHAKE-192s", 1468, 1, 24, (7 * 9), 7, 9, 14,
    17, 39, 3, 48, 16224
  }, {
    "SLH-DSA-SHA2-192f", 1463, 0, 24, (22 * 3), 22, 3, 8,
    33, 42, 3, 48, 35664, 128
  }, {
    "SLH-DSA-SHAKE-192f", 1469, 1, 24, (22 * 3), 22, 3, 8,
    33, 42, 3, 48, 35664
  },
  {
    "SLH-DSA-SHA2-256s", 1464, 0, 32, (8 * 8), 8, 8, 14,
    22, 47, 5, 64, 29792, 128
  }, {
    "SLH-DSA-SHAKE-256s", 1470, 1, 32, (8 * 8), 8, 8, 14,
    22, 47, 5, 64, 29792
  }, {
    "SLH-DSA-SHA2-256f", 1465, 0, 32, (17 * 4), 17, 4, 9,
    35, 49, 5, 64, 49856, 128
  }, {
    "SLH-DSA-SHAKE-256f", 1471, 1, 32, (17 * 4), 17, 4, 9,
    35, 49, 5, 64, 49856
  }, { ((void *)0) }
};

c_fn const SLH_DSA_PARAMS * ossl_slh_dsa_params_get(const char * alg) {
  const SLH_DSA_PARAMS * p;
  if (alg == ((void *)0))
    return ((void *)0);
  for (p = slh_dsa_params; p->alg != ((void *)0); ++p) {
    if (strcmp(p->alg, alg) == 0)
      return p;
  }
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoSlhDsa.SlhParams
