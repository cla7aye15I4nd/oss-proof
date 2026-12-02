import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoMlDsa.MlDsaParams

open C99

c_tu_begin sourceTU "crypto/ml_dsa/ml_dsa_params.c"


c_typedef unsigned long size_t;

c_struct ml_dsa_params_st {
  const char * alg;
  int evp_type;
  int tau;
  int bit_strength;
  int gamma1;
  int gamma2;
  size_t k;
  size_t l;
  int eta;
  int beta;
  int omega;
  int security_category;
  size_t sk_len;
  size_t pk_len;
  size_t sig_len;
};

c_typedef struct ml_dsa_params_st ML_DSA_PARAMS;

c_global static const ML_DSA_PARAMS ml_dsa_params[4] = { {
    "ML-DSA-44", 1457, 39, 128, (1 << 17), ((8380417 - 1) / 88), 4, 4,
    2, 78, 80, 2, 2560, 1312, 2420
  }, {
    "ML-DSA-65", 1458, 49, 192, (1 << 19), ((8380417 - 1) / 32), 6, 5,
    4, 196, 55, 3, 4032, 1952, 3309
  }, {
    "ML-DSA-87", 1459, 60, 256, (1 << 19), ((8380417 - 1) / 32), 8, 7,
    2, 120, 75, 5, 4896, 2592, 4627
  }, { ((void *)0) } };

c_fn const ML_DSA_PARAMS * ossl_ml_dsa_params_get(int evp_type) {
  const ML_DSA_PARAMS * p;
  for (p = ml_dsa_params; p->alg != ((void *)0); ++p) {
    if (p->evp_type == evp_type)
      return p;
  }
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoMlDsa.MlDsaParams
