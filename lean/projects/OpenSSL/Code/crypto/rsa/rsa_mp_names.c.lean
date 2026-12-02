import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaMpNames

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_mp_names.c"

c_global const char * ossl_rsa_mp_factor_names[11] = {
  "rsa-factor1", "rsa-factor2", "rsa-factor3", "rsa-factor4", "rsa-factor5", "rsa-factor6", "rsa-factor7", "rsa-factor8",
  "rsa-factor9", "rsa-factor10", ((void *)0)
};

c_global const char * ossl_rsa_mp_exp_names[11] = {
  "rsa-exponent1", "rsa-exponent2", "rsa-exponent3", "rsa-exponent4", "rsa-exponent5", "rsa-exponent6", "rsa-exponent7", "rsa-exponent8",
  "rsa-exponent9", "rsa-exponent10", ((void *)0)
};

c_global const char * ossl_rsa_mp_coeff_names[10] = {
  "rsa-coefficient1", "rsa-coefficient2", "rsa-coefficient3", "rsa-coefficient4", "rsa-coefficient5", "rsa-coefficient6", "rsa-coefficient7", "rsa-coefficient8",
  "rsa-coefficient9", ((void *)0)
};

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaMpNames
