import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommonDer.DerMlDsaGen

open C99

c_tu_begin sourceTU "providers/common/der/der_ml_dsa_gen.c"

c_global const unsigned char ossl_der_oid_id_ml_dsa_44[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 17
};

c_global const unsigned char ossl_der_oid_id_ml_dsa_65[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 18
};

c_global const unsigned char ossl_der_oid_id_ml_dsa_87[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 19
};

c_tu_end sourceTU

end OpenSSL.ProvidersCommonDer.DerMlDsaGen
