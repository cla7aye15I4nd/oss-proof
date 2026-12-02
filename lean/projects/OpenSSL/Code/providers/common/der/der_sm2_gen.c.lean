import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommonDer.DerSm2Gen

open C99

c_tu_begin sourceTU "providers/common/der/der_sm2_gen.c"

c_global const unsigned char ossl_der_oid_sm2_with_SM3[10] = {
  6, 8, 42, 129, 28, 207, 85, 1,
  131, 117
};

c_global const unsigned char ossl_der_oid_curveSM2[10] = {
  6, 8, 42, 129, 28, 207, 85, 1,
  130, 45
};

c_tu_end sourceTU

end OpenSSL.ProvidersCommonDer.DerSm2Gen
