import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommonDer.DerHkdfGen

open C99

c_tu_begin sourceTU "providers/common/der/der_hkdf_gen.c"

c_global const unsigned char ossl_der_oid_id_alg_hkdf_with_sha256[13] = {
  6, 11, 42, 134, 72, 134, 247, 13,
  1, 9, 16, 3, 28
};

c_global const unsigned char ossl_der_oid_id_alg_hkdf_with_sha384[13] = {
  6, 11, 42, 134, 72, 134, 247, 13,
  1, 9, 16, 3, 29
};

c_global const unsigned char ossl_der_oid_id_alg_hkdf_with_sha512[13] = {
  6, 11, 42, 134, 72, 134, 247, 13,
  1, 9, 16, 3, 30
};

c_tu_end sourceTU

end OpenSSL.ProvidersCommonDer.DerHkdfGen
