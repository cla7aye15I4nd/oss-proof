import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommonDer.DerWrapGen

open C99

c_tu_begin sourceTU "providers/common/der/der_wrap_gen.c"

c_global const unsigned char ossl_der_oid_id_alg_CMS3DESwrap[13] = {
  6, 11, 42, 134, 72, 134, 247, 13,
  1, 9, 16, 3, 6
};

c_global const unsigned char ossl_der_oid_id_aes128_wrap[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 1, 5
};

c_global const unsigned char ossl_der_oid_id_aes192_wrap[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 1, 25
};

c_global const unsigned char ossl_der_oid_id_aes256_wrap[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 1, 45
};

c_tu_end sourceTU

end OpenSSL.ProvidersCommonDer.DerWrapGen
