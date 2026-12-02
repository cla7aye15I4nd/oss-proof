import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommonDer.DerEcxGen

open C99

c_tu_begin sourceTU "providers/common/der/der_ecx_gen.c"

c_global const unsigned char ossl_der_oid_id_X25519[5] = { 6, 3, 43, 101, 110 };

c_global const unsigned char ossl_der_oid_id_X448[5] = { 6, 3, 43, 101, 111 };

c_global const unsigned char ossl_der_oid_id_Ed25519[5] = { 6, 3, 43, 101, 112 };

c_global const unsigned char ossl_der_oid_id_Ed448[5] = { 6, 3, 43, 101, 113 };

c_tu_end sourceTU

end OpenSSL.ProvidersCommonDer.DerEcxGen
