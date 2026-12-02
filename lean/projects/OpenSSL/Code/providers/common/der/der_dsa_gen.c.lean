import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommonDer.DerDsaGen

open C99

c_tu_begin sourceTU "providers/common/der/der_dsa_gen.c"

c_global const unsigned char ossl_der_oid_id_dsa[9] = {
  6, 7, 42, 134, 72, 206, 56, 4,
  1
};

c_global const unsigned char ossl_der_oid_id_dsa_with_sha1[9] = {
  6, 7, 42, 134, 72, 206, 56, 4,
  3
};

c_global const unsigned char ossl_der_oid_id_dsa_with_sha224[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 1
};

c_global const unsigned char ossl_der_oid_id_dsa_with_sha256[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 2
};

c_global const unsigned char ossl_der_oid_id_dsa_with_sha384[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 3
};

c_global const unsigned char ossl_der_oid_id_dsa_with_sha512[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 4
};

c_global const unsigned char ossl_der_oid_id_dsa_with_sha3_224[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 5
};

c_global const unsigned char ossl_der_oid_id_dsa_with_sha3_256[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 6
};

c_global const unsigned char ossl_der_oid_id_dsa_with_sha3_384[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 7
};

c_global const unsigned char ossl_der_oid_id_dsa_with_sha3_512[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 8
};

c_tu_end sourceTU

end OpenSSL.ProvidersCommonDer.DerDsaGen
