import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommonDer.DerEcGen

open C99

c_tu_begin sourceTU "providers/common/der/der_ec_gen.c"

c_global const unsigned char ossl_der_oid_ecdsa_with_SHA1[9] = {
  6, 7, 42, 134, 72, 206, 61, 4,
  1
};

c_global const unsigned char ossl_der_oid_id_ecPublicKey[9] = {
  6, 7, 42, 134, 72, 206, 61, 2,
  1
};

c_global const unsigned char ossl_der_oid_c2pnb163v1[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 1
};

c_global const unsigned char ossl_der_oid_c2pnb163v2[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 2
};

c_global const unsigned char ossl_der_oid_c2pnb163v3[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 3
};

c_global const unsigned char ossl_der_oid_c2pnb176w1[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 4
};

c_global const unsigned char ossl_der_oid_c2tnb191v1[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 5
};

c_global const unsigned char ossl_der_oid_c2tnb191v2[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 6
};

c_global const unsigned char ossl_der_oid_c2tnb191v3[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 7
};

c_global const unsigned char ossl_der_oid_c2onb191v4[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 8
};

c_global const unsigned char ossl_der_oid_c2onb191v5[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 9
};

c_global const unsigned char ossl_der_oid_c2pnb208w1[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 10
};

c_global const unsigned char ossl_der_oid_c2tnb239v1[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 11
};

c_global const unsigned char ossl_der_oid_c2tnb239v2[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 12
};

c_global const unsigned char ossl_der_oid_c2tnb239v3[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 13
};

c_global const unsigned char ossl_der_oid_c2onb239v4[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 14
};

c_global const unsigned char ossl_der_oid_c2onb239v5[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 15
};

c_global const unsigned char ossl_der_oid_c2pnb272w1[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 16
};

c_global const unsigned char ossl_der_oid_c2pnb304w1[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 17
};

c_global const unsigned char ossl_der_oid_c2tnb359v1[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 18
};

c_global const unsigned char ossl_der_oid_c2pnb368w1[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 19
};

c_global const unsigned char ossl_der_oid_c2tnb431r1[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  0, 20
};

c_global const unsigned char ossl_der_oid_prime192v1[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  1, 1
};

c_global const unsigned char ossl_der_oid_prime192v2[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  1, 2
};

c_global const unsigned char ossl_der_oid_prime192v3[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  1, 3
};

c_global const unsigned char ossl_der_oid_prime239v1[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  1, 4
};

c_global const unsigned char ossl_der_oid_prime239v2[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  1, 5
};

c_global const unsigned char ossl_der_oid_prime239v3[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  1, 6
};

c_global const unsigned char ossl_der_oid_prime256v1[10] = {
  6, 8, 42, 134, 72, 206, 61, 3,
  1, 7
};

c_global const unsigned char ossl_der_oid_ecdsa_with_SHA224[10] = {
  6, 8, 42, 134, 72, 206, 61, 4,
  3, 1
};

c_global const unsigned char ossl_der_oid_ecdsa_with_SHA256[10] = {
  6, 8, 42, 134, 72, 206, 61, 4,
  3, 2
};

c_global const unsigned char ossl_der_oid_ecdsa_with_SHA384[10] = {
  6, 8, 42, 134, 72, 206, 61, 4,
  3, 3
};

c_global const unsigned char ossl_der_oid_ecdsa_with_SHA512[10] = {
  6, 8, 42, 134, 72, 206, 61, 4,
  3, 4
};

c_global const unsigned char ossl_der_oid_id_ecdsa_with_sha3_224[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 9
};

c_global const unsigned char ossl_der_oid_id_ecdsa_with_sha3_256[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 10
};

c_global const unsigned char ossl_der_oid_id_ecdsa_with_sha3_384[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 11
};

c_global const unsigned char ossl_der_oid_id_ecdsa_with_sha3_512[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 12
};

c_tu_end sourceTU

end OpenSSL.ProvidersCommonDer.DerEcGen
