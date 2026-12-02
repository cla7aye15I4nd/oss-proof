import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommonDer.DerDigestsGen

open C99

c_tu_begin sourceTU "providers/common/der/der_digests_gen.c"

c_global const unsigned char ossl_der_oid_sigAlgs[10] = {
  6, 8, 96, 134, 72, 1, 101, 3,
  4, 3
};

c_global const unsigned char ossl_der_oid_id_sha1[7] = { 6, 5, 43, 14, 3, 2, 26 };

c_global const unsigned char ossl_der_oid_id_md2[10] = {
  6, 8, 42, 134, 72, 134, 247, 13,
  2, 2
};

c_global const unsigned char ossl_der_oid_id_md5[10] = {
  6, 8, 42, 134, 72, 134, 247, 13,
  2, 5
};

c_global const unsigned char ossl_der_oid_id_sha256[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 2, 1
};

c_global const unsigned char ossl_der_oid_id_sha384[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 2, 2
};

c_global const unsigned char ossl_der_oid_id_sha512[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 2, 3
};

c_global const unsigned char ossl_der_oid_id_sha224[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 2, 4
};

c_global const unsigned char ossl_der_oid_id_sha512_224[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 2, 5
};

c_global const unsigned char ossl_der_oid_id_sha512_256[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 2, 6
};

c_global const unsigned char ossl_der_oid_id_sha3_224[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 2, 7
};

c_global const unsigned char ossl_der_oid_id_sha3_256[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 2, 8
};

c_global const unsigned char ossl_der_oid_id_sha3_384[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 2, 9
};

c_global const unsigned char ossl_der_oid_id_sha3_512[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 2, 10
};

c_global const unsigned char ossl_der_oid_id_shake128[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 2, 11
};

c_global const unsigned char ossl_der_oid_id_shake256[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 2, 12
};

c_global const unsigned char ossl_der_oid_id_shake128_len[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 2, 17
};

c_global const unsigned char ossl_der_oid_id_shake256_len[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 2, 18
};

c_global const unsigned char ossl_der_oid_id_KMACWithSHAKE128[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 2, 19
};

c_global const unsigned char ossl_der_oid_id_KMACWithSHAKE256[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 2, 20
};

c_tu_end sourceTU

end OpenSSL.ProvidersCommonDer.DerDigestsGen
