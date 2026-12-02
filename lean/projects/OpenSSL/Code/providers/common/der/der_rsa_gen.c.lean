import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommonDer.DerRsaGen

open C99

c_tu_begin sourceTU "providers/common/der/der_rsa_gen.c"

c_global const unsigned char ossl_der_oid_hashAlgs[10] = {
  6, 8, 96, 134, 72, 1, 101, 3,
  4, 2
};

c_global const unsigned char ossl_der_oid_rsaEncryption[11] = {
  6, 9, 42, 134, 72, 134, 247, 13,
  1, 1, 1
};

c_global const unsigned char ossl_der_oid_id_RSAES_OAEP[11] = {
  6, 9, 42, 134, 72, 134, 247, 13,
  1, 1, 7
};

c_global const unsigned char ossl_der_oid_id_pSpecified[11] = {
  6, 9, 42, 134, 72, 134, 247, 13,
  1, 1, 9
};

c_global const unsigned char ossl_der_oid_id_RSASSA_PSS[11] = {
  6, 9, 42, 134, 72, 134, 247, 13,
  1, 1, 10
};

c_global const unsigned char ossl_der_oid_md2WithRSAEncryption[11] = {
  6, 9, 42, 134, 72, 134, 247, 13,
  1, 1, 2
};

c_global const unsigned char ossl_der_oid_md5WithRSAEncryption[11] = {
  6, 9, 42, 134, 72, 134, 247, 13,
  1, 1, 4
};

c_global const unsigned char ossl_der_oid_sha1WithRSAEncryption[11] = {
  6, 9, 42, 134, 72, 134, 247, 13,
  1, 1, 5
};

c_global const unsigned char ossl_der_oid_sha224WithRSAEncryption[11] = {
  6, 9, 42, 134, 72, 134, 247, 13,
  1, 1, 14
};

c_global const unsigned char ossl_der_oid_sha256WithRSAEncryption[11] = {
  6, 9, 42, 134, 72, 134, 247, 13,
  1, 1, 11
};

c_global const unsigned char ossl_der_oid_sha384WithRSAEncryption[11] = {
  6, 9, 42, 134, 72, 134, 247, 13,
  1, 1, 12
};

c_global const unsigned char ossl_der_oid_sha512WithRSAEncryption[11] = {
  6, 9, 42, 134, 72, 134, 247, 13,
  1, 1, 13
};

c_global const unsigned char ossl_der_oid_sha512_224WithRSAEncryption[11] = {
  6, 9, 42, 134, 72, 134, 247, 13,
  1, 1, 15
};

c_global const unsigned char ossl_der_oid_sha512_256WithRSAEncryption[11] = {
  6, 9, 42, 134, 72, 134, 247, 13,
  1, 1, 16
};

c_global const unsigned char ossl_der_oid_id_mgf1[11] = {
  6, 9, 42, 134, 72, 134, 247, 13,
  1, 1, 8
};

c_global const unsigned char ossl_der_oid_id_rsassa_pkcs1_v1_5_with_sha3_224[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 13
};

c_global const unsigned char ossl_der_oid_id_rsassa_pkcs1_v1_5_with_sha3_256[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 14
};

c_global const unsigned char ossl_der_oid_id_rsassa_pkcs1_v1_5_with_sha3_384[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 15
};

c_global const unsigned char ossl_der_oid_id_rsassa_pkcs1_v1_5_with_sha3_512[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 16
};

c_global const unsigned char ossl_der_oid_md4WithRSAEncryption[11] = {
  6, 9, 42, 134, 72, 134, 247, 13,
  1, 1, 3
};

c_global const unsigned char ossl_der_oid_ripemd160WithRSAEncryption[8] = { 6, 6, 43, 36, 3, 3, 1, 2 };

c_global const unsigned char ossl_der_oid_mdc2WithRSASignature[7] = { 6, 5, 43, 14, 3, 2, 14 };

c_tu_end sourceTU

end OpenSSL.ProvidersCommonDer.DerRsaGen
