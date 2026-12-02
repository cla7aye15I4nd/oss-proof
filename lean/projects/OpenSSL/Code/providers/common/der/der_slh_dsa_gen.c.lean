import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommonDer.DerSlhDsaGen

open C99

c_tu_begin sourceTU "providers/common/der/der_slh_dsa_gen.c"

c_global const unsigned char ossl_der_oid_id_slh_dsa_sha2_128s[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 20
};

c_global const unsigned char ossl_der_oid_id_slh_dsa_sha2_128f[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 21
};

c_global const unsigned char ossl_der_oid_id_slh_dsa_sha2_192s[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 22
};

c_global const unsigned char ossl_der_oid_id_slh_dsa_sha2_192f[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 23
};

c_global const unsigned char ossl_der_oid_id_slh_dsa_sha2_256s[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 24
};

c_global const unsigned char ossl_der_oid_id_slh_dsa_sha2_256f[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 25
};

c_global const unsigned char ossl_der_oid_id_slh_dsa_shake_128s[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 26
};

c_global const unsigned char ossl_der_oid_id_slh_dsa_shake_128f[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 27
};

c_global const unsigned char ossl_der_oid_id_slh_dsa_shake_192s[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 28
};

c_global const unsigned char ossl_der_oid_id_slh_dsa_shake_192f[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 29
};

c_global const unsigned char ossl_der_oid_id_slh_dsa_shake_256s[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 30
};

c_global const unsigned char ossl_der_oid_id_slh_dsa_shake_256f[11] = {
  6, 9, 96, 134, 72, 1, 101, 3,
  4, 3, 31
};

c_tu_end sourceTU

end OpenSSL.ProvidersCommonDer.DerSlhDsaGen
