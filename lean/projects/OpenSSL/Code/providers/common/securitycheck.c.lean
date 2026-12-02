import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommon.Securitycheck

open C99

c_tu_begin sourceTU "providers/common/securitycheck.c"


c_typedef unsigned long size_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct dh_st;

c_typedef struct dh_st DH;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_proto int BN_num_bits(const BIGNUM * a);

c_proto extern int RSA_bits(const RSA * rsa);

c_proto extern int RSA_test_flags(const RSA * r, int flags);

c_proto extern int DH_get_nid(const DH * dh);

c_proto extern const BIGNUM * DH_get0_p(const DH * dh);

c_proto extern const BIGNUM * DH_get0_q(const DH * dh);

c_proto extern const BIGNUM * DSA_get0_p(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_q(const DSA * d);

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_proto int EC_GROUP_order_bits(const EC_GROUP * group);

c_proto int EC_GROUP_get_curve_name(const EC_GROUP * group);

c_proto const char * EC_curve_nid2nist(int nid);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ossl_kdf_check_key_size(size_t keylen);

c_fn int ossl_rsa_key_op_get_protect(const RSA * rsa, int operation, int * outprotect) {
  int protect = 0;
  switch (operation) {
  case (1 << 4):
  case (1 << 14):
    protect = 1;
  case (1 << 5):
  case (1 << 15):
    break;
  case (1 << 12):
  case (1 << 9):
    protect = 1;
  case (1 << 6):
  case (1 << 13):
  case (1 << 10):
    if (RSA_test_flags(rsa, 61440) == 4096) {
      (ERR_new(), ERR_set_debug("providers/common/securitycheck.c", 47, __func__), ERR_set_error)(57, 178, "operation: %d", operation);
      return 0;
    }
  break;
  default:
    (ERR_new(), ERR_set_debug("providers/common/securitycheck.c", 54, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "invalid operation: %d", operation);
  return 0;
  }
  *outprotect = protect;
  return 1;
}

c_fn int ossl_rsa_check_key_size(const RSA * rsa, int protect) {
  int sz = RSA_bits(rsa);
  if (protect ? (sz < 2048) : (sz < 1024))
    return 0;
  return 1;
}

c_fn int ossl_kdf_check_key_size(size_t keylen) {
  return (keylen * 8) >= 112;
}

c_fn int ossl_mac_check_key_size(size_t keylen) {
  return ossl_kdf_check_key_size(keylen);
}

c_fn int ossl_ec_check_curve_allowed(const EC_GROUP * group) {
  const char * curve_name;
  int nid = EC_GROUP_get_curve_name(group);
  if (nid == 0)
    return 0;
  curve_name = EC_curve_nid2nist(nid);
  if (curve_name == ((void *)0))
    return 0;
  return 1;
}

c_fn int ossl_ec_check_security_strength(const EC_GROUP * group, int protect) {
  int strength = EC_GROUP_order_bits(group) / 2;
  if (strength < 80)
    return 0;
  if (protect && strength < 112)
    return 0;
  return 1;
}

c_fn int ossl_dsa_check_key(const DSA * dsa, int sign) {
  size_t L;
  size_t N;
  const BIGNUM * p;
  const BIGNUM * q;
  if (dsa == ((void *)0))
    return 0;
  p = DSA_get0_p(dsa);
  q = DSA_get0_q(dsa);
  if (p == ((void *)0) || q == ((void *)0))
    return 0;
  L = BN_num_bits(p);
  N = BN_num_bits(q);
  if (!sign) {
    if (L < 512 || N < 160)
      return 0;
    if (L < 2048 || N < 224)
      return 1;
  }
  if (L == 2048 && (N == 224 || N == 256))
    return 1;
  return (L == 3072 && N == 256);
}

c_fn int ossl_dh_check_key(const DH * dh) {
  size_t L;
  size_t N;
  const BIGNUM * p;
  const BIGNUM * q;
  if (dh == ((void *)0))
    return 0;
  p = DH_get0_p(dh);
  q = DH_get0_q(dh);
  if (p == ((void *)0) || q == ((void *)0))
    return 0;
  L = BN_num_bits(p);
  if (L < 2048)
    return 0;
  if (DH_get_nid(dh))
    return 1;
  N = BN_num_bits(q);
  return (L == 2048 && (N == 224 || N == 256));
}

c_tu_end sourceTU

end OpenSSL.ProvidersCommon.Securitycheck
