import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnConst

open C99

c_tu_begin sourceTU "crypto/bn/bn_const.c"

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_global extern const BIGNUM ossl_bignum_modp_1536_p;

c_global extern const BIGNUM ossl_bignum_modp_2048_p;

c_global extern const BIGNUM ossl_bignum_modp_3072_p;

c_global extern const BIGNUM ossl_bignum_modp_4096_p;

c_global extern const BIGNUM ossl_bignum_modp_6144_p;

c_global extern const BIGNUM ossl_bignum_modp_8192_p;

c_fn BIGNUM * BN_get_rfc2409_prime_768(BIGNUM * bn) {
  static const unsigned char RFC2409_PRIME_768[96] = {
    255, 255, 255, 255, 255, 255, 255, 255,
    201, 15, 218, 162, 33, 104, 194, 52,
    196, 198, 98, 139, 128, 220, 28, 209,
    41, 2, 78, 8, 138, 103, 204, 116,
    2, 11, 190, 166, 59, 19, 155, 34,
    81, 74, 8, 121, 142, 52, 4, 221,
    239, 149, 25, 179, 205, 58, 67, 27,
    48, 43, 10, 109, 242, 95, 20, 55,
    79, 225, 53, 109, 109, 81, 194, 69,
    228, 133, 181, 118, 98, 94, 126, 198,
    244, 76, 66, 233, 166, 58, 54, 32,
    255, 255, 255, 255, 255, 255, 255, 255
  };
  return BN_bin2bn(RFC2409_PRIME_768, (sizeof((RFC2409_PRIME_768))), bn);
}

c_fn BIGNUM * BN_get_rfc2409_prime_1024(BIGNUM * bn) {
  static const unsigned char RFC2409_PRIME_1024[128] = {
    255, 255, 255, 255, 255, 255, 255, 255,
    201, 15, 218, 162, 33, 104, 194, 52,
    196, 198, 98, 139, 128, 220, 28, 209,
    41, 2, 78, 8, 138, 103, 204, 116,
    2, 11, 190, 166, 59, 19, 155, 34,
    81, 74, 8, 121, 142, 52, 4, 221,
    239, 149, 25, 179, 205, 58, 67, 27,
    48, 43, 10, 109, 242, 95, 20, 55,
    79, 225, 53, 109, 109, 81, 194, 69,
    228, 133, 181, 118, 98, 94, 126, 198,
    244, 76, 66, 233, 166, 55, 237, 107,
    11, 255, 92, 182, 244, 6, 183, 237,
    238, 56, 107, 251, 90, 137, 159, 165,
    174, 159, 36, 17, 124, 75, 31, 230,
    73, 40, 102, 81, 236, 230, 83, 129,
    255, 255, 255, 255, 255, 255, 255, 255
  };
  return BN_bin2bn(RFC2409_PRIME_1024, (sizeof((RFC2409_PRIME_1024))), bn);
}

c_fn BIGNUM * BN_get_rfc3526_prime_1536(BIGNUM * bn) {
  return (bn != ((void *)0)) ? BN_copy(bn, &ossl_bignum_modp_1536_p) : BN_dup(&ossl_bignum_modp_1536_p);
}

c_fn BIGNUM * BN_get_rfc3526_prime_2048(BIGNUM * bn) {
  return (bn != ((void *)0)) ? BN_copy(bn, &ossl_bignum_modp_2048_p) : BN_dup(&ossl_bignum_modp_2048_p);
}

c_fn BIGNUM * BN_get_rfc3526_prime_3072(BIGNUM * bn) {
  return (bn != ((void *)0)) ? BN_copy(bn, &ossl_bignum_modp_3072_p) : BN_dup(&ossl_bignum_modp_3072_p);
}

c_fn BIGNUM * BN_get_rfc3526_prime_4096(BIGNUM * bn) {
  return (bn != ((void *)0)) ? BN_copy(bn, &ossl_bignum_modp_4096_p) : BN_dup(&ossl_bignum_modp_4096_p);
}

c_fn BIGNUM * BN_get_rfc3526_prime_6144(BIGNUM * bn) {
  return (bn != ((void *)0)) ? BN_copy(bn, &ossl_bignum_modp_6144_p) : BN_dup(&ossl_bignum_modp_6144_p);
}

c_fn BIGNUM * BN_get_rfc3526_prime_8192(BIGNUM * bn) {
  return (bn != ((void *)0)) ? BN_copy(bn, &ossl_bignum_modp_8192_p) : BN_dup(&ossl_bignum_modp_8192_p);
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnConst
