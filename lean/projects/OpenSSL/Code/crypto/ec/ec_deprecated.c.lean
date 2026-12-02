import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcDeprecated

open C99

c_tu_begin sourceTU "crypto/ec/ec_deprecated.c"


c_typedef unsigned long size_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2binpad(const BIGNUM * a, unsigned char * to, int tolen);

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto EC_POINT * EC_POINT_new(const EC_GROUP * group);

c_proto void EC_POINT_clear_free(EC_POINT * point);

c_proto int EC_POINT_oct2point(const EC_GROUP * group, EC_POINT * p, const unsigned char * buf, size_t len, BN_CTX * ctx);

c_proto size_t EC_POINT_point2buf(const EC_GROUP * group, const EC_POINT * point, point_conversion_form_t form, unsigned char * * pbuf, BN_CTX * ctx);

c_fn BIGNUM * EC_POINT_point2bn(const EC_GROUP * group, const EC_POINT * point, point_conversion_form_t form, BIGNUM * ret, BN_CTX * ctx) {
  size_t buf_len = 0;
  unsigned char * buf;
  buf_len = EC_POINT_point2buf(group, point, form, &buf, ctx);
  if (buf_len == 0 || buf_len > 2147483647)
    return ((void *)0);
  ret = BN_bin2bn(buf, (int)buf_len, ret);
  CRYPTO_free(buf, "crypto/ec/ec_deprecated.c", 36);
  return ret;
}

c_fn EC_POINT * EC_POINT_bn2point(const EC_GROUP * group, const BIGNUM * bn, EC_POINT * point, BN_CTX * ctx) {
  int buf_len = 0;
  unsigned char * buf;
  EC_POINT * ret;
  if ((buf_len = ((BN_num_bits(bn) + 7) / 8)) == 0)
    buf_len = 1;
  if ((buf = CRYPTO_malloc(buf_len, "crypto/ec/ec_deprecated.c", 50)) == ((void *)0))
    return ((void *)0);
  if (BN_bn2binpad(bn, buf, buf_len) < 0) {
    CRYPTO_free(buf, "crypto/ec/ec_deprecated.c", 54);
    return ((void *)0);
  }
  if (point == ((void *)0)) {
    if ((ret = EC_POINT_new(group)) == ((void *)0)) {
      CRYPTO_free(buf, "crypto/ec/ec_deprecated.c", 60);
      return ((void *)0);
    }
  } else
    ret = point;
  if (!EC_POINT_oct2point(group, ret, buf, buf_len, ctx)) {
    if (ret != point)
      EC_POINT_clear_free(ret);
    CRYPTO_free(buf, "crypto/ec/ec_deprecated.c", 69);
    return ((void *)0);
  }
  CRYPTO_free(buf, "crypto/ec/ec_deprecated.c", 73);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcDeprecated
