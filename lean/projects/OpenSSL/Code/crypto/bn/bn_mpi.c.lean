import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnMpi

open C99

c_tu_begin sourceTU "crypto/bn/bn_mpi.c"

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_typedef unsigned long BN_ULONG;

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2bin(const BIGNUM * a, unsigned char * to);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_clear_bit(BIGNUM * a, int n);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_fn int BN_bn2mpi(const BIGNUM * a, unsigned char * d) {
  int bits;
  int num = 0;
  int ext = 0;
  long l;
  bits = BN_num_bits(a);
  num = (bits + 7) / 8;
  if (bits > 0) {
    ext = ((bits & 7) == 0);
  }
  if (d == ((void *)0))
    return (num + 4 + ext);
  l = num + ext;
  d[0] = (unsigned char)(l >> 24) & 255;
  d[1] = (unsigned char)(l >> 16) & 255;
  d[2] = (unsigned char)(l >> 8) & 255;
  d[3] = (unsigned char)(l) & 255;
  if (ext)
    d[4] = 0;
  num = BN_bn2bin(a, &(d[4 + ext]));
  if (a->neg)
    d[4] |= 128;
  return (num + 4 + ext);
}

c_fn BIGNUM * BN_mpi2bn(const unsigned char * d, int n, BIGNUM * ain) {
  long len;
  int neg = 0;
  BIGNUM * a = ((void *)0);
  if (n < 4 || (d[0] & 128) != 0) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_mpi.c", 49, __func__), ERR_set_error)((3), (106), ((void *)0));
    return ((void *)0);
  }
  len = ((long)d[0] << 24) | ((long)d[1] << 16) | ((int)d[2] << 8) | (int)d[3];
  if ((len + 4) != n) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_mpi.c", 54, __func__), ERR_set_error)((3), (104), ((void *)0));
    return ((void *)0);
  }
  if (ain == ((void *)0))
    a = BN_new();
  else
    a = ain;
  if (a == ((void *)0))
    return ((void *)0);
  if (len == 0) {
    a->neg = 0;
    a->top = 0;
    return a;
  }
  d += 4;
  if ((*d) & 128)
    neg = 1;
  if (BN_bin2bn(d, (int)len, a) == ((void *)0)) {
    if (ain == ((void *)0))
      BN_free(a);
    return ((void *)0);
  }
  a->neg = neg;
  if (neg) {
    BN_clear_bit(a, BN_num_bits(a) - 1);
  }
  ;
  return a;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnMpi
