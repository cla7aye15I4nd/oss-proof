import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaDepr

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_depr.c"

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_proto BN_GENCB * BN_GENCB_new(void);

c_proto void BN_GENCB_free(BN_GENCB * cb);

c_proto void BN_GENCB_set_old(BN_GENCB * gencb, void (*callback)(int, int, void *), void * cb_arg);

c_proto BIGNUM * BN_new(void);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_set_bit(BIGNUM * a, int n);

c_proto extern RSA * RSA_new(void);

c_proto extern int RSA_generate_key_ex(RSA * rsa, int bits, BIGNUM * e, BN_GENCB * cb);

c_proto extern void RSA_free(RSA * r);

c_fn RSA * RSA_generate_key(int bits, unsigned long e_value, void (*callback)(int, int, void *), void * cb_arg) {
  int i;
  BN_GENCB * cb = BN_GENCB_new();
  RSA * rsa = RSA_new();
  BIGNUM * e = BN_new();
  if (cb == ((void *)0) || rsa == ((void *)0) || e == ((void *)0))
    goto err;
  for (i = 0; i < (int)(sizeof(unsigned long)) * 8; i++) {
    if (e_value & (1UL << i))
      if (BN_set_bit(e, i) == 0)
        goto err;
  }
  BN_GENCB_set_old(cb, callback, cb_arg);
  if (RSA_generate_key_ex(rsa, bits, e, cb)) {
    BN_free(e);
    BN_GENCB_free(cb);
    return rsa;
  }
  err:
  BN_free(e);
  RSA_free(rsa);
  BN_GENCB_free(cb);
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaDepr
