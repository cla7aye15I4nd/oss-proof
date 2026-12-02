import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDsa.DsaDepr

open C99

c_tu_begin sourceTU "crypto/dsa/dsa_depr.c"

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_proto BN_GENCB * BN_GENCB_new(void);

c_proto void BN_GENCB_free(BN_GENCB * cb);

c_proto void BN_GENCB_set_old(BN_GENCB * gencb, void (*callback)(int, int, void *), void * cb_arg);

c_proto extern DSA * DSA_new(void);

c_proto extern void DSA_free(DSA * r);

c_proto extern int DSA_generate_parameters_ex(DSA * dsa, int bits, const unsigned char * seed, int seed_len, int * counter_ret, unsigned long * h_ret, BN_GENCB * cb);

c_fn DSA * DSA_generate_parameters(int bits, unsigned char * seed_in, int seed_len, int * counter_ret, unsigned long * h_ret, void (*callback)(int, int, void *), void * cb_arg) {
  BN_GENCB * cb;
  DSA * ret;
  if ((ret = DSA_new()) == ((void *)0))
    return ((void *)0);
  cb = BN_GENCB_new();
  if (cb == ((void *)0))
    goto err;
  BN_GENCB_set_old(cb, callback, cb_arg);
  if (DSA_generate_parameters_ex(ret, bits, seed_in, seed_len, counter_ret, h_ret, cb)) {
    BN_GENCB_free(cb);
    return ret;
  }
  BN_GENCB_free(cb);
  err:
  DSA_free(ret);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoDsa.DsaDepr
