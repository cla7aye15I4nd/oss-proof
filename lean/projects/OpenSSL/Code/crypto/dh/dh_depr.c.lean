import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDh.DhDepr

open C99

c_tu_begin sourceTU "crypto/dh/dh_depr.c"

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_fwd struct dh_st;

c_typedef struct dh_st DH;

c_proto BN_GENCB * BN_GENCB_new(void);

c_proto void BN_GENCB_free(BN_GENCB * cb);

c_proto void BN_GENCB_set_old(BN_GENCB * gencb, void (*callback)(int, int, void *), void * cb_arg);

c_proto extern DH * DH_new(void);

c_proto extern void DH_free(DH * dh);

c_proto extern int DH_generate_parameters_ex(DH * dh, int prime_len, int generator, BN_GENCB * cb);

c_fn DH * DH_generate_parameters(int prime_len, int generator, void (*callback)(int, int, void *), void * cb_arg) {
  BN_GENCB * cb;
  DH * ret = ((void *)0);
  if ((ret = DH_new()) == ((void *)0))
    return ((void *)0);
  cb = BN_GENCB_new();
  if (cb == ((void *)0)) {
    DH_free(ret);
    return ((void *)0);
  }
  BN_GENCB_set_old(cb, callback, cb_arg);
  if (DH_generate_parameters_ex(ret, prime_len, generator, cb)) {
    BN_GENCB_free(cb);
    return ret;
  }
  BN_GENCB_free(cb);
  DH_free(ret);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoDh.DhDepr
