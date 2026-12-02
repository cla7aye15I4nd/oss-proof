import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDes.RandKey

open C99

c_tu_begin sourceTU "crypto/des/rand_key.c"

c_typedef unsigned char DES_cblock[8];

c_typedef unsigned char const_DES_cblock[8];

c_proto extern void DES_set_odd_parity(DES_cblock * key);

c_proto extern int DES_is_weak_key(const_DES_cblock * key);

c_proto int RAND_priv_bytes(unsigned char * buf, int num);

c_fn int DES_random_key(DES_cblock * ret) {
  do {
    if (RAND_priv_bytes((unsigned char *)ret, (sizeof(DES_cblock))) != 1)
      return 0;
  } while (DES_is_weak_key(ret));
  DES_set_odd_parity(ret);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoDes.RandKey
