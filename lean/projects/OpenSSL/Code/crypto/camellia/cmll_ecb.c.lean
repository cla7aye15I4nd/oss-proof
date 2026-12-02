import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCamellia.CmllEcb

open C99

c_tu_begin sourceTU "crypto/camellia/cmll_ecb.c"

c_typedef unsigned int KEY_TABLE_TYPE[68];

c_struct camellia_key_st {
  union {
    double d;
    KEY_TABLE_TYPE rd_key;
  } u;
  int grand_rounds;
};

c_typedef struct camellia_key_st CAMELLIA_KEY;

c_proto extern void Camellia_encrypt(const unsigned char * in, unsigned char * out, const CAMELLIA_KEY * key);

c_proto extern void Camellia_decrypt(const unsigned char * in, unsigned char * out, const CAMELLIA_KEY * key);

c_fn void Camellia_ecb_encrypt(const unsigned char * in, unsigned char * out, const CAMELLIA_KEY * key, int enc) {
  if (1 == enc)
    Camellia_encrypt(in, out, key);
  else
    Camellia_decrypt(in, out, key);
}

c_tu_end sourceTU

end OpenSSL.CryptoCamellia.CmllEcb
