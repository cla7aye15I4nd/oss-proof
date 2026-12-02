import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCamellia.CmllCtr

open C99

c_tu_begin sourceTU "crypto/camellia/cmll_ctr.c"


c_typedef unsigned long size_t;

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

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_proto void CRYPTO_ctr128_encrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, unsigned char * ecount_buf, unsigned int * num, block128_f block);

c_fn void Camellia_ctr128_encrypt(const unsigned char * in, unsigned char * out, size_t length, const CAMELLIA_KEY * key, unsigned char * ivec, unsigned char * ecount_buf, unsigned int * num) {
  CRYPTO_ctr128_encrypt(in, out, length, key, ivec, ecount_buf, num, (block128_f)Camellia_encrypt);
}

c_tu_end sourceTU

end OpenSSL.CryptoCamellia.CmllCtr
