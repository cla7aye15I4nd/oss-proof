import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCamellia.CmllMisc

open C99

c_tu_begin sourceTU "crypto/camellia/cmll_misc.c"

c_typedef unsigned int KEY_TABLE_TYPE[68];

c_struct camellia_key_st {
  union {
    double d;
    KEY_TABLE_TYPE rd_key;
  } u;
  int grand_rounds;
};

c_typedef struct camellia_key_st CAMELLIA_KEY;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_proto int Camellia_Ekeygen(int keyBitLength, const uint8_t * rawKey, unsigned int * keyTable);

c_proto void Camellia_EncryptBlock_Rounds(int grandRounds, const uint8_t * plaintext, const unsigned int * keyTable, uint8_t * ciphertext);

c_proto void Camellia_DecryptBlock_Rounds(int grandRounds, const uint8_t * ciphertext, const unsigned int * keyTable, uint8_t * plaintext);

c_fn int Camellia_set_key(const unsigned char * userKey, int bits, CAMELLIA_KEY * key) {
  if (!userKey || !key)
    return -1;
  if (bits != 128 && bits != 192 && bits != 256)
    return -2;
  key->grand_rounds = Camellia_Ekeygen(bits, userKey, key->u.rd_key);
  return 0;
}

c_fn void Camellia_encrypt(const unsigned char * in, unsigned char * out, const CAMELLIA_KEY * key) {
  Camellia_EncryptBlock_Rounds(key->grand_rounds, in, key->u.rd_key, out);
}

c_fn void Camellia_decrypt(const unsigned char * in, unsigned char * out, const CAMELLIA_KEY * key) {
  Camellia_DecryptBlock_Rounds(key->grand_rounds, in, key->u.rd_key, out);
}

c_tu_end sourceTU

end OpenSSL.CryptoCamellia.CmllMisc
