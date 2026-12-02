import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDes.Str2key

open C99

c_tu_begin sourceTU "crypto/des/str2key.c"


c_typedef unsigned long size_t;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned int DES_LONG;

c_typedef unsigned char DES_cblock[8];

c_typedef unsigned char const_DES_cblock[8];

c_struct DES_ks {
  union {
    DES_cblock cblock;
    DES_LONG deslong[2];
  } ks[16];
};

c_typedef struct DES_ks DES_key_schedule;

c_proto extern DES_LONG DES_cbc_cksum(const unsigned char * input, DES_cblock * output, long length, DES_key_schedule * schedule, const_DES_cblock * ivec);

c_proto extern void DES_set_odd_parity(DES_cblock * key);

c_proto extern void DES_set_key_unchecked(const_DES_cblock * key, DES_key_schedule * schedule);

c_fn void DES_string_to_key(const char * str, DES_cblock * key) {
  DES_key_schedule ks;
  int i;
  size_t length;
  memset(key, 0, 8);
  length = strlen(str);
  if (length > 2147483647)
    length = 2147483647;
  for (i = 0; i < (int)length; i++) {
    unsigned char j = str[i];
    if ((i % 16) < 8)
      (*key)[i % 8] ^= (j << 1);
    else {
      j = ((j << 4) & 240) | ((j >> 4) & 15);
      j = ((j << 2) & 204) | ((j >> 2) & 51);
      j = ((j << 1) & 170) | ((j >> 1) & 85);
      (*key)[7 - (i % 8)] ^= j;
    }
  }
  DES_set_odd_parity(key);
  DES_set_key_unchecked(key, &ks);
  DES_cbc_cksum((const unsigned char *)str, key, (int)length, &ks, key);
  OPENSSL_cleanse(&ks, (sizeof((ks))));
  DES_set_odd_parity(key);
}

c_fn void DES_string_to_2keys(const char * str, DES_cblock * key1, DES_cblock * key2) {
  DES_key_schedule ks;
  int i;
  size_t length;
  memset(key1, 0, 8);
  memset(key2, 0, 8);
  length = strlen(str);
  if (length > 2147483647)
    length = 2147483647;
  for (i = 0; i < (int)length; i++) {
    unsigned char j = str[i];
    if ((i % 32) < 16) {
      if ((i % 16) < 8)
        (*key1)[i % 8] ^= (j << 1);
      else
        (*key2)[i % 8] ^= (j << 1);
    } else {
      j = ((j << 4) & 240) | ((j >> 4) & 15);
      j = ((j << 2) & 204) | ((j >> 2) & 51);
      j = ((j << 1) & 170) | ((j >> 1) & 85);
      if ((i % 16) < 8)
        (*key1)[7 - (i % 8)] ^= j;
      else
        (*key2)[7 - (i % 8)] ^= j;
    }
  }
  if (length <= 8)
    memcpy(key2, key1, 8);
  DES_set_odd_parity(key1);
  DES_set_odd_parity(key2);
  DES_set_key_unchecked(key1, &ks);
  DES_cbc_cksum((const unsigned char *)str, key1, (int)length, &ks, key1);
  DES_set_key_unchecked(key2, &ks);
  DES_cbc_cksum((const unsigned char *)str, key2, (int)length, &ks, key2);
  OPENSSL_cleanse(&ks, (sizeof((ks))));
  DES_set_odd_parity(key1);
  DES_set_odd_parity(key2);
}

c_tu_end sourceTU

end OpenSSL.CryptoDes.Str2key
