import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoHashtable.Hashfunc

open C99

c_tu_begin sourceTU "crypto/hashtable/hashfunc.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_pp "__attribute__((unused))"
c_fn uint64_t ossl_fnv1a_hash(uint8_t * key, size_t len) {
  uint64_t hash = 14695981039346656037ULL;
  size_t i;
  for (i = 0; i < len; i++) {
    hash ^= key[i];
    hash *= 1099511628211ULL;
  }
  return hash;
}

c_tu_end sourceTU

end OpenSSL.CryptoHashtable.Hashfunc
