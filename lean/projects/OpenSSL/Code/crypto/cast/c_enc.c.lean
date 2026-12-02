import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCast.CEnc

open C99

c_tu_begin sourceTU "crypto/cast/c_enc.c"

c_typedef unsigned int CAST_LONG;

c_struct cast_key_st {
  CAST_LONG data[32];
  int short_key;
};

c_typedef struct cast_key_st CAST_KEY;

c_proto extern void CAST_encrypt(CAST_LONG * data, const CAST_KEY * key);

c_proto extern void CAST_decrypt(CAST_LONG * data, const CAST_KEY * key);

c_global extern const CAST_LONG CAST_S_table0[256];

c_global extern const CAST_LONG CAST_S_table1[256];

c_global extern const CAST_LONG CAST_S_table2[256];

c_global extern const CAST_LONG CAST_S_table3[256];

c_fn void CAST_encrypt(CAST_LONG * data, const CAST_KEY * key) {
  CAST_LONG l;
  CAST_LONG r;
  CAST_LONG t;
  const CAST_LONG * k;
  k = &(key->data[0]);
  l = data[0];
  r = data[1];
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[0 * 2] + r) & 4294967295U;
    t = ((((t) << ((k[0 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[0 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    l ^= (((((a ^ b) & 4294967295L) - c) & 4294967295L) + d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[1 * 2] ^ l) & 4294967295U;
    t = ((((t) << ((k[1 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[1 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    r ^= (((((a - b) & 4294967295L) + c) & 4294967295L) ^ d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[2 * 2] - r) & 4294967295U;
    t = ((((t) << ((k[2 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[2 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    l ^= (((((a + b) & 4294967295L) ^ c) & 4294967295L) - d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[3 * 2] + l) & 4294967295U;
    t = ((((t) << ((k[3 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[3 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    r ^= (((((a ^ b) & 4294967295L) - c) & 4294967295L) + d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[4 * 2] ^ r) & 4294967295U;
    t = ((((t) << ((k[4 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[4 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    l ^= (((((a - b) & 4294967295L) + c) & 4294967295L) ^ d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[5 * 2] - l) & 4294967295U;
    t = ((((t) << ((k[5 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[5 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    r ^= (((((a + b) & 4294967295L) ^ c) & 4294967295L) - d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[6 * 2] + r) & 4294967295U;
    t = ((((t) << ((k[6 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[6 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    l ^= (((((a ^ b) & 4294967295L) - c) & 4294967295L) + d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[7 * 2] ^ l) & 4294967295U;
    t = ((((t) << ((k[7 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[7 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    r ^= (((((a - b) & 4294967295L) + c) & 4294967295L) ^ d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[8 * 2] - r) & 4294967295U;
    t = ((((t) << ((k[8 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[8 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    l ^= (((((a + b) & 4294967295L) ^ c) & 4294967295L) - d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[9 * 2] + l) & 4294967295U;
    t = ((((t) << ((k[9 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[9 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    r ^= (((((a ^ b) & 4294967295L) - c) & 4294967295L) + d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[10 * 2] ^ r) & 4294967295U;
    t = ((((t) << ((k[10 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[10 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    l ^= (((((a - b) & 4294967295L) + c) & 4294967295L) ^ d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[11 * 2] - l) & 4294967295U;
    t = ((((t) << ((k[11 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[11 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    r ^= (((((a + b) & 4294967295L) ^ c) & 4294967295L) - d) & 4294967295L;
  }
  ;
  if (!key->short_key) {
    {
      CAST_LONG a;
      CAST_LONG b;
      CAST_LONG c;
      CAST_LONG d;
      t = (k[12 * 2] + r) & 4294967295U;
      t = ((((t) << ((k[12 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[12 * 2 + 1]))) & 31)));
      a = CAST_S_table0[(t >> 8) & 255];
      b = CAST_S_table1[(t) & 255];
      c = CAST_S_table2[(t >> 24) & 255];
      d = CAST_S_table3[(t >> 16) & 255];
      l ^= (((((a ^ b) & 4294967295L) - c) & 4294967295L) + d) & 4294967295L;
    }
    ;
    {
      CAST_LONG a;
      CAST_LONG b;
      CAST_LONG c;
      CAST_LONG d;
      t = (k[13 * 2] ^ l) & 4294967295U;
      t = ((((t) << ((k[13 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[13 * 2 + 1]))) & 31)));
      a = CAST_S_table0[(t >> 8) & 255];
      b = CAST_S_table1[(t) & 255];
      c = CAST_S_table2[(t >> 24) & 255];
      d = CAST_S_table3[(t >> 16) & 255];
      r ^= (((((a - b) & 4294967295L) + c) & 4294967295L) ^ d) & 4294967295L;
    }
    ;
    {
      CAST_LONG a;
      CAST_LONG b;
      CAST_LONG c;
      CAST_LONG d;
      t = (k[14 * 2] - r) & 4294967295U;
      t = ((((t) << ((k[14 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[14 * 2 + 1]))) & 31)));
      a = CAST_S_table0[(t >> 8) & 255];
      b = CAST_S_table1[(t) & 255];
      c = CAST_S_table2[(t >> 24) & 255];
      d = CAST_S_table3[(t >> 16) & 255];
      l ^= (((((a + b) & 4294967295L) ^ c) & 4294967295L) - d) & 4294967295L;
    }
    ;
    {
      CAST_LONG a;
      CAST_LONG b;
      CAST_LONG c;
      CAST_LONG d;
      t = (k[15 * 2] + l) & 4294967295U;
      t = ((((t) << ((k[15 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[15 * 2 + 1]))) & 31)));
      a = CAST_S_table0[(t >> 8) & 255];
      b = CAST_S_table1[(t) & 255];
      c = CAST_S_table2[(t >> 24) & 255];
      d = CAST_S_table3[(t >> 16) & 255];
      r ^= (((((a ^ b) & 4294967295L) - c) & 4294967295L) + d) & 4294967295L;
    }
    ;
  }
  data[1] = l & 4294967295L;
  data[0] = r & 4294967295L;
}

c_fn void CAST_decrypt(CAST_LONG * data, const CAST_KEY * key) {
  CAST_LONG l;
  CAST_LONG r;
  CAST_LONG t;
  const CAST_LONG * k;
  k = &(key->data[0]);
  l = data[0];
  r = data[1];
  if (!key->short_key) {
    {
      CAST_LONG a;
      CAST_LONG b;
      CAST_LONG c;
      CAST_LONG d;
      t = (k[15 * 2] + r) & 4294967295U;
      t = ((((t) << ((k[15 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[15 * 2 + 1]))) & 31)));
      a = CAST_S_table0[(t >> 8) & 255];
      b = CAST_S_table1[(t) & 255];
      c = CAST_S_table2[(t >> 24) & 255];
      d = CAST_S_table3[(t >> 16) & 255];
      l ^= (((((a ^ b) & 4294967295L) - c) & 4294967295L) + d) & 4294967295L;
    }
    ;
    {
      CAST_LONG a;
      CAST_LONG b;
      CAST_LONG c;
      CAST_LONG d;
      t = (k[14 * 2] - l) & 4294967295U;
      t = ((((t) << ((k[14 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[14 * 2 + 1]))) & 31)));
      a = CAST_S_table0[(t >> 8) & 255];
      b = CAST_S_table1[(t) & 255];
      c = CAST_S_table2[(t >> 24) & 255];
      d = CAST_S_table3[(t >> 16) & 255];
      r ^= (((((a + b) & 4294967295L) ^ c) & 4294967295L) - d) & 4294967295L;
    }
    ;
    {
      CAST_LONG a;
      CAST_LONG b;
      CAST_LONG c;
      CAST_LONG d;
      t = (k[13 * 2] ^ r) & 4294967295U;
      t = ((((t) << ((k[13 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[13 * 2 + 1]))) & 31)));
      a = CAST_S_table0[(t >> 8) & 255];
      b = CAST_S_table1[(t) & 255];
      c = CAST_S_table2[(t >> 24) & 255];
      d = CAST_S_table3[(t >> 16) & 255];
      l ^= (((((a - b) & 4294967295L) + c) & 4294967295L) ^ d) & 4294967295L;
    }
    ;
    {
      CAST_LONG a;
      CAST_LONG b;
      CAST_LONG c;
      CAST_LONG d;
      t = (k[12 * 2] + l) & 4294967295U;
      t = ((((t) << ((k[12 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[12 * 2 + 1]))) & 31)));
      a = CAST_S_table0[(t >> 8) & 255];
      b = CAST_S_table1[(t) & 255];
      c = CAST_S_table2[(t >> 24) & 255];
      d = CAST_S_table3[(t >> 16) & 255];
      r ^= (((((a ^ b) & 4294967295L) - c) & 4294967295L) + d) & 4294967295L;
    }
    ;
  }
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[11 * 2] - r) & 4294967295U;
    t = ((((t) << ((k[11 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[11 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    l ^= (((((a + b) & 4294967295L) ^ c) & 4294967295L) - d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[10 * 2] ^ l) & 4294967295U;
    t = ((((t) << ((k[10 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[10 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    r ^= (((((a - b) & 4294967295L) + c) & 4294967295L) ^ d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[9 * 2] + r) & 4294967295U;
    t = ((((t) << ((k[9 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[9 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    l ^= (((((a ^ b) & 4294967295L) - c) & 4294967295L) + d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[8 * 2] - l) & 4294967295U;
    t = ((((t) << ((k[8 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[8 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    r ^= (((((a + b) & 4294967295L) ^ c) & 4294967295L) - d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[7 * 2] ^ r) & 4294967295U;
    t = ((((t) << ((k[7 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[7 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    l ^= (((((a - b) & 4294967295L) + c) & 4294967295L) ^ d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[6 * 2] + l) & 4294967295U;
    t = ((((t) << ((k[6 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[6 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    r ^= (((((a ^ b) & 4294967295L) - c) & 4294967295L) + d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[5 * 2] - r) & 4294967295U;
    t = ((((t) << ((k[5 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[5 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    l ^= (((((a + b) & 4294967295L) ^ c) & 4294967295L) - d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[4 * 2] ^ l) & 4294967295U;
    t = ((((t) << ((k[4 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[4 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    r ^= (((((a - b) & 4294967295L) + c) & 4294967295L) ^ d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[3 * 2] + r) & 4294967295U;
    t = ((((t) << ((k[3 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[3 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    l ^= (((((a ^ b) & 4294967295L) - c) & 4294967295L) + d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[2 * 2] - l) & 4294967295U;
    t = ((((t) << ((k[2 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[2 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    r ^= (((((a + b) & 4294967295L) ^ c) & 4294967295L) - d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[1 * 2] ^ r) & 4294967295U;
    t = ((((t) << ((k[1 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[1 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    l ^= (((((a - b) & 4294967295L) + c) & 4294967295L) ^ d) & 4294967295L;
  }
  ;
  {
    CAST_LONG a;
    CAST_LONG b;
    CAST_LONG c;
    CAST_LONG d;
    t = (k[0 * 2] + l) & 4294967295U;
    t = ((((t) << ((k[0 * 2 + 1]))) & 4294967295L) | ((t) >> ((32 - ((k[0 * 2 + 1]))) & 31)));
    a = CAST_S_table0[(t >> 8) & 255];
    b = CAST_S_table1[(t) & 255];
    c = CAST_S_table2[(t >> 24) & 255];
    d = CAST_S_table3[(t >> 16) & 255];
    r ^= (((((a ^ b) & 4294967295L) - c) & 4294967295L) + d) & 4294967295L;
  }
  ;
  data[1] = l & 4294967295L;
  data[0] = r & 4294967295L;
}

c_fn void CAST_cbc_encrypt(const unsigned char * in, unsigned char * out, long length, const CAST_KEY * ks, unsigned char * iv, int enc) {
  CAST_LONG tin0;
  CAST_LONG tin1;
  CAST_LONG tout0;
  CAST_LONG tout1;
  CAST_LONG xor0;
  CAST_LONG xor1;
  long l = length;
  CAST_LONG tin[2];
  if (enc) {
    (tout0 = ((unsigned long)(*((iv)++))) << 24, tout0 |= ((unsigned long)(*((iv)++))) << 16, tout0 |= ((unsigned long)(*((iv)++))) << 8, tout0 |= ((unsigned long)(*((iv)++))));
    (tout1 = ((unsigned long)(*((iv)++))) << 24, tout1 |= ((unsigned long)(*((iv)++))) << 16, tout1 |= ((unsigned long)(*((iv)++))) << 8, tout1 |= ((unsigned long)(*((iv)++))));
    iv -= 8;
    for (l -= 8; l >= 0; l -= 8) {
      (tin0 = ((unsigned long)(*((in)++))) << 24, tin0 |= ((unsigned long)(*((in)++))) << 16, tin0 |= ((unsigned long)(*((in)++))) << 8, tin0 |= ((unsigned long)(*((in)++))));
      (tin1 = ((unsigned long)(*((in)++))) << 24, tin1 |= ((unsigned long)(*((in)++))) << 16, tin1 |= ((unsigned long)(*((in)++))) << 8, tin1 |= ((unsigned long)(*((in)++))));
      tin0 ^= tout0;
      tin1 ^= tout1;
      tin[0] = tin0;
      tin[1] = tin1;
      CAST_encrypt(tin, ks);
      tout0 = tin[0];
      tout1 = tin[1];
      (*((out)++) = (unsigned char)(((tout0) >> 24) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0)) & 255));
      (*((out)++) = (unsigned char)(((tout1) >> 24) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1)) & 255));
    }
    if (l != -8) {
      {
        in += l + 8;
        tin0 = tin1 = 0;
        switch (l + 8) {
        case 8:
          tin1 = ((unsigned long)(*(.-(in))));
        case 7:
          tin1 |= ((unsigned long)(*(.-(in)))) << 8;
        case 6:
          tin1 |= ((unsigned long)(*(.-(in)))) << 16;
        case 5:
          tin1 |= ((unsigned long)(*(.-(in)))) << 24;
        case 4:
          tin0 = ((unsigned long)(*(.-(in))));
        case 3:
          tin0 |= ((unsigned long)(*(.-(in)))) << 8;
        case 2:
          tin0 |= ((unsigned long)(*(.-(in)))) << 16;
        case 1:
          tin0 |= ((unsigned long)(*(.-(in)))) << 24;
        }
      }
      ;
      tin0 ^= tout0;
      tin1 ^= tout1;
      tin[0] = tin0;
      tin[1] = tin1;
      CAST_encrypt(tin, ks);
      tout0 = tin[0];
      tout1 = tin[1];
      (*((out)++) = (unsigned char)(((tout0) >> 24) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0)) & 255));
      (*((out)++) = (unsigned char)(((tout1) >> 24) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1)) & 255));
    }
    (*((iv)++) = (unsigned char)(((tout0) >> 24) & 255), *((iv)++) = (unsigned char)(((tout0) >> 16) & 255), *((iv)++) = (unsigned char)(((tout0) >> 8) & 255), *((iv)++) = (unsigned char)(((tout0)) & 255));
    (*((iv)++) = (unsigned char)(((tout1) >> 24) & 255), *((iv)++) = (unsigned char)(((tout1) >> 16) & 255), *((iv)++) = (unsigned char)(((tout1) >> 8) & 255), *((iv)++) = (unsigned char)(((tout1)) & 255));
  } else {
    (xor0 = ((unsigned long)(*((iv)++))) << 24, xor0 |= ((unsigned long)(*((iv)++))) << 16, xor0 |= ((unsigned long)(*((iv)++))) << 8, xor0 |= ((unsigned long)(*((iv)++))));
    (xor1 = ((unsigned long)(*((iv)++))) << 24, xor1 |= ((unsigned long)(*((iv)++))) << 16, xor1 |= ((unsigned long)(*((iv)++))) << 8, xor1 |= ((unsigned long)(*((iv)++))));
    iv -= 8;
    for (l -= 8; l >= 0; l -= 8) {
      (tin0 = ((unsigned long)(*((in)++))) << 24, tin0 |= ((unsigned long)(*((in)++))) << 16, tin0 |= ((unsigned long)(*((in)++))) << 8, tin0 |= ((unsigned long)(*((in)++))));
      (tin1 = ((unsigned long)(*((in)++))) << 24, tin1 |= ((unsigned long)(*((in)++))) << 16, tin1 |= ((unsigned long)(*((in)++))) << 8, tin1 |= ((unsigned long)(*((in)++))));
      tin[0] = tin0;
      tin[1] = tin1;
      CAST_decrypt(tin, ks);
      tout0 = tin[0] ^ xor0;
      tout1 = tin[1] ^ xor1;
      (*((out)++) = (unsigned char)(((tout0) >> 24) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0)) & 255));
      (*((out)++) = (unsigned char)(((tout1) >> 24) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1)) & 255));
      xor0 = tin0;
      xor1 = tin1;
    }
    if (l != -8) {
      (tin0 = ((unsigned long)(*((in)++))) << 24, tin0 |= ((unsigned long)(*((in)++))) << 16, tin0 |= ((unsigned long)(*((in)++))) << 8, tin0 |= ((unsigned long)(*((in)++))));
      (tin1 = ((unsigned long)(*((in)++))) << 24, tin1 |= ((unsigned long)(*((in)++))) << 16, tin1 |= ((unsigned long)(*((in)++))) << 8, tin1 |= ((unsigned long)(*((in)++))));
      tin[0] = tin0;
      tin[1] = tin1;
      CAST_decrypt(tin, ks);
      tout0 = tin[0] ^ xor0;
      tout1 = tin[1] ^ xor1;
      {
        out += l + 8;
        switch (l + 8) {
        case 8:
          *(.-(out)) = (unsigned char)(((tout1)) & 255);
        case 7:
          *(.-(out)) = (unsigned char)(((tout1) >> 8) & 255);
        case 6:
          *(.-(out)) = (unsigned char)(((tout1) >> 16) & 255);
        case 5:
          *(.-(out)) = (unsigned char)(((tout1) >> 24) & 255);
        case 4:
          *(.-(out)) = (unsigned char)(((tout0)) & 255);
        case 3:
          *(.-(out)) = (unsigned char)(((tout0) >> 8) & 255);
        case 2:
          *(.-(out)) = (unsigned char)(((tout0) >> 16) & 255);
        case 1:
          *(.-(out)) = (unsigned char)(((tout0) >> 24) & 255);
        }
      }
      ;
      xor0 = tin0;
      xor1 = tin1;
    }
    (*((iv)++) = (unsigned char)(((xor0) >> 24) & 255), *((iv)++) = (unsigned char)(((xor0) >> 16) & 255), *((iv)++) = (unsigned char)(((xor0) >> 8) & 255), *((iv)++) = (unsigned char)(((xor0)) & 255));
    (*((iv)++) = (unsigned char)(((xor1) >> 24) & 255), *((iv)++) = (unsigned char)(((xor1) >> 16) & 255), *((iv)++) = (unsigned char)(((xor1) >> 8) & 255), *((iv)++) = (unsigned char)(((xor1)) & 255));
  }
  tin0 = tin1 = tout0 = tout1 = xor0 = xor1 = 0;
  tin[0] = tin[1] = 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoCast.CEnc
