import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Poly1305

open C99

c_tu_begin sourceTU "src/poly1305.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_proto void poly1305_auth(unsigned char * out, const unsigned char * m, size_t inlen, const unsigned char * key);

c_fn void poly1305_auth(unsigned char * out, const unsigned char * m, size_t inlen, const unsigned char * key) {
  uint32_t t0;
  uint32_t t1;
  uint32_t t2;
  uint32_t t3;
  uint32_t h0;
  uint32_t h1;
  uint32_t h2;
  uint32_t h3;
  uint32_t h4;
  uint32_t r0;
  uint32_t r1;
  uint32_t r2;
  uint32_t r3;
  uint32_t r4;
  uint32_t s1;
  uint32_t s2;
  uint32_t s3;
  uint32_t s4;
  uint32_t b;
  uint32_t nb;
  size_t j;
  uint64_t t[5];
  uint64_t f0;
  uint64_t f1;
  uint64_t f2;
  uint64_t f3;
  uint32_t g0;
  uint32_t g1;
  uint32_t g2;
  uint32_t g3;
  uint32_t g4;
  uint64_t c;
  unsigned char mp[16];
  t0 = (((uint32_t)((key + 0)[0])) | ((uint32_t)((key + 0)[1]) << 8) | ((uint32_t)((key + 0)[2]) << 16) | ((uint32_t)((key + 0)[3]) << 24));
  t1 = (((uint32_t)((key + 4)[0])) | ((uint32_t)((key + 4)[1]) << 8) | ((uint32_t)((key + 4)[2]) << 16) | ((uint32_t)((key + 4)[3]) << 24));
  t2 = (((uint32_t)((key + 8)[0])) | ((uint32_t)((key + 8)[1]) << 8) | ((uint32_t)((key + 8)[2]) << 16) | ((uint32_t)((key + 8)[3]) << 24));
  t3 = (((uint32_t)((key + 12)[0])) | ((uint32_t)((key + 12)[1]) << 8) | ((uint32_t)((key + 12)[2]) << 16) | ((uint32_t)((key + 12)[3]) << 24));
  r0 = t0 & 67108863;
  t0 >>= 26;
  t0 |= t1 << 6;
  r1 = t0 & 67108611;
  t1 >>= 20;
  t1 |= t2 << 12;
  r2 = t1 & 67092735;
  t2 >>= 14;
  t2 |= t3 << 18;
  r3 = t2 & 66076671;
  t3 >>= 8;
  r4 = t3 & 1048575;
  s1 = r1 * 5;
  s2 = r2 * 5;
  s3 = r3 * 5;
  s4 = r4 * 5;
  h0 = 0;
  h1 = 0;
  h2 = 0;
  h3 = 0;
  h4 = 0;
  if (inlen < 16)
    goto poly1305_donna_atmost15bytes;
  poly1305_donna_16bytes:
  m += 16;
  inlen -= 16;
  t0 = (((uint32_t)((m - 16)[0])) | ((uint32_t)((m - 16)[1]) << 8) | ((uint32_t)((m - 16)[2]) << 16) | ((uint32_t)((m - 16)[3]) << 24));
  t1 = (((uint32_t)((m - 12)[0])) | ((uint32_t)((m - 12)[1]) << 8) | ((uint32_t)((m - 12)[2]) << 16) | ((uint32_t)((m - 12)[3]) << 24));
  t2 = (((uint32_t)((m - 8)[0])) | ((uint32_t)((m - 8)[1]) << 8) | ((uint32_t)((m - 8)[2]) << 16) | ((uint32_t)((m - 8)[3]) << 24));
  t3 = (((uint32_t)((m - 4)[0])) | ((uint32_t)((m - 4)[1]) << 8) | ((uint32_t)((m - 4)[2]) << 16) | ((uint32_t)((m - 4)[3]) << 24));
  h0 += t0 & 67108863;
  h1 += ((uint32_t)((((uint64_t)t1 << 32) | t0) >> 26) & 67108863);
  h2 += ((uint32_t)((((uint64_t)t2 << 32) | t1) >> 20) & 67108863);
  h3 += ((uint32_t)((((uint64_t)t3 << 32) | t2) >> 14) & 67108863);
  h4 += (t3 >> 8) | (1 << 24);
  poly1305_donna_mul:
  t[0] = ((uint64_t)(h0) * (r0)) + ((uint64_t)(h1) * (s4)) + ((uint64_t)(h2) * (s3)) + ((uint64_t)(h3) * (s2)) + ((uint64_t)(h4) * (s1));
  t[1] = ((uint64_t)(h0) * (r1)) + ((uint64_t)(h1) * (r0)) + ((uint64_t)(h2) * (s4)) + ((uint64_t)(h3) * (s3)) + ((uint64_t)(h4) * (s2));
  t[2] = ((uint64_t)(h0) * (r2)) + ((uint64_t)(h1) * (r1)) + ((uint64_t)(h2) * (r0)) + ((uint64_t)(h3) * (s4)) + ((uint64_t)(h4) * (s3));
  t[3] = ((uint64_t)(h0) * (r3)) + ((uint64_t)(h1) * (r2)) + ((uint64_t)(h2) * (r1)) + ((uint64_t)(h3) * (r0)) + ((uint64_t)(h4) * (s4));
  t[4] = ((uint64_t)(h0) * (r4)) + ((uint64_t)(h1) * (r3)) + ((uint64_t)(h2) * (r2)) + ((uint64_t)(h3) * (r1)) + ((uint64_t)(h4) * (r0));
  h0 = (uint32_t)t[0] & 67108863;
  c = (t[0] >> 26);
  t[1] += c;
  h1 = (uint32_t)t[1] & 67108863;
  b = (uint32_t)(t[1] >> 26);
  t[2] += b;
  h2 = (uint32_t)t[2] & 67108863;
  b = (uint32_t)(t[2] >> 26);
  t[3] += b;
  h3 = (uint32_t)t[3] & 67108863;
  b = (uint32_t)(t[3] >> 26);
  t[4] += b;
  h4 = (uint32_t)t[4] & 67108863;
  b = (uint32_t)(t[4] >> 26);
  h0 += b * 5;
  if (inlen >= 16)
    goto poly1305_donna_16bytes;
  poly1305_donna_atmost15bytes:
  if (!inlen)
    goto poly1305_donna_finish;
  for (j = 0; j < inlen; j++)
    mp[j] = m[j];
  mp[j++] = 1;
  for (; j < 16; j++)
    mp[j] = 0;
  inlen = 0;
  t0 = (((uint32_t)((mp + 0)[0])) | ((uint32_t)((mp + 0)[1]) << 8) | ((uint32_t)((mp + 0)[2]) << 16) | ((uint32_t)((mp + 0)[3]) << 24));
  t1 = (((uint32_t)((mp + 4)[0])) | ((uint32_t)((mp + 4)[1]) << 8) | ((uint32_t)((mp + 4)[2]) << 16) | ((uint32_t)((mp + 4)[3]) << 24));
  t2 = (((uint32_t)((mp + 8)[0])) | ((uint32_t)((mp + 8)[1]) << 8) | ((uint32_t)((mp + 8)[2]) << 16) | ((uint32_t)((mp + 8)[3]) << 24));
  t3 = (((uint32_t)((mp + 12)[0])) | ((uint32_t)((mp + 12)[1]) << 8) | ((uint32_t)((mp + 12)[2]) << 16) | ((uint32_t)((mp + 12)[3]) << 24));
  h0 += t0 & 67108863;
  h1 += ((uint32_t)((((uint64_t)t1 << 32) | t0) >> 26) & 67108863);
  h2 += ((uint32_t)((((uint64_t)t2 << 32) | t1) >> 20) & 67108863);
  h3 += ((uint32_t)((((uint64_t)t3 << 32) | t2) >> 14) & 67108863);
  h4 += (t3 >> 8);
  goto poly1305_donna_mul;
  poly1305_donna_finish:
  b = h0 >> 26;
  h0 = h0 & 67108863;
  h1 += b;
  b = h1 >> 26;
  h1 = h1 & 67108863;
  h2 += b;
  b = h2 >> 26;
  h2 = h2 & 67108863;
  h3 += b;
  b = h3 >> 26;
  h3 = h3 & 67108863;
  h4 += b;
  b = h4 >> 26;
  h4 = h4 & 67108863;
  h0 += b * 5;
  b = h0 >> 26;
  h0 = h0 & 67108863;
  h1 += b;
  g0 = h0 + 5;
  b = g0 >> 26;
  g0 &= 67108863;
  g1 = h1 + b;
  b = g1 >> 26;
  g1 &= 67108863;
  g2 = h2 + b;
  b = g2 >> 26;
  g2 &= 67108863;
  g3 = h3 + b;
  b = g3 >> 26;
  g3 &= 67108863;
  g4 = h4 + b - (1 << 26);
  b = (g4 >> 31) - 1;
  nb = ~b;
  h0 = (h0 & nb) | (g0 & b);
  h1 = (h1 & nb) | (g1 & b);
  h2 = (h2 & nb) | (g2 & b);
  h3 = (h3 & nb) | (g3 & b);
  h4 = (h4 & nb) | (g4 & b);
  f0 = (h0 | (h1 << 26)) + (uint64_t)(((uint32_t)((&key[16])[0])) | ((uint32_t)((&key[16])[1]) << 8) | ((uint32_t)((&key[16])[2]) << 16) | ((uint32_t)((&key[16])[3]) << 24));
  f1 = ((h1 >> 6) | (h2 << 20)) + (uint64_t)(((uint32_t)((&key[20])[0])) | ((uint32_t)((&key[20])[1]) << 8) | ((uint32_t)((&key[20])[2]) << 16) | ((uint32_t)((&key[20])[3]) << 24));
  f2 = ((h2 >> 12) | (h3 << 14)) + (uint64_t)(((uint32_t)((&key[24])[0])) | ((uint32_t)((&key[24])[1]) << 8) | ((uint32_t)((&key[24])[2]) << 16) | ((uint32_t)((&key[24])[3]) << 24));
  f3 = ((h3 >> 18) | (h4 << 8)) + (uint64_t)(((uint32_t)((&key[28])[0])) | ((uint32_t)((&key[28])[1]) << 8) | ((uint32_t)((&key[28])[2]) << 16) | ((uint32_t)((&key[28])[3]) << 24));
  do {
    (&out[0])[0] = (uint8_t)((f0));
    (&out[0])[1] = (uint8_t)((f0) >> 8);
    (&out[0])[2] = (uint8_t)((f0) >> 16);
    (&out[0])[3] = (uint8_t)((f0) >> 24);
  } while (0);
  f1 += (f0 >> 32);
  do {
    (&out[4])[0] = (uint8_t)((f1));
    (&out[4])[1] = (uint8_t)((f1) >> 8);
    (&out[4])[2] = (uint8_t)((f1) >> 16);
    (&out[4])[3] = (uint8_t)((f1) >> 24);
  } while (0);
  f2 += (f1 >> 32);
  do {
    (&out[8])[0] = (uint8_t)((f2));
    (&out[8])[1] = (uint8_t)((f2) >> 8);
    (&out[8])[2] = (uint8_t)((f2) >> 16);
    (&out[8])[3] = (uint8_t)((f2) >> 24);
  } while (0);
  f3 += (f2 >> 32);
  do {
    (&out[12])[0] = (uint8_t)((f3));
    (&out[12])[1] = (uint8_t)((f3) >> 8);
    (&out[12])[2] = (uint8_t)((f3) >> 16);
    (&out[12])[3] = (uint8_t)((f3) >> 24);
  } while (0);
}

c_tu_end sourceTU

end Libssh2.Poly1305
