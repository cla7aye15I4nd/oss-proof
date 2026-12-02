import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoIdea.ISkey

open C99

c_tu_begin sourceTU "crypto/idea/i_skey.c"

c_typedef unsigned int IDEA_INT;

c_struct idea_key_st {
  IDEA_INT data[9][6];
};

c_typedef struct idea_key_st IDEA_KEY_SCHEDULE;

c_proto static IDEA_INT inverse(unsigned int xin);

c_fn void IDEA_set_encrypt_key(const unsigned char * key, IDEA_KEY_SCHEDULE * ks) {
  int i;
  IDEA_INT * kt;
  IDEA_INT * kf;
  IDEA_INT r0;
  IDEA_INT r1;
  IDEA_INT r2;
  kt = &(ks->data[0][0]);
  ((kt[0] = (((unsigned int)((key)[0])) << 8) | (((unsigned int)((key)[1])))), (key) += 2);
  ((kt[1] = (((unsigned int)((key)[0])) << 8) | (((unsigned int)((key)[1])))), (key) += 2);
  ((kt[2] = (((unsigned int)((key)[0])) << 8) | (((unsigned int)((key)[1])))), (key) += 2);
  ((kt[3] = (((unsigned int)((key)[0])) << 8) | (((unsigned int)((key)[1])))), (key) += 2);
  ((kt[4] = (((unsigned int)((key)[0])) << 8) | (((unsigned int)((key)[1])))), (key) += 2);
  ((kt[5] = (((unsigned int)((key)[0])) << 8) | (((unsigned int)((key)[1])))), (key) += 2);
  ((kt[6] = (((unsigned int)((key)[0])) << 8) | (((unsigned int)((key)[1])))), (key) += 2);
  ((kt[7] = (((unsigned int)((key)[0])) << 8) | (((unsigned int)((key)[1])))), (key) += 2);
  kf = kt;
  kt += 8;
  for (i = 0; i < 6; i++) {
    r2 = kf[1];
    r1 = kf[2];
    *(kt++) = ((r2 << 9) | (r1 >> 7)) & 65535;
    r0 = kf[3];
    *(kt++) = ((r1 << 9) | (r0 >> 7)) & 65535;
    r1 = kf[4];
    *(kt++) = ((r0 << 9) | (r1 >> 7)) & 65535;
    r0 = kf[5];
    *(kt++) = ((r1 << 9) | (r0 >> 7)) & 65535;
    r1 = kf[6];
    *(kt++) = ((r0 << 9) | (r1 >> 7)) & 65535;
    r0 = kf[7];
    *(kt++) = ((r1 << 9) | (r0 >> 7)) & 65535;
    r1 = kf[0];
    if (i >= 5)
      break;
    *(kt++) = ((r0 << 9) | (r1 >> 7)) & 65535;
    *(kt++) = ((r1 << 9) | (r2 >> 7)) & 65535;
    kf += 8;
  }
}

c_fn void IDEA_set_decrypt_key(IDEA_KEY_SCHEDULE * ek, IDEA_KEY_SCHEDULE * dk) {
  int r;
  IDEA_INT * fp;
  IDEA_INT * tp;
  IDEA_INT t;
  tp = &(dk->data[0][0]);
  fp = &(ek->data[8][0]);
  for (r = 0; r < 9; r++) {
    *(tp++) = inverse(fp[0]);
    *(tp++) = ((int)(65536L - fp[2]) & 65535);
    *(tp++) = ((int)(65536L - fp[1]) & 65535);
    *(tp++) = inverse(fp[3]);
    if (r == 8)
      break;
    fp -= 6;
    *(tp++) = fp[4];
    *(tp++) = fp[5];
  }
  tp = &(dk->data[0][0]);
  t = tp[1];
  tp[1] = tp[2];
  tp[2] = t;
  t = tp[49];
  tp[49] = tp[50];
  tp[50] = t;
}

c_fn static IDEA_INT inverse(unsigned int xin) {
  long n1;
  long n2;
  long q;
  long r;
  long b1;
  long b2;
  long t;
  if (xin == 0)
    b2 = 0;
  else {
    n1 = 65537;
    n2 = xin;
    b2 = 1;
    b1 = 0;
    do {
      r = (n1 % n2);
      q = (n1 - r) / n2;
      if (r == 0) {
        if (b2 < 0)
          b2 = 65537 + b2;
      } else {
        n1 = n2;
        n2 = r;
        t = b2;
        b2 = b1 - q * b2;
        b1 = t;
      }
    } while (r != 0);
  }
  return (IDEA_INT)b2;
}

c_tu_end sourceTU

end OpenSSL.CryptoIdea.ISkey
