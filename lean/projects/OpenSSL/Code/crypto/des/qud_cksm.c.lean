import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDes.QudCksm

open C99

c_tu_begin sourceTU "crypto/des/qud_cksm.c"

c_typedef unsigned int DES_LONG;

c_typedef unsigned char DES_cblock[8];

c_fn DES_LONG DES_quad_cksum(const unsigned char * input, DES_cblock * output, long length, int out_count, DES_cblock * seed) {
  DES_LONG z0;
  DES_LONG z1;
  DES_LONG t0;
  DES_LONG t1;
  int i;
  long l;
  const unsigned char * cp;
  DES_LONG * lp;
  if (out_count < 1)
    out_count = 1;
  lp = (DES_LONG *)&(output[0])[0];
  z0 = (((DES_LONG)((*seed)[0]))) | (((DES_LONG)((*seed)[1])) << 8) | (((DES_LONG)((*seed)[2])) << 16) | (((DES_LONG)((*seed)[3])) << 24);
  z1 = (((DES_LONG)((*seed)[4]))) | (((DES_LONG)((*seed)[5])) << 8) | (((DES_LONG)((*seed)[6])) << 16) | (((DES_LONG)((*seed)[7])) << 24);
  for (i = 0; ((i < 4) && (i < out_count)); i++) {
    cp = input;
    l = length;
    while (l > 0) {
      if (l > 1) {
        t0 = (DES_LONG)(*(cp++));
        t0 |= (DES_LONG)(((DES_LONG)(*(cp++))) << 8);
        l.-;
      } else
        t0 = (DES_LONG)(*(cp++));
      l.-;
      t0 += z0;
      t0 &= 4294967295L;
      t1 = z1;
      z0 = ((((t0 * t0) & 4294967295L) + ((t1 * t1) & 4294967295L)) & 4294967295L) % 2147483647L;
      z1 = ((t0 * ((t1 + ((DES_LONG)83653421L)) & 4294967295L)) & 4294967295L) % 2147483647L;
    }
    if (lp != ((void *)0)) {
      *lp++ = z0;
      *lp++ = z1;
    }
  }
  return z0;
}

c_tu_end sourceTU

end OpenSSL.CryptoDes.QudCksm
