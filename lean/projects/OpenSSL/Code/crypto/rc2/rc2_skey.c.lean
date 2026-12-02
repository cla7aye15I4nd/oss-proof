import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRc2.Rc2Skey

open C99

c_tu_begin sourceTU "crypto/rc2/rc2_skey.c"

c_typedef unsigned int RC2_INT;

c_struct rc2_key_st {
  RC2_INT data[64];
};

c_typedef struct rc2_key_st RC2_KEY;

c_global static const unsigned char key_table[256] = {
  217, 120, 249, 196, 25, 221, 181, 237,
  40, 233, 253, 121, 74, 160, 216, 157,
  198, 126, 55, 131, 43, 118, 83, 142,
  98, 76, 100, 136, 68, 139, 251, 162,
  23, 154, 89, 245, 135, 179, 79, 19,
  97, 69, 109, 141, 9, 129, 125, 50,
  189, 143, 64, 235, 134, 183, 123, 11,
  240, 149, 33, 34, 92, 107, 78, 130,
  84, 214, 101, 147, 206, 96, 178, 28,
  115, 86, 192, 20, 167, 140, 241, 220,
  18, 117, 202, 31, 59, 190, 228, 209,
  66, 61, 212, 48, 163, 60, 182, 38,
  111, 191, 14, 218, 70, 105, 7, 87,
  39, 242, 29, 155, 188, 148, 67, 3,
  248, 17, 199, 246, 144, 239, 62, 231,
  6, 195, 213, 47, 200, 102, 30, 215,
  8, 232, 234, 222, 128, 82, 238, 247,
  132, 170, 114, 172, 53, 77, 106, 42,
  150, 26, 210, 113, 90, 21, 73, 116,
  75, 159, 208, 94, 4, 24, 164, 236,
  194, 224, 65, 110, 15, 81, 203, 204,
  36, 145, 175, 80, 161, 244, 112, 57,
  153, 124, 58, 133, 35, 184, 180, 122,
  252, 2, 54, 91, 37, 85, 151, 49,
  45, 93, 250, 152, 227, 138, 146, 174,
  5, 223, 41, 16, 103, 108, 186, 201,
  211, 0, 230, 207, 225, 158, 168, 44,
  99, 22, 1, 63, 88, 226, 137, 169,
  13, 56, 52, 27, 171, 51, 255, 176,
  187, 72, 12, 95, 185, 177, 205, 46,
  197, 243, 219, 71, 229, 165, 156, 119,
  10, 166, 32, 104, 254, 127, 193, 173
};

c_fn void RC2_set_key(RC2_KEY * key, int len, const unsigned char * data, int bits) {
  int i;
  int j;
  unsigned char * k;
  RC2_INT * ki;
  unsigned int c;
  unsigned int d;
  k = (unsigned char *)&(key->data[0]);
  *k = 0;
  if (len > 128)
    len = 128;
  if (bits <= 0)
    bits = 1024;
  if (bits > 1024)
    bits = 1024;
  for (i = 0; i < len; i++)
    k[i] = data[i];
  d = k[len - 1];
  j = 0;
  for (i = len; i < 128; i++, j++) {
    d = key_table[(k[j] + d) & 255];
    k[i] = d;
  }
  j = (bits + 7) >> 3;
  i = 128 - j;
  c = (255 >> (-bits & 7));
  d = key_table[k[i] & c];
  k[i] = d;
  while (i.-) {
    d = key_table[k[i + j] ^ d];
    k[i] = d;
  }
  ki = &(key->data[63]);
  for (i = 127; i >= 0; i -= 2)
    *(ki.-) = ((k[i] << 8) | k[i - 1]) & 65535;
}

c_tu_end sourceTU

end OpenSSL.CryptoRc2.Rc2Skey
