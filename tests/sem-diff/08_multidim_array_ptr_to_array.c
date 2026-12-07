#include <stdint.h>

static int sum_row(const unsigned char (*row)[16]) {
  return (int)(*row)[0] + (int)(*row)[15];
}

int main(void) {
  int mat[3][4];
  for (int i = 0; i < 3; i++) {
    for (int j = 0; j < 4; j++) {
      mat[i][j] = i * 10 + j;
    }
  }
  unsigned char block[16];
  for (int k = 0; k < 16; k++)
    block[k] = (unsigned char)(k + 1);
  const unsigned char (*p)[16] = (const unsigned char (*)[16])&block;
  /* mat[2][3] = 23, sum_row = 1 + 16 = 17 => 40 */
  return mat[2][3] + sum_row(p);
}
