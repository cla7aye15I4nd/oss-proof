import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.RsazExp

open C99

c_tu_begin sourceTU "crypto/bn/rsaz_exp.c"


c_typedef unsigned long size_t;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_typedef unsigned long BN_ULONG;

c_fn static inline BN_ULONG value_barrier_bn(BN_ULONG a) {
  BN_ULONG r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline BN_ULONG constant_time_select_bn(BN_ULONG mask, BN_ULONG a, BN_ULONG b) {
  return (value_barrier_bn(mask) & a) | (value_barrier_bn(~mask) & b);
}

c_proto BN_ULONG bn_sub_words(BN_ULONG * rp, const BN_ULONG * ap, const BN_ULONG * bp, int num);

c_fn static inline void bn_select_words(BN_ULONG * r, BN_ULONG mask, const BN_ULONG * a, const BN_ULONG * b, size_t num) {
  size_t i;
  for (i = 0; i < num; i++) {
    r[i] = constant_time_select_bn(mask, a[i], b[i]);
  }
}

c_fn static inline BN_ULONG bn_reduce_once_in_place(BN_ULONG * r, BN_ULONG carry, const BN_ULONG * m, BN_ULONG * tmp, size_t num) {
  carry -= bn_sub_words(tmp, r, m, (int)num);
  bn_select_words(r, carry, r, tmp, num);
  return carry;
}

c_proto void rsaz_1024_norm2red_avx2(void * red, const void * norm);

c_proto void rsaz_1024_mul_avx2(void * ret, const void * a, const void * b, const void * n, BN_ULONG k);

c_proto void rsaz_1024_sqr_avx2(void * ret, const void * a, const void * n, BN_ULONG k, int cnt);

c_proto void rsaz_1024_scatter5_avx2(void * tbl, const void * val, int i);

c_proto void rsaz_1024_gather5_avx2(void * val, const void * tbl, int i);

c_proto void rsaz_1024_red2norm_avx2(void * norm, const void * red);

c_global static const __c_aligned(64) BN_ULONG one[40] = {
  1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
};

c_global static const __c_aligned(64) BN_ULONG two80[40] = {
  0, 0, 1 << 22, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
};

c_fn void RSAZ_1024_mod_exp_avx2(BN_ULONG * result_norm, const BN_ULONG * base_norm, const BN_ULONG * exponent, const BN_ULONG * m_norm, const BN_ULONG * RR, BN_ULONG k0) {
  unsigned char storage[5632];
  unsigned char * p_str = storage + (64 - ((size_t)storage % 64));
  unsigned char * a_inv;
  unsigned char * m;
  unsigned char * result;
  unsigned char * table_s = p_str + 320 * 3;
  unsigned char * R2 = table_s;
  int index;
  int wvalue;
  BN_ULONG tmp[16];
  if ((((size_t)p_str & 4095) + 320) >> 12) {
    result = p_str;
    a_inv = p_str + 320;
    m = p_str + 320 * 2;
  } else {
    m = p_str;
    result = p_str + 320;
    a_inv = p_str + 320 * 2;
  }
  rsaz_1024_norm2red_avx2(m, m_norm);
  rsaz_1024_norm2red_avx2(a_inv, base_norm);
  rsaz_1024_norm2red_avx2(R2, RR);
  rsaz_1024_mul_avx2(R2, R2, R2, m, k0);
  rsaz_1024_mul_avx2(R2, R2, two80, m, k0);
  rsaz_1024_mul_avx2(result, R2, one, m, k0);
  rsaz_1024_mul_avx2(a_inv, a_inv, R2, m, k0);
  rsaz_1024_scatter5_avx2(table_s, result, 0);
  rsaz_1024_scatter5_avx2(table_s, a_inv, 1);
  rsaz_1024_sqr_avx2(result, a_inv, m, k0, 1);
  rsaz_1024_scatter5_avx2(table_s, result, 2);
  rsaz_1024_sqr_avx2(result, result, m, k0, 1);
  rsaz_1024_scatter5_avx2(table_s, result, 4);
  rsaz_1024_sqr_avx2(result, result, m, k0, 1);
  rsaz_1024_scatter5_avx2(table_s, result, 8);
  rsaz_1024_sqr_avx2(result, result, m, k0, 1);
  rsaz_1024_scatter5_avx2(table_s, result, 16);
  rsaz_1024_mul_avx2(result, result, a_inv, m, k0);
  rsaz_1024_scatter5_avx2(table_s, result, 17);
  rsaz_1024_gather5_avx2(result, table_s, 2);
  rsaz_1024_mul_avx2(result, result, a_inv, m, k0);
  rsaz_1024_scatter5_avx2(table_s, result, 3);
  rsaz_1024_sqr_avx2(result, result, m, k0, 1);
  rsaz_1024_scatter5_avx2(table_s, result, 6);
  rsaz_1024_sqr_avx2(result, result, m, k0, 1);
  rsaz_1024_scatter5_avx2(table_s, result, 12);
  rsaz_1024_sqr_avx2(result, result, m, k0, 1);
  rsaz_1024_scatter5_avx2(table_s, result, 24);
  rsaz_1024_mul_avx2(result, result, a_inv, m, k0);
  rsaz_1024_scatter5_avx2(table_s, result, 25);
  rsaz_1024_gather5_avx2(result, table_s, 4);
  rsaz_1024_mul_avx2(result, result, a_inv, m, k0);
  rsaz_1024_scatter5_avx2(table_s, result, 5);
  rsaz_1024_sqr_avx2(result, result, m, k0, 1);
  rsaz_1024_scatter5_avx2(table_s, result, 10);
  rsaz_1024_sqr_avx2(result, result, m, k0, 1);
  rsaz_1024_scatter5_avx2(table_s, result, 20);
  rsaz_1024_mul_avx2(result, result, a_inv, m, k0);
  rsaz_1024_scatter5_avx2(table_s, result, 21);
  rsaz_1024_gather5_avx2(result, table_s, 6);
  rsaz_1024_mul_avx2(result, result, a_inv, m, k0);
  rsaz_1024_scatter5_avx2(table_s, result, 7);
  rsaz_1024_sqr_avx2(result, result, m, k0, 1);
  rsaz_1024_scatter5_avx2(table_s, result, 14);
  rsaz_1024_sqr_avx2(result, result, m, k0, 1);
  rsaz_1024_scatter5_avx2(table_s, result, 28);
  rsaz_1024_mul_avx2(result, result, a_inv, m, k0);
  rsaz_1024_scatter5_avx2(table_s, result, 29);
  rsaz_1024_gather5_avx2(result, table_s, 8);
  rsaz_1024_mul_avx2(result, result, a_inv, m, k0);
  rsaz_1024_scatter5_avx2(table_s, result, 9);
  rsaz_1024_sqr_avx2(result, result, m, k0, 1);
  rsaz_1024_scatter5_avx2(table_s, result, 18);
  rsaz_1024_mul_avx2(result, result, a_inv, m, k0);
  rsaz_1024_scatter5_avx2(table_s, result, 19);
  rsaz_1024_gather5_avx2(result, table_s, 10);
  rsaz_1024_mul_avx2(result, result, a_inv, m, k0);
  rsaz_1024_scatter5_avx2(table_s, result, 11);
  rsaz_1024_sqr_avx2(result, result, m, k0, 1);
  rsaz_1024_scatter5_avx2(table_s, result, 22);
  rsaz_1024_mul_avx2(result, result, a_inv, m, k0);
  rsaz_1024_scatter5_avx2(table_s, result, 23);
  rsaz_1024_gather5_avx2(result, table_s, 12);
  rsaz_1024_mul_avx2(result, result, a_inv, m, k0);
  rsaz_1024_scatter5_avx2(table_s, result, 13);
  rsaz_1024_sqr_avx2(result, result, m, k0, 1);
  rsaz_1024_scatter5_avx2(table_s, result, 26);
  rsaz_1024_mul_avx2(result, result, a_inv, m, k0);
  rsaz_1024_scatter5_avx2(table_s, result, 27);
  rsaz_1024_gather5_avx2(result, table_s, 14);
  rsaz_1024_mul_avx2(result, result, a_inv, m, k0);
  rsaz_1024_scatter5_avx2(table_s, result, 15);
  rsaz_1024_sqr_avx2(result, result, m, k0, 1);
  rsaz_1024_scatter5_avx2(table_s, result, 30);
  rsaz_1024_mul_avx2(result, result, a_inv, m, k0);
  rsaz_1024_scatter5_avx2(table_s, result, 31);
  p_str = (unsigned char *)exponent;
  wvalue = p_str[127] >> 3;
  rsaz_1024_gather5_avx2(result, table_s, wvalue);
  index = 1014;
  while (index > -1) {
    rsaz_1024_sqr_avx2(result, result, m, k0, 5);
    wvalue = (p_str[(index / 8) + 1] << 8) | p_str[index / 8];
    wvalue = (wvalue >> (index % 8)) & 31;
    index -= 5;
    rsaz_1024_gather5_avx2(a_inv, table_s, wvalue);
    rsaz_1024_mul_avx2(result, result, a_inv, m, k0);
  }
  rsaz_1024_sqr_avx2(result, result, m, k0, 4);
  wvalue = p_str[0] & 15;
  rsaz_1024_gather5_avx2(a_inv, table_s, wvalue);
  rsaz_1024_mul_avx2(result, result, a_inv, m, k0);
  rsaz_1024_mul_avx2(result, result, one, m, k0);
  rsaz_1024_red2norm_avx2(result_norm, result);
  bn_reduce_once_in_place(result_norm, 0, m_norm, tmp, 16);
  OPENSSL_cleanse(storage, (sizeof((storage))));
  OPENSSL_cleanse(tmp, (sizeof((tmp))));
}

c_proto void rsaz_512_mul(void * ret, const void * a, const void * b, const void * n, BN_ULONG k);

c_proto void rsaz_512_mul_scatter4(void * ret, const void * a, const void * n, BN_ULONG k, const void * tbl, unsigned int power);

c_proto void rsaz_512_mul_gather4(void * ret, const void * a, const void * tbl, const void * n, BN_ULONG k, unsigned int power);

c_proto void rsaz_512_mul_by_one(void * ret, const void * a, const void * n, BN_ULONG k);

c_proto void rsaz_512_sqr(void * ret, const void * a, const void * n, BN_ULONG k, int cnt);

c_proto void rsaz_512_scatter4(void * tbl, const BN_ULONG * val, int power);

c_proto void rsaz_512_gather4(BN_ULONG * val, const void * tbl, int power);

c_fn void RSAZ_512_mod_exp(BN_ULONG * result, const BN_ULONG * base, const BN_ULONG * exponent, const BN_ULONG * m, BN_ULONG k0, const BN_ULONG * RR) {
  unsigned char storage[1216];
  unsigned char * table = storage + (64 - ((size_t)storage % 64));
  BN_ULONG * a_inv = (BN_ULONG *)(table + 16 * 8 * 8);
  BN_ULONG * temp = (BN_ULONG *)(table + 16 * 8 * 8 + 8 * 8);
  unsigned char * p_str = (unsigned char *)exponent;
  int index;
  unsigned int wvalue;
  BN_ULONG tmp[8];
  temp[0] = 0 - m[0];
  temp[1] = ~m[1];
  temp[2] = ~m[2];
  temp[3] = ~m[3];
  temp[4] = ~m[4];
  temp[5] = ~m[5];
  temp[6] = ~m[6];
  temp[7] = ~m[7];
  rsaz_512_scatter4(table, temp, 0);
  rsaz_512_mul(a_inv, base, RR, m, k0);
  rsaz_512_scatter4(table, a_inv, 1);
  rsaz_512_sqr(temp, a_inv, m, k0, 1);
  rsaz_512_scatter4(table, temp, 2);
  for (index = 3; index < 16; index++)
    rsaz_512_mul_scatter4(temp, a_inv, m, k0, table, index);
  wvalue = p_str[63];
  rsaz_512_gather4(temp, table, wvalue >> 4);
  rsaz_512_sqr(temp, temp, m, k0, 4);
  rsaz_512_mul_gather4(temp, temp, table, m, k0, wvalue & 15);
  for (index = 62; index >= 0; index.-) {
    wvalue = p_str[index];
    rsaz_512_sqr(temp, temp, m, k0, 4);
    rsaz_512_mul_gather4(temp, temp, table, m, k0, wvalue >> 4);
    rsaz_512_sqr(temp, temp, m, k0, 4);
    rsaz_512_mul_gather4(temp, temp, table, m, k0, wvalue & 15);
  }
  rsaz_512_mul_by_one(result, temp, m, k0);
  bn_reduce_once_in_place(result, 0, m, tmp, 8);
  OPENSSL_cleanse(storage, (sizeof((storage))));
  OPENSSL_cleanse(tmp, (sizeof((tmp))));
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.RsazExp
