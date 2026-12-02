import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.RsazExpX2

open C99

c_tu_begin sourceTU "crypto/bn/rsaz_exp_x2.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "void OPENSSL_die(const char *, const char *, int) __attribute__((noreturn));"
c_proto void OPENSSL_die(const char * assertion, const char * file, int line);

c_typedef unsigned long BN_ULONG;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fn static inline BN_ULONG value_barrier_bn(BN_ULONG a) {
  BN_ULONG r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline BN_ULONG constant_time_select_bn(BN_ULONG mask, BN_ULONG a, BN_ULONG b) {
  return (value_barrier_bn(mask) & a) | (value_barrier_bn(~mask) & b);
}

c_proto BN_ULONG bn_sub_words(BN_ULONG * rp, const BN_ULONG * ap, const BN_ULONG * bp, int num);

c_proto int ossl_rsaz_avx512ifma_eligible(void);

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

c_proto static inline uint64_t get_digit(const uint8_t * in, int in_len);

c_proto static inline void put_digit(uint8_t * out, int out_len, uint64_t digit);

c_proto static void to_words52(BN_ULONG * out, int out_len, const BN_ULONG * in, int in_bitsize);

c_proto static void from_words52(BN_ULONG * bn_out, int out_bitsize, const BN_ULONG * in);

c_proto static inline void set_bit(BN_ULONG * a, int idx);

c_fn static inline int number_of_digits(int bitsize, int digit_size) {
  return (bitsize + digit_size - 1) / digit_size;
}

c_proto void ossl_rsaz_amm52x20_x1_ifma256(BN_ULONG * res, const BN_ULONG * a, const BN_ULONG * b, const BN_ULONG * m, BN_ULONG k0);

c_proto void ossl_rsaz_amm52x20_x2_ifma256(BN_ULONG * out, const BN_ULONG * a, const BN_ULONG * b, const BN_ULONG * m, const BN_ULONG * k0);

c_proto void ossl_extract_multiplier_2x20_win5(BN_ULONG * red_Y, const BN_ULONG * red_table, int red_table_idx1, int red_table_idx2);

c_proto void ossl_rsaz_amm52x30_x1_ifma256(BN_ULONG * res, const BN_ULONG * a, const BN_ULONG * b, const BN_ULONG * m, BN_ULONG k0);

c_proto void ossl_rsaz_amm52x30_x2_ifma256(BN_ULONG * out, const BN_ULONG * a, const BN_ULONG * b, const BN_ULONG * m, const BN_ULONG * k0);

c_proto void ossl_extract_multiplier_2x30_win5(BN_ULONG * red_Y, const BN_ULONG * red_table, int red_table_idx1, int red_table_idx2);

c_proto void ossl_rsaz_amm52x40_x1_ifma256(BN_ULONG * res, const BN_ULONG * a, const BN_ULONG * b, const BN_ULONG * m, BN_ULONG k0);

c_proto void ossl_rsaz_amm52x40_x2_ifma256(BN_ULONG * out, const BN_ULONG * a, const BN_ULONG * b, const BN_ULONG * m, const BN_ULONG * k0);

c_proto void ossl_extract_multiplier_2x40_win5(BN_ULONG * red_Y, const BN_ULONG * red_table, int red_table_idx1, int red_table_idx2);

c_proto void ossl_rsaz_amm52x20_x1_avxifma256(BN_ULONG * res, const BN_ULONG * a, const BN_ULONG * b, const BN_ULONG * m, BN_ULONG k0);

c_proto void ossl_rsaz_amm52x20_x2_avxifma256(BN_ULONG * out, const BN_ULONG * a, const BN_ULONG * b, const BN_ULONG * m, const BN_ULONG * k0);

c_proto void ossl_extract_multiplier_2x20_win5_avx(BN_ULONG * red_Y, const BN_ULONG * red_table, int red_table_idx1, int red_table_idx2);

c_proto void ossl_rsaz_amm52x30_x1_avxifma256(BN_ULONG * res, const BN_ULONG * a, const BN_ULONG * b, const BN_ULONG * m, BN_ULONG k0);

c_proto void ossl_rsaz_amm52x30_x2_avxifma256(BN_ULONG * out, const BN_ULONG * a, const BN_ULONG * b, const BN_ULONG * m, const BN_ULONG * k0);

c_proto void ossl_extract_multiplier_2x30_win5_avx(BN_ULONG * red_Y, const BN_ULONG * red_table, int red_table_idx1, int red_table_idx2);

c_proto void ossl_rsaz_amm52x40_x1_avxifma256(BN_ULONG * res, const BN_ULONG * a, const BN_ULONG * b, const BN_ULONG * m, BN_ULONG k0);

c_proto void ossl_rsaz_amm52x40_x2_avxifma256(BN_ULONG * out, const BN_ULONG * a, const BN_ULONG * b, const BN_ULONG * m, const BN_ULONG * k0);

c_proto void ossl_extract_multiplier_2x40_win5_avx(BN_ULONG * red_Y, const BN_ULONG * red_table, int red_table_idx1, int red_table_idx2);

c_typedef void (*AMM)(BN_ULONG *, const BN_ULONG *, const BN_ULONG *, const BN_ULONG *, BN_ULONG);

c_global static AMM ossl_rsaz_amm52_x1[6] = { ossl_rsaz_amm52x20_x1_avxifma256, ossl_rsaz_amm52x20_x1_ifma256, ossl_rsaz_amm52x30_x1_avxifma256, ossl_rsaz_amm52x30_x1_ifma256, ossl_rsaz_amm52x40_x1_avxifma256, ossl_rsaz_amm52x40_x1_ifma256 };

c_typedef void (*DAMM)(BN_ULONG *, const BN_ULONG *, const BN_ULONG *, const BN_ULONG *, const BN_ULONG *);

c_global static DAMM ossl_rsaz_amm52_x2[6] = { ossl_rsaz_amm52x20_x2_avxifma256, ossl_rsaz_amm52x20_x2_ifma256, ossl_rsaz_amm52x30_x2_avxifma256, ossl_rsaz_amm52x30_x2_ifma256, ossl_rsaz_amm52x40_x2_avxifma256, ossl_rsaz_amm52x40_x2_ifma256 };

c_typedef void (*DEXTRACT)(BN_ULONG *, const BN_ULONG *, int, int);

c_global static const DEXTRACT ossl_extract_multiplier_win5[6] = { ossl_extract_multiplier_2x20_win5_avx, ossl_extract_multiplier_2x20_win5, ossl_extract_multiplier_2x30_win5_avx, ossl_extract_multiplier_2x30_win5, ossl_extract_multiplier_2x40_win5_avx, ossl_extract_multiplier_2x40_win5 };

c_proto static int RSAZ_mod_exp_x2_ifma256(BN_ULONG * res, const BN_ULONG * base, const BN_ULONG * * exp, const BN_ULONG * m, const BN_ULONG * rr, const BN_ULONG * k0, int modulus_bitsize);

c_fn int ossl_rsaz_mod_exp_avx512_x2(BN_ULONG * res1, const BN_ULONG * base1, const BN_ULONG * exp1, const BN_ULONG * m1, const BN_ULONG * rr1, BN_ULONG k0_1, BN_ULONG * res2, const BN_ULONG * base2, const BN_ULONG * exp2, const BN_ULONG * m2, const BN_ULONG * rr2, BN_ULONG k0_2, int factor_size) {
  int ret = 0;
  int exp_digits = number_of_digits(factor_size + 2, (52));
  int coeff_pow = 4 * ((52) * exp_digits - factor_size);
  int ymm_regs_num = (((exp_digits) * 64 + (256) - 1) / (256));
  int regs_capacity = ymm_regs_num * 4;
  BN_ULONG * base1_red;
  BN_ULONG * m1_red;
  BN_ULONG * rr1_red;
  BN_ULONG * base2_red;
  BN_ULONG * m2_red;
  BN_ULONG * rr2_red;
  BN_ULONG * coeff_red;
  BN_ULONG * storage = ((void *)0);
  BN_ULONG * storage_aligned = ((void *)0);
  int storage_len_bytes = 7 * regs_capacity * (sizeof(BN_ULONG)) + 64;
  const BN_ULONG * exp[2] = { 0 };
  BN_ULONG k0[2] = { 0 };
  AMM amm = ((void *)0);
  int avx512ifma = !!ossl_rsaz_avx512ifma_eligible();
  if (factor_size != 1024 && factor_size != 1536 && factor_size != 2048)
    goto err;
  amm = ossl_rsaz_amm52_x1[(factor_size / 512 - 2) * 2 + avx512ifma];
  storage = (BN_ULONG *)CRYPTO_malloc(storage_len_bytes, "crypto/bn/rsaz_exp_x2.c", 248);
  if (storage == ((void *)0))
    goto err;
  storage_aligned = (BN_ULONG *)((unsigned char *)(storage) + (64 - (((size_t)(storage)) & (64 - 1))));
  base1_red = storage_aligned;
  base2_red = storage_aligned + 1 * regs_capacity;
  m1_red = storage_aligned + 2 * regs_capacity;
  m2_red = storage_aligned + 3 * regs_capacity;
  rr1_red = storage_aligned + 4 * regs_capacity;
  rr2_red = storage_aligned + 5 * regs_capacity;
  coeff_red = storage_aligned + 6 * regs_capacity;
  to_words52(base1_red, regs_capacity, base1, factor_size);
  to_words52(base2_red, regs_capacity, base2, factor_size);
  to_words52(m1_red, regs_capacity, m1, factor_size);
  to_words52(m2_red, regs_capacity, m2, factor_size);
  to_words52(rr1_red, regs_capacity, rr1, factor_size);
  to_words52(rr2_red, regs_capacity, rr2, factor_size);
  memset(coeff_red, 0, exp_digits * (sizeof(BN_ULONG)));
  set_bit(coeff_red, 64 * (int)(coeff_pow / 52) + coeff_pow % 52);
  amm(rr1_red, rr1_red, rr1_red, m1_red, k0_1);
  amm(rr1_red, rr1_red, coeff_red, m1_red, k0_1);
  amm(rr2_red, rr2_red, rr2_red, m2_red, k0_2);
  amm(rr2_red, rr2_red, coeff_red, m2_red, k0_2);
  exp[0] = exp1;
  exp[1] = exp2;
  k0[0] = k0_1;
  k0[1] = k0_2;
  ret = RSAZ_mod_exp_x2_ifma256(rr1_red, base1_red, exp, m1_red, rr1_red, k0, factor_size);
  if (!ret)
    goto err;
  from_words52(res1, factor_size, rr1_red);
  from_words52(res2, factor_size, rr2_red);
  factor_size /= (sizeof(BN_ULONG)) * 8;
  bn_reduce_once_in_place(res1, 0, m1, storage, factor_size);
  bn_reduce_once_in_place(res2, 0, m2, storage, factor_size);
  err:
  if (storage != ((void *)0)) {
    OPENSSL_cleanse(storage, storage_len_bytes);
    CRYPTO_free(storage, "crypto/bn/rsaz_exp_x2.c", 321);
  }
  return ret;
}

c_fn static int RSAZ_mod_exp_x2_ifma256(BN_ULONG * out, const BN_ULONG * base, const BN_ULONG * * exp, const BN_ULONG * m, const BN_ULONG * rr, const BN_ULONG * k0, int modulus_bitsize) {
  int ret = 0;
  int idx;
  int exp_win_size = 5;
  int exp_win_mask = (1U << exp_win_size) - 1;
  int red_digits = 0;
  int exp_digits = 0;
  BN_ULONG * storage = ((void *)0);
  BN_ULONG * storage_aligned = ((void *)0);
  int storage_len_bytes = 0;
  BN_ULONG * red_Y = ((void *)0);
  BN_ULONG * red_X = ((void *)0);
  BN_ULONG * red_table = ((void *)0);
  BN_ULONG * expz = ((void *)0);
  DAMM damm = ((void *)0);
  DEXTRACT extract = ((void *)0);
  int avx512ifma = !!ossl_rsaz_avx512ifma_eligible();
  if (modulus_bitsize != 1024 && modulus_bitsize != 1536 && modulus_bitsize != 2048)
    goto err;
  damm = ossl_rsaz_amm52_x2[(modulus_bitsize / 512 - 2) * 2 + avx512ifma];
  extract = ossl_extract_multiplier_win5[(modulus_bitsize / 512 - 2) * 2 + avx512ifma];
  switch (modulus_bitsize) {
  case 1024:
    red_digits = 20;
  exp_digits = 16;
  break;
  case 1536:
    red_digits = 30 + 2;
  exp_digits = 24;
  break;
  case 2048:
    red_digits = 40;
  exp_digits = 32;
  break;
  default:
    goto err;
  }
  storage_len_bytes = (2 * red_digits + 2 * red_digits + 2 * red_digits * (1U << exp_win_size) + 2 * (exp_digits + 1)) * (sizeof(BN_ULONG)) + 64;
  storage = (BN_ULONG *)CRYPTO_zalloc(storage_len_bytes, "crypto/bn/rsaz_exp_x2.c", 425);
  if (storage == ((void *)0))
    goto err;
  storage_aligned = (BN_ULONG *)((unsigned char *)(storage) + (64 - (((size_t)(storage)) & (64 - 1))));
  red_Y = storage_aligned;
  red_X = red_Y + 2 * red_digits;
  red_table = red_X + 2 * red_digits;
  expz = red_table + 2 * red_digits * (1U << exp_win_size);
  red_X[0 * red_digits] = 1;
  red_X[1 * red_digits] = 1;
  damm(&red_table[0 * 2 * red_digits], (const BN_ULONG *)red_X, rr, m, k0);
  damm(&red_table[1 * 2 * red_digits], base, rr, m, k0);
  for (idx = 1; idx < (int)((1U << exp_win_size) / 2); idx++) {
    damm((&red_table[(2 * idx + 0) * 2 * red_digits]), (&red_table[(1 * idx) * 2 * red_digits]), (&red_table[(1 * idx) * 2 * red_digits]), (m), (k0));
    damm(&red_table[(2 * idx + 1) * 2 * red_digits], &red_table[(2 * idx) * 2 * red_digits], &red_table[1 * 2 * red_digits], m, k0);
  }
  memcpy(&expz[0 * (exp_digits + 1)], exp[0], exp_digits * (sizeof(BN_ULONG)));
  expz[1 * (exp_digits + 1) - 1] = 0;
  memcpy(&expz[1 * (exp_digits + 1)], exp[1], exp_digits * (sizeof(BN_ULONG)));
  expz[2 * (exp_digits + 1) - 1] = 0;
  {
    const int rem = modulus_bitsize % exp_win_size;
    const BN_ULONG table_idx_mask = exp_win_mask;
    int exp_bit_no = modulus_bitsize - rem;
    int exp_chunk_no = exp_bit_no / 64;
    int exp_chunk_shift = exp_bit_no % 64;
    BN_ULONG red_table_idx_0;
    BN_ULONG red_table_idx_1;
    (void)((rem != 0) ? 0 : (OPENSSL_die("assertion failed: rem != 0", "crypto/bn/rsaz_exp_x2.c", 478), 1));
    red_table_idx_0 = expz[exp_chunk_no + 0 * (exp_digits + 1)];
    red_table_idx_1 = expz[exp_chunk_no + 1 * (exp_digits + 1)];
    red_table_idx_0 >>= exp_chunk_shift;
    red_table_idx_1 >>= exp_chunk_shift;
    extract(&red_Y[0 * red_digits], (const BN_ULONG *)red_table, (int)red_table_idx_0, (int)red_table_idx_1);
    for (exp_bit_no -= exp_win_size; exp_bit_no >= 0; exp_bit_no -= exp_win_size) {
      {
        BN_ULONG T;
        exp_chunk_no = exp_bit_no / 64;
        exp_chunk_shift = exp_bit_no % 64;
        {
          red_table_idx_0 = expz[exp_chunk_no + 0 * (exp_digits + 1)];
          T = expz[exp_chunk_no + 1 + 0 * (exp_digits + 1)];
          red_table_idx_0 >>= exp_chunk_shift;
          if (exp_chunk_shift > 64 - exp_win_size) {
            T <<= (64 - exp_chunk_shift);
            red_table_idx_0 ^= T;
          }
          red_table_idx_0 &= table_idx_mask;
        }
        {
          red_table_idx_1 = expz[exp_chunk_no + 1 * (exp_digits + 1)];
          T = expz[exp_chunk_no + 1 + 1 * (exp_digits + 1)];
          red_table_idx_1 >>= exp_chunk_shift;
          if (exp_chunk_shift > 64 - exp_win_size) {
            T <<= (64 - exp_chunk_shift);
            red_table_idx_1 ^= T;
          }
          red_table_idx_1 &= table_idx_mask;
        }
        extract(&red_X[0 * red_digits], (const BN_ULONG *)red_table, (int)red_table_idx_0, (int)red_table_idx_1);
      }
      damm(((BN_ULONG *)red_Y), ((const BN_ULONG *)red_Y), ((const BN_ULONG *)red_Y), (m), (k0));
      damm(((BN_ULONG *)red_Y), ((const BN_ULONG *)red_Y), ((const BN_ULONG *)red_Y), (m), (k0));
      damm(((BN_ULONG *)red_Y), ((const BN_ULONG *)red_Y), ((const BN_ULONG *)red_Y), (m), (k0));
      damm(((BN_ULONG *)red_Y), ((const BN_ULONG *)red_Y), ((const BN_ULONG *)red_Y), (m), (k0));
      damm(((BN_ULONG *)red_Y), ((const BN_ULONG *)red_Y), ((const BN_ULONG *)red_Y), (m), (k0));
      damm((BN_ULONG *)red_Y, (const BN_ULONG *)red_Y, (const BN_ULONG *)red_X, m, k0);
    }
  }
  memset(red_X, 0, 2 * red_digits * (sizeof(BN_ULONG)));
  red_X[0 * red_digits] = 1;
  red_X[1 * red_digits] = 1;
  damm(out, (const BN_ULONG *)red_Y, (const BN_ULONG *)red_X, m, k0);
  ret = 1;
  err:
  if (storage != ((void *)0)) {
    OPENSSL_cleanse(storage, storage_len_bytes);
    CRYPTO_free(storage, "crypto/bn/rsaz_exp_x2.c", 569);
  }
  return ret;
}

c_fn static inline uint64_t get_digit(const uint8_t * in, int in_len) {
  uint64_t digit = 0;
  ((void)(0));
  ((void)(0));
  for (; in_len > 0; in_len.-) {
    digit <<= 8;
    digit += (uint64_t)(in[in_len - 1]);
  }
  return digit;
}

c_fn static void to_words52(BN_ULONG * out, int out_len, const BN_ULONG * in, int in_bitsize) {
  uint8_t * in_str = ((void *)0);
  ((void)(0));
  ((void)(0));
  ((void)(0));
  in_str = (uint8_t *)in;
  for (; in_bitsize >= (2 * (52)); in_bitsize -= (2 * (52)), out += 2) {
    uint64_t digit;
    memcpy(&digit, in_str, (sizeof((digit))));
    out[0] = digit & ((uint64_t)4503599627370495L);
    in_str += 6;
    memcpy(&digit, in_str, (sizeof((digit))));
    out[1] = (digit >> 4) & ((uint64_t)4503599627370495L);
    in_str += 7;
    out_len -= 2;
  }
  if (in_bitsize > (52)) {
    uint64_t digit = get_digit(in_str, 7);
    out[0] = digit & ((uint64_t)4503599627370495L);
    in_str += 6;
    in_bitsize -= (52);
    digit = get_digit(in_str, (((in_bitsize) + 7) >> 3));
    out[1] = digit >> 4;
    out += 2;
    out_len -= 2;
  } else
    if (in_bitsize > 0) {
      out[0] = get_digit(in_str, (((in_bitsize) + 7) >> 3));
      out++;
      out_len.-;
    }
  memset(out, 0, out_len * (sizeof(BN_ULONG)));
}

c_fn static inline void put_digit(uint8_t * out, int out_len, uint64_t digit) {
  ((void)(0));
  ((void)(0));
  for (; out_len > 0; out_len.-) {
    *out++ = (uint8_t)(digit & 255);
    digit >>= 8;
  }
}

c_fn static void from_words52(BN_ULONG * out, int out_bitsize, const BN_ULONG * in) {
  int i;
  int out_len = (((out_bitsize) + 63) >> 6);
  ((void)(0));
  ((void)(0));
  for (i = 0; i < out_len; i++)
    out[i] = 0;
  {
    uint8_t * out_str = (uint8_t *)out;
    for (; out_bitsize >= (2 * (52)); out_bitsize -= (2 * (52)), in += 2) {
      uint64_t digit;
      digit = in[0];
      memcpy(out_str, &digit, (sizeof((digit))));
      out_str += 6;
      digit = digit >> 48 | in[1] << 4;
      memcpy(out_str, &digit, (sizeof((digit))));
      out_str += 7;
    }
    if (out_bitsize > (52)) {
      put_digit(out_str, 7, in[0]);
      out_str += 6;
      out_bitsize -= (52);
      put_digit(out_str, (((out_bitsize) + 7) >> 3), (in[1] << 4 | in[0] >> 48));
    } else
      if (out_bitsize) {
        put_digit(out_str, (((out_bitsize) + 7) >> 3), in[0]);
      }
  }
}

c_fn static inline void set_bit(BN_ULONG * a, int idx) {
  ((void)(0));
  {
    int i;
    int j;
    i = idx / (8 * 8);
    j = idx % (8 * 8);
    a[i] |= (((BN_ULONG)1) << j);
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.RsazExpX2
