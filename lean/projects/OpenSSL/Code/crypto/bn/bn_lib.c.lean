import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnLib

open C99

c_tu_begin sourceTU "crypto/bn/bn_lib.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_pp "void * CRYPTO_secure_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_calloc(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_typedef unsigned long BN_ULONG;

c_proto int BN_get_flags(const BIGNUM * b, int n);

c_proto int BN_abs_is_word(const BIGNUM * a, const BN_ULONG w);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto int BN_num_bits_word(BN_ULONG l);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_secure_new(void);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto BIGNUM * BN_signed_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2binpad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_signed_bn2bin(const BIGNUM * a, unsigned char * to, int tolen);

c_proto BIGNUM * BN_lebin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto BIGNUM * BN_signed_lebin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2lebinpad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_signed_bn2lebin(const BIGNUM * a, unsigned char * to, int tolen);

c_proto void BN_free(BIGNUM * a);

c_proto void BN_clear(BIGNUM * a);

c_proto int BN_mod_mul_montgomery(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto BIGNUM * bn_expand2(BIGNUM * a, int words);

c_proto void bn_correct_top(BIGNUM * a);

c_proto int ossl_bn_mask_bits_fixed_top(BIGNUM * a, int n);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_struct bn_mont_ctx_st {
  BIGNUM RR;
  BIGNUM N;
  BIGNUM Ni;
  BN_ULONG n0[2];
  int ri;
  int flags;
};

c_struct bn_gencb_st {
  unsigned int ver;
  void * arg;
  union {
    void (*cb_1)(int, int, void *);
    int (*cb_2)(int, int, BN_GENCB *);
  } cb;
};

c_proto int bn_cmp_words(const BN_ULONG * a, const BN_ULONG * b, int n);

c_fn static inline BIGNUM * bn_expand(BIGNUM * a, int bits) {
  if (bits > (2147483647 - (8 * 8) + 1))
    return ((void *)0);
  if (((bits + (8 * 8) - 1) / (8 * 8)) <= (a)->dmax)
    return a;
  return bn_expand2((a), (bits + (8 * 8) - 1) / (8 * 8));
}

c_proto static inline unsigned int constant_time_msb(unsigned int a);

c_proto static inline unsigned int constant_time_is_zero(unsigned int a);

c_proto static inline unsigned int constant_time_eq(unsigned int a, unsigned int b);

c_proto static inline unsigned int constant_time_eq_int(int a, int b);

c_proto static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b);

c_proto static inline int constant_time_select_int(unsigned int mask, int a, int b);

c_fn static inline unsigned int constant_time_msb(unsigned int a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline BN_ULONG value_barrier_bn(BN_ULONG a) {
  BN_ULONG r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline BN_ULONG constant_time_msb_bn(BN_ULONG a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline BN_ULONG constant_time_lt_bn(BN_ULONG a, BN_ULONG b) {
  return constant_time_msb_bn(a ^ ((a ^ b) | ((a - b) ^ b)));
}

c_fn static inline BN_ULONG constant_time_is_zero_bn(BN_ULONG a) {
  return constant_time_msb_bn(~a & (a - 1));
}

c_fn static inline BN_ULONG constant_time_eq_bn(BN_ULONG a, BN_ULONG b) {
  return constant_time_is_zero_bn(a ^ b);
}

c_fn static inline unsigned int constant_time_is_zero(unsigned int a) {
  return constant_time_msb(~a & (a - 1));
}

c_fn static inline unsigned int constant_time_eq(unsigned int a, unsigned int b) {
  return constant_time_is_zero(a ^ b);
}

c_fn static inline unsigned int constant_time_eq_int(int a, int b) {
  return constant_time_eq((unsigned int)(a), (unsigned int)(b));
}

c_fn static inline unsigned int value_barrier(unsigned int a) {
  unsigned int r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b) {
  return (value_barrier(mask) & a) | (value_barrier(~mask) & b);
}

c_fn static inline int constant_time_select_int(unsigned int mask, int a, int b) {
  return (int)constant_time_select(mask, (unsigned int)(a), (unsigned int)(b));
}

c_global static int bn_limit_bits = 0;

c_global static int bn_limit_bits_low = 0;

c_global static int bn_limit_bits_high = 0;

c_global static int bn_limit_bits_mont = 0;

c_fn void BN_set_params(int mult, int high, int low, int mont) {
  if (mult >= 0) {
    if (mult > (int)((sizeof(int)) * 8) - 1)
      mult = (sizeof(int)) * 8 - 1;
    bn_limit_bits = mult;
  }
  if (high >= 0) {
    if (high > (int)((sizeof(int)) * 8) - 1)
      high = (sizeof(int)) * 8 - 1;
    bn_limit_bits_high = high;
  }
  if (low >= 0) {
    if (low > (int)((sizeof(int)) * 8) - 1)
      low = (sizeof(int)) * 8 - 1;
    bn_limit_bits_low = low;
  }
  if (mont >= 0) {
    if (mont > (int)((sizeof(int)) * 8) - 1)
      mont = (sizeof(int)) * 8 - 1;
    bn_limit_bits_mont = mont;
  }
}

c_fn int BN_get_params(int which) {
  if (which == 0)
    return bn_limit_bits;
  else
    if (which == 1)
      return bn_limit_bits_high;
    else
      if (which == 2)
        return bn_limit_bits_low;
      else
        if (which == 3)
          return bn_limit_bits_mont;
        else
          return 0;
}

c_fn const BIGNUM * BN_value_one(void) {
  static const BN_ULONG data_one = 1L;
  static const BIGNUM const_one = { (BN_ULONG *)&data_one, 1, 1, 0, 2 };
  return &const_one;
}

c_fn int BN_num_bits_word(BN_ULONG l) {
  BN_ULONG x;
  BN_ULONG mask;
  int bits = (l != 0);
  x = l >> 32;
  mask = (0 - x) & (18446744073709551615UL);
  mask = (0 - (mask >> ((8 * 8) - 1)));
  bits += 32 & mask;
  l ^= (x ^ l) & mask;
  x = l >> 16;
  mask = (0 - x) & (18446744073709551615UL);
  mask = (0 - (mask >> ((8 * 8) - 1)));
  bits += 16 & mask;
  l ^= (x ^ l) & mask;
  x = l >> 8;
  mask = (0 - x) & (18446744073709551615UL);
  mask = (0 - (mask >> ((8 * 8) - 1)));
  bits += 8 & mask;
  l ^= (x ^ l) & mask;
  x = l >> 4;
  mask = (0 - x) & (18446744073709551615UL);
  mask = (0 - (mask >> ((8 * 8) - 1)));
  bits += 4 & mask;
  l ^= (x ^ l) & mask;
  x = l >> 2;
  mask = (0 - x) & (18446744073709551615UL);
  mask = (0 - (mask >> ((8 * 8) - 1)));
  bits += 2 & mask;
  l ^= (x ^ l) & mask;
  x = l >> 1;
  mask = (0 - x) & (18446744073709551615UL);
  mask = (0 - (mask >> ((8 * 8) - 1)));
  bits += 1 & mask;
  return bits;
}

c_fn static inline int bn_num_bits_consttime(const BIGNUM * a) {
  int j;
  int ret;
  unsigned int mask;
  unsigned int past_i;
  int i = a->top - 1;
  ;
  for (j = 0, past_i = 0, ret = 0; j < a->dmax; j++) {
    mask = constant_time_eq_int(i, j);
    ret += (8 * 8) & (~mask & ~past_i);
    ret += BN_num_bits_word(a->d[j]) & mask;
    past_i |= mask;
  }
  mask = ~(constant_time_eq_int(i, ((int)-1)));
  return ret & mask;
}

c_fn int BN_num_bits(const BIGNUM * a) {
  int i = a->top - 1;
  ;
  if (a->flags & 4) {
    return bn_num_bits_consttime(a);
  }
  if (__builtin_expect(!!(BN_is_zero(a)), 0))
    return 0;
  return ((i * (8 * 8)) + BN_num_bits_word(a->d[i]));
}

c_fn static void bn_free_d(BIGNUM * a, int clear) {
  if (BN_get_flags(a, 8))
    CRYPTO_secure_clear_free(a->d, a->dmax * (sizeof((a->d[0]))), "crypto/bn/bn_lib.c", 200);
  else
    if (clear != 0)
      CRYPTO_clear_free(a->d, a->dmax * (sizeof((a->d[0]))), "crypto/bn/bn_lib.c", 202);
    else
      CRYPTO_free(a->d, "crypto/bn/bn_lib.c", 204);
}

c_fn void BN_clear_free(BIGNUM * a) {
  if (a == ((void *)0))
    return;
  if (a->d != ((void *)0) && !BN_get_flags(a, 2))
    bn_free_d(a, 1);
  if (BN_get_flags(a, 1)) {
    OPENSSL_cleanse(a, (sizeof((*a))));
    CRYPTO_free(a, "crypto/bn/bn_lib.c", 215);
  }
}

c_fn void BN_free(BIGNUM * a) {
  if (a == ((void *)0))
    return;
  if (!BN_get_flags(a, 2))
    bn_free_d(a, 0);
  if (a->flags & 1)
    CRYPTO_free(a, "crypto/bn/bn_lib.c", 226);
}

c_fn void bn_init(BIGNUM * a) {
  static BIGNUM nilbn;
  *a = nilbn;
  ;
}

c_fn BIGNUM * BN_new(void) {
  BIGNUM * ret;
  if ((ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/bn/bn_lib.c", 241)) == ((void *)0))
    return ((void *)0);
  ret->flags = 1;
  ;
  return ret;
}

c_fn BIGNUM * BN_secure_new(void) {
  BIGNUM * ret = BN_new();
  if (ret != ((void *)0))
    ret->flags |= 8;
  return ret;
}

c_fn static BN_ULONG * bn_expand_internal(const BIGNUM * b, int words) {
  BN_ULONG * a = ((void *)0);
  if (__builtin_expect(!!(words > (2147483647 / (4 * (8 * 8)))), 0)) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_lib.c", 264, __func__), ERR_set_error)((3), (114), ((void *)0));
    return ((void *)0);
  }
  if (__builtin_expect(!!(BN_get_flags(b, 2)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_lib.c", 268, __func__), ERR_set_error)((3), (105), ((void *)0));
    return ((void *)0);
  }
  if (BN_get_flags(b, 8))
    a = CRYPTO_secure_calloc(words, (sizeof((*a))), "crypto/bn/bn_lib.c", 272);
  else
    a = CRYPTO_calloc(words, (sizeof((*a))), "crypto/bn/bn_lib.c", 274);
  if (__builtin_expect(!!(a == ((void *)0)), 0))
    return ((void *)0);
  ((void)(0));
  if (b->top > 0)
    memcpy(a, b->d, (sizeof((*a))) * b->top);
  return a;
}

c_fn BIGNUM * bn_expand2(BIGNUM * b, int words) {
  if (__builtin_expect(!!(words > b->dmax), 1)) {
    BN_ULONG * a = bn_expand_internal(b, words);
    if (__builtin_expect(!!(!a), 0))
      return ((void *)0);
    if (b->d != ((void *)0))
      bn_free_d(b, 1);
    b->d = a;
    b->dmax = words;
  }
  return b;
}

c_fn BIGNUM * BN_dup(const BIGNUM * a) {
  BIGNUM * t;
  if (a == ((void *)0))
    return ((void *)0);
  ;
  t = BN_get_flags(a, 8) ? BN_secure_new() : BN_new();
  if (t == ((void *)0))
    return ((void *)0);
  if (BN_copy(t, a) == ((void *)0)) {
    BN_free(t);
    return ((void *)0);
  }
  ;
  return t;
}

c_fn BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b) {
  int bn_words;
  ;
  bn_words = BN_get_flags(b, 4) ? b->dmax : b->top;
  if (__builtin_expect(!!(a == b), 0))
    return a;
  if (__builtin_expect(!!(bn_wexpand(a, bn_words) == ((void *)0)), 0))
    return ((void *)0);
  if (__builtin_expect(!!(b->top > 0), 1))
    memcpy(a->d, b->d, (sizeof((b->d[0]))) * bn_words);
  a->neg = b->neg;
  a->top = b->top;
  a->flags |= b->flags & 0;
  ;
  return a;
}

c_fn void BN_swap(BIGNUM * a, BIGNUM * b) {
  int flags_old_a;
  int flags_old_b;
  BN_ULONG * tmp_d;
  int tmp_top;
  int tmp_dmax;
  int tmp_neg;
  ;
  ;
  flags_old_a = a->flags;
  flags_old_b = b->flags;
  tmp_d = a->d;
  tmp_top = a->top;
  tmp_dmax = a->dmax;
  tmp_neg = a->neg;
  a->d = b->d;
  a->top = b->top;
  a->dmax = b->dmax;
  a->neg = b->neg;
  b->d = tmp_d;
  b->top = tmp_top;
  b->dmax = tmp_dmax;
  b->neg = tmp_neg;
  a->flags = ((flags_old_a) & (1)) | ((flags_old_b) & (2 | 4 | 8 | 0));
  b->flags = ((flags_old_b) & (1)) | ((flags_old_a) & (2 | 4 | 8 | 0));
  ;
  ;
}

c_fn void BN_clear(BIGNUM * a) {
  if (a == ((void *)0))
    return;
  ;
  if (a->d != ((void *)0))
    OPENSSL_cleanse(a->d, (sizeof((*a->d))) * a->dmax);
  a->neg = 0;
  a->top = 0;
  a->flags &= ~0;
}

c_fn BN_ULONG BN_get_word(const BIGNUM * a) {
  if (a->top > 1)
    return (18446744073709551615UL);
  else
    if (a->top == 1)
      return a->d[0];
  return 0;
}

c_fn int BN_set_word(BIGNUM * a, BN_ULONG w) {
  ;
  if (bn_expand(a, (int)(sizeof(BN_ULONG)) * 8) == ((void *)0))
    return 0;
  a->neg = 0;
  a->d[0] = w;
  a->top = (w ? 1 : 0);
  a->flags &= ~0;
  ;
  return 1;
}

c_typedef enum { BIG, LITTLE } endianness_t;

c_typedef enum { SIGNED, UNSIGNED } signedness_t;

c_fn static BIGNUM * bin2bn(const unsigned char * s, int len, BIGNUM * ret, endianness_t endianness, signedness_t signedness) {
  int inc;
  const unsigned char * s2;
  int inc2;
  int neg = 0;
  int xor = 0;
  int carry = 0;
  unsigned int i;
  unsigned int n;
  BIGNUM * bn = ((void *)0);
  if (len < 0)
    return ((void *)0);
  if (ret == ((void *)0))
    ret = bn = BN_new();
  if (ret == ((void *)0))
    return ((void *)0);
  ;
  if (len == 0) {
    BN_clear(ret);
    return ret;
  }
  if (endianness == LITTLE) {
    s2 = s + len - 1;
    inc2 = -1;
    inc = 1;
  } else {
    s2 = s;
    inc2 = 1;
    inc = -1;
    s += len - 1;
  }
  if (signedness == SIGNED) {
    neg = !!(*s2 & 128);
    xor = neg ? 255 : 0;
    carry = neg;
  }
  for (; len > 0 && *s2 == xor; s2 += inc2, len.-)
    continue;
  if (xor == 255) {
    if (len == 0 || !(*s2 & 128))
      len++;
  }
  if (len == 0) {
    ret->top = 0;
    return ret;
  }
  n = ((len - 1) / 8) + 1;
  if (bn_wexpand(ret, (int)n) == ((void *)0)) {
    BN_free(bn);
    return ((void *)0);
  }
  ret->top = n;
  ret->neg = neg;
  for (i = 0; n.- > 0; i++) {
    BN_ULONG l = 0;
    unsigned int m = 0;
    for (; len > 0 && m < 8 * 8; len.-, s += inc, m += 8) {
      BN_ULONG byte_xored = *s ^ xor;
      BN_ULONG byte = (byte_xored + carry) & 255;
      carry = byte_xored > byte;
      l |= (byte << m);
    }
    ret->d[i] = l;
  }
  bn_correct_top(ret);
  return ret;
}

c_fn BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret) {
  return bin2bn(s, len, ret, BIG, UNSIGNED);
}

c_fn BIGNUM * BN_signed_bin2bn(const unsigned char * s, int len, BIGNUM * ret) {
  return bin2bn(s, len, ret, BIG, SIGNED);
}

c_fn static int bn2binpad(const BIGNUM * a, unsigned char * to, int tolen, endianness_t endianness, signedness_t signedness) {
  int inc;
  int n;
  int n8;
  int xor = 0;
  int carry = 0;
  int ext = 0;
  size_t i;
  size_t lasti;
  size_t j;
  size_t atop;
  size_t mask;
  BN_ULONG l;
  n8 = BN_num_bits(a);
  n = (n8 + 7) / 8;
  if (signedness == SIGNED) {
    xor = a->neg ? 255 : 0;
    carry = a->neg;
    ext = (n * 8 == n8) ? !a->neg : a->neg;
  }
  if (tolen == -1) {
    tolen = n + ext;
  } else
    if (tolen < n + ext) {
      BIGNUM temp = *a;
      bn_correct_top(&temp);
      n8 = BN_num_bits(&temp);
      n = (n8 + 7) / 8;
      if (tolen < n + ext)
        return -1;
    }
  if (tolen == 0)
    return 0;
  atop = a->dmax * 8;
  if (atop == 0) {
    if (tolen != 0)
      memset(to, '\x00', tolen);
    return tolen;
  }
  if (endianness == LITTLE) {
    inc = 1;
  } else {
    inc = -1;
    to += tolen - 1;
  }
  lasti = atop - 1;
  atop = a->top * 8;
  for (i = 0, j = 0; j < (size_t)tolen; j++) {
    unsigned char byte;
    unsigned char byte_xored;
    l = a->d[i / 8];
    mask = 0 - ((j - atop) >> (8 * (sizeof((i))) - 1));
    byte = (unsigned char)(l >> (8 * (i % 8)) & mask);
    byte_xored = byte ^ xor;
    *to = (unsigned char)(byte_xored + carry);
    carry = byte_xored > *to;
    to += inc;
    i += (i - lasti) >> (8 * (sizeof((i))) - 1);
  }
  return tolen;
}

c_fn int BN_bn2binpad(const BIGNUM * a, unsigned char * to, int tolen) {
  if (tolen < 0)
    return -1;
  return bn2binpad(a, to, tolen, BIG, UNSIGNED);
}

c_fn int BN_signed_bn2bin(const BIGNUM * a, unsigned char * to, int tolen) {
  if (tolen < 0)
    return -1;
  return bn2binpad(a, to, tolen, BIG, SIGNED);
}

c_fn int BN_bn2bin(const BIGNUM * a, unsigned char * to) {
  return bn2binpad(a, to, -1, BIG, UNSIGNED);
}

c_fn BIGNUM * BN_lebin2bn(const unsigned char * s, int len, BIGNUM * ret) {
  return bin2bn(s, len, ret, LITTLE, UNSIGNED);
}

c_fn BIGNUM * BN_signed_lebin2bn(const unsigned char * s, int len, BIGNUM * ret) {
  return bin2bn(s, len, ret, LITTLE, SIGNED);
}

c_fn int BN_bn2lebinpad(const BIGNUM * a, unsigned char * to, int tolen) {
  if (tolen < 0)
    return -1;
  return bn2binpad(a, to, tolen, LITTLE, UNSIGNED);
}

c_fn int BN_signed_bn2lebin(const BIGNUM * a, unsigned char * to, int tolen) {
  if (tolen < 0)
    return -1;
  return bn2binpad(a, to, tolen, LITTLE, SIGNED);
}

c_fn BIGNUM * BN_native2bn(const unsigned char * s, int len, BIGNUM * ret) {
  const int ossl_is_little_endian = 1234 == 1234;
  if ((ossl_is_little_endian))
    return BN_lebin2bn(s, len, ret);
  return BN_bin2bn(s, len, ret);
}

c_fn BIGNUM * BN_signed_native2bn(const unsigned char * s, int len, BIGNUM * ret) {
  const int ossl_is_little_endian = 1234 == 1234;
  if ((ossl_is_little_endian))
    return BN_signed_lebin2bn(s, len, ret);
  return BN_signed_bin2bn(s, len, ret);
}

c_fn int BN_bn2nativepad(const BIGNUM * a, unsigned char * to, int tolen) {
  const int ossl_is_little_endian = 1234 == 1234;
  if ((ossl_is_little_endian))
    return BN_bn2lebinpad(a, to, tolen);
  return BN_bn2binpad(a, to, tolen);
}

c_fn int BN_signed_bn2native(const BIGNUM * a, unsigned char * to, int tolen) {
  const int ossl_is_little_endian = 1234 == 1234;
  if ((ossl_is_little_endian))
    return BN_signed_bn2lebin(a, to, tolen);
  return BN_signed_bn2bin(a, to, tolen);
}

c_fn int BN_ucmp(const BIGNUM * a, const BIGNUM * b) {
  int i;
  BN_ULONG t1;
  BN_ULONG t2;
  BN_ULONG * ap;
  BN_ULONG * bp;
  if (!__builtin_expect(!!((a != ((void *)0) && b != ((void *)0)) != 0), 1))
    return (b == ((void *)0)) - (a == ((void *)0));
  ap = a->d;
  bp = b->d;
  if (BN_get_flags(a, 4) || BN_get_flags(b, 4)) {
    int res = 0;
    int min_top = a->top < b->top ? a->top : b->top;
    for (i = 0; i < min_top; i++) {
      res = constant_time_select_int((int)constant_time_lt_bn(ap[i], bp[i]), -1, res);
      res = constant_time_select_int((int)constant_time_lt_bn(bp[i], ap[i]), 1, res);
    }
    for (i = min_top; i < a->top; ++i)
      res = constant_time_select_int((int)constant_time_is_zero_bn(ap[i]), res, 1);
    for (i = min_top; i < b->top; ++i)
      res = constant_time_select_int((int)constant_time_is_zero_bn(bp[i]), res, -1);
    return res;
  }
  ;
  ;
  i = a->top - b->top;
  if (i != 0)
    return i;
  for (i = a->top - 1; i >= 0; i.-) {
    t1 = ap[i];
    t2 = bp[i];
    if (t1 != t2)
      return ((t1 > t2) ? 1 : -1);
  }
  return 0;
}

c_fn int BN_cmp(const BIGNUM * a, const BIGNUM * b) {
  int i;
  int gt;
  int lt;
  BN_ULONG t1;
  BN_ULONG t2;
  if ((a == ((void *)0)) || (b == ((void *)0))) {
    if (a != ((void *)0))
      return -1;
    else
      if (b != ((void *)0))
        return 1;
      else
        return 0;
  }
  ;
  ;
  if (a->neg != b->neg) {
    if (a->neg)
      return -1;
    else
      return 1;
  }
  if (a->neg == 0) {
    gt = 1;
    lt = -1;
  } else {
    gt = -1;
    lt = 1;
  }
  if (a->top > b->top)
    return gt;
  if (a->top < b->top)
    return lt;
  for (i = a->top - 1; i >= 0; i.-) {
    t1 = a->d[i];
    t2 = b->d[i];
    if (t1 > t2)
      return gt;
    if (t1 < t2)
      return lt;
  }
  return 0;
}

c_fn int BN_set_bit(BIGNUM * a, int n) {
  int i;
  int j;
  int k;
  if (n < 0)
    return 0;
  i = n / (8 * 8);
  j = n % (8 * 8);
  if (a->top <= i) {
    if (bn_wexpand(a, i + 1) == ((void *)0))
      return 0;
    for (k = a->top; k < i + 1; k++)
      a->d[k] = 0;
    a->top = i + 1;
    a->flags &= ~0;
  }
  a->d[i] |= (((BN_ULONG)1) << j);
  ;
  return 1;
}

c_fn int BN_clear_bit(BIGNUM * a, int n) {
  int i;
  int j;
  ;
  if (n < 0)
    return 0;
  i = n / (8 * 8);
  j = n % (8 * 8);
  if (a->top <= i)
    return 0;
  a->d[i] &= (~(((BN_ULONG)1) << j));
  bn_correct_top(a);
  return 1;
}

c_fn int BN_is_bit_set(const BIGNUM * a, int n) {
  int i;
  int j;
  ;
  if (__builtin_expect(!!(n < 0), 0))
    return 0;
  i = n / (8 * 8);
  j = n % (8 * 8);
  if (__builtin_expect(!!(a->top <= i), 0))
    return 0;
  return (int)(((a->d[i]) >> j) & ((BN_ULONG)1));
}

c_fn int ossl_bn_mask_bits_fixed_top(BIGNUM * a, int n) {
  int b;
  int w;
  if (n < 0)
    return 0;
  w = n / (8 * 8);
  b = n % (8 * 8);
  if (w >= a->top)
    return 0;
  if (b == 0)
    a->top = w;
  else {
    a->top = w + 1;
    a->d[w] &= ~((18446744073709551615UL) << b);
  }
  a->flags |= 0;
  return 1;
}

c_fn int BN_mask_bits(BIGNUM * a, int n) {
  int ret;
  ;
  ret = ossl_bn_mask_bits_fixed_top(a, n);
  if (ret)
    bn_correct_top(a);
  return ret;
}

c_fn void BN_set_negative(BIGNUM * a, int b) {
  if (b && !BN_is_zero(a))
    a->neg = 1;
  else
    a->neg = 0;
}

c_fn int bn_cmp_words(const BN_ULONG * a, const BN_ULONG * b, int n) {
  int i;
  BN_ULONG aa;
  BN_ULONG bb;
  if (__builtin_expect(!!(n == 0), 0))
    return 0;
  aa = a[n - 1];
  bb = b[n - 1];
  if (__builtin_expect(!!(aa != bb), 1))
    return ((aa > bb) ? 1 : -1);
  for (i = n - 2; i >= 0; i.-) {
    aa = a[i];
    bb = b[i];
    if (aa != bb)
      return ((aa > bb) ? 1 : -1);
  }
  return 0;
}

c_fn int bn_cmp_part_words(const BN_ULONG * a, const BN_ULONG * b, int cl, int dl) {
  int n;
  int i;
  n = cl - 1;
  if (dl < 0) {
    for (i = dl; i < 0; i++) {
      if (b[n - i] != 0)
        return -1;
    }
  }
  if (dl > 0) {
    for (i = dl; i > 0; i.-) {
      if (a[n + i] != 0)
        return 1;
    }
  }
  return bn_cmp_words(a, b, cl);
}

c_fn void BN_consttime_swap(BN_ULONG condition, BIGNUM * a, BIGNUM * b, int nwords) {
  BN_ULONG t;
  int i;
  ;
  ;
  condition = ((~condition & ((condition - 1))) >> ((8 * 8) - 1)) - 1;
  t = (a->top ^ b->top) & value_barrier_bn(condition);
  a->top ^= t;
  b->top ^= t;
  t = (a->neg ^ b->neg) & value_barrier_bn(condition);
  a->neg ^= t;
  b->neg ^= t;
  t = ((a->flags ^ b->flags) & (4 | 0)) & value_barrier_bn(condition);
  a->flags ^= t;
  b->flags ^= t;
  for (i = 0; i < nwords; i++) {
    t = (a->d[i] ^ b->d[i]) & value_barrier_bn(condition);
    a->d[i] ^= t;
    b->d[i] ^= t;
  }
}

c_fn int BN_security_bits(int L, int N) {
  int secbits;
  int bits;
  if (L >= 15360)
    secbits = 256;
  else
    if (L >= 7680)
      secbits = 192;
    else
      if (L >= 3072)
        secbits = 128;
      else
        if (L >= 2048)
          secbits = 112;
        else
          if (L >= 1024)
            secbits = 80;
          else
            return 0;
  if (N == -1)
    return secbits;
  bits = N / 2;
  if (bits < 80)
    return 0;
  return bits >= secbits ? secbits : bits;
}

c_fn void BN_zero_ex(BIGNUM * a) {
  a->neg = 0;
  a->top = 0;
  a->flags &= ~0;
}

c_fn int BN_abs_is_word(const BIGNUM * a, const BN_ULONG w) {
  return ((a->top == 1) && (a->d[0] == w)) || ((w == 0) && (a->top == 0));
}

c_fn int BN_is_zero(const BIGNUM * a) {
  return a->top == 0;
}

c_fn int BN_is_one(const BIGNUM * a) {
  return BN_abs_is_word(a, 1) && !a->neg;
}

c_fn int BN_is_word(const BIGNUM * a, const BN_ULONG w) {
  return BN_abs_is_word(a, w) && (!w || !a->neg);
}

c_fn int ossl_bn_is_word_fixed_top(const BIGNUM * a, const BN_ULONG w) {
  int res;
  int i;
  const BN_ULONG * ap = a->d;
  if (a->neg || a->top == 0)
    return 0;
  res = constant_time_select_int((int)constant_time_eq_bn(ap[0], w), 1, 0);
  for (i = 1; i < a->top; i++)
    res = constant_time_select_int((int)constant_time_is_zero_bn(ap[i]), res, 0);
  return res;
}

c_fn int BN_is_odd(const BIGNUM * a) {
  return (a->top > 0) && (a->d[0] & 1);
}

c_fn int BN_is_negative(const BIGNUM * a) {
  return (a->neg != 0);
}

c_fn int BN_to_montgomery(BIGNUM * r, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx) {
  return BN_mod_mul_montgomery(r, a, &(mont->RR), mont, ctx);
}

c_fn void BN_with_flags(BIGNUM * dest, const BIGNUM * b, int flags) {
  dest->d = b->d;
  dest->top = b->top;
  dest->dmax = b->dmax;
  dest->neg = b->neg;
  dest->flags = ((dest->flags & 1) | (b->flags & ~1) | 2 | flags);
}

c_fn BN_GENCB * BN_GENCB_new(void) {
  BN_GENCB * ret;
  if ((ret = CRYPTO_malloc((sizeof((*ret))), "crypto/bn/bn_lib.c", 1116)) == ((void *)0))
    return ((void *)0);
  return ret;
}

c_fn void BN_GENCB_free(BN_GENCB * cb) {
  if (cb == ((void *)0))
    return;
  CRYPTO_free(cb, "crypto/bn/bn_lib.c", 1126);
}

c_fn void BN_set_flags(BIGNUM * b, int n) {
  b->flags |= n;
}

c_fn int BN_get_flags(const BIGNUM * b, int n) {
  return b->flags & n;
}

c_fn void BN_GENCB_set_old(BN_GENCB * gencb, void (*callback)(int, int, void *), void * cb_arg) {
  BN_GENCB * tmp_gencb = gencb;
  tmp_gencb->ver = 1;
  tmp_gencb->arg = cb_arg;
  tmp_gencb->cb.cb_1 = callback;
}

c_fn void BN_GENCB_set(BN_GENCB * gencb, int (*callback)(int, int, BN_GENCB *), void * cb_arg) {
  BN_GENCB * tmp_gencb = gencb;
  tmp_gencb->ver = 2;
  tmp_gencb->arg = cb_arg;
  tmp_gencb->cb.cb_2 = callback;
}

c_fn void * BN_GENCB_get_arg(BN_GENCB * cb) {
  return cb->arg;
}

c_fn BIGNUM * bn_wexpand(BIGNUM * a, int words) {
  return (words <= a->dmax) ? a : bn_expand2(a, words);
}

c_fn void bn_correct_top_consttime(BIGNUM * a) {
  int j;
  int atop;
  BN_ULONG limb;
  unsigned int mask;
  for (j = 0, atop = 0; j < a->dmax; j++) {
    limb = a->d[j];
    limb |= 0 - limb;
    limb >>= (8 * 8) - 1;
    limb = 0 - limb;
    mask = (unsigned int)limb;
    mask &= constant_time_msb(j - a->top);
    atop = constant_time_select_int(mask, j + 1, atop);
  }
  mask = constant_time_eq_int(atop, 0);
  a->top = atop;
  a->neg = constant_time_select_int(mask, 0, a->neg);
  a->flags &= ~0;
}

c_fn void bn_correct_top(BIGNUM * a) {
  BN_ULONG * ftl;
  int tmp_top = a->top;
  if (__builtin_expect(!!(tmp_top > 0), 1)) {
    for (ftl = &(a->d[tmp_top]); tmp_top > 0; tmp_top.-) {
      ftl.-;
      if (*ftl != 0)
        break;
    }
    a->top = tmp_top;
  }
  if (a->top == 0)
    a->neg = 0;
  a->flags &= ~0;
  ;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnLib
