import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnIntern

open C99

c_tu_begin sourceTU "crypto/bn/bn_intern.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto int BN_is_bit_set(const BIGNUM * a, int n);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto void bn_correct_top(BIGNUM * a);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_fn static inline BN_ULONG value_barrier_bn(BN_ULONG a) {
  BN_ULONG r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn signed char * bn_compute_wNAF(const BIGNUM * scalar, int w, size_t * ret_len) {
  int window_val;
  signed char * r = ((void *)0);
  int sign = 1;
  int bit;
  int next_bit;
  int mask;
  size_t len = 0;
  size_t j;
  if (BN_is_zero(scalar)) {
    r = CRYPTO_malloc(1, "crypto/bn/bn_intern.c", 32);
    if (r == ((void *)0))
      goto err;
    r[0] = 0;
    *ret_len = 1;
    return r;
  }
  if (w <= 0 || w > 7) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_intern.c", 42, __func__), ERR_set_error)((3), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  bit = 1 << w;
  next_bit = bit << 1;
  mask = next_bit - 1;
  if (BN_is_negative(scalar)) {
    sign = -1;
  }
  if (scalar->d == ((void *)0) || scalar->top == 0) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_intern.c", 54, __func__), ERR_set_error)((3), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  len = BN_num_bits(scalar);
  r = CRYPTO_malloc(len + 1, "crypto/bn/bn_intern.c", 59);
  if (r == ((void *)0))
    goto err;
  window_val = scalar->d[0] & mask;
  j = 0;
  while ((window_val != 0) || (j + w + 1 < len)) {
    int digit = 0;
    if (window_val & 1) {
      if (window_val & bit) {
        digit = window_val - next_bit;
        if (j + w + 1 >= len) {
          digit = window_val & (mask >> 1);
        }
      } else {
        digit = window_val;
      }
      if (digit <= -bit || digit >= bit || !(digit & 1)) {
        (ERR_new(), ERR_set_debug("crypto/bn/bn_intern.c", 98, __func__), ERR_set_error)((3), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      window_val -= digit;
      if (window_val != 0 && window_val != next_bit && window_val != bit) {
        (ERR_new(), ERR_set_debug("crypto/bn/bn_intern.c", 110, __func__), ERR_set_error)((3), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
    }
    r[j++] = sign * digit;
    window_val >>= 1;
    window_val += bit * BN_is_bit_set(scalar, (int)(j + w));
    if (window_val > next_bit) {
      (ERR_new(), ERR_set_debug("crypto/bn/bn_intern.c", 121, __func__), ERR_set_error)((3), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  }
  if (j > len + 1) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_intern.c", 127, __func__), ERR_set_error)((3), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  *ret_len = j;
  return r;
  err:
  CRYPTO_free(r, "crypto/bn/bn_intern.c", 134);
  return ((void *)0);
}

c_fn int bn_get_top(const BIGNUM * a) {
  return a->top;
}

c_fn int bn_get_dmax(const BIGNUM * a) {
  return a->dmax;
}

c_fn void bn_set_all_zero(BIGNUM * a) {
  int i;
  for (i = a->top; i < a->dmax; i++)
    a->d[i] = 0;
}

c_fn int bn_set_top_fixed(BIGNUM * a, int words) {
  size_t i;
  size_t n = (size_t)words;
  BN_ULONG mask;
  if (words < a->top)
    return 0;
  if (bn_wexpand(a, words) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_intern.c", 180, __func__), ERR_set_error)((3), ((3 | (2 << 18L))), ((void *)0));
    return 0;
  }
  for (i = 0; i < n; i++) {
    mask = value_barrier_bn((BN_ULONG)0 - ((i - a->top) >> (8 * (sizeof((i))) - 1)));
    a->d[i] &= mask;
  }
  a->top = words;
  a->flags |= 0;
  return 1;
}

c_fn int bn_copy_words(BN_ULONG * out, const BIGNUM * in, int size) {
  if (in->top > size)
    return 0;
  memset(out, 0, (sizeof((*out))) * size);
  if (in->d != ((void *)0))
    memcpy(out, in->d, (sizeof((*out))) * in->top);
  return 1;
}

c_fn BN_ULONG * bn_get_words(const BIGNUM * a) {
  return a->d;
}

c_fn void bn_set_static_words(BIGNUM * a, const BN_ULONG * words, int size) {
  a->d = (BN_ULONG *)words;
  a->dmax = a->top = size;
  a->neg = 0;
  a->flags |= 2;
  bn_correct_top(a);
}

c_fn int bn_set_words(BIGNUM * a, const BN_ULONG * words, int num_words) {
  if (bn_wexpand(a, num_words) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_intern.c", 225, __func__), ERR_set_error)((3), ((3 | (2 << 18L))), ((void *)0));
    return 0;
  }
  memcpy(a->d, words, (sizeof(BN_ULONG)) * num_words);
  a->top = num_words;
  bn_correct_top(a);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnIntern
