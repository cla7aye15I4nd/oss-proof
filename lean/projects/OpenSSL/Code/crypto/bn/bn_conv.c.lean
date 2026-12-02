import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnConv

open C99

c_tu_begin sourceTU "crypto/bn/bn_conv.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_typedef __uint8_t uint8_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_proto int OPENSSL_hexchar2int(unsigned char c);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ossl_ctype_check(int c, unsigned int mask);

c_proto int ossl_isdigit(int c);

c_typedef unsigned long BN_ULONG;

c_proto int BN_get_flags(const BIGNUM * b, int n);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto void BN_zero_ex(BIGNUM * a);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto BN_ULONG BN_div_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_mul_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_add_word(BIGNUM * a, BN_ULONG w);

c_proto void BN_free(BIGNUM * a);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_proto int BN_hex2bn(BIGNUM * * a, const char * str);

c_proto int BN_dec2bn(BIGNUM * * a, const char * str);

c_proto size_t ossl_to_hex(char * buf, uint8_t n);

c_proto BIGNUM * bn_expand2(BIGNUM * a, int words);

c_proto void bn_correct_top(BIGNUM * a);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_fn static inline BIGNUM * bn_expand(BIGNUM * a, int bits) {
  if (bits > (2147483647 - (8 * 8) + 1))
    return ((void *)0);
  if (((bits + (8 * 8) - 1) / (8 * 8)) <= (a)->dmax)
    return a;
  return bn_expand2((a), (bits + (8 * 8) - 1) / (8 * 8));
}

c_fn char * BN_bn2hex(const BIGNUM * a) {
  int i;
  int j;
  int v;
  int z = 0;
  char * buf;
  char * p;
  if (BN_is_zero(a))
    return CRYPTO_strdup("0", "crypto/bn/bn_conv.c", 24);
  buf = CRYPTO_malloc(a->top * 8 * 2 + 2, "crypto/bn/bn_conv.c", 25);
  if (buf == ((void *)0))
    goto err;
  p = buf;
  if (a->neg)
    *p++ = '-';
  for (i = a->top - 1; i >= 0; i.-) {
    for (j = (8 * 8) - 8; j >= 0; j -= 8) {
      v = (int)((a->d[i] >> j) & 255);
      if (z || v != 0) {
        p += ossl_to_hex(p, v);
        z = 1;
      }
    }
  }
  *p = '\x00';
  err:
  return buf;
}

c_fn char * BN_bn2dec(const BIGNUM * a) {
  int i = 0;
  int num;
  int ok = 0;
  int n;
  int tbytes;
  char * buf = ((void *)0);
  char * p;
  BIGNUM * t = ((void *)0);
  BN_ULONG * bn_data = ((void *)0);
  BN_ULONG * lp;
  int bn_data_num;
  i = BN_num_bits(a) * 3;
  num = (i / 10 + i / 1000 + 1) + 1;
  tbytes = num + 3;
  bn_data_num = num / 19 + 1;
  bn_data = CRYPTO_malloc_array(bn_data_num, (sizeof(BN_ULONG)), "crypto/bn/bn_conv.c", 68);
  buf = CRYPTO_malloc(tbytes, "crypto/bn/bn_conv.c", 69);
  if (buf == ((void *)0) || bn_data == ((void *)0))
    goto err;
  if ((t = BN_dup(a)) == ((void *)0))
    goto err;
  p = buf;
  lp = bn_data;
  if (BN_is_zero(t)) {
    *p++ = '0';
    *p++ = '\x00';
  } else {
    if (BN_is_negative(t))
      *p++ = '-';
    while (!BN_is_zero(t)) {
      if (lp - bn_data >= bn_data_num)
        goto err;
      *lp = BN_div_word(t, (10000000000000000000UL));
      if (*lp == (BN_ULONG)-1)
        goto err;
      lp++;
    }
    lp.-;
    n = snprintf(p, tbytes - (size_t)(p - buf), "%lu", *lp);
    if (n < 0 || (size_t)n >= tbytes - (size_t)(p - buf))
      goto err;
    p += n;
    while (lp != bn_data) {
      lp.-;
      n = snprintf(p, tbytes - (size_t)(p - buf), "%019lu", *lp);
      if (n < 0 || (size_t)n >= tbytes - (size_t)(p - buf))
        goto err;
      p += n;
    }
  }
  ok = 1;
  err:
  CRYPTO_free(bn_data, "crypto/bn/bn_conv.c", 112);
  BN_free(t);
  if (ok)
    return buf;
  CRYPTO_free(buf, "crypto/bn/bn_conv.c", 116);
  return ((void *)0);
}

c_fn int BN_hex2bn(BIGNUM * * bn, const char * a) {
  BIGNUM * ret = ((void *)0);
  BN_ULONG l = 0;
  int neg = 0;
  int h;
  int m;
  int i;
  int j;
  int k;
  int c;
  int num;
  if (a == ((void *)0) || *a == '\x00')
    return 0;
  if (*a == '-') {
    neg = 1;
    a++;
  }
  for (i = 0; i <= 2147483647 / 4 && (ossl_ctype_check((a[i]), 16)); i++)
    continue;
  if (i == 0 || i > 2147483647 / 4)
    return 0;
  num = i + neg;
  if (bn == ((void *)0))
    return num;
  if (*bn == ((void *)0)) {
    if ((ret = BN_new()) == ((void *)0))
      return 0;
  } else {
    ret = *bn;
    if (BN_get_flags(ret, 2)) {
      (ERR_new(), ERR_set_debug("crypto/bn/bn_conv.c", 153, __func__), ERR_set_error)((3), ((262 | (2 << 18L))), ((void *)0));
      return 0;
    }
    BN_zero_ex(ret);
  }
  if (bn_expand(ret, i * 4) == ((void *)0))
    goto err;
  j = i;
  m = 0;
  h = 0;
  while (j > 0) {
    m = (8 * 2 <= j) ? 8 * 2 : j;
    l = 0;
    for (; ; ) {
      c = a[j - m];
      k = OPENSSL_hexchar2int(c);
      if (k < 0)
        k = 0;
      l = (l << 4) | k;
      if (.-m <= 0) {
        ret->d[h++] = l;
        break;
      }
    }
    j -= 8 * 2;
  }
  ret->top = h;
  bn_correct_top(ret);
  *bn = ret;
  ;
  if (ret->top != 0)
    ret->neg = neg;
  return num;
  err:
  if (*bn == ((void *)0))
    BN_free(ret);
  return 0;
}

c_fn int BN_dec2bn(BIGNUM * * bn, const char * a) {
  BIGNUM * ret = ((void *)0);
  BN_ULONG l = 0;
  int neg = 0;
  int i;
  int j;
  int num;
  if (a == ((void *)0) || *a == '\x00')
    return 0;
  if (*a == '-') {
    neg = 1;
    a++;
  }
  for (i = 0; i <= 2147483647 / 4 && ossl_isdigit(a[i]); i++)
    continue;
  if (i == 0 || i > 2147483647 / 4)
    goto err;
  num = i + neg;
  if (bn == ((void *)0))
    return num;
  if (*bn == ((void *)0)) {
    if ((ret = BN_new()) == ((void *)0))
      return 0;
  } else {
    ret = *bn;
    BN_zero_ex(ret);
  }
  if (bn_expand(ret, i * 4) == ((void *)0))
    goto err;
  j = 19 - i % 19;
  if (j == 19)
    j = 0;
  l = 0;
  while (.-i >= 0) {
    l *= 10;
    l += *a - '0';
    a++;
    if (++j == 19) {
      if (!BN_mul_word(ret, (10000000000000000000UL)) || !BN_add_word(ret, l))
        goto err;
      l = 0;
      j = 0;
    }
  }
  bn_correct_top(ret);
  *bn = ret;
  ;
  if (ret->top != 0)
    ret->neg = neg;
  return num;
  err:
  if (*bn == ((void *)0))
    BN_free(ret);
  return 0;
}

c_fn int BN_asc2bn(BIGNUM * * bn, const char * a) {
  const char * p = a;
  if (*p == '-')
    p++;
  if (p[0] == '0' && (p[1] == 'X' || p[1] == 'x')) {
    if (!BN_hex2bn(bn, p + 2))
      return 0;
  } else {
    if (!BN_dec2bn(bn, p))
      return 0;
  }
  if (*a == '-' && (*bn)->top != 0)
    (*bn)->neg = 1;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnConv
