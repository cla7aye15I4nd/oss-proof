import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.ABitstr

open C99

c_tu_begin sourceTU "crypto/asn1/a_bitstr.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef __uint8_t uint8_t;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_clear_realloc(void * addr, size_t old_num, size_t num, const char * file, int line);

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto extern ASN1_BIT_STRING * ASN1_BIT_STRING_new(void);

c_proto extern void ASN1_BIT_STRING_free(ASN1_BIT_STRING * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_proto void ossl_asn1_bit_string_set_unused_bits(ASN1_STRING * str, unsigned int num);

c_proto int ossl_asn1_string_set_internal(ASN1_STRING * str, const uint8_t * data, int len_in, int add_nul_byte);

c_fn int ASN1_BIT_STRING_set(ASN1_BIT_STRING * x, unsigned char * d, int len) {
  return ossl_asn1_string_set_internal(x, d, len, 0);
}

c_fn int ossl_i2c_ASN1_BIT_STRING(const ASN1_BIT_STRING * a, unsigned char * * pp) {
  int ret = 0;
  int bits = 0;
  int len;
  unsigned char * p;
  unsigned char * d;
  if (a == ((void *)0))
    goto err;
  len = a->length;
  if (len > 2147483647 - 1 || len < 0)
    goto err;
  if ((len > 0) && (a->flags & 8))
    bits = (int)a->flags & 7;
  if (pp == ((void *)0))
    goto done;
  p = *pp;
  *(p++) = (unsigned char)bits;
  d = a->data;
  if (len > 0) {
    memcpy(p, d, len);
    p += len;
    p[-1] &= (255 << bits);
  }
  *pp = p;
  done:
  ret = len + 1;
  err:
  return ret;
}

c_fn ASN1_BIT_STRING * ossl_c2i_ASN1_BIT_STRING(ASN1_BIT_STRING * * a, const unsigned char * * pp, long len) {
  ASN1_BIT_STRING * ret = ((void *)0);
  const unsigned char * p;
  unsigned char * s;
  int i = 0;
  if (len < 1) {
    i = 152;
    goto err;
  }
  if (len > 2147483647) {
    i = 151;
    goto err;
  }
  if ((a == ((void *)0)) || ((*a) == ((void *)0))) {
    if ((ret = ASN1_BIT_STRING_new()) == ((void *)0))
      return ((void *)0);
  } else
    ret = (*a);
  p = *pp;
  i = *(p++);
  if (i > 7) {
    i = 220;
    goto err;
  }
  ossl_asn1_bit_string_set_unused_bits(ret, i);
  if (len.- > 1) {
    s = CRYPTO_malloc((int)len, "crypto/asn1/a_bitstr.c", 99);
    if (s == ((void *)0)) {
      goto err;
    }
    memcpy(s, p, (int)len);
    s[len - 1] &= (255 << i);
    p += len;
  } else
    s = ((void *)0);
  ASN1_STRING_set0(ret, s, (int)len);
  ret->type = 3;
  if (a != ((void *)0))
    (*a) = ret;
  *pp = p;
  return ret;
  err:
  if (i != 0)
    (ERR_new(), ERR_set_debug("crypto/asn1/a_bitstr.c", 117, __func__), ERR_set_error)((13), (i), ((void *)0));
  if ((a == ((void *)0)) || (*a != ret))
    ASN1_BIT_STRING_free(ret);
  return ((void *)0);
}

c_fn int ASN1_BIT_STRING_set_bit(ASN1_BIT_STRING * a, int n, int value) {
  int w;
  int v;
  int iv;
  unsigned char * c;
  if (n < 0)
    return 0;
  w = n / 8;
  v = 1 << (7 - (n & 7));
  iv = ~v;
  if (!value)
    v = 0;
  if (a == ((void *)0))
    return 0;
  a->flags &= ~(8 | 7);
  if ((a->length < (w + 1)) || (a->data == ((void *)0))) {
    if (!value)
      return 1;
    c = CRYPTO_clear_realloc(a->data, a->length, w + 1, "crypto/asn1/a_bitstr.c", 148);
    if (c == ((void *)0))
      return 0;
    if (w + 1 - a->length > 0)
      memset(c + a->length, 0, w + 1 - a->length);
    a->data = c;
    a->length = w + 1;
  }
  a->data[w] = ((a->data[w]) & iv) | v;
  while ((a->length > 0) && (a->data[a->length - 1] == 0))
    a->length.-;
  if (a->length > 0) {
    uint8_t u8 = a->data[a->length - 1];
    uint8_t unused_bits = 7;
    u8 &= 256 - u8;
    if ((u8 & 15) != 0)
      unused_bits -= 4;
    if ((u8 & 51) != 0)
      unused_bits -= 2;
    if ((u8 & 85) != 0)
      unused_bits -= 1;
    ossl_asn1_bit_string_set_unused_bits(a, unused_bits);
  }
  return 1;
}

c_fn int ASN1_BIT_STRING_get_bit(const ASN1_BIT_STRING * a, int n) {
  int w;
  int v;
  if (n < 0)
    return 0;
  w = n / 8;
  v = 1 << (7 - (n & 7));
  if ((a == ((void *)0)) || (a->length < (w + 1)) || (a->data == ((void *)0)))
    return 0;
  return ((a->data[w] & v) != 0);
}

c_fn int ASN1_BIT_STRING_check(const ASN1_BIT_STRING * a, const unsigned char * flags, int flags_len) {
  int i;
  int ok;
  if (!a || !a->data)
    return 1;
  ok = 1;
  for (i = 0; i < a->length && ok; ++i) {
    unsigned char mask = i < flags_len ? ~flags[i] : 255;
    ok = (a->data[i] & mask) == 0;
  }
  return ok;
}

c_fn int ASN1_BIT_STRING_get_length(const ASN1_BIT_STRING * abs, size_t * out_length, int * out_unused_bits) {
  size_t length;
  int unused_bits;
  if (abs == ((void *)0) || abs->type != 3)
    return 0;
  if (out_length == ((void *)0) || out_unused_bits == ((void *)0) || abs->length < 0)
    return 0;
  length = abs->length;
  unused_bits = 0;
  if ((abs->flags & 8) != 0)
    unused_bits = abs->flags & 7;
  if (length == 0 && unused_bits != 0)
    return 0;
  if (unused_bits != 0) {
    unsigned char mask = (1 << unused_bits) - 1;
    if ((abs->data[length - 1] & mask) != 0)
      return 0;
  }
  *out_length = length;
  *out_unused_bits = unused_bits;
  return 1;
}

c_fn int ASN1_BIT_STRING_set1(ASN1_BIT_STRING * abs, const uint8_t * data, size_t length, int unused_bits) {
  if (abs == ((void *)0))
    return 0;
  if (length > 2147483647 || unused_bits < 0 || unused_bits > 7)
    return 0;
  if (length == 0 && unused_bits != 0)
    return 0;
  if (length > 0 && (data[length - 1] & ((1 << unused_bits) - 1)) != 0)
    return 0;
  if (!ossl_asn1_string_set_internal(abs, data, (int)length, 0))
    return 0;
  abs->type = 3;
  ossl_asn1_bit_string_set_unused_bits(abs, unused_bits);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.ABitstr
