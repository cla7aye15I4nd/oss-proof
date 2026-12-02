import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.AInt

open C99

c_tu_begin sourceTU "crypto/asn1/a_int.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_typedef struct asn1_string_st ASN1_STRING;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2bin(const BIGNUM * a, unsigned char * to);

c_proto void BN_set_negative(BIGNUM * b, int n);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto extern ASN1_STRING * ASN1_STRING_dup(const ASN1_STRING * a);

c_proto ASN1_STRING * ASN1_STRING_type_new(int type);

c_proto int ASN1_STRING_cmp(const ASN1_STRING * a, const ASN1_STRING * b);

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_new(void);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto int ASN1_INTEGER_get_int64(int64_t * pr, const ASN1_INTEGER * a);

c_proto int ASN1_INTEGER_set_int64(ASN1_INTEGER * a, int64_t r);

c_proto int ASN1_ENUMERATED_get_int64(int64_t * pr, const ASN1_ENUMERATED * a);

c_proto int ASN1_ENUMERATED_set_int64(ASN1_ENUMERATED * a, int64_t r);

c_proto int ASN1_get_object(const unsigned char * * pp, long * plength, int * ptag, int * pclass, long omax);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_proto int ossl_asn1_string_set1_data(ASN1_STRING * str, const uint8_t * data, size_t len);

c_fn ASN1_INTEGER * ASN1_INTEGER_dup(const ASN1_INTEGER * x) {
  return ASN1_STRING_dup(x);
}

c_fn int ASN1_INTEGER_cmp(const ASN1_INTEGER * x, const ASN1_INTEGER * y) {
  int neg;
  int ret;
  neg = x->type & 256;
  if (neg != (y->type & 256)) {
    if (neg)
      return -1;
    else
      return 1;
  }
  ret = ASN1_STRING_cmp(x, y);
  if (neg)
    return -ret;
  else
    return ret;
}

c_fn static void twos_complement(unsigned char * dst, const unsigned char * src, size_t len, unsigned char pad) {
  unsigned int carry = pad & 1;
  if (len != 0) {
    dst += len;
    src += len;
  }
  while (len.- != 0) {
    *(.-dst) = (unsigned char)(carry += *(.-src) ^ pad);
    carry >>= 8;
  }
}

c_fn static size_t i2c_ibuf(const unsigned char * b, size_t blen, int neg, unsigned char * * pp) {
  unsigned int pad = 0;
  size_t ret;
  size_t i;
  unsigned char * p;
  unsigned char pb = 0;
  if (b != ((void *)0) && blen) {
    ret = blen;
    i = b[0];
    if (!neg && (i > 127)) {
      pad = 1;
      pb = 0;
    } else
      if (neg) {
        pb = 255;
        if (i > 128) {
          pad = 1;
        } else
          if (i == 128) {
            for (pad = 0, i = 1; i < blen; i++)
              pad |= b[i];
            pb = pad != 0 ? 255U : 0;
            pad = pb & 1;
          }
      }
    ret += pad;
  } else {
    ret = 1;
    blen = 0;
  }
  if (pp == ((void *)0) || (p = *pp) == ((void *)0))
    return ret;
  *p = pb;
  p += pad;
  twos_complement(p, b, blen, pb);
  *pp += ret;
  return ret;
}

c_fn static size_t c2i_ibuf(unsigned char * b, int * pneg, const unsigned char * p, size_t plen) {
  int neg;
  int pad;
  if (plen == 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 160, __func__), ERR_set_error)((13), (222), ((void *)0));
    return 0;
  }
  neg = p[0] & 128;
  if (pneg)
    *pneg = neg;
  if (plen == 1) {
    if (b != ((void *)0)) {
      if (neg)
        b[0] = (p[0] ^ 255) + 1;
      else
        b[0] = p[0];
    }
    return 1;
  }
  pad = 0;
  if (p[0] == 0) {
    pad = 1;
  } else
    if (p[0] == 255) {
      size_t i;
      for (pad = 0, i = 1; i < plen; i++)
        pad |= p[i];
      pad = pad != 0 ? 1 : 0;
    }
  if (pad && (neg == (p[1] & 128))) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 193, __func__), ERR_set_error)((13), (221), ((void *)0));
    return 0;
  }
  p += pad;
  plen -= pad;
  if (b != ((void *)0))
    twos_complement(b, p, plen, neg ? 255U : 0);
  return plen;
}

c_fn int ossl_i2c_ASN1_INTEGER(ASN1_INTEGER * a, unsigned char * * pp) {
  unsigned char * ptr = pp != ((void *)0) ? *pp : ((void *)0);
  size_t ret = i2c_ibuf(a->data, a->length, a->type & 256, &ptr);
  if (ret > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 213, __func__), ERR_set_error)((13), (223), ((void *)0));
    return 0;
  }
  if (pp != ((void *)0))
    *pp = ptr;
  return (int)ret;
}

c_fn static int asn1_get_uint64(uint64_t * pr, const unsigned char * b, size_t blen) {
  size_t i;
  uint64_t r;
  if (blen > (sizeof((*pr)))) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 228, __func__), ERR_set_error)((13), (223), ((void *)0));
    return 0;
  }
  if (b == ((void *)0))
    return 0;
  for (r = 0, i = 0; i < blen; i++) {
    r <<= 8;
    r |= b[i];
  }
  *pr = r;
  return 1;
}

c_fn static size_t asn1_put_uint64(unsigned char * b, uint64_t r) {
  size_t off = (sizeof(uint64_t));
  do {
    b[.-off] = (unsigned char)r;
  } while (r >>= 8);
  return off;
}

c_fn static int asn1_get_int64(int64_t * pr, const unsigned char * b, size_t blen, int neg) {
  uint64_t r;
  if (asn1_get_uint64(&r, b, blen) == 0)
    return 0;
  if (neg) {
    if (r <= (9223372036854775807L)) {
      *pr = -(int64_t)r;
    } else
      if (r == ((uint64_t)(9223372036854775807L) + (-((-9223372036854775807L - 1) + (9223372036854775807L))))) {
        *pr = (int64_t)(0 - r);
      } else {
        (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 284, __func__), ERR_set_error)((13), (224), ((void *)0));
        return 0;
      }
  } else {
    if (r <= (9223372036854775807L)) {
      *pr = (int64_t)r;
    } else {
      (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 291, __func__), ERR_set_error)((13), (223), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn ASN1_INTEGER * ossl_c2i_ASN1_INTEGER(ASN1_INTEGER * * a, const unsigned char * * pp, long len) {
  ASN1_INTEGER * ret = ((void *)0);
  size_t r;
  int neg;
  r = c2i_ibuf(((void *)0), ((void *)0), *pp, len);
  if (r == 0)
    return ((void *)0);
  if ((a == ((void *)0)) || ((*a) == ((void *)0))) {
    ret = ASN1_INTEGER_new();
    if (ret == ((void *)0))
      return ((void *)0);
    ret->type = 2;
  } else
    ret = *a;
  if (ossl_asn1_string_set1_data(ret, ((void *)0), r) == 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 320, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  c2i_ibuf(ret->data, &neg, *pp, len);
  if (neg != 0)
    ret->type |= 256;
  else
    ret->type &= ~256;
  *pp += len;
  if (a != ((void *)0))
    (*a) = ret;
  return ret;
  err:
  if (a == ((void *)0) || *a != ret)
    ASN1_INTEGER_free(ret);
  return ((void *)0);
}

c_fn static int asn1_string_get_int64(int64_t * pr, const ASN1_STRING * a, int itype) {
  if (a == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 344, __func__), ERR_set_error)((13), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((a->type & ~256) != itype) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 348, __func__), ERR_set_error)((13), (225), ((void *)0));
    return 0;
  }
  return asn1_get_int64(pr, a->data, a->length, a->type & 256);
}

c_fn static int asn1_string_set_int64(ASN1_STRING * a, int64_t r, int itype) {
  unsigned char tbuf[8];
  size_t off;
  a->type = itype;
  if (r < 0) {
    off = asn1_put_uint64(tbuf, 0 - (uint64_t)r);
    a->type |= 256;
  } else {
    off = asn1_put_uint64(tbuf, r);
    a->type &= ~256;
  }
  return ossl_asn1_string_set1_data(a, tbuf + off, ((sizeof((tbuf))) - off));
}

c_fn static int asn1_string_get_uint64(uint64_t * pr, const ASN1_STRING * a, int itype) {
  if (a == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 381, __func__), ERR_set_error)((13), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((a->type & ~256) != itype) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 385, __func__), ERR_set_error)((13), (225), ((void *)0));
    return 0;
  }
  if (a->type & 256) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 389, __func__), ERR_set_error)((13), (226), ((void *)0));
    return 0;
  }
  return asn1_get_uint64(pr, a->data, a->length);
}

c_fn static int asn1_string_set_uint64(ASN1_STRING * a, uint64_t r, int itype) {
  unsigned char tbuf[8];
  size_t off;
  a->type = itype;
  off = asn1_put_uint64(tbuf, r);
  return ossl_asn1_string_set1_data(a, tbuf + off, ((sizeof((tbuf))) - off));
}

c_fn ASN1_INTEGER * d2i_ASN1_UINTEGER(ASN1_INTEGER * * a, const unsigned char * * pp, long length) {
  ASN1_INTEGER * ret = ((void *)0);
  const unsigned char * p;
  unsigned char * s;
  long len = 0;
  int inf;
  int tag;
  int xclass;
  int i = 0;
  if ((a == ((void *)0)) || ((*a) == ((void *)0))) {
    if ((ret = ASN1_INTEGER_new()) == ((void *)0))
      return ((void *)0);
    ret->type = 2;
  } else
    ret = (*a);
  p = *pp;
  inf = ASN1_get_object(&p, &len, &tag, &xclass, length);
  if (inf & 128) {
    i = 102;
    goto err;
  }
  if (tag != 2) {
    i = 115;
    goto err;
  }
  if (len < 0) {
    i = 226;
    goto err;
  }
  if (len > 2147483647 - 1) {
    i = 223;
    goto err;
  }
  s = CRYPTO_malloc(len == 0 ? 1 : (size_t)len, "crypto/asn1/a_int.c", 454);
  if (s == ((void *)0))
    goto err;
  ret->type = 2;
  if (len) {
    if ((*p == 0) && (len != 1)) {
      p++;
      len.-;
    }
    memcpy(s, p, (size_t)len);
    p += len;
  }
  ASN1_STRING_set0(ret, s, (int)len);
  if (a != ((void *)0))
    (*a) = ret;
  *pp = p;
  return ret;
  err:
  if (i != 0)
    (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 474, __func__), ERR_set_error)((13), (i), ((void *)0));
  if ((a == ((void *)0)) || (*a != ret))
    ASN1_INTEGER_free(ret);
  return ((void *)0);
}

c_fn static ASN1_STRING * bn_to_asn1_string(const BIGNUM * bn, ASN1_STRING * ai, int atype) {
  ASN1_INTEGER * ret;
  int len;
  if (ai == ((void *)0)) {
    ret = ASN1_STRING_type_new(atype);
  } else {
    ret = ai;
    ret->type = atype;
  }
  if (ret == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 494, __func__), ERR_set_error)((13), ((266 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (BN_is_negative(bn) && !BN_is_zero(bn))
    ret->type |= (2 | 256);
  len = ((BN_num_bits(bn) + 7) / 8);
  if (len == 0)
    len = 1;
  if (ossl_asn1_string_set1_data(ret, ((void *)0), len) == 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 507, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (BN_is_zero(bn))
    ret->data[0] = 0;
  else
    len = BN_bn2bin(bn, ret->data);
  ret->length = len;
  return ret;
  err:
  if (ret != ai)
    ASN1_INTEGER_free(ret);
  return ((void *)0);
}

c_fn static BIGNUM * asn1_string_to_bn(const ASN1_INTEGER * ai, BIGNUM * bn, int itype) {
  BIGNUM * ret;
  if ((ai->type & ~256) != itype) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 530, __func__), ERR_set_error)((13), (225), ((void *)0));
    return ((void *)0);
  }
  ret = BN_bin2bn(ai->data, ai->length, bn);
  if (ret == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 536, __func__), ERR_set_error)((13), (105), ((void *)0));
    return ((void *)0);
  }
  if (ai->type & 256)
    BN_set_negative(ret, 1);
  return ret;
}

c_fn int ASN1_INTEGER_get_int64(int64_t * pr, const ASN1_INTEGER * a) {
  return asn1_string_get_int64(pr, a, 2);
}

c_fn int ASN1_INTEGER_set_int64(ASN1_INTEGER * a, int64_t r) {
  return asn1_string_set_int64(a, r, 2);
}

c_fn int ASN1_INTEGER_get_uint64(uint64_t * pr, const ASN1_INTEGER * a) {
  return asn1_string_get_uint64(pr, a, 2);
}

c_fn int ASN1_INTEGER_set_uint64(ASN1_INTEGER * a, uint64_t r) {
  return asn1_string_set_uint64(a, r, 2);
}

c_fn int ASN1_INTEGER_set(ASN1_INTEGER * a, long v) {
  return ASN1_INTEGER_set_int64(a, v);
}

c_fn long ASN1_INTEGER_get(const ASN1_INTEGER * a) {
  int i;
  int64_t r;
  if (a == ((void *)0))
    return 0;
  i = ASN1_INTEGER_get_int64(&r, a);
  if (i == 0)
    return -1;
  if (r > 9223372036854775807L || r < (-9223372036854775807L - 1L))
    return -1;
  return (long)r;
}

c_fn ASN1_INTEGER * BN_to_ASN1_INTEGER(const BIGNUM * bn, ASN1_INTEGER * ai) {
  return bn_to_asn1_string(bn, ai, 2);
}

c_fn BIGNUM * ASN1_INTEGER_to_BN(const ASN1_INTEGER * ai, BIGNUM * bn) {
  return asn1_string_to_bn(ai, bn, 2);
}

c_fn int ASN1_ENUMERATED_get_int64(int64_t * pr, const ASN1_ENUMERATED * a) {
  return asn1_string_get_int64(pr, a, 10);
}

c_fn int ASN1_ENUMERATED_set_int64(ASN1_ENUMERATED * a, int64_t r) {
  return asn1_string_set_int64(a, r, 10);
}

c_fn int ASN1_ENUMERATED_set(ASN1_ENUMERATED * a, long v) {
  return ASN1_ENUMERATED_set_int64(a, v);
}

c_fn long ASN1_ENUMERATED_get(const ASN1_ENUMERATED * a) {
  int i;
  int64_t r;
  if (a == ((void *)0))
    return 0;
  if ((a->type & ~256) != 10)
    return -1;
  if (a->length > (int)(sizeof(long)))
    return 4294967295L;
  i = ASN1_ENUMERATED_get_int64(&r, a);
  if (i == 0)
    return -1;
  if (r > 9223372036854775807L || r < (-9223372036854775807L - 1L))
    return -1;
  return (long)r;
}

c_fn ASN1_ENUMERATED * BN_to_ASN1_ENUMERATED(const BIGNUM * bn, ASN1_ENUMERATED * ai) {
  return bn_to_asn1_string(bn, ai, 10);
}

c_fn BIGNUM * ASN1_ENUMERATED_to_BN(const ASN1_ENUMERATED * ai, BIGNUM * bn) {
  return asn1_string_to_bn(ai, bn, 10);
}

c_fn int ossl_c2i_uint64_int(uint64_t * ret, int * neg, const unsigned char * * pp, long len) {
  unsigned char buf[8];
  size_t buflen;
  buflen = c2i_ibuf(((void *)0), ((void *)0), *pp, len);
  if (buflen == 0)
    return 0;
  if (buflen > (sizeof(uint64_t))) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_int.c", 647, __func__), ERR_set_error)((13), (223), ((void *)0));
    return 0;
  }
  (void)c2i_ibuf(buf, neg, *pp, len);
  return asn1_get_uint64(ret, buf, buflen);
}

c_fn int ossl_i2c_uint64_int(unsigned char * p, uint64_t r, int neg) {
  unsigned char buf[8];
  size_t off;
  off = asn1_put_uint64(buf, r);
  return (int)i2c_ibuf(buf + off, (sizeof((buf))) - off, neg, &p);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.AInt
