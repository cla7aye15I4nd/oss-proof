import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.AMbstr

open C99

c_tu_begin sourceTU "crypto/asn1/a_mbstr.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_proto int ossl_ctype_check(int c, unsigned int mask);

c_proto int ossl_isdigit(int c);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_STRING;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto ASN1_STRING * ASN1_STRING_type_new(int type);

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto int ASN1_mbstring_ncopy(ASN1_STRING * * out, const unsigned char * in, int len, int inform, unsigned long mask, long minsize, long maxsize);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_enum { SURROGATE_MIN = 55296U, SURROGATE_MAX = 57343U, UNICODE_MAX = 1114111U, UNICODE_LIMIT };

c_pp "__attribute__((unused))"
c_fn static inline int is_unicode_surrogate(unsigned long value) {
  return value >= SURROGATE_MIN && value <= SURROGATE_MAX;
}

c_pp "__attribute__((unused))"
c_fn static inline int is_unicode_valid(unsigned long value) {
  return value <= UNICODE_MAX && !is_unicode_surrogate(value);
}

c_pp "__attribute__((unused))"
c_fn static inline const unsigned char * OPENSSL_load_u16_be(uint16_t * val, const unsigned char * in) {
  uint16_t t;
  memcpy((unsigned char *)&t, in, 2);
  *val = __bswap_16(t);
  return in + 2;
}

c_pp "__attribute__((unused))"
c_fn static inline const unsigned char * OPENSSL_load_u32_be(uint32_t * val, const unsigned char * in) {
  uint32_t t;
  memcpy((unsigned char *)&t, in, 4);
  *val = __bswap_32(t);
  return in + 4;
}

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_proto int ossl_utf8_getc_internal(const unsigned char * str, int len, uint32_t * val);

c_proto int ossl_utf8_putc_internal(unsigned char * str, int len, uint32_t value);

c_proto static int traverse_string(const unsigned char * p, int len, int inform, int (*rfunc)(uint32_t, void *), void * arg);

c_proto static int in_utf8(uint32_t value, void * arg);

c_proto static int out_utf8(uint32_t value, void * arg);

c_proto static int type_str(uint32_t value, void * arg);

c_proto static int cpy_asc(uint32_t value, void * arg);

c_proto static int cpy_bmp(uint32_t value, void * arg);

c_proto static int cpy_univ(uint32_t value, void * arg);

c_proto static int cpy_utf8(uint32_t value, void * arg);

c_fn int ASN1_mbstring_copy(ASN1_STRING * * out, const unsigned char * in, int len, int inform, unsigned long mask) {
  return ASN1_mbstring_ncopy(out, in, len, inform, mask, 0, 0);
}

c_fn int ASN1_mbstring_ncopy(ASN1_STRING * * out, const unsigned char * in, int len, int inform, unsigned long mask_in, long minsize, long maxsize) {
  int str_type;
  int ret;
  char free_out;
  int outform;
  int outlen = 0;
  ASN1_STRING * dest;
  unsigned char * p;
  int nchar;
  uint32_t mask = (uint32_t)mask_in;
  int (*cpyfunc)(uint32_t, void *) = ((void *)0);
  if (len == -1) {
    size_t len_s = strlen((const char *)in);
    if (len_s >= 2147483647) {
      (ERR_new(), ERR_set_debug("crypto/asn1/a_mbstr.c", 62, __func__), ERR_set_error)((13), (151), ((void *)0));
      return -1;
    }
    len = (int)len_s;
  }
  if (!mask)
    mask = (2 | 4 | 2048 | 8192);
  if (len < 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_mbstr.c", 70, __func__), ERR_set_error)((13), ((262 | (2 << 18L))), ((void *)0));
    return -1;
  } else
    if (len >= 2147483647) {
      (ERR_new(), ERR_set_debug("crypto/asn1/a_mbstr.c", 73, __func__), ERR_set_error)((13), (151), ((void *)0));
      return -1;
    }
  switch (inform) {
  case (4096 | 2):
    if (len & 1) {
      (ERR_new(), ERR_set_debug("crypto/asn1/a_mbstr.c", 82, __func__), ERR_set_error)((13), (129), ((void *)0));
      return -1;
    }
  nchar = len >> 1;
  break;
  case (4096 | 4):
    if (len & 3) {
      (ERR_new(), ERR_set_debug("crypto/asn1/a_mbstr.c", 90, __func__), ERR_set_error)((13), (133), ((void *)0));
      return -1;
    }
  nchar = len >> 2;
  break;
  case (4096):
    nchar = 0;
  ret = traverse_string(in, len, (4096), in_utf8, &nchar);
  if (ret < 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_mbstr.c", 101, __func__), ERR_set_error)((13), (134), ((void *)0));
    return -1;
  }
  break;
  case (4096 | 1):
    nchar = len;
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/asn1/a_mbstr.c", 111, __func__), ERR_set_error)((13), (160), ((void *)0));
  return -1;
  }
  if ((minsize > 0) && (nchar < minsize)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_mbstr.c", 116, __func__), ERR_set_error)(13, 152, "minsize=%ld", minsize);
    return -1;
  }
  if ((maxsize > 0) && (nchar > maxsize)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_mbstr.c", 122, __func__), ERR_set_error)(13, 151, "maxsize=%ld", maxsize);
    return -1;
  }
  if (traverse_string(in, len, inform, type_str, &mask) < 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_mbstr.c", 129, __func__), ERR_set_error)((13), (124), ((void *)0));
    return -1;
  }
  outform = (4096 | 1);
  if (mask & 1)
    str_type = 18;
  else
    if (mask & 2)
      str_type = 19;
    else
      if (mask & 16)
        str_type = 22;
      else
        if (mask & 4)
          str_type = 20;
        else
          if (mask & 2048) {
            str_type = 30;
            outform = (4096 | 2);
          } else
            if (mask & 256) {
              str_type = 28;
              outform = (4096 | 4);
            } else {
              str_type = 12;
              outform = (4096);
            }
  if (!out)
    return str_type;
  if (*out) {
    free_out = 0;
    dest = *out;
  } else {
    free_out = 1;
    dest = ASN1_STRING_type_new(str_type);
    if (dest == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/a_mbstr.c", 165, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
      return -1;
    }
    *out = dest;
  }
  if (inform == outform) {
    if ((p = CRYPTO_malloc((size_t)len + 1, "crypto/asn1/a_mbstr.c", 172)) == ((void *)0)) {
      if (free_out) {
        ASN1_STRING_free(dest);
        *out = ((void *)0);
      }
      return -1;
    }
    if (len > 0)
      memcpy(p, in, (size_t)len);
    p[len] = '\x00';
    ASN1_STRING_set0(dest, p, len);
    dest->type = str_type;
    return str_type;
  }
  switch (outform) {
  case (4096 | 1):
    outlen = nchar;
  cpyfunc = cpy_asc;
  break;
  case (4096 | 2):
    if (nchar > 2147483647 / 2) {
      (ERR_new(), ERR_set_debug("crypto/asn1/a_mbstr.c", 196, __func__), ERR_set_error)((13), (151), ((void *)0));
      if (free_out) {
        ASN1_STRING_free(dest);
        *out = ((void *)0);
      }
      return -1;
    }
  outlen = nchar << 1;
  cpyfunc = cpy_bmp;
  break;
  case (4096 | 4):
    if (nchar > 2147483647 / 4) {
      (ERR_new(), ERR_set_debug("crypto/asn1/a_mbstr.c", 209, __func__), ERR_set_error)((13), (151), ((void *)0));
      if (free_out) {
        ASN1_STRING_free(dest);
        *out = ((void *)0);
      }
      return -1;
    }
  outlen = nchar << 2;
  cpyfunc = cpy_univ;
  break;
  case (4096):
    outlen = 0;
  ret = traverse_string(in, len, inform, out_utf8, &outlen);
  if (ret < 0) {
    if (free_out) {
      ASN1_STRING_free(dest);
      *out = ((void *)0);
    }
    return -1;
  }
  cpyfunc = cpy_utf8;
  break;
  }
  if ((p = CRYPTO_malloc(outlen + 1, "crypto/asn1/a_mbstr.c", 233)) == ((void *)0)) {
    if (free_out) {
      ASN1_STRING_free(dest);
      *out = ((void *)0);
    }
    return -1;
  }
  {
    unsigned char * q = p;
    p[outlen] = 0;
    traverse_string(in, len, inform, cpyfunc, &q);
  }
  ASN1_STRING_set0(dest, p, outlen);
  dest->type = str_type;
  return str_type;
}

c_fn static int traverse_string(const unsigned char * p, int len, int inform, int (*rfunc)(uint32_t, void *), void * arg) {
  uint32_t value;
  int ret;
  while (len) {
    if (inform == (4096 | 1)) {
      value = *p++;
      len.-;
    } else
      if (inform == (4096 | 2)) {
        uint16_t tmp;
        p = OPENSSL_load_u16_be(&tmp, p);
        value = tmp;
        len -= 2;
      } else
        if (inform == (4096 | 4)) {
          p = OPENSSL_load_u32_be(&value, p);
          len -= 4;
        } else {
          ret = ossl_utf8_getc_internal(p, len, &value);
          if (ret < 0)
            return -1;
          len -= ret;
          p += ret;
        }
    if (rfunc) {
      ret = rfunc(value, arg);
      if (ret <= 0)
        return ret;
    }
  }
  return 1;
}

c_fn static int in_utf8(uint32_t value, void * arg) {
  int * nchar;
  if (!is_unicode_valid(value))
    return -2;
  nchar = arg;
  (*nchar)++;
  return 1;
}

c_fn static int out_utf8(uint32_t value, void * arg) {
  int * outlen;
  int len;
  len = ossl_utf8_putc_internal(((void *)0), -1, value);
  if (len <= 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_mbstr.c", 313, __func__), ERR_set_error)((13), (134), ((void *)0));
    return len;
  }
  outlen = arg;
  if (*outlen >= 2147483647 - len) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_mbstr.c", 318, __func__), ERR_set_error)((13), (151), ((void *)0));
    return -1;
  }
  *outlen += len;
  return 1;
}

c_fn static int type_str(uint32_t value, void * arg) {
  uint32_t usable_types = *((uint32_t *)arg);
  uint32_t types = usable_types;
  const int native = value > 2147483647 ? 2147483647 : (value);
  types &= 1 | 2 | 16 | 4 | 2048 | 256 | 8192;
  if (types != usable_types)
    types |= 8192;
  if ((types & 1) && !(ossl_isdigit(native) || native == ' '))
    types &= ~1;
  if ((types & 2) && !(ossl_ctype_check((native), 2048)))
    types &= ~2;
  if ((types & 16) && !(((native) & ~127) == 0))
    types &= ~16;
  if ((types & 4) && (value > 255))
    types &= ~4;
  if ((types & 2048) && (value > 65535))
    types &= ~2048;
  if ((types & 8192) && !is_unicode_valid(value))
    types &= ~8192;
  if (!types)
    return -1;
  *((uint32_t *)arg) = types;
  return 1;
}

c_fn static int cpy_asc(uint32_t value, void * arg) {
  unsigned char * * p;
  unsigned char * q;
  p = arg;
  q = *p;
  *q = (unsigned char)value;
  (*p)++;
  return 1;
}

c_fn static int cpy_bmp(uint32_t value, void * arg) {
  unsigned char * * p;
  unsigned char * q;
  p = arg;
  q = *p;
  *q++ = (unsigned char)((value >> 8) & 255);
  *q = (unsigned char)(value & 255);
  *p += 2;
  return 1;
}

c_fn static int cpy_univ(uint32_t value, void * arg) {
  unsigned char * * p;
  unsigned char * q;
  p = arg;
  q = *p;
  *q++ = (unsigned char)((value >> 24) & 255);
  *q++ = (unsigned char)((value >> 16) & 255);
  *q++ = (unsigned char)((value >> 8) & 255);
  *q = (unsigned char)(value & 255);
  *p += 4;
  return 1;
}

c_fn static int cpy_utf8(uint32_t value, void * arg) {
  unsigned char * * p;
  int ret;
  p = arg;
  ret = ossl_utf8_putc_internal(*p, 255, value);
  if (ret < 0)
    return ret;
  *p += ret;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.AMbstr
