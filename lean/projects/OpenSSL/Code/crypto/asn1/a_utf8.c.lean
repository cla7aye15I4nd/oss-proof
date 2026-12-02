import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.AUtf8

open C99

c_tu_begin sourceTU "crypto/asn1/a_utf8.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_enum { SURROGATE_MIN = 55296U, SURROGATE_MAX = 57343U, UNICODE_MAX = 1114111U, UNICODE_LIMIT };

c_pp "__attribute__((unused))"
c_fn static inline int is_unicode_surrogate(unsigned long value) {
  return value >= SURROGATE_MIN && value <= SURROGATE_MAX;
}

c_proto int ossl_utf8_getc_internal(const unsigned char * str, int len, uint32_t * val);

c_proto int ossl_utf8_putc_internal(unsigned char * str, int len, uint32_t value);

c_fn int ossl_utf8_getc_internal(const unsigned char * str, int len, uint32_t * val) {
  const unsigned char * p;
  uint32_t value;
  int ret;
  if (len <= 0)
    return 0;
  p = str;
  if ((*p & 128) == 0) {
    value = *p++ & 127;
    ret = 1;
  } else
    if ((*p & 224) == 192) {
      if (len < 2)
        return -1;
      if ((p[1] & 192) != 128)
        return -3;
      value = (*p++ & 31) << 6;
      value |= *p++ & 63;
      if (value < 128)
        return -4;
      ret = 2;
    } else
      if ((*p & 240) == 224) {
        if (len < 3)
          return -1;
        if (((p[1] & 192) != 128) || ((p[2] & 192) != 128))
          return -3;
        value = (*p++ & 15) << 12;
        value |= (*p++ & 63) << 6;
        value |= *p++ & 63;
        if (value < 2048)
          return -4;
        if (is_unicode_surrogate(value))
          return -2;
        ret = 3;
      } else
        if ((*p & 248) == 240) {
          if (len < 4)
            return -1;
          if (((p[1] & 192) != 128) || ((p[2] & 192) != 128) || ((p[3] & 192) != 128))
            return -3;
          value = ((unsigned long)(*p++ & 7)) << 18;
          value |= (*p++ & 63) << 12;
          value |= (*p++ & 63) << 6;
          value |= *p++ & 63;
          if (value < 65536 || value >= UNICODE_LIMIT)
            return -4;
          ret = 4;
        } else
          return -2;
  *val = value;
  return ret;
}

c_fn int UTF8_getc(const unsigned char * str, int len, unsigned long * val) {
  uint32_t value = 0;
  int ret;
  ret = ossl_utf8_getc_internal(str, len, &value);
  if (ret)
    *val = (unsigned long)value;
  return ret;
}

c_fn int ossl_utf8_putc_internal(unsigned char * str, int len, uint32_t value) {
  if (!str)
    len = 4;
  else
    if (len <= 0)
      return -1;
  if (value < 128) {
    if (str)
      *str = (unsigned char)value;
    return 1;
  }
  if (value < 2048) {
    if (len < 2)
      return -1;
    if (str) {
      *str++ = (unsigned char)(((value >> 6) & 31) | 192);
      *str = (unsigned char)((value & 63) | 128);
    }
    return 2;
  }
  if (value < 65536) {
    if (is_unicode_surrogate(value))
      return -2;
    if (len < 3)
      return -1;
    if (str) {
      *str++ = (unsigned char)(((value >> 12) & 15) | 224);
      *str++ = (unsigned char)(((value >> 6) & 63) | 128);
      *str = (unsigned char)((value & 63) | 128);
    }
    return 3;
  }
  if (value < UNICODE_LIMIT) {
    if (len < 4)
      return -1;
    if (str) {
      *str++ = (unsigned char)(((value >> 18) & 7) | 240);
      *str++ = (unsigned char)(((value >> 12) & 63) | 128);
      *str++ = (unsigned char)(((value >> 6) & 63) | 128);
      *str = (unsigned char)((value & 63) | 128);
    }
    return 4;
  }
  return -2;
}

c_fn int UTF8_putc(unsigned char * str, int len, unsigned long value) {
  return ossl_utf8_putc_internal(str, len, (uint32_t)value);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.AUtf8
