import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Str

open C99

c_tu_begin sourceTU "lib/ngtcp2_str.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_typedef struct in_addr ngtcp2_in_addr;

c_typedef struct in6_addr ngtcp2_in6_addr;

c_proto void ngtcp2_secure_clear(void * data, size_t len);

c_proto void * ngtcp2_cpymem(void * dest, const void * src, size_t n);

c_proto uint8_t * ngtcp2_setmem(uint8_t * dest, uint8_t b, size_t n);

c_proto const void * ngtcp2_get_bytes(void * dest, const void * src, size_t n);

c_proto uint8_t * ngtcp2_encode_hex(uint8_t * dest, const uint8_t * data, size_t len);

c_proto uint8_t * ngtcp2_encode_hex_byte(uint8_t * dest, uint8_t b);

c_proto size_t ngtcp2_encode_uint_hexlen(uint64_t n);

c_proto uint8_t * ngtcp2_encode_uint_hex(uint8_t * dest, uint64_t n);

c_proto uint8_t * ngtcp2_encode_ipv4(uint8_t * dest, const ngtcp2_in_addr * addr);

c_proto uint8_t * ngtcp2_encode_ipv6(uint8_t * dest, const ngtcp2_in6_addr * addr);

c_proto uint8_t * ngtcp2_encode_printable_ascii(uint8_t * dest, const uint8_t * data, size_t len);

c_proto int ngtcp2_cmemeq(const uint8_t * a, const uint8_t * b, size_t n);

c_proto size_t ngtcp2_encode_uintlen(uint64_t n);

c_proto uint8_t * ngtcp2_encode_uint(uint8_t * dest, uint64_t n);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void explicit_bzero(void *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void explicit_bzero(void * __s, size_t __n);

c_fn static inline long long ngtcp2_max_long_long_int(long long a, long long b) {
  return a < b ? b : a;
}

c_fn static inline long ngtcp2_max_long_int(long a, long b) {
  return a < b ? b : a;
}

c_fn static inline int ngtcp2_max_int(int a, int b) {
  return a < b ? b : a;
}

c_fn static inline short ngtcp2_max_short_int(short a, short b) {
  return a < b ? b : a;
}

c_fn static inline signed char ngtcp2_max_signed_char(signed char a, signed char b) {
  return a < b ? b : a;
}

c_fn static inline char ngtcp2_max_char(char a, char b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long long ngtcp2_max_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long ngtcp2_max_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned int ngtcp2_max_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? b : a;
}

c_fn static inline unsigned short ngtcp2_max_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? b : a;
}

c_fn static inline unsigned char ngtcp2_max_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? b : a;
}

c_fn static inline long long ngtcp2_min_long_long_int(long long a, long long b) {
  return a < b ? a : b;
}

c_fn static inline long ngtcp2_min_long_int(long a, long b) {
  return a < b ? a : b;
}

c_fn static inline int ngtcp2_min_int(int a, int b) {
  return a < b ? a : b;
}

c_fn static inline short ngtcp2_min_short_int(short a, short b) {
  return a < b ? a : b;
}

c_fn static inline signed char ngtcp2_min_signed_char(signed char a, signed char b) {
  return a < b ? a : b;
}

c_fn static inline char ngtcp2_min_char(char a, char b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long long ngtcp2_min_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long ngtcp2_min_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned int ngtcp2_min_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? a : b;
}

c_fn static inline unsigned short ngtcp2_min_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? a : b;
}

c_fn static inline unsigned char ngtcp2_min_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? a : b;
}

c_pp "void ngtcp2_unreachable_fail(const char *, int, const char *) __attribute__((noreturn));"
c_proto void ngtcp2_unreachable_fail(const char * file, int line, const char * func);

c_fn void * ngtcp2_cpymem(void * dest, const void * src, size_t n) {
  memcpy(dest, src, n);
  return (uint8_t *)dest + n;
}

c_fn uint8_t * ngtcp2_setmem(uint8_t * dest, uint8_t b, size_t n) {
  memset(dest, b, n);
  return dest + n;
}

c_fn void ngtcp2_secure_clear(void * data, size_t len) {
  explicit_bzero(data, len);
}

c_fn const void * ngtcp2_get_bytes(void * dest, const void * src, size_t n) {
  memcpy(dest, src, n);
  return (uint8_t *)src + n;
}

c_fn uint8_t * ngtcp2_encode_hex(uint8_t * dest, const uint8_t * data, size_t len) {
  size_t i;
  for (i = 0; i < len; ++i) {
    *dest++ = (uint8_t)"0123456789abcdef"[data[i] >> 4];
    *dest++ = (uint8_t)"0123456789abcdef"[data[i] & 15U];
  }
  return dest;
}

c_fn uint8_t * ngtcp2_encode_hex_byte(uint8_t * dest, uint8_t b) {
  *dest++ = (uint8_t)"0123456789abcdef"[b >> 4];
  *dest++ = (uint8_t)"0123456789abcdef"[b & 15U];
  return dest;
}

c_fn size_t ngtcp2_encode_uint_hexlen(uint64_t n) {
  size_t i;
  uint8_t d;
  if (n == 0) {
    return 1;
  }
  for (i = 0; i < (sizeof((n))); ++i) {
    d = (uint8_t)(n >> ((sizeof((n))) - 1 - i) * 8);
    if (!d) {
      continue;
    }
    if (d >> 4) {
      return ((sizeof((n))) - i) * 2;
    }
    return ((sizeof((n))) - i) * 2 - 1;
  }
  ngtcp2_unreachable_fail("ngtcp2_str.c", 105, __func__);
}

c_fn uint8_t * ngtcp2_encode_uint_hex(uint8_t * dest, uint64_t n) {
  size_t i;
  uint8_t d;
  if (n == 0) {
    *dest++ = '0';
    return dest;
  }
  for (i = 0; i < (sizeof((n))); ++i) {
    d = (uint8_t)(n >> ((sizeof((n))) - 1 - i) * 8);
    if (d) {
      if (d >> 4) {
        *dest++ = (uint8_t)"0123456789abcdef"[d >> 4];
      }
      *dest++ = (uint8_t)"0123456789abcdef"[d & 15U];
      ++i;
      break;
    }
  }
  for (; i < (sizeof((n))); ++i) {
    d = (uint8_t)(n >> ((sizeof((n))) - 1 - i) * 8);
    *dest++ = (uint8_t)"0123456789abcdef"[d >> 4];
    *dest++ = (uint8_t)"0123456789abcdef"[d & 15U];
  }
  return dest;
}

c_fn uint8_t * ngtcp2_encode_printable_ascii(uint8_t * dest, const uint8_t * data, size_t len) {
  size_t i;
  uint8_t c;
  for (i = 0; i < len; ++i) {
    c = data[i];
    if (32 <= c && c <= 126) {
      *dest++ = c;
    } else {
      *dest++ = '.';
    }
  }
  return dest;
}

c_fn uint8_t * ngtcp2_encode_ipv4(uint8_t * dest, const ngtcp2_in_addr * addr) {
  size_t i;
  const uint8_t * in = (const uint8_t *)addr;
  dest = ngtcp2_encode_uint(dest, in[0]);
  for (i = 1; i < 4; ++i) {
    *dest++ = '.';
    dest = ngtcp2_encode_uint(dest, in[i]);
  }
  return dest;
}

c_fn static uint8_t * write_hex_zsup(uint8_t * dest, const uint8_t * data, size_t len) {
  size_t i;
  uint8_t * p = dest;
  uint8_t d;
  for (i = 0; i < len; ++i) {
    d = data[i];
    if (d >> 4) {
      break;
    }
    d &= 15U;
    if (d) {
      *p++ = (uint8_t)"0123456789abcdef"[d];
      ++i;
      break;
    }
  }
  if (p == dest && i == len) {
    *p++ = '0';
    return p;
  }
  for (; i < len; ++i) {
    d = data[i];
    *p++ = (uint8_t)"0123456789abcdef"[d >> 4];
    *p++ = (uint8_t)"0123456789abcdef"[d & 15U];
  }
  return p;
}

c_fn uint8_t * ngtcp2_encode_ipv6(uint8_t * dest, const ngtcp2_in6_addr * addr) {
  uint16_t blks[8];
  size_t i;
  size_t zlen;
  size_t zoff;
  size_t max_zlen = 0;
  size_t max_zoff = 8;
  const uint8_t * in = (const uint8_t *)addr;
  for (i = 0; i < 16; i += (sizeof(uint16_t))) {
    memcpy(&blks[i / (sizeof(uint16_t))], in + i, (sizeof(uint16_t)));
  }
  for (i = 0; i < 8; ) {
    if (blks[i]) {
      ++i;
      continue;
    }
    zlen = 1;
    zoff = i;
    ++i;
    for (; i < 8 && blks[i] == 0; ++i, ++zlen)
      ;
    if (zlen > max_zlen) {
      max_zlen = zlen;
      max_zoff = zoff;
    }
  }
  if (max_zlen == 1) {
    max_zoff = 8;
  }
  if (max_zoff != 0) {
    dest = write_hex_zsup(dest, (const uint8_t *)blks, (sizeof(uint16_t)));
    for (i = 1; i < max_zoff; ++i) {
      *dest++ = ':';
      dest = write_hex_zsup(dest, (const uint8_t *)(blks + i), (sizeof(uint16_t)));
    }
  }
  if (max_zoff != 8) {
    *dest++ = ':';
    if (max_zoff + max_zlen == 8) {
      *dest++ = ':';
    } else {
      for (i = max_zoff + max_zlen; i < 8; ++i) {
        *dest++ = ':';
        dest = write_hex_zsup(dest, (const uint8_t *)(blks + i), (sizeof(uint16_t)));
      }
    }
  }
  return dest;
}

c_fn int ngtcp2_cmemeq(const uint8_t * a, const uint8_t * b, size_t n) {
  size_t i;
  int rv = 0;
  for (i = 0; i < n; ++i) {
    rv |= a[i] ^ b[i];
  }
  return rv == 0;
}

c_fn static int countl_zero(uint64_t x) {
  return __builtin_clzll(x);
}

c_fn static size_t count_digit(uint64_t x) {
  static const uint64_t count_digit_tbl[19] = {
    9ULL, 99ULL, 999ULL, 9999ULL, 99999ULL, 999999ULL, 9999999ULL, 99999999ULL,
    999999999ULL, 9999999999ULL, 99999999999ULL, 999999999999ULL, 9999999999999ULL, 99999999999999ULL, 999999999999999ULL, 9999999999999999ULL,
    99999999999999999ULL, 999999999999999999ULL, 9999999999999999999ULL
  };
  size_t y = (size_t)(19 * (63 - countl_zero(x | 1)) >> 6);
  y += x > count_digit_tbl[y];
  return y + 1;
}

c_fn size_t ngtcp2_encode_uintlen(uint64_t n) {
  return count_digit(n);
}

c_fn uint8_t * ngtcp2_encode_uint(uint8_t * dest, uint64_t n) {
  static const uint8_t uint_digits[201] = "00010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899";
  uint8_t * p;
  const uint8_t * tp;
  if (n < 10) {
    *dest++ = (uint8_t)('0' + n);
    return dest;
  }
  if (n < 100) {
    tp = &uint_digits[n * 2];
    *dest++ = *tp++;
    *dest++ = *tp;
    return dest;
  }
  dest += count_digit(n);
  p = dest;
  for (; n >= 100; n /= 100) {
    p -= 2;
    tp = &uint_digits[(n % 100) * 2];
    p[0] = *tp++;
    p[1] = *tp;
  }
  if (n < 10) {
    *.-p = (uint8_t)('0' + n);
    return dest;
  }
  p -= 2;
  tp = &uint_digits[n * 2];
  p[0] = *tp++;
  p[1] = *tp;
  return dest;
}

c_tu_end sourceTU

end Ngtcp2.Str
