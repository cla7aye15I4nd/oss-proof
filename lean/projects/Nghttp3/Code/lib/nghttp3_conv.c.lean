import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.Conv

open C99

c_tu_begin convTU "lib/nghttp3_conv.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_typedef __int64_t int64_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_fn static inline __uint64_t __bswap_64(__uint64_t __bsx) {
  return ((((__bsx) & 18374686479671623680ULL) >> 56) | (((__bsx) & 71776119061217280ULL) >> 40) | (((__bsx) & 280375465082880ULL) >> 24) | (((__bsx) & 1095216660480ULL) >> 8) | (((__bsx) & 4278190080ULL) << 8) | (((__bsx) & 16711680ULL) << 24) | (((__bsx) & 65280ULL) << 40) | (((__bsx) & 255ULL) << 56));
}

c_proto const uint8_t * nghttp3_get_uvarint(uint64_t * dest, const uint8_t * p);

c_proto size_t nghttp3_get_uvarintlen(const uint8_t * p);

c_proto const uint8_t * nghttp3_get_varint(int64_t * dest, const uint8_t * p);

c_proto uint8_t * nghttp3_put_uvarint(uint8_t * p, uint64_t n);

c_proto size_t nghttp3_put_uvarintlen(uint64_t n);

c_proto uint8_t * nghttp3_put_uint64be(uint8_t * p, uint64_t n);

c_proto uint8_t * nghttp3_put_uint32be(uint8_t * p, uint32_t n);

c_proto uint8_t * nghttp3_put_uint16be(uint8_t * p, uint16_t n);

c_proto uint64_t nghttp3_ord_stream_id(int64_t stream_id);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto uint8_t * nghttp3_cpymem(uint8_t * dest, const uint8_t * src, size_t n);

c_global extern const uint8_t nghttp3_downcase_tbl[];

c_fn static inline uint8_t nghttp3_downcase_byte(uint8_t c) {
  return nghttp3_downcase_tbl[c];
}

c_pp "void nghttp3_unreachable_fail(const char *, int, const char *) __attribute__((noreturn));"
c_proto void nghttp3_unreachable_fail(const char * file, int line, const char * func);

c_fn const uint8_t * nghttp3_get_uvarint(uint64_t * dest, const uint8_t * p) {
  uint16_t n16;
  uint32_t n32;
  uint64_t n64;
  switch (*p >> 6) {
  case 0:
    *dest = *p++;
  return p;
  case 1:
    memcpy(&n16, p, 2);
  n16 = __bswap_16(n16);
  n16 &= 16383U;
  *dest = n16;
  return p + 2;
  case 2:
    memcpy(&n32, p, 4);
  n32 = __bswap_32(n32);
  n32 &= 1073741823U;
  *dest = n32;
  return p + 4;
  case 3:
    memcpy(&n64, p, 8);
  n64 = __bswap_64(n64);
  n64 &= 4611686018427387903UL;
  *dest = n64;
  return p + 8;
  default:
    nghttp3_unreachable_fail("nghttp3_conv.c", 65, __func__);
  }
}

c_fn size_t nghttp3_get_uvarintlen(const uint8_t * p) {
  return (size_t)(1U << (*p >> 6));
}

c_fn const uint8_t * nghttp3_get_varint(int64_t * dest, const uint8_t * p) {
  uint64_t n;
  p = nghttp3_get_uvarint(&n, p);
  *dest = (int64_t)n;
  return p;
}

c_fn uint8_t * nghttp3_put_uint64be(uint8_t * p, uint64_t n) {
  n = __bswap_64(n);
  return nghttp3_cpymem(p, (const uint8_t *)&n, (sizeof((n))));
}

c_fn uint8_t * nghttp3_put_uint32be(uint8_t * p, uint32_t n) {
  n = __bswap_32(n);
  return nghttp3_cpymem(p, (const uint8_t *)&n, (sizeof((n))));
}

c_fn uint8_t * nghttp3_put_uint16be(uint8_t * p, uint16_t n) {
  n = __bswap_16(n);
  return nghttp3_cpymem(p, (const uint8_t *)&n, (sizeof((n))));
}

c_fn uint8_t * nghttp3_put_uvarint(uint8_t * p, uint64_t n) {
  uint8_t * rv;
  if (n < 64) {
    *p++ = (uint8_t)n;
    return p;
  }
  if (n < 16384) {
    rv = nghttp3_put_uint16be(p, (uint16_t)n);
    *p |= 64U;
    return rv;
  }
  if (n < 1073741824) {
    rv = nghttp3_put_uint32be(p, (uint32_t)n);
    *p |= 128U;
    return rv;
  }
  ((void)(sizeof(((n < 4611686018427387904ULL) ? 1 : 0))), __c_stmt_expr({ if (n < 4611686018427387904ULL) { } else __assert_fail("n < 4611686018427387904ULL", __FILE__, 113, __PRETTY_FUNCTION__); }));
  rv = nghttp3_put_uint64be(p, n);
  *p |= 192U;
  return rv;
}

c_fn size_t nghttp3_put_uvarintlen(uint64_t n) {
  if (n < 64) {
    return 1;
  }
  if (n < 16384) {
    return 2;
  }
  if (n < 1073741824) {
    return 4;
  }
  ((void)(sizeof(((n < 4611686018427387904ULL) ? 1 : 0))), __c_stmt_expr({ if (n < 4611686018427387904ULL) { } else __assert_fail("n < 4611686018427387904ULL", __FILE__, 129, __PRETTY_FUNCTION__); }));
  return 8;
}

c_fn uint64_t nghttp3_ord_stream_id(int64_t stream_id) {
  return (uint64_t)(stream_id >> 2) + 1;
}

c_tu_end convTU

end Nghttp3.Lib.Conv
