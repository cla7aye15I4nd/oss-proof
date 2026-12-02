import C99.DSL
import Ngtcp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Conv

open C99 Machine

c_spec_lib C99.Spec

c_tu_begin sourceTU "lib/ngtcp2_conv.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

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

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_proto const uint8_t * ngtcp2_get_uint64be(uint64_t * dest, const uint8_t * p);

c_proto const uint8_t * ngtcp2_get_uint32be(uint32_t * dest, const uint8_t * p);

c_proto const uint8_t * ngtcp2_get_uint24be(uint32_t * dest, const uint8_t * p);

c_proto const uint8_t * ngtcp2_get_uint16be(uint16_t * dest, const uint8_t * p);

c_proto const uint8_t * ngtcp2_get_uint16(uint16_t * dest, const uint8_t * p);

c_proto const uint8_t * ngtcp2_get_uvarint(uint64_t * dest, const uint8_t * p);

c_fn static inline const uint8_t * ngtcp2_get_varint(int64_t * dest, const uint8_t * p) {
  uint64_t n;
  p = ngtcp2_get_uvarint(&n, p);
  *dest = (int64_t)n;
  return p;
}

c_proto int64_t ngtcp2_get_pkt_num(const uint8_t * p, size_t pkt_numlen);

c_proto uint8_t * ngtcp2_put_uint64be(uint8_t * p, uint64_t n);

c_proto uint8_t * ngtcp2_put_uint32be(uint8_t * p, uint32_t n);

c_proto uint8_t * ngtcp2_put_uint24be(uint8_t * p, uint32_t n);

c_proto uint8_t * ngtcp2_put_uint16be(uint8_t * p, uint16_t n);

c_proto uint8_t * ngtcp2_put_uint16(uint8_t * p, uint16_t n);

c_proto uint8_t * ngtcp2_put_uvarint(uint8_t * p, uint64_t n);

c_proto uint8_t * ngtcp2_put_uvarint30(uint8_t * p, uint32_t n);

c_proto uint8_t * ngtcp2_put_pkt_num(uint8_t * p, int64_t pkt_num, size_t len);

c_proto size_t ngtcp2_get_uvarintlen(const uint8_t * p);

c_proto size_t ngtcp2_put_uvarintlen(uint64_t n);

c_proto uint64_t ngtcp2_ord_stream_id(int64_t stream_id);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto void * ngtcp2_cpymem(void * dest, const void * src, size_t n);

c_pp "void ngtcp2_unreachable_fail(const char *, int, const char *) __attribute__((noreturn));"
c_proto void ngtcp2_unreachable_fail(const char * file, int line, const char * func);

c_fn const uint8_t * ngtcp2_get_uint64be(uint64_t * dest, const uint8_t * p) {
  memcpy(dest, p, (sizeof((*dest))));
  *dest = __bswap_64(*dest);
  return p + (sizeof((*dest)));
}

c_fn const uint8_t * ngtcp2_get_uint32be(uint32_t * dest, const uint8_t * p) {
  memcpy(dest, p, (sizeof((*dest))));
  *dest = __bswap_32(*dest);
  return p + (sizeof((*dest)));
}

c_fn const uint8_t * ngtcp2_get_uint24be(uint32_t * dest, const uint8_t * p) {
  *dest = 0;
  memcpy(((uint8_t *)dest) + 1, p, 3);
  *dest = __bswap_32(*dest);
  return p + 3;
}

c_fn const uint8_t * ngtcp2_get_uint16be(uint16_t * dest, const uint8_t * p) {
  memcpy(dest, p, (sizeof((*dest))));
  *dest = __bswap_16(*dest);
  return p + (sizeof((*dest)));
}

c_fn const uint8_t * ngtcp2_get_uint16(uint16_t * dest, const uint8_t * p) {
  memcpy(dest, p, (sizeof((*dest))));
  return p + (sizeof((*dest)));
}

c_fn const uint8_t * ngtcp2_get_uvarint(uint64_t * dest, const uint8_t * p) {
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
    ngtcp2_unreachable_fail("ngtcp2_conv.c", 96, __func__);
  }
}

c_fn int64_t ngtcp2_get_pkt_num(const uint8_t * p, size_t pkt_numlen) {
  uint32_t l;
  uint16_t s;
  switch (pkt_numlen) {
  case 1:
    return *p;
  case 2:
    ngtcp2_get_uint16be(&s, p);
  return (int64_t)s;
  case 3:
    ngtcp2_get_uint24be(&l, p);
  return (int64_t)l;
  case 4:
    ngtcp2_get_uint32be(&l, p);
  return (int64_t)l;
  default:
    ngtcp2_unreachable_fail("ngtcp2_conv.c", 117, __func__);
  }
}

c_fn uint8_t * ngtcp2_put_uint64be(uint8_t * p, uint64_t n) {
  n = __bswap_64(n);
  return ngtcp2_cpymem(p, (const uint8_t *)&n, (sizeof((n))));
}

c_fn uint8_t * ngtcp2_put_uint32be(uint8_t * p, uint32_t n) {
  n = __bswap_32(n);
  return ngtcp2_cpymem(p, (const uint8_t *)&n, (sizeof((n))));
}

c_fn uint8_t * ngtcp2_put_uint24be(uint8_t * p, uint32_t n) {
  n = __bswap_32(n);
  return ngtcp2_cpymem(p, ((const uint8_t *)&n) + 1, 3);
}

c_fn uint8_t * ngtcp2_put_uint16be(uint8_t * p, uint16_t n) {
  n = __bswap_16(n);
  return ngtcp2_cpymem(p, (const uint8_t *)&n, (sizeof((n))));
}

c_fn uint8_t * ngtcp2_put_uint16(uint8_t * p, uint16_t n) {
  return ngtcp2_cpymem(p, (const uint8_t *)&n, (sizeof((n))));
}

c_fn uint8_t * ngtcp2_put_uvarint(uint8_t * p, uint64_t n) {
  uint8_t * rv;
  if (n < 64) {
    *p++ = (uint8_t)n;
    return p;
  }
  if (n < 16384) {
    rv = ngtcp2_put_uint16be(p, (uint16_t)n);
    *p |= 64U;
    return rv;
  }
  if (n < 1073741824) {
    rv = ngtcp2_put_uint32be(p, (uint32_t)n);
    *p |= 128U;
    return rv;
  }
  ((void)(sizeof(((n < 4611686018427387904ULL) ? 1 : 0))), __c_stmt_expr({ if (n < 4611686018427387904ULL) { } else __assert_fail("n < 4611686018427387904ULL", __FILE__, 161, __PRETTY_FUNCTION__); }));
  rv = ngtcp2_put_uint64be(p, n);
  *p |= 192U;
  return rv;
}

c_fn uint8_t * ngtcp2_put_uvarint30(uint8_t * p, uint32_t n) {
  uint8_t * rv;
  ((void)(sizeof(((n < 1073741824) ? 1 : 0))), __c_stmt_expr({ if (n < 1073741824) { } else __assert_fail("n < 1073741824", __FILE__, 170, __PRETTY_FUNCTION__); }));
  rv = ngtcp2_put_uint32be(p, n);
  *p |= 128U;
  return rv;
}

c_fn uint8_t * ngtcp2_put_pkt_num(uint8_t * p, int64_t pkt_num, size_t len) {
  switch (len) {
  case 1:
    *p++ = (uint8_t)pkt_num;
  return p;
  case 2:
    return ngtcp2_put_uint16be(p, (uint16_t)pkt_num);
  case 3:
    return ngtcp2_put_uint24be(p, (uint32_t)pkt_num);
  case 4:
    return ngtcp2_put_uint32be(p, (uint32_t)pkt_num);
  default:
    ngtcp2_unreachable_fail("ngtcp2_conv.c", 190, __func__);
  }
}

c_fn size_t ngtcp2_get_uvarintlen(const uint8_t * p)
  requires readable(p, 1);
  ensures true;
{
  return (size_t)(1U << (*p >> 6));
}

c_fn size_t ngtcp2_put_uvarintlen(uint64_t n) {
  if (n < 64) {
    return 1;
  }
  if (n < 16384) {
    return 2;
  }
  if (n < 1073741824) {
    return 4;
  }
  ((void)(sizeof(((n < 4611686018427387904ULL) ? 1 : 0))), __c_stmt_expr({ if (n < 4611686018427387904ULL) { } else __assert_fail("n < 4611686018427387904ULL", __FILE__, 208, __PRETTY_FUNCTION__); }));
  return 8;
}

c_fn uint64_t ngtcp2_ord_stream_id(int64_t stream_id)
  requires true;
  ensures true;
{
  return (uint64_t)(stream_id >> 2) + 1;
}

c_tu_end sourceTU

end Ngtcp2.Conv
