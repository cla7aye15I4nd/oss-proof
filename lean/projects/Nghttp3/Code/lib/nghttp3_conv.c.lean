import Nghttp3.Code.lib.«nghttp3_conv.h»
import Nghttp3.Code.lib.«nghttp3_str.h»
import Nghttp3.Contract

/-! Variable-length integer and big-endian byte-order conversions from nghttp3 upstream main (`lib/nghttp3_conv.c`).
Copyright 2019 nghttp3 and 2017 ngtcp2 contributors, MIT license. -/

namespace Nghttp3.Conv

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred get_uvarintlen_pre [m] := Nghttp3.Spec.GetUvarintLenPre
c_spec_pred get_uvarintlen_post [m] := Nghttp3.Spec.GetUvarintLenPost
c_spec_pred get_uvarint_pre [tags, owned, m] := Nghttp3.Spec.GetUvarintPre
c_spec_pred get_uvarint_post [m, m'] := Nghttp3.Spec.GetUvarintPost
c_spec_pred get_varint_pre [tags, owned, m] := Nghttp3.Spec.GetVarintPre
c_spec_pred get_varint_post [m, m'] := Nghttp3.Spec.GetVarintPost
c_spec_pred put_uvarintlen_pre [] := Nghttp3.Spec.PutUvarintLenPre
c_spec_pred put_uvarintlen_post [] := Nghttp3.Spec.PutUvarintLenPost
c_spec_pred put_uvarint_pre [owned, m] := Nghttp3.Spec.PutUvarintPre
c_spec_pred put_uvarint_post [m'] := Nghttp3.Spec.PutUvarintPost
c_spec_pred ptr_add_val [] := Nghttp3.Spec.PtrAddVal

c_macro bswap16(x) := (uint16_t)((((x) >> 8) & 0xFFU) | (((x) & 0xFFU) << 8))
c_macro bswap32(x) := ((((x) & 0xFF000000U) >> 24) | (((x) & 0x00FF0000U) >> 8) | (((x) & 0x0000FF00U) << 8) | (((x) & 0x000000FFU) << 24))
c_macro bswap64(x) := ((((x) & 0xFF00000000000000ULL) >> 56) | (((x) & 0x00FF000000000000ULL) >> 40) | (((x) & 0x0000FF0000000000ULL) >> 24) | (((x) & 0x000000FF00000000ULL) >> 8) | (((x) & 0x00000000FF000000ULL) << 8) | (((x) & 0x0000000000FF0000ULL) << 24) | (((x) & 0x000000000000FF00ULL) << 40) | (((x) & 0x00000000000000FFULL) << 56))

c_tu_begin convTU "lib/nghttp3_conv.c"
c_include_local "nghttp3_conv.h"
c_include "string.h"
c_include "assert.h"
c_include_local "nghttp3_str.h"
c_include_local "nghttp3_unreachable.h"

c_fn const uint8_t *nghttp3_get_uvarint(uint64_t *dest, const uint8_t *p)
  requires get_uvarint_pre(dest, p);
  modifies dest;
  ensures get_uvarint_post(dest, p, ret);
{
  uint16_t n16;
  uint32_t n32;
  uint64_t n64;

  switch (*p >> 6) {
  case 0:
    *dest = *p++;
    return p;
  case 1:
    memcpy(&n16, p, 2);
    n16 = bswap16(n16);
    n16 &= 0x3FFFU;
    *dest = n16;

    return p + 2;
  case 2:
    memcpy(&n32, p, 4);
    n32 = bswap32(n32);
    n32 &= 0x3FFFFFFFU;
    *dest = n32;

    return p + 4;
  case 3:
    memcpy(&n64, p, 8);
    n64 = bswap64(n64);
    n64 &= 0x3FFFFFFFFFFFFFFFU;
    *dest = n64;

    return p + 8;
  default:
    nghttp3_unreachable_fail("nghttp3_conv.c", 65, __func__);
  }
}

c_fn size_t nghttp3_get_uvarintlen(const uint8_t *p)
  requires get_uvarintlen_pre(p);
  ensures get_uvarintlen_post(p, ret);
{
  return (size_t)(1U << (*p >> 6));
}

c_fn const uint8_t *nghttp3_get_varint(int64_t *dest, const uint8_t *p)
  requires get_varint_pre(dest, p);
  modifies dest;
  ensures get_varint_post(dest, p, ret);
{
  uint64_t n;

  p = nghttp3_get_uvarint(&n, p);
  *dest = (int64_t)n;

  return p;
}

c_fn uint8_t *nghttp3_put_uint64be(uint8_t *p, uint64_t n)
  requires writable(p, 8) && disjoint_owned(p);
  modifies p;
  ensures ptr_add_val(p, 8, ret) && readable(p, 8);
{
  n = bswap64(n);
  return nghttp3_cpymem(p, (const uint8_t *)&n, sizeof(n));
}

c_fn uint8_t *nghttp3_put_uint32be(uint8_t *p, uint32_t n)
  requires writable(p, 4) && disjoint_owned(p);
  modifies p;
  ensures ptr_add_val(p, 4, ret) && readable(p, 4);
{
  n = bswap32(n);
  return nghttp3_cpymem(p, (const uint8_t *)&n, sizeof(n));
}

c_fn uint8_t *nghttp3_put_uint16be(uint8_t *p, uint16_t n)
  requires writable(p, 2) && disjoint_owned(p);
  modifies p;
  ensures ptr_add_val(p, 2, ret) && readable(p, 2);
{
  n = bswap16(n);
  return nghttp3_cpymem(p, (const uint8_t *)&n, sizeof(n));
}

c_fn uint8_t *nghttp3_put_uvarint(uint8_t *p, uint64_t n)
  requires put_uvarint_pre(p, n);
  modifies p;
  ensures put_uvarint_post(p, n, ret);
{
  uint8_t *rv;
  if (n < 64) {
    *p++ = (uint8_t)n;
    return p;
  }
  if (n < 16384) {
    rv = nghttp3_put_uint16be(p, (uint16_t)n);
    *p |= 0x40U;
    return rv;
  }
  if (n < 1073741824) {
    rv = nghttp3_put_uint32be(p, (uint32_t)n);
    *p |= 0x80U;
    return rv;
  }
  if (!(n < 4611686018427387904ULL)) {
    __assert_fail("n < 4611686018427387904ULL", __FILE__, 113, __PRETTY_FUNCTION__);
  }
  rv = nghttp3_put_uint64be(p, n);
  *p |= 0xC0U;
  return rv;
}

c_fn size_t nghttp3_put_uvarintlen(uint64_t n)
  requires put_uvarintlen_pre(n);
  ensures put_uvarintlen_post(n, ret);
{
  if (n < 64) {
    return 1;
  }
  if (n < 16384) {
    return 2;
  }
  if (n < 1073741824) {
    return 4;
  }
  if (!(n < 4611686018427387904ULL)) {
    __assert_fail("n < 4611686018427387904ULL", __FILE__, 129, __PRETTY_FUNCTION__);
  }
  return 8;
}

c_fn uint64_t nghttp3_ord_stream_id(int64_t stream_id)
  requires true;
  ensures true;
{
  return (uint64_t)(stream_id >> 2) + 1;
}

c_tu_end convTU

end Nghttp3.Conv
