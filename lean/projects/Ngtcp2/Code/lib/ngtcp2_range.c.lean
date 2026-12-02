import C99.DSL
import Ngtcp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Range

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred struct_valid [tags, m] := Ngtcp2.Spec.StructValid
c_spec_pred struct_valid_out [tags, m'] := Ngtcp2.Spec.StructValid
c_spec_pred struct_writable [tags, owned, m] := Ngtcp2.Spec.StructWritable
c_spec_pred struct_mut_valid [tags, owned, m] := Ngtcp2.Spec.StructMutValid

c_tu_begin sourceTU "lib/ngtcp2_range.c"

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_struct ngtcp2_range {
  uint64_t begin;
  uint64_t end;
};

c_typedef struct ngtcp2_range ngtcp2_range;

c_proto void ngtcp2_range_init(ngtcp2_range * r, uint64_t begin, uint64_t end);

c_proto ngtcp2_range ngtcp2_range_intersect(const ngtcp2_range * a, const ngtcp2_range * b);

c_proto uint64_t ngtcp2_range_len(const ngtcp2_range * r);

c_proto int ngtcp2_range_eq(const ngtcp2_range * a, const ngtcp2_range * b);

c_proto void ngtcp2_range_cut(ngtcp2_range * left, ngtcp2_range * right, const ngtcp2_range * a, const ngtcp2_range * b);

c_proto int ngtcp2_range_not_after(const ngtcp2_range * a, const ngtcp2_range * b);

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

c_fn void ngtcp2_range_init(ngtcp2_range * r, uint64_t begin, uint64_t end) {
  *r = (ngtcp2_range){ begin, end };
}

c_fn ngtcp2_range ngtcp2_range_intersect(const ngtcp2_range * a, const ngtcp2_range * b) {
  ngtcp2_range r;
  uint64_t begin = ngtcp2_max_unsigned_long_int((a->begin), (b->begin));
  uint64_t end = ngtcp2_min_unsigned_long_int((a->end), (b->end));
  if (begin < end) {
    ngtcp2_range_init(&r, begin, end);
  } else {
    r = (ngtcp2_range){ 0, 0 };
  }
  return r;
}

c_fn uint64_t ngtcp2_range_len(const ngtcp2_range * r)
  requires struct_valid(r, lean("ngtcp2_range"));
  ensures true;
{
  return r->end - r->begin;
}

c_fn int ngtcp2_range_eq(const ngtcp2_range * a, const ngtcp2_range * b)
  requires struct_valid(a, lean("ngtcp2_range")) && struct_valid(b, lean("ngtcp2_range"));
  ensures true;
{
  return a->begin == b->begin && a->end == b->end;
}

c_fn void ngtcp2_range_cut(ngtcp2_range * left, ngtcp2_range * right, const ngtcp2_range * a, const ngtcp2_range * b) {
  *left = (ngtcp2_range){ a->begin, b->begin };
  *right = (ngtcp2_range){ b->end, a->end };
}

c_fn int ngtcp2_range_not_after(const ngtcp2_range * a, const ngtcp2_range * b)
  requires struct_valid(a, lean("ngtcp2_range")) && struct_valid(b, lean("ngtcp2_range"));
  ensures true;
{
  return a->end <= b->end;
}

c_tu_end sourceTU

end Ngtcp2.Range
