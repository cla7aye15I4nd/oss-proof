import Nghttp3.Code.lib.«nghttp3_range.h»

/-! Half-closed `[begin, end)` byte range arithmetic from nghttp3 upstream main.
Copyright 2019 nghttp3 and 2017 ngtcp2 contributors, MIT license. -/

namespace Nghttp3.Range

open C99 Machine

c_tu_begin rangeTU "lib/nghttp3_range.c"
c_include_local "nghttp3_range.h"
c_include_local "nghttp3_macro.h"

c_fn void nghttp3_range_init(nghttp3_range *r, uint64_t begin, uint64_t end) {
  r->begin = begin;
  r->end = end;
}

c_fn nghttp3_range nghttp3_range_intersect(const nghttp3_range *a, const nghttp3_range *b) {
  nghttp3_range r;
  uint64_t begin = a->begin < b->begin ? b->begin : a->begin;
  uint64_t end = a->end < b->end ? a->end : b->end;

  if (begin < end) {
    nghttp3_range_init(&r, begin, end);
  } else {
    r.begin = 0;
    r.end = 0;
  }

  return r;
}

c_fn uint64_t nghttp3_range_len(const nghttp3_range *r) {
  return r->end - r->begin;
}

c_fn int nghttp3_range_eq(const nghttp3_range *a, const nghttp3_range *b) {
  return a->begin == b->begin && a->end == b->end;
}

c_fn void nghttp3_range_cut(nghttp3_range *left, nghttp3_range *right,
                            const nghttp3_range *a, const nghttp3_range *b) {
  uint64_t l_begin = a->begin;
  uint64_t l_end = b->begin;
  uint64_t r_begin;
  uint64_t r_end;
  left->begin = l_begin;
  left->end = l_end;
  r_begin = b->end;
  r_end = a->end;
  right->begin = r_begin;
  right->end = r_end;
}

c_fn int nghttp3_range_not_after(const nghttp3_range *a, const nghttp3_range *b) {
  return a->end <= b->end;
}

c_tu_end rangeTU

end Nghttp3.Range
