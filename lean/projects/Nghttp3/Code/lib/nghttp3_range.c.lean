import Nghttp3.Code.lib.«nghttp3_range.h»
import Nghttp3.Contract

/-! Half-closed `[begin, end)` byte range arithmetic from nghttp3 upstream main.
Copyright 2019 nghttp3 and 2017 ngtcp2 contributors, MIT license. -/

namespace Nghttp3.Range

open C99 Machine

c_spec_lib C99.Spec

c_tu_begin rangeTU "lib/nghttp3_range.c"
c_include_local "nghttp3_range.h"
c_include_local "nghttp3_macro.h"

c_fn void nghttp3_range_init(nghttp3_range *r, uint64_t begin, uint64_t end)
  requires valid(r) && disjoint_owned(r);
  modifies r;
  ensures initialized(r->begin) && r->begin == begin && initialized(r->end) && r->end == end;
{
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

c_fn uint64_t nghttp3_range_len(const nghttp3_range *r)
  requires initialized(r->begin) && initialized(r->end);
  ensures r->begin > r->end || ret == r->end - r->begin;
{
  return r->end - r->begin;
}

c_fn int nghttp3_range_eq(const nghttp3_range *a, const nghttp3_range *b)
  requires initialized(a->begin) && initialized(a->end) && initialized(b->begin) && initialized(b->end);
  ensures ret == ((a->begin == b->begin && a->end == b->end) ? 1 : 0);
{
  return a->begin == b->begin && a->end == b->end;
}

c_fn void nghttp3_range_cut(nghttp3_range *left, nghttp3_range *right,
                            const nghttp3_range *a, const nghttp3_range *b)
  requires valid(left) && valid(right) && disjoint_owned(left, right);
  requires initialized(a->begin) && initialized(a->end) && initialized(b->begin) && initialized(b->end);
  requires lean(Nghttp3.Spec.SeparatedSlices left 16 right 16 ∧ Nghttp3.Spec.SeparatedSlices left 16 a 16 ∧ Nghttp3.Spec.SeparatedSlices left 16 b 16);
  modifies left, right;
  ensures lean(C99.Spec.readField? tags m' left "nghttp3_range" "begin" = C99.Spec.readField? tags m a "nghttp3_range" "begin" ∧ C99.Spec.readField? tags m' left "nghttp3_range" "end" = C99.Spec.readField? tags m b "nghttp3_range" "begin" ∧ C99.Spec.readField? tags m' right "nghttp3_range" "begin" = C99.Spec.readField? tags m b "nghttp3_range" "end" ∧ C99.Spec.readField? tags m' right "nghttp3_range" "end" = C99.Spec.readField? tags m a "nghttp3_range" "end");
{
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

c_fn int nghttp3_range_not_after(const nghttp3_range *a, const nghttp3_range *b)
  requires initialized(a->end) && initialized(b->end);
  ensures ret == ((a->end <= b->end) ? 1 : 0);
{
  return a->end <= b->end;
}

c_tu_end rangeTU

end Nghttp3.Range
