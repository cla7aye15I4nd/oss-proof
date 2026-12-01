import Nghttp3.Code.lib.includes.nghttp3.«nghttp3.h»

/-! Internal range structure from nghttp3 upstream main (`lib/nghttp3_range.h`).
Copyright 2019 nghttp3 and 2017 ngtcp2 contributors, MIT license. -/

namespace Nghttp3.Range

open C99

c_header_begin rangeABI "lib/nghttp3_range.h"
c_include "nghttp3/nghttp3.h"

c_typedef struct nghttp3_range {
  uint64_t begin;
  uint64_t end;
} nghttp3_range;

c_proto void nghttp3_range_init(nghttp3_range *r, uint64_t begin, uint64_t end);
c_proto nghttp3_range nghttp3_range_intersect(const nghttp3_range *a, const nghttp3_range *b);
c_proto uint64_t nghttp3_range_len(const nghttp3_range *r);
c_proto int nghttp3_range_eq(const nghttp3_range *a, const nghttp3_range *b);
c_proto void nghttp3_range_cut(nghttp3_range *left, nghttp3_range *right, const nghttp3_range *a, const nghttp3_range *b);
c_proto int nghttp3_range_not_after(const nghttp3_range *a, const nghttp3_range *b);

c_header_end rangeABI

end Nghttp3.Range
