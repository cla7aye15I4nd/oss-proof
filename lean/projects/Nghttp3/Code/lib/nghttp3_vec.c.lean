import Nghttp3.Code.lib.includes.nghttp3.«nghttp3.h»
import Nghttp3.Contract

/-! Vector length operations from nghttp3 upstream main. Copyright 2019 nghttp3
and 2017 ngtcp2 contributors, MIT license. -/

namespace Nghttp3.Vec

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred valid_vec [m] := Nghttp3.Spec.ValidVec
c_spec_pred vec_total [m] := Nghttp3.Spec.VecTotal
c_spec_pred vec_uvarint_post [m, m'] := Nghttp3.Spec.VecUvarintPost

c_tu_begin vecTU "lib/nghttp3_vec.c"
c_include "nghttp3/nghttp3.h"
c_proto int nghttp3_vec_len_uvarint(uint64_t *dest, const nghttp3_vec *vec, size_t n);

c_fn uint64_t nghttp3_vec_len(const nghttp3_vec *vec, size_t n)
  requires valid_vec(vec, n);
  ensures vec_total(vec, n, ret);
{
  size_t i;
  uint64_t res = 0;
  for (i = 0; i < n; ++i) {
    res += vec[i].len;
  }
  return res;
}

c_fn int nghttp3_vec_len_uvarint(uint64_t *dest, const nghttp3_vec *vec, size_t n)
  requires valid_vec(vec, n) && valid(dest) && disjoint_owned(dest);
  modifies dest;
  ensures vec_uvarint_post(dest, vec, n, ret);
{
  uint64_t res = 0;
  size_t len;
  size_t i;
  for (i = 0; i < n; ++i) {
    len = vec[i].len;
    if (len > ((1ULL << 62) - 1) - res) {
      return -1;
    }
    res += len;
  }
  *dest = res;
  return 0;
}
c_tu_end vecTU

end Nghttp3.Vec
