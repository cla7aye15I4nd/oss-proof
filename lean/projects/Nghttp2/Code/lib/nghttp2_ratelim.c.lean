import C99.DSL
import Nghttp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Ratelim

open C99

c_spec_lib C99.Spec
c_spec_pred struct_cell [tags, owned, m] := Nghttp2.Spec.StructCell
c_spec_pred field_init [tags, m] := Nghttp2.Spec.FieldInit
c_spec_pred field_init_post [tags, m'] := Nghttp2.Spec.FieldInit
c_spec_pred field_eq [tags, m'] := Nghttp2.Spec.FieldEq

c_tu_begin ratelimTU "lib/nghttp2_ratelim.c"


c_typedef unsigned long size_t;

c_typedef signed char __int8_t;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int8_t int8_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_struct nghttp2_ratelim {
  uint64_t burst;
  uint64_t rate;
  uint64_t val;
  uint64_t tstamp;
};

c_typedef struct nghttp2_ratelim nghttp2_ratelim;

c_proto void nghttp2_ratelim_init(nghttp2_ratelim * rl, uint64_t burst, uint64_t rate);

c_proto void nghttp2_ratelim_update(nghttp2_ratelim * rl, uint64_t tstamp);

c_proto int nghttp2_ratelim_drain(nghttp2_ratelim * rl, uint64_t n);

c_fn static inline int8_t nghttp2_max_int8(int8_t a, int8_t b) {
  return a < b ? b : a;
}

c_fn static inline int16_t nghttp2_max_int16(int16_t a, int16_t b) {
  return a < b ? b : a;
}

c_fn static inline int32_t nghttp2_max_int32(int32_t a, int32_t b) {
  return a < b ? b : a;
}

c_fn static inline int64_t nghttp2_max_int64(int64_t a, int64_t b) {
  return a < b ? b : a;
}

c_fn static inline uint8_t nghttp2_max_uint8(uint8_t a, uint8_t b) {
  return a < b ? b : a;
}

c_fn static inline uint16_t nghttp2_max_uint16(uint16_t a, uint16_t b) {
  return a < b ? b : a;
}

c_fn static inline uint32_t nghttp2_max_uint32(uint32_t a, uint32_t b) {
  return a < b ? b : a;
}

c_fn static inline uint64_t nghttp2_max_uint64(uint64_t a, uint64_t b) {
  return a < b ? b : a;
}

c_fn static inline size_t nghttp2_max_size(size_t a, size_t b) {
  return a < b ? b : a;
}

c_fn static inline int8_t nghttp2_min_int8(int8_t a, int8_t b) {
  return a < b ? a : b;
}

c_fn static inline int16_t nghttp2_min_int16(int16_t a, int16_t b) {
  return a < b ? a : b;
}

c_fn static inline int32_t nghttp2_min_int32(int32_t a, int32_t b) {
  return a < b ? a : b;
}

c_fn static inline int64_t nghttp2_min_int64(int64_t a, int64_t b) {
  return a < b ? a : b;
}

c_fn static inline uint8_t nghttp2_min_uint8(uint8_t a, uint8_t b) {
  return a < b ? a : b;
}

c_fn static inline uint16_t nghttp2_min_uint16(uint16_t a, uint16_t b) {
  return a < b ? a : b;
}

c_fn static inline uint32_t nghttp2_min_uint32(uint32_t a, uint32_t b) {
  return a < b ? a : b;
}

c_fn static inline uint64_t nghttp2_min_uint64(uint64_t a, uint64_t b) {
  return a < b ? a : b;
}

c_fn static inline size_t nghttp2_min_size(size_t a, size_t b) {
  return a < b ? a : b;
}

c_global extern const uint8_t nghttp2_downcase_tbl[];

c_fn static inline uint8_t nghttp2_downcase_byte(uint8_t c) {
  return nghttp2_downcase_tbl[c];
}

c_fn void nghttp2_ratelim_init(nghttp2_ratelim * rl, uint64_t burst, uint64_t rate) {
  *rl = (nghttp2_ratelim){ burst, rate, burst, 0 };
}

c_fn void nghttp2_ratelim_update(nghttp2_ratelim * rl, uint64_t tstamp)
  requires struct_cell(rl, lean("nghttp2_ratelim")) &&
           field_init(rl, lean("nghttp2_ratelim"), lean("burst")) &&
           field_init(rl, lean("nghttp2_ratelim"), lean("rate")) &&
           field_init(rl, lean("nghttp2_ratelim"), lean("val")) &&
           field_init(rl, lean("nghttp2_ratelim"), lean("tstamp"));
  modifies rl;
  ensures field_eq(rl, lean("nghttp2_ratelim"), lean("tstamp"), lean(Machine.Val.int .u64 tstamp.toBitVec)) &&
          field_init_post(rl, lean("nghttp2_ratelim"), lean("val"));
{
  uint64_t d;
  uint64_t gain;
  if (tstamp == rl->tstamp) {
    return;
  }
  if (tstamp > rl->tstamp) {
    d = tstamp - rl->tstamp;
  } else {
    d = 1;
  }
  rl->tstamp = tstamp;
  if ((18446744073709551615UL) / d < rl->rate) {
    rl->val = rl->burst;
    return;
  }
  gain = rl->rate * d;
  if ((18446744073709551615UL) - gain < rl->val) {
    rl->val = rl->burst;
    return;
  }
  rl->val += gain;
  rl->val = nghttp2_min_uint64(rl->val, rl->burst);
}

c_fn int nghttp2_ratelim_drain(nghttp2_ratelim * rl, uint64_t n)
  requires struct_cell(rl, lean("nghttp2_ratelim")) &&
           field_init(rl, lean("nghttp2_ratelim"), lean("val"));
  modifies rl;
  ensures (ret == 0 || ret == -1) &&
          field_init_post(rl, lean("nghttp2_ratelim"), lean("val"));
{
  if (rl->val < n) {
    return -1;
  }
  rl->val -= n;
  return 0;
}

c_tu_end ratelimTU

end Nghttp2.Lib.Ratelim
