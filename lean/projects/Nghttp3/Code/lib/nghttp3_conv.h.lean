import Nghttp3.Code.lib.includes.nghttp3.«nghttp3.h»

/-! Internal byte-order and varint conversion declarations from nghttp3 upstream main (`lib/nghttp3_conv.h`).
Copyright 2019 nghttp3 and 2017 ngtcp2 contributors, MIT license. -/

namespace Nghttp3.Conv

open C99

c_header_begin convABI "lib/nghttp3_conv.h"
c_include "nghttp3/nghttp3.h"

c_proto uint8_t *nghttp3_put_uint64be(uint8_t *p, uint64_t n);
c_proto uint8_t *nghttp3_put_uint32be(uint8_t *p, uint32_t n);
c_proto uint8_t *nghttp3_put_uint16be(uint8_t *p, uint16_t n);
c_proto uint64_t nghttp3_ord_stream_id(int64_t stream_id);

c_header_end convABI

end Nghttp3.Conv
