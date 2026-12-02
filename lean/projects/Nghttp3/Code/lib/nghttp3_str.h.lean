import Nghttp3.Code.lib.includes.nghttp3.«nghttp3.h»

/-! Internal byte-copy and ASCII-lowercasing declarations from nghttp3 upstream main (`lib/nghttp3_str.h`).
Copyright 2019 nghttp3, 2017 ngtcp2, and 2012 nghttp2 contributors, MIT license. -/

namespace Nghttp3.Str

open C99

c_header_begin strABI "lib/nghttp3_str.h"
c_include "nghttp3/nghttp3.h"

c_proto uint8_t *nghttp3_cpymem(uint8_t *dest, const uint8_t *src, size_t n);
c_proto void nghttp3_downcase(uint8_t *s, size_t len);

c_header_end strABI

end Nghttp3.Str
