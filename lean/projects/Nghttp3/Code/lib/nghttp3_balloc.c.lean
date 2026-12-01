import C99.DSL

/-! The pool alignment expression from lib/nghttp3_balloc.c in upstream main.
Copyright 2022 nghttp3 and ngtcp2 contributors, MIT license. -/

namespace Nghttp3.Pool

open C99

c_typedef unsigned long uintptr_t;
c_typedef unsigned char uint8_t;
c_typedef struct nghttp3_memblock_hd nghttp3_memblock_hd;

c_expression payloadExpr :=
  (uint8_t *)(((uintptr_t)p + (sizeof(nghttp3_memblock_hd)) + 0xFU) & ~(uintptr_t)0xFU)

end Nghttp3.Pool
