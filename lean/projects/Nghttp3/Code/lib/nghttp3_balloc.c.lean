import C99.DSL

/-! The pool alignment expression from lib/nghttp3_balloc.c in upstream main.
Copyright 2022 nghttp3 and ngtcp2 contributors, MIT license. -/

namespace Nghttp3.Pool

open C99

c_typedef unsigned long uintptr_t;
c_typedef unsigned char uint8_t;
c_typedef struct nghttp3_memblock_hd nghttp3_memblock_hd;

/- The target round trip uses the allocation containing p. Its caller must supply room
for the header, padding and payload, and establish that computing the address cannot wrap. -/
c_expression payloadExpr :=
  unsafe[lp64_ptr_roundtrip] {
    (uint8_t *)(((uintptr_t)p + (sizeof(nghttp3_memblock_hd)) + 0xFU) & ~(uintptr_t)0xFU)
  }

end Nghttp3.Pool
