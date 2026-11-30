-- upstream-unit: brotli c/common/platform.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Brotli.Code.c.common.Platform

open C99

c_tu_begin sourceTU "platform.c"


c_typedef unsigned long size_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

#[unproved]
c_fn void * BrotliDefaultAllocFunc(void * opaque, size_t size) {
  (void)(opaque);
  return malloc(size);
}

abbrev «BrotliDefaultAllocFunc» := sourceTU_fn_BrotliDefaultAllocFunc

#[unproved]
c_fn void BrotliDefaultFreeFunc(void * opaque, void * address) {
  (void)(opaque);
  free(address);
}

abbrev «BrotliDefaultFreeFunc» := sourceTU_fn_BrotliDefaultFreeFunc

c_tu_end sourceTU

end Brotli.Code.c.common.Platform
