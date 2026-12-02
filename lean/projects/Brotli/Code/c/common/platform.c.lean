import C99.DSL
import Brotli.Contract

/-! Default allocator callbacks from Brotli. Copyright 2016 Google Inc.
Distributed under the MIT license in `patches/BROTLI-LICENSE`. -/

namespace Brotli.Platform
open C99 Machine

c_spec_lib C99.Spec
c_spec_pred allocated [m, m'] := Brotli.Spec.Allocation
c_spec_pred freeable [m] := Brotli.Spec.Freeable
c_spec_pred released [m, m'] := Brotli.Spec.Released

c_typedef unsigned long size_t;
c_tu_begin platformTU "c/common/platform.c"
c_include "stdlib.h"
c_proto extern void *malloc(size_t size);
c_proto extern void free(void *address);

c_fn void *BrotliDefaultAllocFunc(void *opaque, size_t size)
  requires true;
  ensures allocated(size, ret);
{
  (void)opaque;
  return malloc(size);
}

c_fn void BrotliDefaultFreeFunc(void *opaque, void *address)
  requires freeable(address);
  modifies address;
  ensures released(address);
{
  (void)opaque;
  free(address);
}
c_tu_end platformTU

end Brotli.Platform
