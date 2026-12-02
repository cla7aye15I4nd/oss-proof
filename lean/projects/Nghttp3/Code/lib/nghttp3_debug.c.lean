import Nghttp3.Code.lib.includes.nghttp3.«nghttp3.h»
import Nghttp3.Contract

/-! Release implementation from nghttp3 upstream main (1.19.90), with DEBUGBUILD unset.
Copyright 2019 nghttp3 contributors and 2016 nghttp2 contributors, MIT license. -/

namespace Nghttp3.Debug

open C99 Machine

c_spec_lib C99.Spec

c_tu_begin debugTU "lib/nghttp3_debug.c"
c_include "nghttp3/nghttp3.h"

c_fn void nghttp3_set_debug_vprintf_callback(nghttp3_debug_vprintf_callback debug_vprintf_callback)
  requires true;
  ensures true;
{
  (void)debug_vprintf_callback;
}

c_tu_end debugTU

end Nghttp3.Debug
