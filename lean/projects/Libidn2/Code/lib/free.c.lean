import C99.DSL
import Libidn2.Contract

/-! `lib/free.c` — `idn2_free` wrapper around `free(3)` from GNU libidn2 v2.3.8.
Copyright (C) 2011-2026 Simon Josefsson.
Dual-licensed under LGPLv3+ (`patches/LIBIDN2-LICENSE`) or GPLv2+ (`patches/LIBIDN2-GPL-LICENSE`). -/

namespace Libidn2.Free

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred freeable [m] := Libidn2.Spec.Freeable
c_spec_pred released [m, m'] := Libidn2.Spec.Released

c_tu_begin freeTU "lib/free.c"
c_include "config.h"
c_include_local "idn2.h"
c_include "stdlib.h"
c_proto extern void free(void *ptr);

c_fn void idn2_free(void *ptr)
  requires freeable(ptr);
  modifies ptr;
  ensures released(ptr);
{
  free(ptr);
}

c_tu_end freeTU

end Libidn2.Free
