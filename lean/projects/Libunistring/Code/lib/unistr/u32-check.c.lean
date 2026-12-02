import C99.DSL
import Libunistring.Contract

/-!
# `lib/unistr/u32-check.c` — UTF-32 validation

Translated from GNU libunistring at the commit pinned in `lakefile.toml`.

Copyright (C) 2002, 2006, 2009-2026 Free Software Foundation, Inc.
Written by Bruno Haible <bruno@clisp.org>, 2002.

This file is free software.
It is dual-licensed under "the GNU LGPLv3+ or the GNU GPLv2+".
You can redistribute it and/or modify it under either
  - the terms of the GNU Lesser General Public License as published by
    the Free Software Foundation, either version 3, or (at your option)
    any later version, or
  - the terms of the GNU General Public License as published by the
    Free Software Foundation, either version 2, or (at your option)
    any later version, or
  - the same dual license "the GNU LGPLv3+ or the GNU GPLv2+".

This file is distributed in the hope that it will be useful,
but WITHOUT ANY WARRANTY; without even the implied warranty
of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the GNU
Lesser General Public License and the GNU General Public License
for more details.

You should have received a copy of the GNU Lesser General Public
License and of the GNU General Public License along with this
program. If not, see <https://www.gnu.org/licenses/>.

The accompanying `patches/LIBUNISTRING-LICENSE` and
`patches/LIBUNISTRING-GPL-LICENSE` retain the upstream license texts.
-/

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.U32Check

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred readable_u32 [m] := Libunistring.Spec.ReadableU32
c_spec_pred u32_check_result [m'] := Libunistring.Spec.U32CheckResult

c_tu_begin sourceTU "lib/unistr/u32-check.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_pp "extern const uint32_t * u32_check(const uint32_t *, size_t) __attribute__((pure));"
c_proto extern const uint32_t * u32_check(const uint32_t * s, size_t n);

c_fn const uint32_t * u32_check(const uint32_t * s, size_t n)
  requires readable_u32(s, n);
  ensures u32_check_result(s, n, ret);
{
  const uint32_t * s_end = s + n;
  while (s < s_end) {
    uint32_t c = *s;
    if (c < 55296 || (c >= 57344 && c < 1114112))
      s++;
    else
      return s;
  }
  return ((void *)0);
}

c_tu_end sourceTU

end Libunistring.U32Check
