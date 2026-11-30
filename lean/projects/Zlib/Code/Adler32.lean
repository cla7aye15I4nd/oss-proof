-- reviewed-unit: zlib adler32.c
import C99.DSL.Code
import C99.DSL
import Zlib.Code.Headers

/-!
# `adler32.c` — Adler-32 Checksum

Translated from the pinned, patched zlib with `scripts/c2lean.py` (macros expanded);
the object file it compiles to is byte-identical to upstream's (`make c-equal`).
-/

namespace Zlib.Code.Adler32

open C99 Zlib.Spec

c_tu_begin adler32TU "adler32.c"

c_include_local "abi_common.h"

c_fn uLong ZEXPORT adler32_z(uLong adler, const Bytef * buf, z_size_t len) {
  unsigned long sum2;
  unsigned int n;
  sum2 = (adler >> 16) & 65535;
  adler &= 65535;
  if (len == 1) {
    adler += buf[0];
    if (adler >= 65521U)
      adler -= 65521U;
    sum2 += adler;
    if (sum2 >= 65521U)
      sum2 -= 65521U;
    return adler | (sum2 << 16);
  }
  if (buf == 0)
    return 1L;
  if (len < 16) {
    while (len.-) {
      adler += *buf++;
      sum2 += adler;
    }
    if (adler >= 65521U)
      adler -= 65521U;
    sum2 %= 65521U;
    return adler | (sum2 << 16);
  }
  while (len >= 5552) {
    len -= 5552;
    n = 5552 / 16;
    do {
      {
        adler += (buf)[0];
        sum2 += adler;
      }
      ;
      {
        adler += (buf)[0 + 1];
        sum2 += adler;
      }
      ;
      ;
      {
        adler += (buf)[0 + 2];
        sum2 += adler;
      }
      ;
      {
        adler += (buf)[0 + 2 + 1];
        sum2 += adler;
      }
      ;
      ;
      ;
      {
        adler += (buf)[0 + 4];
        sum2 += adler;
      }
      ;
      {
        adler += (buf)[0 + 4 + 1];
        sum2 += adler;
      }
      ;
      ;
      {
        adler += (buf)[0 + 4 + 2];
        sum2 += adler;
      }
      ;
      {
        adler += (buf)[0 + 4 + 2 + 1];
        sum2 += adler;
      }
      ;
      ;
      ;
      ;
      {
        adler += (buf)[8];
        sum2 += adler;
      }
      ;
      {
        adler += (buf)[8 + 1];
        sum2 += adler;
      }
      ;
      ;
      {
        adler += (buf)[8 + 2];
        sum2 += adler;
      }
      ;
      {
        adler += (buf)[8 + 2 + 1];
        sum2 += adler;
      }
      ;
      ;
      ;
      {
        adler += (buf)[8 + 4];
        sum2 += adler;
      }
      ;
      {
        adler += (buf)[8 + 4 + 1];
        sum2 += adler;
      }
      ;
      ;
      {
        adler += (buf)[8 + 4 + 2];
        sum2 += adler;
      }
      ;
      {
        adler += (buf)[8 + 4 + 2 + 1];
        sum2 += adler;
      }
      ;
      ;
      ;
      ;
      ;
      buf += 16;
    } while (.-n);
    adler %= 65521U;
    sum2 %= 65521U;
  }
  if (len) {
    while (len >= 16) {
      len -= 16;
      {
        adler += (buf)[0];
        sum2 += adler;
      }
      ;
      {
        adler += (buf)[0 + 1];
        sum2 += adler;
      }
      ;
      ;
      {
        adler += (buf)[0 + 2];
        sum2 += adler;
      }
      ;
      {
        adler += (buf)[0 + 2 + 1];
        sum2 += adler;
      }
      ;
      ;
      ;
      {
        adler += (buf)[0 + 4];
        sum2 += adler;
      }
      ;
      {
        adler += (buf)[0 + 4 + 1];
        sum2 += adler;
      }
      ;
      ;
      {
        adler += (buf)[0 + 4 + 2];
        sum2 += adler;
      }
      ;
      {
        adler += (buf)[0 + 4 + 2 + 1];
        sum2 += adler;
      }
      ;
      ;
      ;
      ;
      {
        adler += (buf)[8];
        sum2 += adler;
      }
      ;
      {
        adler += (buf)[8 + 1];
        sum2 += adler;
      }
      ;
      ;
      {
        adler += (buf)[8 + 2];
        sum2 += adler;
      }
      ;
      {
        adler += (buf)[8 + 2 + 1];
        sum2 += adler;
      }
      ;
      ;
      ;
      {
        adler += (buf)[8 + 4];
        sum2 += adler;
      }
      ;
      {
        adler += (buf)[8 + 4 + 1];
        sum2 += adler;
      }
      ;
      ;
      {
        adler += (buf)[8 + 4 + 2];
        sum2 += adler;
      }
      ;
      {
        adler += (buf)[8 + 4 + 2 + 1];
        sum2 += adler;
      }
      ;
      ;
      ;
      ;
      ;
      buf += 16;
    }
    while (len.-) {
      adler += *buf++;
      sum2 += adler;
    }
    adler %= 65521U;
    sum2 %= 65521U;
  }
  return adler | (sum2 << 16);
}

abbrev «adler32_z» := adler32TU_fn_adler32_z

c_fn uLong ZEXPORT adler32(uLong adler, const Bytef * buf, uInt len) {
  return adler32_z(adler, buf, len);
}

abbrev «adler32» := adler32TU_fn_adler32

c_fn static uLong adler32_combine_(uLong adler1, uLong adler2, z_off64_t len2) {
  unsigned long sum1;
  unsigned long sum2;
  unsigned int rem;
  if (len2 < 0)
    return 4294967295UL;
  len2 %= 65521U;
  rem = (unsigned int)len2;
  sum1 = adler1 & 65535;
  sum2 = rem * sum1;
  sum2 %= 65521U;
  sum1 += (adler2 & 65535) + 65521U - 1;
  sum2 += ((adler1 >> 16) & 65535) + ((adler2 >> 16) & 65535) + 65521U - rem;
  if (sum1 >= 65521U)
    sum1 -= 65521U;
  if (sum1 >= 65521U)
    sum1 -= 65521U;
  if (sum2 >= ((unsigned long)65521U << 1))
    sum2 -= ((unsigned long)65521U << 1);
  if (sum2 >= 65521U)
    sum2 -= 65521U;
  return sum1 | (sum2 << 16);
}

abbrev «adler32_combine_» := adler32TU_fn_adler32_combine_

c_fn uLong ZEXPORT adler32_combine(uLong adler1, uLong adler2, z_off_t len2) {
  return adler32_combine_(adler1, adler2, len2);
}

abbrev «adler32_combine» := adler32TU_fn_adler32_combine

c_fn uLong ZEXPORT adler32_combine64(uLong adler1, uLong adler2, z_off64_t len2) {
  return adler32_combine_(adler1, adler2, len2);
}

abbrev «adler32_combine64» := adler32TU_fn_adler32_combine64

c_tu_end adler32TU

end Zlib.Code.Adler32
