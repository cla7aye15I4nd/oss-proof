import C99.DSL
import Example.Contract

/-!
# `bytes.c` — Worked Example Translation Unit (`Example.Code.«bytes.c»`)

The reference file is `upstream/bytes.c`; `C99.EmitC.emitTU bytesTU` prints C that compiles
to the same object file. Contracts use the project-agnostic vocabulary `C99.Spec`
(`c_spec_lib`) plus one functional predicate, `Example.Spec.Filled`. The example has no
client-visible state, so the contract view type is the default, `Unit`.
-/

namespace Example.Bytes

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred filled [m'] := Example.Spec.Filled

c_tu_begin bytesTU "bytes.c"

c_fn unsigned max_u(unsigned a, unsigned b)
  requires true;
  ensures  ret >= a && ret >= b && (ret == a || ret == b);
{
  return a > b ? a : b;
}

c_fn void fill(unsigned char *dst, unsigned long n, unsigned char v)
  requires n == 0 || writable(dst, n);
  modifies dst;
  ensures  n == 0 || filled(dst, n, v);
{
  unsigned long i;
  for (i = 0; i < n; i++)
    dst[i] = v;
}

c_tu_end bytesTU

end Example.Bytes
