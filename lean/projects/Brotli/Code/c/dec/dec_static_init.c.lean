import C99.DSL

/-! Brotli's decoder initialization check in the default, embedded-table build.
Copyright 2025 Google Inc. Distributed under the MIT license in `patches/BROTLI-LICENSE`. -/
namespace Brotli.DecStaticInit
open C99 Machine

c_spec_lib C99.Spec
c_tu_begin initTU "c/dec/dec_static_init.c"
c_pp "#if !defined(_WIN32) && !defined(__CYGWIN__)"
c_pp "#pragma GCC visibility push(hidden)"
c_pp "#endif"

c_fn int BrotliDecoderEnsureStaticInit(void)
  requires true;
  ensures ret == 1;
{
  return 1;
}

c_pp "#if !defined(_WIN32) && !defined(__CYGWIN__)"
c_pp "#pragma GCC visibility pop"
c_pp "#endif"
c_tu_end initTU

end Brotli.DecStaticInit
