import C99.DSL

/-! Encoder initialization in the embedded-table build. See `patches/BROTLI-LICENSE`. -/
namespace Brotli.EncStaticInit
open C99

c_tu_begin initTU "c/enc/enc_static_init.c"
c_pp "#if !defined(_WIN32) && !defined(__CYGWIN__)"
c_pp "#pragma GCC visibility push(hidden)"
c_pp "#endif"
c_fn int BrotliEncoderEnsureStaticInit(void) {
  return 1;
}
c_pp "#if !defined(_WIN32) && !defined(__CYGWIN__)"
c_pp "#pragma GCC visibility pop"
c_pp "#endif"
c_tu_end initTU

end Brotli.EncStaticInit
