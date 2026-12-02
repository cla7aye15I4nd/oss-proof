import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.PrintfFrexp

open C99

c_tu_begin sourceTU "lib/printf-frexp.c"

c_proto extern double libunistring_printf_frexp(double x, int * expptr);

c_pp "extern double frexp(double, int *) __attribute__((nothrow));"
c_proto extern double frexp(double __x, int * __exponent);

c_pp "extern double ldexp(double, int) __attribute__((nothrow));"
c_proto extern double ldexp(double __x, int __exponent);

c_fn double libunistring_printf_frexp(double x, int * expptr) {
  ;
  int exponent;
  x = frexp(x, &exponent);
  x = x + x;
  exponent -= 1;
  if (exponent < (-1021) - 1) {
    x = ldexp(x, exponent - ((-1021) - 1));
    exponent = (-1021) - 1;
  }
  ;
  *expptr = exponent;
  return x;
}

c_tu_end sourceTU

end Libunistring.Lib.PrintfFrexp
