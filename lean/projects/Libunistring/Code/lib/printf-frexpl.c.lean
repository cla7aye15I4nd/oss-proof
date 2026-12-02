import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.PrintfFrexpl

open C99

c_tu_begin sourceTU "lib/printf-frexpl.c"

c_proto extern long double libunistring_printf_frexpl(long double x, int * expptr);

c_pp "extern long double frexpl(long double, int *) __attribute__((nothrow));"
c_proto extern long double frexpl(long double __x, int * __exponent);

c_pp "extern long double ldexpl(long double, int) __attribute__((nothrow));"
c_proto extern long double ldexpl(long double __x, int __exponent);

c_typedef unsigned short fpucw_t;

c_fn long double libunistring_printf_frexpl(long double x, int * expptr) {
  fpucw_t oldcw;
  (oldcw = __c_stmt_expr({ fpucw_t _cw; __asm__("fnstcw %0" : "=m"(*&_cw) : ); _cw; }), __c_stmt_expr({ fpucw_t _ncw = ((oldcw & ~768) | 768); __asm__("fldcw %0" :  : "m"(*&_ncw)); }));
  int exponent;
  x = frexpl(x, &exponent);
  x = x + x;
  exponent -= 1;
  if (exponent < (-16381) - 1) {
    x = ldexpl(x, exponent - ((-16381) - 1));
    exponent = (-16381) - 1;
  }
  __c_stmt_expr({ fpucw_t _ncw = (oldcw); __asm__("fldcw %0" :  : "m"(*&_ncw)); });
  *expptr = exponent;
  return x;
}

c_tu_end sourceTU

end Libunistring.Lib.PrintfFrexpl
