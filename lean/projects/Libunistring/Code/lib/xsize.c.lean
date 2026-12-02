import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.Xsize

open C99

c_tu_begin sourceTU "lib/xsize.c"


c_typedef unsigned long size_t;

c_pp "extern inline size_t libunistring_xsum(size_t, size_t) __attribute__((pure));"
c_proto extern size_t libunistring_xsum(size_t size1, size_t size2);
c_pp "extern inline size_t libunistring_xsum(size_t size1, size_t size2) {"
c_pp "  if (2147483647 < (18446744073709551615UL)) {"
c_pp "    size_t sum = size1 + size2;"
c_pp "    return size1 <= sum ? sum : (18446744073709551615UL);"
c_pp "  }"
c_pp "  return size1 <= (18446744073709551615UL) - size2 ? size1 + size2 : (18446744073709551615UL);"
c_pp "}"

c_pp "extern inline size_t libunistring_xsum3(size_t, size_t, size_t) __attribute__((pure));"
c_proto extern size_t libunistring_xsum3(size_t size1, size_t size2, size_t size3);
c_pp "extern inline size_t libunistring_xsum3(size_t size1, size_t size2, size_t size3) {"
c_pp "  return libunistring_xsum(libunistring_xsum(size1, size2), size3);"
c_pp "}"

c_pp "extern inline size_t libunistring_xsum4(size_t, size_t, size_t, size_t) __attribute__((pure));"
c_proto extern size_t libunistring_xsum4(size_t size1, size_t size2, size_t size3, size_t size4);
c_pp "extern inline size_t libunistring_xsum4(size_t size1, size_t size2, size_t size3, size_t size4) {"
c_pp "  return libunistring_xsum(libunistring_xsum(libunistring_xsum(size1, size2), size3), size4);"
c_pp "}"

c_pp "extern inline size_t libunistring_xmax(size_t, size_t) __attribute__((pure));"
c_proto extern size_t libunistring_xmax(size_t size1, size_t size2);
c_pp "extern inline size_t libunistring_xmax(size_t size1, size_t size2) {"
c_pp "  return (size1 >= size2 ? size1 : size2);"
c_pp "}"

c_tu_end sourceTU

end Libunistring.Lib.Xsize
