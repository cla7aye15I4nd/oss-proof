import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.Mbszero

open C99

c_tu_begin sourceTU "lib/mbszero.c"

c_typedef struct {
  int __count;
  union {
    unsigned int __wch;
    char __wchb[4];
  } __value;
} __mbstate_t;

c_typedef __mbstate_t mbstate_t;

c_pp "extern inline void libunistring_mbszero(mbstate_t *) __attribute__((nonnull(1)));"
c_proto extern void libunistring_mbszero(mbstate_t * ps);
c_pp "extern inline void libunistring_mbszero(mbstate_t * ps) {"
c_pp "  __builtin_memset(ps, 0, (sizeof(mbstate_t)));"
c_pp "}"

c_tu_end sourceTU

end Libunistring.Lib.Mbszero
