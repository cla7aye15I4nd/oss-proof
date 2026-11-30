-- upstream-unit: libidn2 lib/free.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Code.lib.Free

open C99

c_tu_begin sourceTU "free.c"

c_proto extern void free(void * arg0);

c_pp "extern void free(void *) __attribute__((nothrow));"

#[unproved]
c_fn void idn2_free(void * ptr) {
  free(ptr);
}

abbrev «idn2_free» := sourceTU_fn_idn2_free

c_tu_end sourceTU

end Libidn2.Code.lib.Free
