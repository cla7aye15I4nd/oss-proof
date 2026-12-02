import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Gl.Getprogname

open C99

c_tu_begin sourceTU "gl/getprogname.c"

c_pp "const char * getprogname(void) __attribute__((pure));"
c_proto const char * getprogname(void);

c_global extern char * program_invocation_short_name;

c_fn const char * getprogname(void) {
  return program_invocation_short_name;
}

c_tu_end sourceTU

end Libidn2.Gl.Getprogname
