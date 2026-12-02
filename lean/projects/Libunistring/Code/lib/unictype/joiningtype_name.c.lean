import C99.DSL
import Libunistring.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.JoiningtypeName

open C99 Machine

c_spec_lib C99.Spec

c_tu_begin sourceTU "lib/unictype/joiningtype_name.c"

c_pp "extern const char * uc_joining_type_name(int) __attribute__((const));"
c_proto extern const char * uc_joining_type_name(int joining_type);

c_global static const char u_joining_type_name[6][2] = { "U", "T", "C", "L", "R", "D" };

c_fn const char * uc_joining_type_name(int joining_type)
  requires true;
  ensures opt_cstring(ret);
{
  if (joining_type >= 0 && joining_type < (sizeof((u_joining_type_name))) / (sizeof((u_joining_type_name[0]))))
    return u_joining_type_name[joining_type];
  return ((void *)0);
}

c_tu_end sourceTU

end Libunistring.LibUnictype.JoiningtypeName
