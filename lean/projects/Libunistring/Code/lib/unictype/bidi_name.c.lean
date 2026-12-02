import C99.DSL
import Libunistring.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.BidiName

open C99 Machine

c_spec_lib C99.Spec

c_tu_begin sourceTU "lib/unictype/bidi_name.c"

c_pp "extern const char * uc_bidi_class_name(int) __attribute__((const));"
c_proto extern const char * uc_bidi_class_name(int bidi_class);

c_pp "extern const char * uc_bidi_category_name(int) __attribute__((const));"
c_proto extern const char * uc_bidi_category_name(int category);

c_global static const char u_bidi_class_name[19][4] = {
  "L", "LRE", "LRO", "R", "AL", "RLE", "RLO", "PDF",
  "EN", "ES", "ET", "AN", "CS", "NSM", "BN", "B",
  "S", "WS", "ON"
};

c_fn const char * uc_bidi_class_name(int bidi_class)
  requires true;
  ensures opt_cstring(ret);
{
  if (bidi_class >= 0 && bidi_class < (sizeof((u_bidi_class_name))) / (sizeof((u_bidi_class_name[0]))))
    return u_bidi_class_name[bidi_class];
  return ((void *)0);
}

c_fn const char * uc_bidi_category_name(int category)
  requires true;
  ensures opt_cstring(ret);
{
  return uc_bidi_class_name(category);
}

c_tu_end sourceTU

end Libunistring.LibUnictype.BidiName
