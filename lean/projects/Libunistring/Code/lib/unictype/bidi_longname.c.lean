import C99.DSL
import Libunistring.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.BidiLongname

open C99 Machine

c_spec_lib C99.Spec

c_tu_begin sourceTU "lib/unictype/bidi_longname.c"

c_pp "extern const char * uc_bidi_class_long_name(int) __attribute__((const));"
c_proto extern const char * uc_bidi_class_long_name(int bidi_class);

c_global static const char u_bidi_class_long_name[19][24] = {
  "Left To Right", "Left To Right Embedding", "Left To Right Override", "Right To Left", "Arabic Letter", "Right To Left Embedding", "Right To Left Override", "Pop Directional Format",
  "European Number", "European Separator", "European Terminator", "Arabic Number", "Common Separator", "Nonspacing Mark", "Boundary Neutral", "Paragraph Separator",
  "Segment Separator", "White Space", "Other Neutral"
};

c_fn const char * uc_bidi_class_long_name(int bidi_class)
  requires true;
  ensures opt_cstring(ret);
{
  if (bidi_class >= 0 && bidi_class < (sizeof((u_bidi_class_long_name))) / (sizeof((u_bidi_class_long_name[0]))))
    return u_bidi_class_long_name[bidi_class];
  return ((void *)0);
}

c_tu_end sourceTU

end Libunistring.LibUnictype.BidiLongname
