import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.StdcRotateLeft

open C99

c_tu_begin sourceTU "lib/stdc_rotate_left.c"

c_proto extern unsigned char libunistring_stdc_rotate_left_uc(unsigned char v, unsigned int c);
c_pp "extern inline unsigned char libunistring_stdc_rotate_left_uc(unsigned char v, unsigned int c) {"
c_pp "  return (((v) << ((c) & ((sizeof((v))) * 8 - 1))) | ((v) >> (-(c) & ((sizeof((v))) * 8 - 1))));"
c_pp "}"

c_proto extern unsigned short libunistring_stdc_rotate_left_us(unsigned short v, unsigned int c);
c_pp "extern inline unsigned short libunistring_stdc_rotate_left_us(unsigned short v, unsigned int c) {"
c_pp "  return (((v) << ((c) & ((sizeof((v))) * 8 - 1))) | ((v) >> (-(c) & ((sizeof((v))) * 8 - 1))));"
c_pp "}"

c_proto extern unsigned int libunistring_stdc_rotate_left_ui(unsigned int v, unsigned int c);
c_pp "extern inline unsigned int libunistring_stdc_rotate_left_ui(unsigned int v, unsigned int c) {"
c_pp "  return (((v) << ((c) & ((sizeof((v))) * 8 - 1))) | ((v) >> (-(c) & ((sizeof((v))) * 8 - 1))));"
c_pp "}"

c_proto extern unsigned long libunistring_stdc_rotate_left_ul(unsigned long v, unsigned int c);
c_pp "extern inline unsigned long libunistring_stdc_rotate_left_ul(unsigned long v, unsigned int c) {"
c_pp "  return (((v) << ((c) & ((sizeof((v))) * 8 - 1))) | ((v) >> (-(c) & ((sizeof((v))) * 8 - 1))));"
c_pp "}"

c_proto extern unsigned long long libunistring_stdc_rotate_left_ull(unsigned long long v, unsigned int c);
c_pp "extern inline unsigned long long libunistring_stdc_rotate_left_ull(unsigned long long v, unsigned int c) {"
c_pp "  return (((v) << ((c) & ((sizeof((v))) * 8 - 1))) | ((v) >> (-(c) & ((sizeof((v))) * 8 - 1))));"
c_pp "}"

c_tu_end sourceTU

end Libunistring.Lib.StdcRotateLeft
