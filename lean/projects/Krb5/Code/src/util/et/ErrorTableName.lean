-- upstream-unit: krb5-comerr src/util/et/et_name.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.Code.src.util.et.ErrorTableName

open C99

c_tu_begin sourceTU "et_name.c"

c_proto const char * error_table_name_r(unsigned long arg0, char * outbuf);

c_global static const char char_set[64] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_";

#[unproved]
c_fn const char * error_table_name_r(unsigned long num, char * outbuf) {
  long ch;
  int i;
  char * p;
  p = outbuf;
  num >>= 8;
  for (i = 3; i >= 0; i.-) {
    ch = (num >> 6 * i) & ((1 << 6) - 1);
    if (ch != 0)
      *p++ = char_set[ch - 1];
  }
  *p = '\x00';
  return (outbuf);
}

abbrev «error_table_name_r» := sourceTU_fn_error_table_name_r

#[unproved]
c_fn const char * error_table_name(unsigned long num) {
  static char buf[6];
  return error_table_name_r(num, buf);
}

abbrev «error_table_name» := sourceTU_fn_error_table_name

c_tu_end sourceTU

end Krb5.Code.src.util.et.ErrorTableName
