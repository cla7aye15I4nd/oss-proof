import C99.DSL
import Krb5.Contract

/-! `src/util/et/et_name.c` — `error_table_name_r` and `error_table_name` from MIT Kerberos 5 1.23-prerelease.
Copyright 1997 by Massachusetts Institute of Technology.
Copyright 1987 by MIT Student Information Processing Board.
Licensed under the MIT Kerberos 5 license (`patches/KRB5-LICENSE`). -/

namespace Krb5.ErrorTableName

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred et_name_result [m'] := Krb5.Spec.EtNameResult
c_spec_pred et_static_result [m'] := Krb5.Spec.EtStaticResult

c_tu_begin etNameTU "src/util/et/et_name.c"
c_include_local "com_err.h"
c_include_local "error_table.h"

c_define_const ERRCODE_RANGE := 8
c_define_const BITS_PER_CHAR := 6

c_global static const char char_set[] =
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_";

c_fn const char *error_table_name_r(unsigned long num, char *outbuf)
  requires writable(outbuf, 5);
  modifies outbuf;
  ensures et_name_result(num, outbuf, ret);
{
  long ch;
  int i;
  char *p;
  p = outbuf;
  num >>= ERRCODE_RANGE;
  for (i = 3; i >= 0; i.-) {
    ch = (num >> BITS_PER_CHAR * i) & ((1 << BITS_PER_CHAR) - 1);
    if (ch != 0)
      *p++ = char_set[ch - 1];
  }
  *p = '\x00';
  return (outbuf);
}

c_fn const char *error_table_name(unsigned long num)
  requires true;
  ensures et_static_result(num, ret);
{
  static char buf[6];
  return error_table_name_r(num, buf);
}

c_tu_end etNameTU

end Krb5.ErrorTableName
