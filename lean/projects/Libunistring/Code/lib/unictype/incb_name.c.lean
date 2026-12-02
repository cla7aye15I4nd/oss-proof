import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.IncbName

open C99

c_tu_begin sourceTU "lib/unictype/incb_name.c"

c_pp "extern const char * uc_indic_conjunct_break_name(int) __attribute__((const));"
c_proto extern const char * uc_indic_conjunct_break_name(int indic_conjunct_break);

c_global static const char u_indic_conjunct_break_name[4][10] = { "None", "Consonant", "Linker", "Extend" };

c_fn const char * uc_indic_conjunct_break_name(int indic_conjunct_break) {
  if (indic_conjunct_break >= 0 && indic_conjunct_break < (sizeof((u_indic_conjunct_break_name))) / (sizeof((u_indic_conjunct_break_name[0]))))
    return u_indic_conjunct_break_name[indic_conjunct_break];
  return ((void *)0);
}

c_tu_end sourceTU

end Libunistring.LibUnictype.IncbName
