import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKdb.AdbErr

open C99

c_tu_begin sourceTU "src/lib/kdb/adb_err.c"

c_proto extern void initialize_adb_error_table(void);

c_typedef const char * ncptr;

c_global static const ncptr text[16] = {
  ("No Error"), ("Principal or policy already exists"), ("Principal or policy does not exist"), ("Database not initialized"), ("Invalid policy name"), ("Invalid principal name"), ("Database inconsistency detected"), ("XDR encoding error"),
  ("Failure!"), ("Bad lock mode"), ("Cannot lock database"), ("Database not locked"), ("KADM5 administration database lock file missing"), ("Insufficient permission to lock file"), "mit-krb5", 0
};

c_typedef long errcode_t;

c_struct error_table {
  const char *const * msgs;
  long base;
  unsigned int n_msgs;
};

c_proto extern errcode_t add_error_table(const struct error_table * arg0);

c_global const struct error_table et_adb_error_table = { text, 28810240L, 14 };

c_fn void initialize_adb_error_table(void) {
  (void)add_error_table(&et_adb_error_table);
}

c_tu_end sourceTU

end Krb5.LibKdb.AdbErr
