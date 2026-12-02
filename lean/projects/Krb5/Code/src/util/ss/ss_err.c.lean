import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilSs.SsErr

open C99

c_tu_begin sourceTU "src/util/ss/ss_err.c"

c_proto extern void initialize_ss_error_table(void);

c_typedef const char * ncptr;

c_global static const ncptr text[14] = {
  ("Subsystem aborted"), ("Version mismatch"), ("No current invocation"), ("No info directory"), ("Command not found"), ("Command line aborted"), ("End-of-file reached"), ("Permission denied"),
  ("Request table not found"), ("No info available"), ("Shell escapes are disabled"), ("Sorry, this request is not yet implemented"), "mit-krb5", 0
};

c_typedef long errcode_t;

c_struct error_table {
  const char *const * msgs;
  long base;
  unsigned int n_msgs;
};

c_proto extern errcode_t add_error_table(const struct error_table * arg0);

c_global const struct error_table et_ss_error_table = { text, 748800L, 12 };

c_fn void initialize_ss_error_table(void) {
  (void)add_error_table(&et_ss_error_table);
}

c_tu_end sourceTU

end Krb5.UtilSs.SsErr
