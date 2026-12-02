import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5ErrorTables.Krb524Err

open C99

c_tu_begin sourceTU "src/lib/krb5/error_tables/krb524_err.c"

c_proto extern void initialize_k524_error_table(void);

c_typedef const char * ncptr;

c_global static const ncptr text[11] = {
  ("Cannot convert V5 keyblock"), ("Cannot convert V5 address information"), ("Cannot convert V5 principal"), ("V5 realm name longer than V4 maximum"), ("Kerberos V4 error"), ("Encoding too large"), ("Decoding out of data"), ("Service not responding"),
  ("Kerberos version 4 support is disabled"), "mit-krb5", 0
};

c_typedef long errcode_t;

c_struct error_table {
  const char *const * msgs;
  long base;
  unsigned int n_msgs;
};

c_proto extern errcode_t add_error_table(const struct error_table * arg0);

c_global const struct error_table et_k524_error_table = { text, -1750206208L, 9 };

c_fn void initialize_k524_error_table(void) {
  (void)add_error_table(&et_k524_error_table);
}

c_tu_end sourceTU

end Krb5.LibKrb5ErrorTables.Krb524Err
