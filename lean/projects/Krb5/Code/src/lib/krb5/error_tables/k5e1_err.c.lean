import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5ErrorTables.K5e1Err

open C99

c_tu_begin sourceTU "src/lib/krb5/error_tables/k5e1_err.c"

c_proto extern void initialize_k5e1_error_table(void);

c_typedef const char * ncptr;

c_global static const ncptr text[16] = {
  ("Plugin does not support interface version"), ("Invalid module specifier"), ("Plugin module name not found"), ("The KDC should discard this request"), ("Can't create new subsidiary cache"), ("Invalid keyring anchor name"), ("Unknown keyring collection version"), ("Invalid UID in persistent keyring name"),
  ("Malformed reply from KCM daemon"), ("Mach RPC error communicating with KCM daemon"), ("KCM daemon reply too big"), ("No KCM server found"), ("Authorize and set hw-authent ticket flag"), ("Set hw-authent ticket flag but do not authorize"), "mit-krb5", 0
};

c_typedef long errcode_t;

c_struct error_table {
  const char *const * msgs;
  long base;
  unsigned int n_msgs;
};

c_proto extern errcode_t add_error_table(const struct error_table * arg0);

c_global const struct error_table et_k5e1_error_table = { text, -1750600192L, 14 };

c_fn void initialize_k5e1_error_table(void) {
  (void)add_error_table(&et_k5e1_error_table);
}

c_tu_end sourceTU

end Krb5.LibKrb5ErrorTables.K5e1Err
