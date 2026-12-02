import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5ErrorTables.Kdb5Err

open C99

c_tu_begin sourceTU "src/lib/krb5/error_tables/kdb5_err.c"

c_proto extern void initialize_kdb5_error_table(void);

c_typedef const char * ncptr;

c_global static const ncptr text[49] = {
  ("$Id$"), ("Entry already exists in database"), ("Database store error"), ("Database read error"), ("Insufficient access to perform requested operation"), ("No such entry in the database"), ("Illegal use of wildcard"), ("Database is locked or in use--try again later"),
  ("Database was modified during read"), ("Database record is incomplete or corrupted"), ("Attempt to lock database twice"), ("Attempt to unlock database when not locked"), ("Invalid kdb lock mode"), ("Database has not been initialized"), ("Database has already been initialized"), ("Bad direction for converting keys"),
  ("Cannot find master key record in database"), ("Master key does not match database"), ("Key size in database is invalid"), ("Cannot find/read stored master key"), ("Stored master key is corrupted"), ("Cannot find active master key"), ("KVNO of new master key does not match expected value"), ("Stored master key is not current"),
  ("Insufficient access to lock database"), ("Database format error"), ("Unsupported version in database entry"), ("Unsupported salt type"), ("Unsupported encryption type"), ("Bad database creation flags"), ("No matching key in entry having a permitted enctype"), ("No matching key in entry"),
  ("Unable to find requested database type"), ("Database type not supported"), ("Database library failed to initialize"), ("Server error"), ("Unable to access Kerberos database"), ("Kerberos database internal error"), ("Kerberos database constraints violated"), ("Update log conversion error"),
  ("Update log is unstable"), ("Update log is corrupt"), ("Generic update log error"), ("Database module does not match KDC version"), ("Policy is in use"), ("Too much string mapping data"), ("Operation unsupported on alias principal name"), "mit-krb5",
  0
};

c_typedef long errcode_t;

c_struct error_table {
  const char *const * msgs;
  long base;
  unsigned int n_msgs;
};

c_proto extern errcode_t add_error_table(const struct error_table * arg0);

c_global const struct error_table et_kdb5_error_table = { text, -1780008448L, 47 };

c_fn void initialize_kdb5_error_table(void) {
  (void)add_error_table(&et_kdb5_error_table);
}

c_tu_end sourceTU

end Krb5.LibKrb5ErrorTables.Kdb5Err
