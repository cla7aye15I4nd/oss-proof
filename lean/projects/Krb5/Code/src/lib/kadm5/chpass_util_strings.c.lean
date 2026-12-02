import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKadm5.ChpassUtilStrings

open C99

c_tu_begin sourceTU "src/lib/kadm5/chpass_util_strings.c"

c_proto extern void initialize_ovku_error_table(void);

c_typedef const char * ncptr;

c_global static const ncptr text[18] = {
  ("while getting policy info."), ("while getting principal info."), ("New passwords do not match - password not changed.\x0a"), ("New password"), ("New password (again)"), ("You must type a password. Passwords must be at least one character long.\x0a"), ("yet no policy set!  Contact your system security administrator."), ("Password changed.\x0a"),
  ("New password was found in a dictionary of possible passwords and\x0atherefore may be easily guessed. Please choose another password.\x0aSee the kpasswd man page for help in choosing a good password."), ("Password not changed."), ("New password is too short.\x0aPlease choose a password which is at least %d characters long."), ("New password does not have enough character classes.\x0aThe character classes are:\x0a\x09- lower-case letters,\x0a\x09- upper-case letters,\x0a\x09- digits,\x0a\x09- punctuation, and\x0a\x09- all other characters (e.g., control characters).\x0aPlease choose a password with at least %d character classes."), ("Password cannot be changed because it was changed too recently.\x0aPlease wait until %s before you change it.\x0aIf you need to change your password before then, contact your system\x0asecurity administrator."), ("New password was used previously. Please choose a different password."), ("while trying to change password."), ("while reading new password."),
  "mit-krb5", 0
};

c_typedef long errcode_t;

c_struct error_table {
  const char *const * msgs;
  long base;
  unsigned int n_msgs;
};

c_proto extern errcode_t add_error_table(const struct error_table * arg0);

c_global const struct error_table et_ovku_error_table = { text, -1492553984L, 16 };

c_fn void initialize_ovku_error_table(void) {
  (void)add_error_table(&et_ovku_error_table);
}

c_tu_end sourceTU

end Krb5.LibKadm5.ChpassUtilStrings
