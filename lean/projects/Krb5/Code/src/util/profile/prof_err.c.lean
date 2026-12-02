import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilProfile.ProfErr

open C99

c_tu_begin sourceTU "src/util/profile/prof_err.c"

c_proto extern void initialize_prof_error_table(void);

c_typedef const char * ncptr;

c_global static const ncptr text[40] = {
  ("Profile version 0.0"), ("Bad magic value in profile_node"), ("Profile section not found"), ("Profile relation not found"), ("Attempt to add a relation to node which is not a section"), ("A profile section header has a non-zero value"), ("Bad linked list in profile structures"), ("Bad group level in profile structures"),
  ("Bad parent pointer in profile structures"), ("Bad magic value in profile iterator"), ("Can't set value on section node"), ("Invalid argument passed to profile library"), ("Attempt to modify read-only profile"), ("Profile section header not at top level"), ("Syntax error in profile section header"), ("Syntax error in profile relation"),
  ("Extra closing brace in profile"), ("Missing open brace in profile"), ("Bad magic value in profile_t"), ("Bad magic value in profile_section_t"), ("Iteration through all top level section not supported"), ("Invalid profile_section object"), ("No more sections"), ("Bad nameset passed to query routine"),
  ("No profile file open"), ("Bad magic value in profile_file_t"), ("Couldn't open profile file"), ("Section already exists"), ("Invalid boolean value"), ("Invalid integer value"), ("Bad magic value in profile_file_data_t"), ("Included profile file could not be read"),
  ("Included profile directory could not be read"), ("Operation not supported on this profile"), ("Bad magic value in profile iterator"), ("Unexpected module declaration in profile"), ("Invalid syntax of module declaration in profile"), ("Invalid profile module"), "mit-krb5", 0
};

c_typedef long errcode_t;

c_struct error_table {
  const char *const * msgs;
  long base;
  unsigned int n_msgs;
};

c_proto extern errcode_t add_error_table(const struct error_table * arg0);

c_global const struct error_table et_prof_error_table = { text, -1429577728L, 38 };

c_fn void initialize_prof_error_table(void) {
  (void)add_error_table(&et_prof_error_table);
}

c_tu_end sourceTU

end Krb5.UtilProfile.ProfErr
