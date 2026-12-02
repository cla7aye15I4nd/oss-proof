import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilVerto.Module

open C99

c_tu_begin sourceTU "src/util/verto/module.c"

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_fn int module_symbol_is_present(const char * modname, const char * symbname) {
  return 0;
}

c_fn int module_get_filename_for_symbol(void * addr, char * * filename) {
  return 0;
}

c_fn void module_close(void * dll) {
}

c_fn char * module_load(const char * filename, const char * symbname, int (*shouldload)(void *, void *, char * *), void * misc, void * * dll, void * * symb) {
  if (dll)
    *dll = ((void *)0);
  if (symb)
    *symb = ((void *)0);
  return strdup("module loading disabled");
}

c_tu_end sourceTU

end Krb5.UtilVerto.Module
