import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDso.DsoErr

open C99

c_tu_begin sourceTU "crypto/dso/dso_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA DSO_str_reasons[17] = {
  { ((((unsigned long)(37) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "control command failed" }, { ((((unsigned long)(37) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "dso already loaded" }, { ((((unsigned long)(37) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "empty file structure" }, { ((((unsigned long)(37) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "failure" }, { ((((unsigned long)(37) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "filename too big" }, { ((((unsigned long)(37) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "cleanup method function failed" }, { ((((unsigned long)(37) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "incorrect file syntax" }, { ((((unsigned long)(37) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "could not load the shared library" },
  { ((((unsigned long)(37) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "name translation failed" }, { ((((unsigned long)(37) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "no filename" }, { ((((unsigned long)(37) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "a null shared library handle was used" }, { ((((unsigned long)(37) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "set filename failed" }, { ((((unsigned long)(37) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "the meth_data stack is corrupt" }, { ((((unsigned long)(37) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "could not bind to the requested symbol name" }, { ((((unsigned long)(37) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "could not unload the shared library" }, { ((((unsigned long)(37) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "functionality not supported" },
  { 0, ((void *)0) }
};

c_fn int ossl_err_load_DSO_strings(void) {
  if (ERR_reason_error_string(DSO_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(DSO_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoDso.DsoErr
