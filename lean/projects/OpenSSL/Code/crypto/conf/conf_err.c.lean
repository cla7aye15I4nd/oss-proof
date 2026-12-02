import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoConf.ConfErr

open C99

c_tu_begin sourceTU "crypto/conf/conf_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA CONF_str_reasons[28] = {
  { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "error loading dso" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(122) & 8388607))), "invalid pragma" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "list cannot be null" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(123) & 8388607))), "mandatory braces in variable expansion" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "missing close square bracket" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "missing equal sign" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "missing init function" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "module initialization error" },
  { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "no close brace" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "no conf" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "no conf or environment variable" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "no section" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "no such file" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "no value" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(121) & 8388607))), "number too large" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(124) & 8388607))), "openssl conf references missing section" },
  { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "recursive directory include" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(126) & 8388607))), "recursive section reference" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(125) & 8388607))), "relative path" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(117) & 8388607))), "ssl command section empty" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(118) & 8388607))), "ssl command section not found" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(119) & 8388607))), "ssl section empty" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(120) & 8388607))), "ssl section not found" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "unable to create new section" },
  { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "unknown module name" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(116) & 8388607))), "variable expansion too long" }, { ((((unsigned long)(14) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "variable has no value" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_CONF_strings(void) {
  if (ERR_reason_error_string(CONF_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(CONF_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoConf.ConfErr
