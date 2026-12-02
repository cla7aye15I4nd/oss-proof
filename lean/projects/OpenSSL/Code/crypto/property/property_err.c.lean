import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoProperty.PropertyErr

open C99

c_tu_begin sourceTU "crypto/property/property_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA PROP_str_reasons[12] = {
  { ((((unsigned long)(55) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "name too long" }, { ((((unsigned long)(55) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "not an ascii character" }, { ((((unsigned long)(55) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "not an hexadecimal digit" }, { ((((unsigned long)(55) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "not an identifier" }, { ((((unsigned long)(55) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "not an octal digit" }, { ((((unsigned long)(55) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "not a decimal digit" }, { ((((unsigned long)(55) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "no matching string delimiter" }, { ((((unsigned long)(55) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "no value" },
  { ((((unsigned long)(55) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "parse failed" }, { ((((unsigned long)(55) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "string too long" }, { ((((unsigned long)(55) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "trailing characters" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_PROP_strings(void) {
  if (ERR_reason_error_string(PROP_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(PROP_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoProperty.PropertyErr
