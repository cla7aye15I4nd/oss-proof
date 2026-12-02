import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoUi.UiErr

open C99

c_tu_begin sourceTU "crypto/ui/ui_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA UI_str_reasons[14] = {
  { ((((unsigned long)(40) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "common ok and cancel characters" }, { ((((unsigned long)(40) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "index too large" }, { ((((unsigned long)(40) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "index too small" }, { ((((unsigned long)(40) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "no result buffer" }, { ((((unsigned long)(40) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "processing error" }, { ((((unsigned long)(40) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "result too large" }, { ((((unsigned long)(40) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "result too small" }, { ((((unsigned long)(40) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "sys$assign error" },
  { ((((unsigned long)(40) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "sys$dassgn error" }, { ((((unsigned long)(40) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "sys$qiow error" }, { ((((unsigned long)(40) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "unknown control command" }, { ((((unsigned long)(40) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "unknown ttyget errno value" }, { ((((unsigned long)(40) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "user data duplication unsupported" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_UI_strings(void) {
  if (ERR_reason_error_string(UI_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(UI_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoUi.UiErr
