import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCt.CtErr

open C99

c_tu_begin sourceTU "crypto/ct/ct_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA CT_str_reasons[18] = {
  { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "base64 decode error" }, { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "invalid log id length" }, { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "log conf invalid" }, { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "log conf invalid key" }, { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "log conf missing description" }, { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "log conf missing key" }, { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "log key invalid" }, { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(116) & 8388607))), "sct future timestamp" },
  { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "sct invalid" }, { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "sct invalid signature" }, { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "sct list invalid" }, { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "sct log id mismatch" }, { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "sct not set" }, { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "sct unsupported version" }, { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "unrecognized signature nid" }, { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "unsupported entry type" },
  { ((((unsigned long)(50) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "unsupported version" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_CT_strings(void) {
  if (ERR_reason_error_string(CT_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(CT_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoCt.CtErr
