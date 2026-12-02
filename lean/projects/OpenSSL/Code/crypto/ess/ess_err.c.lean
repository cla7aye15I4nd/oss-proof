import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEss.EssErr

open C99

c_tu_begin sourceTU "crypto/ess/ess_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA ESS_str_reasons[10] = {
  { ((((unsigned long)(54) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "empty ess cert id list" }, { ((((unsigned long)(54) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "ess cert digest error" }, { ((((unsigned long)(54) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "ess cert id not found" }, { ((((unsigned long)(54) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "ess cert id wrong order" }, { ((((unsigned long)(54) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "ess digest alg unknown" }, { ((((unsigned long)(54) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "ess signing certificate error" }, { ((((unsigned long)(54) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "ess signing cert add error" }, { ((((unsigned long)(54) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "ess signing cert v2 add error" },
  { ((((unsigned long)(54) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "missing signing certificate attribute" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_ESS_strings(void) {
  if (ERR_reason_error_string(ESS_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(ESS_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoEss.EssErr
