import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSm2.Sm2Err

open C99

c_tu_begin sourceTU "crypto/sm2/sm2_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA SM2_str_reasons[15] = {
  { ((((unsigned long)(53) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "asn1 error" }, { ((((unsigned long)(53) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "bad signature" }, { ((((unsigned long)(53) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "buffer too small" }, { ((((unsigned long)(53) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "dist id too large" }, { ((((unsigned long)(53) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "id not set" }, { ((((unsigned long)(53) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "id too large" }, { ((((unsigned long)(53) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "invalid curve" }, { ((((unsigned long)(53) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "invalid digest" },
  { ((((unsigned long)(53) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "invalid digest type" }, { ((((unsigned long)(53) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "invalid encoding" }, { ((((unsigned long)(53) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "invalid field" }, { ((((unsigned long)(53) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "invalid private key" }, { ((((unsigned long)(53) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "no parameters set" }, { ((((unsigned long)(53) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "user id too large" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_SM2_strings(void) {
  if (ERR_reason_error_string(SM2_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(SM2_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoSm2.Sm2Err
