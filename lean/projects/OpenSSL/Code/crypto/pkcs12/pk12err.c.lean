import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs12.Pk12err

open C99

c_tu_begin sourceTU "crypto/pkcs12/pk12err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA PKCS12_str_reasons[23] = {
  { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "callback failed" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "can't pack structure" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(121) & 8388607))), "content type not data" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "decode error" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "encode error" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "encrypt error" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(120) & 8388607))), "error setting encrypted data type" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "invalid null argument" },
  { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "invalid null pkcs12 pointer" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(117) & 8388607))), "invalid salt length" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "invalid type" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "iv gen error" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "key gen error" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "mac absent" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "mac generation error" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "mac setup error" },
  { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "mac string set error" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "mac verify failure" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "parse error" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(116) & 8388607))), "pkcs12 cipherfinal error" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(118) & 8388607))), "unknown digest algorithm" }, { ((((unsigned long)(35) & 255) << 23L) | (((unsigned long)(119) & 8388607))), "unsupported pkcs12 mode" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_PKCS12_strings(void) {
  if (ERR_reason_error_string(PKCS12_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(PKCS12_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs12.Pk12err
