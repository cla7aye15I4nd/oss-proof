import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPem.PemErr

open C99

c_tu_begin sourceTU "crypto/pem/pem_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA PEM_str_reasons[35] = {
  { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "bad base64 decode" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "bad decrypt" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "bad end line" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "bad iv chars" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(116) & 8388607))), "bad magic number" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "bad password read" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(117) & 8388607))), "bad version number" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(118) & 8388607))), "bio write failure" },
  { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(127) & 8388607))), "cipher is null" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "error converting private key" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(131) & 8388607))), "expecting dss key blob" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(119) & 8388607))), "expecting private key blob" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(120) & 8388607))), "expecting public key blob" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(132) & 8388607))), "expecting rsa key blob" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(128) & 8388607))), "header too long" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(121) & 8388607))), "inconsistent header" },
  { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(122) & 8388607))), "keyblob header parse error" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(123) & 8388607))), "keyblob too short" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(129) & 8388607))), "missing dek iv" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "not dek info" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "not encrypted" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "not proc type" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "no start line" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "problems getting password" },
  { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(124) & 8388607))), "pvk data too short" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(125) & 8388607))), "pvk too short" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "read key" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "short header" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(130) & 8388607))), "unexpected dek iv" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "unsupported cipher" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "unsupported encryption" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(126) & 8388607))), "unsupported key components" },
  { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "unsupported public key type" }, { ((((unsigned long)(9) & 255) << 23L) | (((unsigned long)(133) & 8388607))), "unsupported pvk key type" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_PEM_strings(void) {
  if (ERR_reason_error_string(PEM_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(PEM_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoPem.PemErr
