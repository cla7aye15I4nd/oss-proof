import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoTs.TsErr

open C99

c_tu_begin sourceTU "crypto/ts/ts_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA TS_str_reasons[40] = {
  { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(132) & 8388607))), "bad pkcs7 type" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(133) & 8388607))), "bad type" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(137) & 8388607))), "cannot load certificate" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(138) & 8388607))), "cannot load private key" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "certificate verify error" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(127) & 8388607))), "could not set engine" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "could not set time" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(134) & 8388607))), "detached content" },
  { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(116) & 8388607))), "ess add signing cert error" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(139) & 8388607))), "ess add signing cert v2 error" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "ess signing certificate error" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "invalid null pointer" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(117) & 8388607))), "invalid signer certificate purpose" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "message imprint mismatch" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "nonce mismatch" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "nonce not returned" },
  { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "no content" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "no time stamp token" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(118) & 8388607))), "pkcs7 add signature error" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(119) & 8388607))), "pkcs7 add signed attr error" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(129) & 8388607))), "pkcs7 to ts tst info failed" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "policy mismatch" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(120) & 8388607))), "private key does not match certificate" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(121) & 8388607))), "response setup error" },
  { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "signature failure" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "there must be one signer" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(122) & 8388607))), "time syscall error" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(130) & 8388607))), "token not present" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(131) & 8388607))), "token present" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "tsa name mismatch" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "tsa untrusted" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(123) & 8388607))), "tst info setup error" },
  { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(124) & 8388607))), "ts datasign" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(125) & 8388607))), "unacceptable policy" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(126) & 8388607))), "unsupported md algorithm" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "unsupported version" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(135) & 8388607))), "var bad value" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(136) & 8388607))), "cannot find config variable" }, { ((((unsigned long)(47) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "wrong content type" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_TS_strings(void) {
  if (ERR_reason_error_string(TS_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(TS_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoTs.TsErr
