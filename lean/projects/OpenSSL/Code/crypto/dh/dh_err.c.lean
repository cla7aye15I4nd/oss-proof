import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDh.DhErr

open C99

c_tu_begin sourceTU "crypto/dh/dh_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA DH_str_reasons[32] = {
  { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(127) & 8388607))), "bad ffc parameters" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "bad generator" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "bn decode error" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "bn error" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "check invalid j value" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(116) & 8388607))), "check invalid q value" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(122) & 8388607))), "check pubkey invalid" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(123) & 8388607))), "check pubkey too large" },
  { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(124) & 8388607))), "check pubkey too small" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(117) & 8388607))), "check p not prime" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(118) & 8388607))), "check p not safe prime" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(119) & 8388607))), "check q not prime" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "decode error" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "invalid parameter name" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "invalid parameter nid" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "invalid public key" },
  { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(128) & 8388607))), "invalid secret" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(129) & 8388607))), "invalid size" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "kdf parameter error" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "keys not set" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(125) & 8388607))), "missing pubkey" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "modulus too large" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(126) & 8388607))), "modulus too small" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(120) & 8388607))), "not suitable generator" },
  { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "no parameters set" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "no private value" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "parameter encoding error" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "peer key error" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(130) & 8388607))), "q too large" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "shared info error" }, { ((((unsigned long)(5) & 255) << 23L) | (((unsigned long)(121) & 8388607))), "unable to check generator" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_DH_strings(void) {
  if (ERR_reason_error_string(DH_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(DH_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoDh.DhErr
