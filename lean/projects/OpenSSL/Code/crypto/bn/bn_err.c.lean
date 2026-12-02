import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnErr

open C99

c_tu_begin sourceTU "crypto/bn/bn_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA BN_str_reasons[23] = {
  { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "arg2 lt arg3" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "bad reciprocal" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "bignum too long" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(118) & 8388607))), "bits too small" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "called with even modulus" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "div by zero" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "encoding error" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "expand on static bignum data" },
  { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "input not reduced" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "invalid length" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "invalid range" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(119) & 8388607))), "invalid shift" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "not a square" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "not initialized" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "no inverse" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(121) & 8388607))), "no prime candidate" },
  { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(116) & 8388607))), "no solution" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(120) & 8388607))), "no suitable digest" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(117) & 8388607))), "private key too large" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "p is not prime" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "too many iterations" }, { ((((unsigned long)(3) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "too many temporary variables" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_BN_strings(void) {
  if (ERR_reason_error_string(BN_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(BN_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnErr
