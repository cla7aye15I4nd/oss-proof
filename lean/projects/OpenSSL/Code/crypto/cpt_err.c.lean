import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.CptErr

open C99

c_tu_begin sourceTU "crypto/cpt_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA CRYPTO_str_reasons[32] = {
  { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(117) & 8388607))), "bad algorithm name" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(118) & 8388607))), "conflicting names" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(121) & 8388607))), "hex string too short" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "illegal hex digit" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "insufficient data space" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "insufficient param size" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "insufficient secure data space" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(127) & 8388607))), "integer overflow" },
  { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(122) & 8388607))), "invalid negative value" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "invalid null argument" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "invalid ossl param type" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(131) & 8388607))), "no params to merge" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(128) & 8388607))), "no space for terminating null" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "odd number of digits" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(123) & 8388607))), "param cannot be represented exactly" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(124) & 8388607))), "param not integer type" },
  { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(129) & 8388607))), "param of incompatible type" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(125) & 8388607))), "param unsigned integer negative value unsupported" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(130) & 8388607))), "param unsupported floating point format" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(126) & 8388607))), "param value too large for destination" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "provider already exists" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "provider section error" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(119) & 8388607))), "random section error" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "secure malloc failure" },
  { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "string too long" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "too many bytes" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(132) & 8388607))), "too many names" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "too many records" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(116) & 8388607))), "too small buffer" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(120) & 8388607))), "unknown name in random section" }, { ((((unsigned long)(15) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "zero length number" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_CRYPTO_strings(void) {
  if (ERR_reason_error_string(CRYPTO_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(CRYPTO_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.Crypto.CptErr
