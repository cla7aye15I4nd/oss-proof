import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDsa.DsaErr

open C99

c_tu_begin sourceTU "crypto/dsa/dsa_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA DSA_str_reasons[17] = {
  { ((((unsigned long)(10) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "bad ffc parameters" }, { ((((unsigned long)(10) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "bad q value" }, { ((((unsigned long)(10) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "bn decode error" }, { ((((unsigned long)(10) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "bn error" }, { ((((unsigned long)(10) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "decode error" }, { ((((unsigned long)(10) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "invalid digest type" }, { ((((unsigned long)(10) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "invalid parameters" }, { ((((unsigned long)(10) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "missing parameters" },
  { ((((unsigned long)(10) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "missing private key" }, { ((((unsigned long)(10) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "modulus too large" }, { ((((unsigned long)(10) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "no parameters set" }, { ((((unsigned long)(10) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "parameter encoding error" }, { ((((unsigned long)(10) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "p not prime" }, { ((((unsigned long)(10) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "q not prime" }, { ((((unsigned long)(10) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "seed_len is less than the length of q" }, { ((((unsigned long)(10) & 255) << 23L) | (((unsigned long)(116) & 8388607))), "too many retries" },
  { 0, ((void *)0) }
};

c_fn int ossl_err_load_DSA_strings(void) {
  if (ERR_reason_error_string(DSA_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(DSA_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoDsa.DsaErr
