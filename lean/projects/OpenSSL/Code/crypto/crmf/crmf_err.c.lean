import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCrmf.CrmfErr

open C99

c_tu_begin sourceTU "crypto/crmf/crmf_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA CRMF_str_reasons[31] = {
  { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "bad pbm iterationcount" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(122) & 8388607))), "cms not supported" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "crmferror" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "error" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "error decoding certificate" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(123) & 8388607))), "error decoding encryptedkey" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "error decrypting certificate" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(124) & 8388607))), "error decrypting encryptedkey" },
  { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(125) & 8388607))), "error decrypting encryptedvalue" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "error decrypting symmetric key" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(126) & 8388607))), "error setting purpose" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(129) & 8388607))), "error signing popo" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(127) & 8388607))), "error verifying encryptedkey" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "failure obtaining random" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "iterationcount below 100" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "malformed iv" },
  { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "null argument" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "poposkinput not supported" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(128) & 8388607))), "popo inconsistent central keygen" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(117) & 8388607))), "popo inconsistent public key" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(121) & 8388607))), "popo missing" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(118) & 8388607))), "popo missing public key" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(119) & 8388607))), "popo missing subject" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(120) & 8388607))), "popo raverified not accepted" },
  { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "setting mac algor failure" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "setting owf algor failure" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "unsupported algorithm" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "unsupported cipher" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "unsupported method for creating popo" }, { ((((unsigned long)(56) & 255) << 23L) | (((unsigned long)(116) & 8388607))), "unsupported popo method" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_CRMF_strings(void) {
  if (ERR_reason_error_string(CRMF_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(CRMF_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoCrmf.CrmfErr
