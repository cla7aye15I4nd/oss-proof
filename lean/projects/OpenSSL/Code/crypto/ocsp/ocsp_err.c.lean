import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoOcsp.OcspErr

open C99

c_tu_begin sourceTU "crypto/ocsp/ocsp_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA OCSP_str_reasons[26] = {
  { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "certificate verify error" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "digest err" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "digest name err" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "digest size err" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(122) & 8388607))), "error in nextupdate field" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(123) & 8388607))), "error in thisupdate field" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "missing ocspsigning usage" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(124) & 8388607))), "nextupdate before thisupdate" },
  { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "not basic response" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "no certificates in chain" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "no response data" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "no revoked time" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(130) & 8388607))), "no signer key" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "private key does not match certificate" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(128) & 8388607))), "request not signed" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "response contains no revocation data" },
  { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "root ca not trusted" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(117) & 8388607))), "signature failure" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(118) & 8388607))), "signer certificate not found" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(125) & 8388607))), "status expired" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(126) & 8388607))), "status not yet valid" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(127) & 8388607))), "status too old" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(119) & 8388607))), "unknown message digest" }, { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(120) & 8388607))), "unknown nid" },
  { ((((unsigned long)(39) & 255) << 23L) | (((unsigned long)(129) & 8388607))), "unsupported requestorname type" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_OCSP_strings(void) {
  if (ERR_reason_error_string(OCSP_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(OCSP_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoOcsp.OcspErr
