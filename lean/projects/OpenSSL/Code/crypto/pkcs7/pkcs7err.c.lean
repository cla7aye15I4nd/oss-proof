import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs7.Pkcs7err

open C99

c_tu_begin sourceTU "crypto/pkcs7/pkcs7err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA PKCS7_str_reasons[39] = {
  { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(117) & 8388607))), "certificate verify error" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(144) & 8388607))), "cipher has no object identifier" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(116) & 8388607))), "cipher not initialized" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(118) & 8388607))), "content and data present" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(152) & 8388607))), "ctrl error" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(119) & 8388607))), "decrypt error" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "digest failure" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(149) & 8388607))), "encryption ctrl failure" },
  { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(150) & 8388607))), "encryption not supported for this key type" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(120) & 8388607))), "error adding recipient" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(121) & 8388607))), "error setting cipher" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(143) & 8388607))), "invalid null pointer" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(155) & 8388607))), "invalid signed data type" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(122) & 8388607))), "no content" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(151) & 8388607))), "no default digest" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(154) & 8388607))), "no matching digest type found" },
  { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "no recipient matches certificate" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(123) & 8388607))), "no signatures on data" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(142) & 8388607))), "no signers" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "operation not supported on this type" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(124) & 8388607))), "pkcs7 add signature error" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(153) & 8388607))), "pkcs7 add signer error" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(145) & 8388607))), "pkcs7 datasign" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(127) & 8388607))), "private key does not match certificate" },
  { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "signature failure" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(128) & 8388607))), "signer certificate not found" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(147) & 8388607))), "signing ctrl failure" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(148) & 8388607))), "signing not supported for this key type" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(129) & 8388607))), "smime text error" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "unable to find certificate" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "unable to find mem bio" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "unable to find message digest" },
  { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "unknown digest type" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "unknown operation" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "unsupported cipher type" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "unsupported content type" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "wrong content type" }, { ((((unsigned long)(33) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "wrong pkcs7 type" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_PKCS7_strings(void) {
  if (ERR_reason_error_string(PKCS7_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(PKCS7_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs7.Pkcs7err
