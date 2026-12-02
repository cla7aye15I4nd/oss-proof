import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509Err

open C99

c_tu_begin sourceTU "crypto/x509/x509_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA X509_str_reasons[48] = {
  { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "akid mismatch" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(133) & 8388607))), "bad selector" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "bad x509 filetype" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(118) & 8388607))), "base64 decode error" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "can't check dh key" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(139) & 8388607))), "certificate verification failed" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "cert already in hash table" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(127) & 8388607))), "crl already delta" },
  { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(147) & 8388607))), "crl signature algorithm mismatch" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(131) & 8388607))), "crl verify failure" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(140) & 8388607))), "duplicate attribute" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(141) & 8388607))), "error getting md by nid" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(142) & 8388607))), "error using siginf set" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(128) & 8388607))), "idp mismatch" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(138) & 8388607))), "invalid attributes" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "invalid directory" },
  { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(143) & 8388607))), "invalid distpoint" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(146) & 8388607))), "invalid extension" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(119) & 8388607))), "invalid field name" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(123) & 8388607))), "invalid trust" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(129) & 8388607))), "issuer mismatch" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "key type mismatch" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(116) & 8388607))), "key values mismatch" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "loading cert dir" },
  { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "loading defaults" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(124) & 8388607))), "method not supported" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(134) & 8388607))), "name too long" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(132) & 8388607))), "newer crl not newer" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(135) & 8388607))), "no certificate found" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(136) & 8388607))), "no certificate or crl found" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "no cert set for us to verify" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(137) & 8388607))), "no crl found" },
  { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(130) & 8388607))), "no crl number" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(125) & 8388607))), "public key decode error" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(126) & 8388607))), "public key encode error" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "should retry" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "unable to find parameters in chain" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "unable to get certs public key" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(117) & 8388607))), "unknown key type" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "unknown nid" },
  { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(121) & 8388607))), "unknown purpose id" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(144) & 8388607))), "unknown sigid algs" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(120) & 8388607))), "unknown trust id" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "unsupported algorithm" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(145) & 8388607))), "unsupported version" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "wrong lookup type" }, { ((((unsigned long)(11) & 255) << 23L) | (((unsigned long)(122) & 8388607))), "wrong type" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_X509_strings(void) {
  if (ERR_reason_error_string(X509_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(X509_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509Err
