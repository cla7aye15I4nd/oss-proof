import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3err

open C99

c_tu_begin sourceTU "crypto/x509/v3err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA X509V3_str_reasons[75] = {
  { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(118) & 8388607))), "bad ip address" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(119) & 8388607))), "bad object" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(170) & 8388607))), "bad option" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(171) & 8388607))), "bad value" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "bn dec2bn error" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "bn to asn1 integer error" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(149) & 8388607))), "dirname error" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(160) & 8388607))), "distpoint already set" },
  { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(174) & 8388607))), "duplicate field" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(133) & 8388607))), "duplicate zone id" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(169) & 8388607))), "empty key usage" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(131) & 8388607))), "error converting zone" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(144) & 8388607))), "error creating extension" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(128) & 8388607))), "error in extension" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(137) & 8388607))), "expected a section name" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(145) & 8388607))), "extension exists" },
  { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "extension name error" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "extension not found" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "extension setting not supported" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(116) & 8388607))), "extension value error" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(151) & 8388607))), "illegal empty extension" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(152) & 8388607))), "incorrect policy syntax tag" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(162) & 8388607))), "invalid asnumber" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(163) & 8388607))), "invalid asrange" },
  { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "invalid boolean string" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(158) & 8388607))), "invalid certificate" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "invalid empty name" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "invalid extension string" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(165) & 8388607))), "invalid inheritance" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(166) & 8388607))), "invalid ipaddress" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(161) & 8388607))), "invalid multiple rdns" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "invalid name" },
  { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "invalid null argument" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "invalid null value" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(140) & 8388607))), "invalid number" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(141) & 8388607))), "invalid numbers" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "invalid object identifier" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(138) & 8388607))), "invalid option" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(134) & 8388607))), "invalid policy identifier" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(153) & 8388607))), "invalid proxy policy setting" },
  { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(146) & 8388607))), "invalid purpose" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(164) & 8388607))), "invalid safi" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(135) & 8388607))), "invalid section" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(143) & 8388607))), "invalid syntax" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(126) & 8388607))), "issuer decode error" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(124) & 8388607))), "missing value" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(142) & 8388607))), "need organization and numbers" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(168) & 8388607))), "negative pathlen" },
  { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(136) & 8388607))), "no config database" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(121) & 8388607))), "no issuer certificate" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(127) & 8388607))), "no issuer details" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(139) & 8388607))), "no policy identifier" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(154) & 8388607))), "no proxy cert policy language defined" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "no public key" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(125) & 8388607))), "no subject details" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(148) & 8388607))), "operation not defined" },
  { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(147) & 8388607))), "othername error" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(175) & 8388607))), "pathlen too large" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(155) & 8388607))), "policy language already defined" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(156) & 8388607))), "policy path length" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(157) & 8388607))), "policy path length already defined" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(159) & 8388607))), "policy when proxy language requires no policy" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(173) & 8388607))), "purpose not unique" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(150) & 8388607))), "section not found" },
  { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(122) & 8388607))), "unable to get issuer details" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(123) & 8388607))), "unable to get issuer keyid" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "unknown bit string argument" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(129) & 8388607))), "unknown extension" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(130) & 8388607))), "unknown extension name" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(120) & 8388607))), "unknown option" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(172) & 8388607))), "unknown value" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(117) & 8388607))), "unsupported option" },
  { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(167) & 8388607))), "unsupported type" }, { ((((unsigned long)(34) & 255) << 23L) | (((unsigned long)(132) & 8388607))), "user too long" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_X509V3_strings(void) {
  if (ERR_reason_error_string(X509V3_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(X509V3_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3err
