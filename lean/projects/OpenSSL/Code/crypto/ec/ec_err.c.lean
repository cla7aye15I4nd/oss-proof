import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcErr

open C99

c_tu_begin sourceTU "crypto/ec/ec_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA EC_str_reasons[77] = {
  { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "asn1 error" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(156) & 8388607))), "bad signature" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(144) & 8388607))), "bignum out of range" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "buffer too small" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(165) & 8388607))), "cannot invert" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(146) & 8388607))), "coordinates out of range" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(160) & 8388607))), "curve does not support ecdh" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(170) & 8388607))), "curve does not support ecdsa" },
  { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(159) & 8388607))), "curve does not support signing" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(142) & 8388607))), "decode error" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(118) & 8388607))), "discriminant is zero" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(119) & 8388607))), "ec group new by name failure" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(127) & 8388607))), "explicit params not supported" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(166) & 8388607))), "failed making public key" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(143) & 8388607))), "field too large" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(147) & 8388607))), "gf2m not supported" },
  { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(120) & 8388607))), "group2pkparameters failure" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(121) & 8388607))), "i2d ecpkparameters failure" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "incompatible objects" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(168) & 8388607))), "invalid a" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "invalid argument" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(169) & 8388607))), "invalid b" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(171) & 8388607))), "invalid cofactor" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "invalid compressed point" },
  { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "invalid compression bit" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(141) & 8388607))), "invalid curve" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(151) & 8388607))), "invalid digest" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(138) & 8388607))), "invalid digest type" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "invalid encoding" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "invalid field" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "invalid form" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(173) & 8388607))), "invalid generator" },
  { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(122) & 8388607))), "invalid group order" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(116) & 8388607))), "invalid key" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(117) & 8388607))), "invalid length" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(174) & 8388607))), "invalid named group conversion" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(161) & 8388607))), "invalid output length" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(172) & 8388607))), "invalid p" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(133) & 8388607))), "invalid peer key" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(132) & 8388607))), "invalid pentanomial basis" },
  { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(123) & 8388607))), "invalid private key" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(175) & 8388607))), "invalid seed" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(137) & 8388607))), "invalid trinomial basis" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(148) & 8388607))), "kdf parameter error" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(140) & 8388607))), "keys not set" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(136) & 8388607))), "ladder post failure" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(153) & 8388607))), "ladder pre failure" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(162) & 8388607))), "ladder step failure" },
  { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(167) & 8388607))), "missing OID" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(124) & 8388607))), "missing parameters" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(125) & 8388607))), "missing private key" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(157) & 8388607))), "need new setup values" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(135) & 8388607))), "not a NIST prime" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(126) & 8388607))), "not implemented" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "not initialized" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(139) & 8388607))), "no parameters set" },
  { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(154) & 8388607))), "no private value" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(152) & 8388607))), "operation not supported" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(134) & 8388607))), "passed null parameter" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(149) & 8388607))), "peer key error" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(155) & 8388607))), "point arithmetic failure" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "point at infinity" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(163) & 8388607))), "point coordinates blind failure" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "point is not on curve" },
  { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(158) & 8388607))), "random number generation failed" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(150) & 8388607))), "shared info error" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "slot full" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(176) & 8388607))), "too many retries" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "undefined generator" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(128) & 8388607))), "undefined order" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(164) & 8388607))), "unknown cofactor" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(129) & 8388607))), "unknown group" },
  { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "unknown order" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(131) & 8388607))), "unsupported field" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(145) & 8388607))), "wrong curve parameters" }, { ((((unsigned long)(16) & 255) << 23L) | (((unsigned long)(130) & 8388607))), "wrong order" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_EC_strings(void) {
  if (ERR_reason_error_string(EC_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(EC_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcErr
