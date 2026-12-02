import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BioErr

open C99

c_tu_begin sourceTU "crypto/bio/bio_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA BIO_str_reasons[48] = {
  { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "accept error" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(141) & 8388607))), "addrinfo addr is not af inet" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(129) & 8388607))), "ambiguous host or service" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "bad fopen mode" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(124) & 8388607))), "broken pipe" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "connect error" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(147) & 8388607))), "connect timeout" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "gethostbyname addr is not af inet" },
  { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(132) & 8388607))), "getsockname error" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(133) & 8388607))), "getsockname truncated address" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(134) & 8388607))), "getting socktype" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(125) & 8388607))), "invalid argument" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(135) & 8388607))), "invalid socket" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(123) & 8388607))), "in use" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "length too long" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(136) & 8388607))), "listen v6 only" },
  { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "local addr not available" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(142) & 8388607))), "lookup returned nothing" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(130) & 8388607))), "malformed host or service" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "nbio connect error" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "non fatal" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(143) & 8388607))), "no accept addr or service specified" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(144) & 8388607))), "no hostname or service specified" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "no port defined" },
  { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(128) & 8388607))), "no such file" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "null parameter" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(151) & 8388607))), "peer addr not available" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(150) & 8388607))), "port mismatch" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "tfo disabled" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "tfo no kernel support" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "transfer error" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "transfer timeout" },
  { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(117) & 8388607))), "unable to bind socket" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(118) & 8388607))), "unable to create socket" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(137) & 8388607))), "unable to keepalive" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(119) & 8388607))), "unable to listen socket" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(138) & 8388607))), "unable to nodelay" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(139) & 8388607))), "unable to reuseaddr" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "unable to tfo" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(145) & 8388607))), "unavailable ip family" },
  { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(120) & 8388607))), "uninitialized" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(140) & 8388607))), "unknown info type" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(146) & 8388607))), "unsupported ip family" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(121) & 8388607))), "unsupported method" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(131) & 8388607))), "unsupported protocol family" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(126) & 8388607))), "write to read only BIO" }, { ((((unsigned long)(32) & 255) << 23L) | (((unsigned long)(122) & 8388607))), "WSAStartup" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_BIO_strings(void) {
  if (ERR_reason_error_string(BIO_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(BIO_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BioErr
