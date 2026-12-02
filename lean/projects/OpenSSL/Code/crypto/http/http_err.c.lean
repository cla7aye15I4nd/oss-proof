import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoHttp.HttpErr

open C99

c_tu_begin sourceTU "crypto/http/http_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA HTTP_str_reasons[33] = {
  { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "asn1 len exceeds max resp len" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "connect failure" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(131) & 8388607))), "content type mismatch" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "error parsing asn1 length" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(119) & 8388607))), "error parsing content length" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "error parsing url" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "error receiving" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "error sending" },
  { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(128) & 8388607))), "failed reading data" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(126) & 8388607))), "header parse error" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(120) & 8388607))), "inconsistent content length" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(123) & 8388607))), "invalid port number" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(125) & 8388607))), "invalid url path" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(124) & 8388607))), "invalid url scheme" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(117) & 8388607))), "max resp len exceeded" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "missing asn1 encoding" },
  { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(121) & 8388607))), "missing content type" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "missing redirect location" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "received error" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "received wrong http version" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "redirection from https to http" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(116) & 8388607))), "redirection not enabled" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "response line too long" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "response parse error" },
  { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(130) & 8388607))), "response too many hdrlines" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(129) & 8388607))), "retry timeout" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(127) & 8388607))), "server canceled connection" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(122) & 8388607))), "sock not supported" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "status code unsupported" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "tls not enabled" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "too many redirections" }, { ((((unsigned long)(61) & 255) << 23L) | (((unsigned long)(118) & 8388607))), "unexpected content type" },
  { 0, ((void *)0) }
};

c_fn int ossl_err_load_HTTP_strings(void) {
  if (ERR_reason_error_string(HTTP_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(HTTP_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoHttp.HttpErr
