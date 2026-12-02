import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoStore.StoreErr

open C99

c_tu_begin sourceTU "crypto/store/store_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA OSSL_STORE_str_reasons[26] = {
  { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "ambiguous content type" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "bad password read" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "error verifying pkcs12 mac" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(121) & 8388607))), "fingerprint size does not match digest" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "invalid scheme" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "is not a" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(116) & 8388607))), "loader incomplete" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(117) & 8388607))), "loading started" },
  { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "not a certificate" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "not a crl" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "not a name" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "not a private key" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(122) & 8388607))), "not a public key" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(124) & 8388607))), "not a symmetric key" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "not parameters" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(123) & 8388607))), "no loaders found" },
  { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "passphrase callback error" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "path must be absolute" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(119) & 8388607))), "search only supported for directories" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "ui process interrupted or cancelled" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "unregistered scheme" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "unsupported content type" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(118) & 8388607))), "unsupported operation" }, { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(120) & 8388607))), "unsupported search type" },
  { ((((unsigned long)(44) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "uri authority unsupported" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_OSSL_STORE_strings(void) {
  if (ERR_reason_error_string(OSSL_STORE_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(OSSL_STORE_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoStore.StoreErr
