import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRand.RandErr

open C99

c_tu_begin sourceTU "crypto/rand/rand_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA RAND_str_reasons[46] = {
  { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "additional input too long" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "already instantiated" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "argument out of range" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(121) & 8388607))), "Cannot open file" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(129) & 8388607))), "drbg already initialized" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "drbg not initialised" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "entropy input too long" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(124) & 8388607))), "entropy out of range" },
  { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(127) & 8388607))), "error entropy pool was ignored" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "error initialising drbg" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "error instantiating drbg" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(109) & 8388607))), "error retrieving additional input" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(110) & 8388607))), "error retrieving entropy" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(111) & 8388607))), "error retrieving nonce" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(126) & 8388607))), "failed to create lock" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "Function not implemented" },
  { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(123) & 8388607))), "Error writing file" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(112) & 8388607))), "generate error" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(139) & 8388607))), "insufficient drbg strength" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(113) & 8388607))), "internal error" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(137) & 8388607))), "invalid property query" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(114) & 8388607))), "in error state" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(122) & 8388607))), "Not a regular file" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(115) & 8388607))), "not instantiated" },
  { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(128) & 8388607))), "no drbg implementation selected" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(130) & 8388607))), "parent locking not enabled" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(131) & 8388607))), "parent strength too weak" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(116) & 8388607))), "personalisation string too long" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(133) & 8388607))), "prediction resistance not supported" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "PRNG not seeded" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(142) & 8388607))), "random pool is empty" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(125) & 8388607))), "random pool overflow" },
  { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(134) & 8388607))), "random pool underflow" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(117) & 8388607))), "request too large for drbg" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(118) & 8388607))), "reseed error" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(119) & 8388607))), "selftest failure" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(135) & 8388607))), "too little nonce requested" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(136) & 8388607))), "too much nonce requested" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(143) & 8388607))), "unable to create drbg" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(144) & 8388607))), "unable to fetch drbg" },
  { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(141) & 8388607))), "unable to get parent reseed prop counter" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(138) & 8388607))), "unable to get parent strength" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(140) & 8388607))), "unable to lock parent" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(132) & 8388607))), "unsupported drbg flags" }, { ((((unsigned long)(36) & 255) << 23L) | (((unsigned long)(120) & 8388607))), "unsupported drbg type" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_RAND_strings(void) {
  if (ERR_reason_error_string(RAND_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(RAND_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoRand.RandErr
