import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsync.AsyncErr

open C99

c_tu_begin sourceTU "crypto/async/async_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA ASYNC_str_reasons[5] = { { ((((unsigned long)(51) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "failed to set pool" }, { ((((unsigned long)(51) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "failed to swap context" }, { ((((unsigned long)(51) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "init failed" }, { ((((unsigned long)(51) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "invalid pool size" }, { 0, ((void *)0) } };

c_fn int ossl_err_load_ASYNC_strings(void) {
  if (ERR_reason_error_string(ASYNC_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(ASYNC_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsync.AsyncErr
