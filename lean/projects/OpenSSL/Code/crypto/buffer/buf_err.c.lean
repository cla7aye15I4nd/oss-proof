import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBuffer.BufErr

open C99

c_tu_begin sourceTU "crypto/buffer/buf_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA BUF_str_reasons[1] = { { 0, ((void *)0) } };

c_fn int ossl_err_load_BUF_strings(void) {
  if (ERR_reason_error_string(BUF_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(BUF_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoBuffer.BufErr
