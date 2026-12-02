import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoComp.CompErr

open C99

c_tu_begin sourceTU "crypto/comp/comp_err.c"

c_struct ERR_string_data_st {
  unsigned long error;
  const char * string;
};

c_typedef struct ERR_string_data_st ERR_STRING_DATA;

c_proto const char * ERR_reason_error_string(unsigned long e);

c_proto int ERR_load_strings_const(const ERR_STRING_DATA * str);

c_global static const ERR_STRING_DATA COMP_str_reasons[11] = {
  { ((((unsigned long)(41) & 255) << 23L) | (((unsigned long)(102) & 8388607))), "brotli decode error" }, { ((((unsigned long)(41) & 255) << 23L) | (((unsigned long)(103) & 8388607))), "brotli encode error" }, { ((((unsigned long)(41) & 255) << 23L) | (((unsigned long)(104) & 8388607))), "brotli not supported" }, { ((((unsigned long)(41) & 255) << 23L) | (((unsigned long)(99) & 8388607))), "zlib deflate error" }, { ((((unsigned long)(41) & 255) << 23L) | (((unsigned long)(100) & 8388607))), "zlib inflate error" }, { ((((unsigned long)(41) & 255) << 23L) | (((unsigned long)(101) & 8388607))), "zlib not supported" }, { ((((unsigned long)(41) & 255) << 23L) | (((unsigned long)(105) & 8388607))), "zstd compress error" }, { ((((unsigned long)(41) & 255) << 23L) | (((unsigned long)(106) & 8388607))), "zstd decode error" },
  { ((((unsigned long)(41) & 255) << 23L) | (((unsigned long)(107) & 8388607))), "zstd decompress error" }, { ((((unsigned long)(41) & 255) << 23L) | (((unsigned long)(108) & 8388607))), "zstd not supported" }, { 0, ((void *)0) }
};

c_fn int ossl_err_load_COMP_strings(void) {
  if (ERR_reason_error_string(COMP_str_reasons[0].error) == ((void *)0))
    ERR_load_strings_const(COMP_str_reasons);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoComp.CompErr
