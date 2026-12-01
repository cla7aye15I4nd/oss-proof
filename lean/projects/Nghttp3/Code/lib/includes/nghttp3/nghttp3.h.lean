import C99.DSL

/-! The part of the nghttp3 public ABI used by the version query and debug callback setter.
Copyright 2019 nghttp3 contributors, MIT license in `patches/NGHTTP3-LICENSE`. -/

namespace Nghttp3.Version

open C99

c_header_begin versionABI "lib/includes/nghttp3/nghttp3.h"

c_include "stdarg.h"

c_typedef struct nghttp3_info {
  int age;
  int version_num;
  const char *version_str;
} nghttp3_info;

c_typedef void (*nghttp3_debug_vprintf_callback)(const char *format, va_list args);

c_header_end versionABI

end Nghttp3.Version
