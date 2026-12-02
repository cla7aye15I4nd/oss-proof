import C99.DSL

/-! The part of the nghttp2 public ABI used by the version query.
Copyright 2012, 2013 Tatsuhiro Tsujikawa, MIT license in `patches/NGHTTP2-LICENSE`. -/

namespace Nghttp2.Version

open C99

c_header_begin versionABI "lib/includes/nghttp2/nghttp2.h"

c_typedef struct nghttp2_info {
  int age;
  int version_num;
  const char *version_str;
  const char *proto_str;
} nghttp2_info;

c_header_end versionABI

end Nghttp2.Version
