-- upstream-unit: nghttp2 lib/nghttp2_version.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Code.lib.Version

open C99

c_tu_begin sourceTU "nghttp2_version.c"

c_typedef struct {
  int age;
  int version_num;
  const char * version_str;
  const char * proto_str;
} nghttp2_info;

c_global static nghttp2_info version = { 1, 83802, "1.71.90", "h2" };

#[unproved]
c_fn nghttp2_info * nghttp2_version(int least_version) {
  if (least_version > 83802)
    return ((void *)0);
  return &version;
}

abbrev «nghttp2_version» := sourceTU_fn_nghttp2_version

c_tu_end sourceTU

end Nghttp2.Code.lib.Version
