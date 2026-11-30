-- upstream-unit: nghttp3 lib/nghttp3_version.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Code.lib.Version

open C99

c_tu_begin sourceTU "nghttp3_version.c"

c_struct nghttp3_info {
  int age;
  int version_num;
  const char * version_str;
};

c_typedef struct nghttp3_info nghttp3_info;

c_global static nghttp3_info version = { 1, 70490, "1.19.90" };

#[unproved]
c_fn const nghttp3_info * nghttp3_version(int least_version) {
  if (least_version > 70490) {
    return ((void *)0);
  }
  return &version;
}

abbrev «nghttp3_version» := sourceTU_fn_nghttp3_version

c_tu_end sourceTU

end Nghttp3.Code.lib.Version
