-- upstream-unit: ngtcp2 lib/ngtcp2_version.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Code.lib.Version

open C99

c_tu_begin sourceTU "ngtcp2_version.c"

c_struct ngtcp2_info {
  int age;
  int version_num;
  const char * version_str;
};

c_typedef struct ngtcp2_info ngtcp2_info;

c_global static ngtcp2_info version = { 1, 72282, "1.26.90" };

#[unproved]
c_fn const ngtcp2_info * ngtcp2_version(int least_version) {
  if (least_version > 72282) {
    return ((void *)0);
  }
  return &version;
}

abbrev «ngtcp2_version» := sourceTU_fn_ngtcp2_version

c_tu_end sourceTU

end Ngtcp2.Code.lib.Version
