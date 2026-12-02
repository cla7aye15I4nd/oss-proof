import Nghttp3.Code.lib.includes.nghttp3.«nghttp3.h»
import Nghttp3.Contract

/-! The version query from nghttp3 upstream main (1.19.90). Copyright 2019 nghttp3 contributors.
Distributed under the MIT license in `patches/NGHTTP3-LICENSE`. -/

namespace Nghttp3.Version

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred version_result [tags, m'] := Nghttp3.Spec.VersionResult

c_tu_begin versionTU "lib/nghttp3_version.c"
c_include "nghttp3/nghttp3.h"

c_global static nghttp3_info version = { 1, 0x01135a, "1.19.90" };

c_fn const nghttp3_info *nghttp3_version(int least_version)
  requires true;
  ensures version_result(least_version, ret);
{
  if (least_version > 0x01135a) {
    return ((void *)0);
  }
  return &version;
}

c_tu_end versionTU

end Nghttp3.Version
