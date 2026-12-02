import Nghttp2.Code.lib.includes.nghttp2.«nghttp2.h»
import Nghttp2.Contract

/-! The version query from nghttp2 v1.71.90. Copyright 2012, 2013 Tatsuhiro Tsujikawa.
Distributed under the MIT license in `patches/NGHTTP2-LICENSE`. -/

namespace Nghttp2.Version

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred version_result [tags, m'] := Nghttp2.Spec.VersionResult

c_tu_begin versionTU "lib/nghttp2_version.c"
c_include "nghttp2/nghttp2.h"

c_global static nghttp2_info version = { 1, 0x01475a, "1.71.90", "h2" };

c_fn nghttp2_info *nghttp2_version(int least_version)
  requires true;
  ensures version_result(least_version, ret);
{
  if (least_version > 0x01475a) {
    return ((void *)0);
  }
  return &version;
}

c_tu_end versionTU

end Nghttp2.Version
