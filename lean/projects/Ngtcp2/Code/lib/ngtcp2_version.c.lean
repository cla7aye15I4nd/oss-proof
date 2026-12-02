import Ngtcp2.Code.lib.includes.ngtcp2.«ngtcp2.h»
import Ngtcp2.Contract

/-! The version query from ngtcp2 v1.26.90. Copyright 2019 ngtcp2 contributors.
Distributed under the MIT license in `patches/NGTCP2-LICENSE`. -/

namespace Ngtcp2.Version

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred version_result [tags, m'] := Ngtcp2.Spec.VersionResult

c_tu_begin versionTU "lib/ngtcp2_version.c"
c_include "ngtcp2/ngtcp2.h"

c_global static ngtcp2_info version = { 1, 0x011a5a, "1.26.90" };

c_fn const ngtcp2_info *ngtcp2_version(int least_version)
  requires true;
  ensures version_result(least_version, ret);
{
  if (least_version > 0x011a5a) {
    return ((void *)0);
  }
  return &version;
}

c_tu_end versionTU

end Ngtcp2.Version
