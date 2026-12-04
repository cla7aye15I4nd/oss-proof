import Zlib.Proof.Compress.Bound
import Zlib.Proof.Zutil.Basic

namespace Zlib.Proof

open Zlib.Spec

/-- The default whole-library statement includes the checked executions of the
two public queries on every admitted call from the initialized library. -/
theorem checkedQuerySafety {prog gEnv m0 os0} (hlib : InitLibzProps prog gEnv m0 os0) :
    CheckedQuerySafety prog gEnv :=
  ⟨fun _ _ _ _ => zlibVersion_checkedSafe hlib, fun _ _ _ _ len => compressBound_z_checkedSafe len hlib⟩

end Zlib.Proof
