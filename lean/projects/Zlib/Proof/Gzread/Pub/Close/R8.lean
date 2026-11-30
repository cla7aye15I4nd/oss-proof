import Zlib.Proof.Gzread.Pub.Close.R7

/-! # `gzclose_r`: the callee environment and `CR` (`Zlib.Proof.GzreadPubCloseR8`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Callees of `gzclose_r`: `inflateEnd` (frozen, from `hi`), `gz_error` (core), `free`, `close`. -/
noncomputable def gzrpCloseRSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "inflateEnd" => some hi.inflateEnd.spec
  | "gz_error" => some (gz_errorCoreSpec h userExt).spec
  | "free" => some (freeSpec h.prog_fns_free fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | "close" => some (closeSpec h.prog_fns_close fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | _ => none

end Zlib.Proof.GzreadPub
