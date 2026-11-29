import Zlib.Proof.GzreadPubCloseR7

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

/-- `CR` (the frozen `gzclose_r` spec) from `hdrop` and the semantic chain. -/
noncomputable def gzrpCR {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (hdrop : GzrpCloseRDropObl prog gEnv m0 os0)
    (S : GzrpCloseRSem prog gEnv m0 os0 hi.inflateEnd.spec.toCallContract
      (freeSpec (prog := prog) (cfg := zlibPointerConfig) (ext := zlibExt userExt) h.prog_fns_free
        fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos]).toCallContract
      (closeSpec (prog := prog) (cfg := zlibPointerConfig) (ext := zlibExt userExt) h.prog_fns_close
        fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos]).toCallContract) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzclose_r
      (GzCloseRPre prog gEnv m0 os0) (FrozenGzCloseRPost prog gEnv m0 os0) :=
  gzrpCloseRSpec h userExt (gzrpCloseRSpecs h userExt hi) hdrop
    (gzrp_closeR_tail h userExt rfl hi.inflateEnd.sym_eq hi.inflateEnd.retTy_eq hi.inflateEnd.paramTys_eq
      hi.inflateEnd.variadic_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl S)

end Zlib.Proof.GzreadPub
