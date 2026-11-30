import Zlib.Proof.Gzwrite.Api.Close.W6
import Zlib.Proof.Deflate.Init.End

/-! # `gzclose_w`: callee environment and the field spec from the semantic chain (`Zlib.Proof.GzwriteApiCloseW8`)

`gzwaCloseWSpecs`: `gz_zero`, `gz_comp`, `gz_error`, `deflateEnd` (the closed `deflateEndSpec`), `free`, `close`.
`gzwaCloseWSpecR`: the `gzclose_w` field (`FrozenGzCloseWPost`) from the semantic chain `GzwaCwSem`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Callees of `gzclose_w`. -/
noncomputable def gzwaCloseWSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzwriteWr.GzCompPostC2 prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gz_zero" => some Zc.spec
  | "gz_comp" => some Cc.spec
  | "gz_error" => some (gz_errorCoreSpec h userExt).spec
  | "deflateEnd" => some (Zlib.Proof.deflateEndSpec h userExt).spec
  | "free" => some (freeSpec h.prog_fns_free fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | "close" => some (closeSpec h.prog_fns_close fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos])
  | _ => none

/-- The contracts the semantic chain is about. -/
noncomputable abbrev gzwaCwCd {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler) : CallContract :=
  (Zlib.Proof.deflateEndSpec h userExt).spec.toCallContract

noncomputable abbrev gzwaCwCf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler) : CallContract :=
  (freeSpec (cfg := zlibPointerConfig) (ext := zlibExt userExt) h.prog_fns_free
    fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos]).toCallContract

noncomputable abbrev gzwaCwCc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler) : CallContract :=
  (closeSpec (cfg := zlibPointerConfig) (ext := zlibExt userExt) h.prog_fns_close
    fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos]).toCallContract

/-- **The `gzclose_w` field** from the semantic chain of its tail. -/
noncomputable def gzwaCloseWSpecR {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzwriteWr.GzCompPostC2 prog gEnv m0 os0))
    (HZr : GzwaZeroRestHyp prog gEnv m0 os0) (HZD : GzwaZeroDropHyp prog gEnv m0 os0)
    (HCD : GzwaCompDropHyp prog gEnv m0 os0)
    (S : GzwaCwSem prog gEnv m0 os0 (gzwaCwCd h userExt) (gzwaCwCf h userExt) (gzwaCwCc h userExt)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzclose_w
      (GzCloseWPre prog gEnv m0 os0) (FrozenGzCloseWPost prog gEnv m0 os0) :=
  gzwaCloseWSpecC h userExt (gzwaCloseWSpecs h userExt Zc Cc)
    (gzwa_cw_seg1 h Zc rfl HZr HZD (gzwa_cw_seg2 h Cc rfl HCD
      (gzwa_cw_tail3 h userExt rfl (Zlib.Proof.deflateEndSpec h userExt).sym_eq
        (Zlib.Proof.deflateEndSpec h userExt).retTy_eq
        (Zlib.Proof.deflateEndSpec h userExt).paramTys_eq
        (Zlib.Proof.deflateEndSpec h userExt).variadic_eq
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl S)))

end Zlib.Proof.GzwriteApi
