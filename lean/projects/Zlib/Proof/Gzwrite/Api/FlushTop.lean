import Zlib.Proof.Gzwrite.Api.Flush4
import Zlib.Proof.Gzwrite.Api.Top

/-! # `gzflush`, closed (`Zlib.Proof.GzwriteApiFlushTop`)

`gzwaFlushSpecC`: the body spec of `gzflush` from the lower-layer specs in their corrected types only
(`Zc : … gz_zero GzZeroPre GzZeroPostC`, `Cc : … gz_comp GzCompPre GzCompPostC2`); `gzwa_gzflush_closed`: its
`ContractSafe`, additionally from `hW10`.  (`hW3` is not needed by `gzflush`.) -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr

/-- Callee environment of the public write functions: `gz_error`, `gz_zero`, `gz_comp`. -/
noncomputable def gzwaSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzCompPostC2R prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  SpecEnv.insert (SpecEnv.insert (SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    (gz_errorCoreSpec h userExt).spec) Zc.spec) Cc.spec

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzCompPostC2R prog gEnv m0 os0))

theorem gzwaSpecs_err : (gzwaSpecs h userExt Zc Cc).toContracts "gz_error" =
    some (gz_errorCoreSpec h userExt).spec.toCallContract := by
  have h1 : gzwaSpecs h userExt Zc Cc "gz_error" = some (gz_errorCoreSpec h userExt).spec := by
    dsimp only [gzwaSpecs]
    rw [SpecEnv.insert_ne _ _ (by rw [Cc.sym_eq]; decide), SpecEnv.insert_ne _ _ (by rw [Zc.sym_eq]; decide)]
    exact (gz_errorCoreSpec h userExt).insert_lookup _
  simp [SpecEnv.toContracts, h1]

theorem gzwaSpecs_zero : (gzwaSpecs h userExt Zc Cc).toContracts "gz_zero" = some Zc.spec.toCallContract := by
  have h1 : gzwaSpecs h userExt Zc Cc "gz_zero" = some Zc.spec := by
    dsimp only [gzwaSpecs]
    rw [SpecEnv.insert_ne _ _ (by rw [Cc.sym_eq]; decide)]
    exact Zc.insert_lookup _
  simp [SpecEnv.toContracts, h1]

theorem gzwaSpecs_comp : (gzwaSpecs h userExt Zc Cc).toContracts "gz_comp" = some Cc.spec.toCallContract := by
  have h1 : gzwaSpecs h userExt Zc Cc "gz_comp" = some Cc.spec := Cc.insert_lookup _
  simp [SpecEnv.toContracts, h1]

/-- **`gzflush` body spec, closed** (parameters: the corrected lower-layer specs only). -/
noncomputable def gzwaFlushSpecC (HZr : GzwaZeroRestHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzflush
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) :=
  gzwaFlushSpec h userExt (gzwaSpecs h userExt Zc Cc) (gzwaSpecs_err h userExt Zc Cc)
    (gzwa_flush_tail3 h Zc (gzwaSpecs_zero h userExt Zc Cc) HZr (gzwa_flush_tail4 h Cc (gzwaSpecs_comp h userExt Zc Cc)))

include h Zc Cc in
/-- **`gzflush_safe`, closed** modulo `hW10`. -/
theorem gzwa_gzflush_closed {userWrite : BlockSet}
    (hW10 : GzwaZlibInvGap prog gEnv m0 os0) (HZr : GzwaZeroRestHyp prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzflush_contract :=
  gzwa_gzflush_safe h (gzwa_invStep hW10) (gzwaFlushSpecC h userExt Zc Cc HZr)

end

end Zlib.Proof.GzwriteApi
