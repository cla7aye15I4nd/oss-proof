import Zlib.Proof.Gzwrite.Wr.Spec

/-! # `gz_write`: body spec from the segment chain (`Zlib.Proof.GzwriteWrTop`)

`gzwwSpecs`: callee environment (`gz_error`, `gz_init`, `gz_zero`, `gz_comp`, `memcpy`).
`gzwwWriteSpecB h userExt I Zc Cc L HS HL`: `gz_write` against `GzWritePreT` / `GzWritePostC` from the proved
segments 1-6 (`gzww_write_vc`, `gzww_rest_of4`, `gzww_rest4_of5`, `gzww_rest5_of6`, `gzww_rest6`) and the two branch
hypotheses `HS : GzwwBranchHyp true …` (small-write loop), `HL : GzwwBranchHyp false …` (large-write branch). -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

theorem gzww_zlibExt_memcpy_iff (userExt : ExtHandler) :
    ∀ args m os out, zlibExt userExt "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out := by
  intro args m os out
  dsimp [zlibExt]
  have h2 : isStdLibcSym "memcpy" = true := by decide
  simp [h2]

noncomputable def gzwwSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzInitPostCWrR prog gEnv m0 os0))
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC2 prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gz_error" => some (gz_errorCoreSpec h userExt).spec
  | "gz_init" => some I.spec
  | "gz_zero" => some Zc.spec
  | "gz_comp" => some Cc.spec
  | "memcpy" => some (memcpySpec h.prog_fns_memcpy (gzww_zlibExt_memcpy_iff userExt))
  | _ => none

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzInitPostCWrR prog gEnv m0 os0))
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC2 prog gEnv m0 os0))

theorem gzwwSpecs_err : (gzwwSpecs h userExt I Zc Cc).toContracts "gz_error" =
    some (gz_errorCoreSpec h userExt).spec.toCallContract := rfl
theorem gzwwSpecs_init : (gzwwSpecs h userExt I Zc Cc).toContracts "gz_init" = some I.spec.toCallContract := rfl
theorem gzwwSpecs_zero : (gzwwSpecs h userExt I Zc Cc).toContracts "gz_zero" = some Zc.spec.toCallContract := rfl
theorem gzwwSpecs_comp : (gzwwSpecs h userExt I Zc Cc).toContracts "gz_comp" = some Cc.spec.toCallContract := rfl

/-- **`gz_write` body spec** from segments 1-6 and the two branch hypotheses. -/
noncomputable def gzwwWriteSpecB
    (HZr : GzwriteApi.GzwaZeroRestHyp prog gEnv m0 os0) (L : Nat → Option LoopAnn)
    (HS : GzwwBranchHyp true prog gEnv m0 os0 (gzwwSpecs h userExt I Zc Cc).toContracts L)
    (HL : GzwwBranchHyp false prog gEnv m0 os0 (gzwwSpecs h userExt I Zc Cc).toContracts L) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_write
      (GzWritePreT prog gEnv m0 os0) (GzWritePostC prog gEnv m0 os0) :=
  gzwwWriteSpecOfVC h userExt (gzwwSpecs h userExt I Zc Cc) L
    (gzww_write_vc h userExt _ L
      (gzww_rest_of4 h I (gzwwSpecs_init h userExt I Zc Cc) L
        (gzww_rest4_of5 h Zc (gzwwSpecs_zero h userExt I Zc Cc) HZr L
          (gzww_rest5_of6 h userExt (gzwwSpecs_err h userExt I Zc Cc) L
            (gzww_rest6 h L HS HL)))))

end

end Zlib.Proof.GzwriteWr
