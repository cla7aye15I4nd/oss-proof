import Zlib.Proof.Libz.AsmGz4
import Zlib.Proof.Libz.AsmDeflate
import Zlib.Proof.Libz.AsmDeflate2
import Zlib.Proof.Deflate.Main.All
import Zlib.Proof.Deflate.Api.Params.Params33
import Zlib.Proof.Deflate.Stored.Closed

/-!
# `Zlib.Proof.LibzFinal` — `Goal.libz_safety` from the four open block-function specs

`BlockSpecsRest` collects the specs of `deflate_fast`, `deflate_slow`, `deflate_rle` and `deflate_huff`
(exactly the field types of `DeflateBlockFns`, quantified as a `BundleProducer` needs them);
`deflate_stored` is the closed `deflateStoredSpec0`.  `deflateBundleProducer_of_blocks` fills every field of
`FrozenDeflateExportSpecs` from closed theorems plus `blk`, and `libz_safety_of_blocks` is the final theorem
modulo `blk`.

The only new proof is `deflateParamsSpecF`: the internal `deflateParams` spec against the frozen
`FrozenDeflateParamsPost` (the proved one, `deflateParamsSpec`, ends in the stronger `DapPostE`; a
`FrozenCallSpec` cannot simply be weakened in its post, so the body VC is weakened (`vcFn_post_weaken`) and the
spec rebuilt with the framing lemmas `dap_heff` / `dap_ext` / `dap_mono` / `dap_drop` of the frozen post).
-/

namespace Zlib.Proof.LibzAsm

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.LibzSafety

/-- The specs of the four block functions still being finished, for every initialised library and handler. -/
structure BlockSpecsRest : Type where
  fast : ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 → ∀ userExt : ExtHandler,
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0)
  slow : ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 → ∀ userExt : ExtHandler,
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0)
  rle : ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 → ∀ userExt : ExtHandler,
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0)
  huff : ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 → ∀ userExt : ExtHandler,
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_huff
      (DeflateFastPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0)

/-- The five block-function specs: `deflate_stored` closed, the other four from `blk`. -/
noncomputable def BlockSpecsRest.blockFns (blk : BlockSpecsRest) {prog : Prog} {gEnv : Env} {m0 : Mem}
    {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    DeflateBlockFns prog gEnv m0 os0 userExt where
  stored := deflateStoredSpec0 h userExt
  fast := blk.fast prog gEnv m0 os0 h userExt
  slow := blk.slow prog gEnv m0 os0 h userExt
  rle := blk.rle prog gEnv m0 os0 h userExt
  huff := blk.huff prog gEnv m0 os0 h userExt

/-- Weakening the post of a function VC. -/
theorem vcFn_post_weaken {ext : ExtHandler} {prog : Prog} {cfg : PointerConfig} {specs : SpecEnv prog cfg ext}
    {fn : FnDef} {annBody : AnnStmt} {pre : Mem → OSState → List Val → Prop}
    {P1 P2 : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (hpp : ∀ m os args rv m' os', P1 m os args rv m' os' → P2 m os args rv m' os')
    (h : vcFn prog cfg specs fn annBody pre P1) : vcFn prog cfg specs fn annBody pre P2 := by
  intro m os args h1 h2 hp
  have hv := h m os args h1 h2 hp
  have hle : ContPost.Le (fnEntryPost fn P1 m os args) (fnEntryPost fn P2 m os args) := by
    refine ⟨fun s hs => ?_, fun _ h => h, fun _ h => h, fun _ _ _ h => hpp _ _ _ _ _ _ h, fun _ _ h => h⟩
    simp only [fnEntryPost] at hs ⊢
    by_cases hvd : fn.retTy.isVoid = true
    · simp only [hvd, ↓reduceIte] at hs ⊢; exact hpp _ _ _ _ _ _ hs
    · simp only [hvd] at hs ⊢; exact hpp _ _ _ _ _ _ hs
  rw [vcStmt_eq_vcStmtGen] at hv ⊢
  exact vcStmtGen_mono hle hv

/-- The internal `deflateParams` spec against the frozen `DeflateParamsPre` / `FrozenDeflateParamsPost`,
from `deflate`'s internal spec `fd` only. -/
noncomputable def deflateParamsSpecF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fd : DeflateApiParams.DapDeflateSpec prog gEnv m0 os0 userExt) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateParams
      (DeflateParamsPre prog gEnv m0 os0) (FrozenDeflateParamsPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (DeflateApiParams.dapSpecs h userExt fd)
    deflateTU_fn_deflateParams DeflateApiParams.dapAnn
    (DeflateParamsPre prog gEnv m0 os0) (FrozenDeflateParamsPost prog gEnv m0 os0)
    h.prog_fns_deflateParams DeflateApiParams.dapAnn_erase
    (fun p hp => by
      simp [deflateTU_fn_deflateParams] at hp
      rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    (fun hslot hpre hpo => DeflateApiParams.dap_heff hslot hpre hpo)
    (fun hle hblks hpo => DeflateApiParams.dap_ext hle hblks hpo)
    (fun hslot hpre => DeflateApiParams.dap_mono hslot hpre)
    (fun hslot hstk hpre hpo => DeflateApiParams.dap_drop hslot hstk hpre hpo)
    (vcFn_post_weaken (fun _ _ _ _ _ _ hp => hp.1)
      (DeflateApiParams.dapVC_of_tail4 h userExt fd (DeflateApiParams.dapTail4_of h userExt fd
        DeflateApiParams.dapSymHyp_proved
        (DeflateApiParams.dapInnerHyp_of h userExt fd (DeflateApiParams.dapSlideHyp_of h userExt fd)
          (DeflateApiParams.dapClearHyp_of h userExt fd)))))

/-- **The deflate export bundle** from the four open block-function specs. -/
noncomputable def deflateBundleProducer_of_blocks (blk : BlockSpecsRest) :
    BundleProducer FrozenDeflateExportSpecs :=
  fun _ _ _ _ h userExt _ =>
    let B := blk.blockFns h userExt
    let D := DeflateMain.deflateSpecWFD_of_blocks h userExt B
    let I2 := GzwriteApi.gzwDeflateInit2Closed h userExt
    { deflateInit__safe := deflateInit__safe_closed h
      deflateInit2__safe := deflateInit2__safe_closed h
      deflateSetDictionary_safe := DeflateApi.deflateSetDictionary_safe h
      deflateGetDictionary_safe := DeflateApi.deflateGetDictionary_safe h
      deflateReset_safe := deflateReset_safe h
      deflateSetHeader_safe := DeflateApi.deflateSetHeader_safe h
      deflatePending_safe := DeflateApi.deflatePending_safe h
      deflateUsed_safe := DeflateApi.deflateUsed_safe h
      deflatePrime_safe := DeflateApi.deflatePrime_safe h
      deflateTune_safe := DeflateApi.deflateTune_safe h
      deflateBound_z_safe := DeflateApi.deflateBound_z_safe h
      deflateBound_safe := DeflateApi.deflateBound_safe h
      deflateEnd_safe := deflateEnd_safe h
      deflateCopy_safe := DeflateApi.deflateCopy_safe h
      deflate_safe := DeflateMain.deflate_safe h B
      deflateParams_safe := DeflateApiParams.deflateParams_safe_final h D
      deflateInit_ := deflateInitSpec2X h userExt I2
      deflateInit2_ := I2
      deflateReset := deflateResetCoreSpec h userExt
      deflateEnd := deflateEndCoreSpec h userExt
      deflateParams := deflateParamsSpecF h userExt D
      deflate := D }

/-- The gzwrite bundle from the four open block-function specs (as in `libz_safety_of_deflate`). -/
noncomputable def gzwriteBundleProducer_of_blocks (blk : BlockSpecsRest) : BundleProducer FrozenGzwriteSpecs :=
  GzwriteApi.gzwriteBundleProducer_of
    (fun prog gEnv m0 os0 h userExt =>
      (deflateBundleProducer_of_blocks blk prog gEnv m0 os0 h userExt (fun _ => False)).deflate)
    (fun prog gEnv m0 os0 h userExt =>
      (deflateBundleProducer_of_blocks blk prog gEnv m0 os0 h userExt (fun _ => False)).deflateParams)

/-- **`Goal.libz_safety` from the four open block-function specs.** -/
theorem libz_safety_of_blocks (blk : BlockSpecsRest) : Zlib.Spec.Goal.libz_safety :=
  libz_safety_of_deflate (deflateBundleProducer_of_blocks blk)

end Zlib.Proof.LibzAsm
