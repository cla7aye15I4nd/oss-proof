import OpenSSL.Code.providers.implementations.rands.«drbg_ctr.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/rands/drbg_ctr.c`: bodies proved under an inferred footprint

`drbg_ctr_gettable_ctx_params`, `drbg_ctr_init_lengths`, `drbg_ctr_settable_ctx_params`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersImplementationsRandsDrbgCtr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `drbg_ctr_gettable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def drbg_ctr_gettable_ctx_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsRands.DrbgCtr.sourceTU_fn_drbg_ctr_gettable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsRands.DrbgCtr.sourceTU_fn_drbg_ctr_gettable_ctx_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsRands.DrbgCtr.sourceTU_fn_drbg_ctr_gettable_ctx_params.retTy rv⌝

theorem drbg_ctr_gettable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "drbg_ctr_gettable_ctx_params" ++ prog.globalEnv).lookup "drbg_ctr_get_ctx_params_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 16)))) :
    PCMBodyValid prog cfg ext n "drbg_ctr_gettable_ctx_params" OpenSSL.ProvidersImplementationsRands.DrbgCtr.sourceTU_fn_drbg_ctr_gettable_ctx_params (drbg_ctr_gettable_ctx_params_inferred_spec prog.tags b2) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `drbg_ctr_init_lengths`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def drbg_ctr_init_lengths_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsRands.DrbgCtr.sourceTU_fn_drbg_ctr_init_lengths.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsRands.DrbgCtr.sourceTU_fn_drbg_ctr_init_lengths.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 240 < ptrDiffLimit ∧ g.2.2.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 144) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 160) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 168) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 176) (.typedef "size_t" (.int .u64)) ∗
    PointsTo tags g.1 (g.2.1 + 224) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 240) g.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsRands.DrbgCtr.sourceTU_fn_drbg_ctr_init_lengths.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 144) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 160) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 168) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 176) (.typedef "size_t" (.int .u64)) ∗
    PointsTo tags g.1 (g.2.1 + 224) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 240) g.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2)

theorem drbg_ctr_init_lengths_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "prov_drbg_st") "data" = some (240, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "prov_drbg_st") "max_request" = some (128, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "rand_drbg_ctr_st") "use_df" = some (48, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "prov_drbg_st") "min_entropylen" = some (136, (.typedef "size_t" (.int .u64))))
    (hfl4 : fieldLayout? prog.tags (.structTy "prov_drbg_st") "max_entropylen" = some (144, (.typedef "size_t" (.int .u64))))
    (hfl5 : fieldLayout? prog.tags (.structTy "prov_drbg_st") "min_noncelen" = some (152, (.typedef "size_t" (.int .u64))))
    (hfl6 : fieldLayout? prog.tags (.structTy "prov_drbg_st") "max_noncelen" = some (160, (.typedef "size_t" (.int .u64))))
    (hfl7 : fieldLayout? prog.tags (.structTy "prov_drbg_st") "max_perslen" = some (168, (.typedef "size_t" (.int .u64))))
    (hfl8 : fieldLayout? prog.tags (.structTy "prov_drbg_st") "max_adinlen" = some (176, (.typedef "size_t" (.int .u64))))
    (hfl9 : fieldLayout? prog.tags (.structTy "rand_drbg_ctr_st") "keylen" = some (40, (.typedef "size_t" (.int .u64))))
    (hfl10 : fieldLayout? prog.tags (.structTy "prov_drbg_st") "seedlen" = some (224, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "drbg_ctr_init_lengths" OpenSSL.ProvidersImplementationsRands.DrbgCtr.sourceTU_fn_drbg_ctr_init_lengths (drbg_ctr_init_lengths_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v10, v9, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `drbg_ctr_settable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def drbg_ctr_settable_ctx_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsRands.DrbgCtr.sourceTU_fn_drbg_ctr_settable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsRands.DrbgCtr.sourceTU_fn_drbg_ctr_settable_ctx_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsRands.DrbgCtr.sourceTU_fn_drbg_ctr_settable_ctx_params.retTy rv⌝

theorem drbg_ctr_settable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "drbg_ctr_settable_ctx_params" ++ prog.globalEnv).lookup "drbg_ctr_set_ctx_params_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 7)))) :
    PCMBodyValid prog cfg ext n "drbg_ctr_settable_ctx_params" OpenSSL.ProvidersImplementationsRands.DrbgCtr.sourceTU_fn_drbg_ctr_settable_ctx_params (drbg_ctr_settable_ctx_params_inferred_spec prog.tags b2) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersImplementationsRandsDrbgCtr
