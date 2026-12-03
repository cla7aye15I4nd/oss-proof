import OpenSSL.Code.providers.implementations.encode_decode.«decode_pvk2key.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/encode_decode/decode_pvk2key.c`: bodies proved under an inferred footprint

`pvk2key_does_selection`, `pvk2key_settable_ctx_params`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersImplementationsEncodeDecodeDecodePvk2key

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `pvk2key_does_selection`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def pvk2key_does_selection_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsEncodeDecode.DecodePvk2key.sourceTU_fn_pvk2key_does_selection.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsEncodeDecode.DecodePvk2key.sourceTU_fn_pvk2key_does_selection.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsEncodeDecode.DecodePvk2key.sourceTU_fn_pvk2key_does_selection.retTy rv⌝

theorem pvk2key_does_selection_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "pvk2key_does_selection" OpenSSL.ProvidersImplementationsEncodeDecode.DecodePvk2key.sourceTU_fn_pvk2key_does_selection (pvk2key_does_selection_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `pvk2key_settable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def pvk2key_settable_ctx_params_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsEncodeDecode.DecodePvk2key.sourceTU_fn_pvk2key_settable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsEncodeDecode.DecodePvk2key.sourceTU_fn_pvk2key_settable_ctx_params.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsEncodeDecode.DecodePvk2key.sourceTU_fn_pvk2key_settable_ctx_params.retTy rv⌝

theorem pvk2key_settable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "pvk2key_settable_ctx_params" ++ prog.globalEnv).lookup "pvk2key_set_ctx_params_list" = some (b1, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 2)))) :
    PCMBodyValid prog cfg ext n "pvk2key_settable_ctx_params" OpenSSL.ProvidersImplementationsEncodeDecode.DecodePvk2key.sourceTU_fn_pvk2key_settable_ctx_params (pvk2key_settable_ctx_params_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersImplementationsEncodeDecodeDecodePvk2key
