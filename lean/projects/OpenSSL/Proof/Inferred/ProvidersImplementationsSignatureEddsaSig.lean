import OpenSSL.Code.providers.implementations.signature.«eddsa_sig.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/signature/eddsa_sig.c`: bodies proved under an inferred footprint

`ed25519_sigalg_query_key_types`, `ed448_sigalg_query_key_types`, `eddsa_gettable_ctx_params`,
`eddsa_settable_ctx_params`, `eddsa_settable_variant_ctx_params`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersImplementationsSignatureEddsaSig

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ed25519_sigalg_query_key_types`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ed25519_sigalg_query_key_types_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_ed25519_sigalg_query_key_types.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_ed25519_sigalg_query_key_types.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_ed25519_sigalg_query_key_types.retTy rv⌝

theorem ed25519_sigalg_query_key_types_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ed25519_sigalg_query_key_types" ++ prog.globalEnv).lookup "keytypes" = some (b0, (.array (.ptr (.const_ (.int .i8))) (some 2)))) :
    PCMBodyValid prog cfg ext n "ed25519_sigalg_query_key_types" OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_ed25519_sigalg_query_key_types (ed25519_sigalg_query_key_types_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ed448_sigalg_query_key_types`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ed448_sigalg_query_key_types_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_ed448_sigalg_query_key_types.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_ed448_sigalg_query_key_types.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_ed448_sigalg_query_key_types.retTy rv⌝

theorem ed448_sigalg_query_key_types_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ed448_sigalg_query_key_types" ++ prog.globalEnv).lookup "keytypes" = some (b0, (.array (.ptr (.const_ (.int .i8))) (some 2)))) :
    PCMBodyValid prog cfg ext n "ed448_sigalg_query_key_types" OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_ed448_sigalg_query_key_types (ed448_sigalg_query_key_types_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `eddsa_gettable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def eddsa_gettable_ctx_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_eddsa_gettable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_eddsa_gettable_ctx_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_eddsa_gettable_ctx_params.retTy rv⌝

theorem eddsa_gettable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "eddsa_gettable_ctx_params" ++ prog.globalEnv).lookup "eddsa_get_ctx_params_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 2)))) :
    PCMBodyValid prog cfg ext n "eddsa_gettable_ctx_params" OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_eddsa_gettable_ctx_params (eddsa_gettable_ctx_params_inferred_spec prog.tags b2) := by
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

/-- `eddsa_settable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def eddsa_settable_ctx_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_eddsa_settable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_eddsa_settable_ctx_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_eddsa_settable_ctx_params.retTy rv⌝

theorem eddsa_settable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "eddsa_settable_ctx_params" ++ prog.globalEnv).lookup "eddsa_set_ctx_params_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 3)))) :
    PCMBodyValid prog cfg ext n "eddsa_settable_ctx_params" OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_eddsa_settable_ctx_params (eddsa_settable_ctx_params_inferred_spec prog.tags b2) := by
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

/-- `eddsa_settable_variant_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def eddsa_settable_variant_ctx_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_eddsa_settable_variant_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_eddsa_settable_variant_ctx_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_eddsa_settable_variant_ctx_params.retTy rv⌝

theorem eddsa_settable_variant_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "eddsa_settable_variant_ctx_params" ++ prog.globalEnv).lookup "eddsa_set_variant_ctx_params_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 2)))) :
    PCMBodyValid prog cfg ext n "eddsa_settable_variant_ctx_params" OpenSSL.ProvidersImplementationsSignature.EddsaSig.sourceTU_fn_eddsa_settable_variant_ctx_params (eddsa_settable_variant_ctx_params_inferred_spec prog.tags b2) := by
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

end OpenSSL.Proof.Inferred.ProvidersImplementationsSignatureEddsaSig
