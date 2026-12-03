import OpenSSL.Code.providers.implementations.skeymgmt.«generic.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/skeymgmt/generic.c`: bodies proved under an inferred footprint

`generic_get_algorithm_id`, `generic_get_key_id`, `generic_get_local_keyid`,
`generic_imp_settable_params`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersImplementationsSkeymgmtGeneric

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `generic_get_algorithm_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def generic_get_algorithm_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsSkeymgmt.Generic.sourceTU_fn_generic_get_algorithm_id.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsSkeymgmt.Generic.sourceTU_fn_generic_get_algorithm_id.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64 × Val × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsSkeymgmt.Generic.sourceTU_fn_generic_get_algorithm_id.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))

theorem generic_get_algorithm_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "prov_skey_st") "algorithm_oid" = some (56, (.ptr (.int .u8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "prov_skey_st") "algorithm_oid_len" = some (64, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "prov_skey_st") "algorithm_params" = some (72, (.ptr (.int .u8))))
    (hfl3 : fieldLayout? prog.tags (.structTy "prov_skey_st") "algorithm_params_len" = some (80, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "generic_get_algorithm_id" OpenSSL.ProvidersImplementationsSkeymgmt.Generic.sourceTU_fn_generic_get_algorithm_id (generic_get_algorithm_id_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, q, v0, v2, v4, v6⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `generic_get_key_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def generic_get_key_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsSkeymgmt.Generic.sourceTU_fn_generic_get_key_id.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsSkeymgmt.Generic.sourceTU_fn_generic_get_key_id.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsSkeymgmt.Generic.sourceTU_fn_generic_get_key_id.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem generic_get_key_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "prov_skey_st") "alias" = some (32, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "generic_get_key_id" OpenSSL.ProvidersImplementationsSkeymgmt.Generic.sourceTU_fn_generic_get_key_id (generic_get_key_id_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `generic_get_local_keyid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def generic_get_local_keyid_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsSkeymgmt.Generic.sourceTU_fn_generic_get_local_keyid.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsSkeymgmt.Generic.sourceTU_fn_generic_get_local_keyid.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersImplementationsSkeymgmt.Generic.sourceTU_fn_generic_get_local_keyid.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.2.2.1 (.ptr (.int .u8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.int .u8))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64))

theorem generic_get_local_keyid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "prov_skey_st") "local_keyid" = some (40, (.ptr (.int .u8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "prov_skey_st") "local_keyid_len" = some (48, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "generic_get_local_keyid" OpenSSL.ProvidersImplementationsSkeymgmt.Generic.sourceTU_fn_generic_get_local_keyid (generic_get_local_keyid_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `generic_imp_settable_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def generic_imp_settable_params_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsSkeymgmt.Generic.sourceTU_fn_generic_imp_settable_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsSkeymgmt.Generic.sourceTU_fn_generic_imp_settable_params.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsSkeymgmt.Generic.sourceTU_fn_generic_imp_settable_params.retTy rv⌝

theorem generic_imp_settable_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "generic_imp_settable_params" ++ prog.globalEnv).lookup "generic_skey_import_list" = some (b1, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 6)))) :
    PCMBodyValid prog cfg ext n "generic_imp_settable_params" OpenSSL.ProvidersImplementationsSkeymgmt.Generic.sourceTU_fn_generic_imp_settable_params (generic_imp_settable_params_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersImplementationsSkeymgmtGeneric
