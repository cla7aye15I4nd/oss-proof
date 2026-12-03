import OpenSSL.Code.providers.implementations.keymgmt.«rsa_kmgmt.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/keymgmt/rsa_kmgmt.c`: bodies proved under an inferred footprint

`rsa_gen_settable_params`, `rsa_gettable_params`, `rsa_imexport_type_select`,
`rsa_query_operation_name`, `rsapss_gen_settable_params`, `rsapss_gettable_params`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersImplementationsKeymgmtRsaKmgmt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `rsa_gen_settable_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def rsa_gen_settable_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsa_gen_settable_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsa_gen_settable_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsa_gen_settable_params.retTy rv⌝

theorem rsa_gen_settable_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "rsa_gen_settable_params" ++ prog.globalEnv).lookup "rsa_gen_set_params_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 6)))) :
    PCMBodyValid prog cfg ext n "rsa_gen_settable_params" OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsa_gen_settable_params (rsa_gen_settable_params_inferred_spec prog.tags b2) := by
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

/-- `rsa_gettable_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def rsa_gettable_params_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsa_gettable_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsa_gettable_params.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsa_gettable_params.retTy rv⌝

theorem rsa_gettable_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "rsa_gettable_params" ++ prog.globalEnv).lookup "rsa_get_params_list" = some (b1, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 38)))) :
    PCMBodyValid prog cfg ext n "rsa_gettable_params" OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsa_gettable_params (rsa_gettable_params_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `rsa_imexport_type_select`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def rsa_imexport_type_select_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsa_imexport_type_select.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsa_imexport_type_select.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsa_imexport_type_select.retTy rv⌝

theorem rsa_imexport_type_select_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "RSA_IMEXPORT_TYPE_NONE" = some 0)
    (hgl0 : (prog.fnStatics "rsa_imexport_type_select" ++ prog.globalEnv).lookup "RSA_IMEXPORT_TYPE_NONE" = none)
    (hen1 : enumConst? prog.tags "RSA_IMEXPORT_TYPE_OTHER" = some 1)
    (hgl1 : (prog.fnStatics "rsa_imexport_type_select" ++ prog.globalEnv).lookup "RSA_IMEXPORT_TYPE_OTHER" = none)
    (hen2 : enumConst? prog.tags "RSA_IMEXPORT_TYPE_KEY" = some 2)
    (hgl2 : (prog.fnStatics "rsa_imexport_type_select" ++ prog.globalEnv).lookup "RSA_IMEXPORT_TYPE_KEY" = none) :
    PCMBodyValid prog cfg ext n "rsa_imexport_type_select" OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsa_imexport_type_select (rsa_imexport_type_select_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `rsa_query_operation_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def rsa_query_operation_name_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsa_query_operation_name.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsa_query_operation_name.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsa_query_operation_name.retTy rv⌝

theorem rsa_query_operation_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "rsa_query_operation_name" OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsa_query_operation_name (rsa_query_operation_name_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `rsapss_gen_settable_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def rsapss_gen_settable_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsapss_gen_settable_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsapss_gen_settable_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsapss_gen_settable_params.retTy rv⌝

theorem rsapss_gen_settable_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "rsapss_gen_settable_params" ++ prog.globalEnv).lookup "rsapss_gen_set_params_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 11)))) :
    PCMBodyValid prog cfg ext n "rsapss_gen_settable_params" OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsapss_gen_settable_params (rsapss_gen_settable_params_inferred_spec prog.tags b2) := by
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

/-- `rsapss_gettable_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def rsapss_gettable_params_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsapss_gettable_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsapss_gettable_params.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsapss_gettable_params.retTy rv⌝

theorem rsapss_gettable_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "rsapss_gettable_params" ++ prog.globalEnv).lookup "rsapss_get_params_list" = some (b1, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 43)))) :
    PCMBodyValid prog cfg ext n "rsapss_gettable_params" OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt.sourceTU_fn_rsapss_gettable_params (rsapss_gettable_params_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersImplementationsKeymgmtRsaKmgmt
