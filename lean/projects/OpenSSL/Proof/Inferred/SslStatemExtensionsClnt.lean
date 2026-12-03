import OpenSSL.Code.ssl.statem.«extensions_clnt.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/statem/extensions_clnt.c`: bodies proved under an inferred footprint

`is_ecdhe_group`, `is_ffdhe_group`, `ossl_check_const_OCSP_RESPID_sk_type`,
`ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type`, `ossl_is_grease_value`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslStatemExtensionsClnt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_ecdhe_group`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def is_ecdhe_group_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_is_ecdhe_group.params.map (·.ty)
  retTy := OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_is_ecdhe_group.retTy
  ghost := BitVec 16
  pre := fun g args =>
    ⌜args = [.int .u16 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_is_ecdhe_group.retTy rv⌝

theorem is_ecdhe_group_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "is_ecdhe_group" OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_is_ecdhe_group (is_ecdhe_group_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_ffdhe_group`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def is_ffdhe_group_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_is_ffdhe_group.params.map (·.ty)
  retTy := OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_is_ffdhe_group.retTy
  ghost := BitVec 16
  pre := fun g args =>
    ⌜args = [.int .u16 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_is_ffdhe_group.retTy rv⌝

theorem is_ffdhe_group_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "is_ffdhe_group" OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_is_ffdhe_group (is_ffdhe_group_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_const_OCSP_RESPID_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_OCSP_RESPID_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_ossl_check_const_OCSP_RESPID_sk_type.params.map (·.ty)
  retTy := OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_ossl_check_const_OCSP_RESPID_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_ossl_check_const_OCSP_RESPID_sk_type.retTy rv⌝

theorem ossl_check_const_OCSP_RESPID_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_OCSP_RESPID_sk_type" OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_ossl_check_const_OCSP_RESPID_sk_type (ossl_check_const_OCSP_RESPID_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type.params.map (·.ty)
  retTy := OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type.retTy rv⌝

theorem ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type" OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type (ossl_check_const_SRTP_PROTECTION_PROFILE_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_is_grease_value`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_is_grease_value_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_ossl_is_grease_value.params.map (·.ty)
  retTy := OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_ossl_is_grease_value.retTy
  ghost := BitVec 16
  pre := fun g args =>
    ⌜args = [.int .u16 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_ossl_is_grease_value.retTy rv⌝

theorem ossl_is_grease_value_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_is_grease_value" OpenSSL.SslStatem.ExtensionsClnt.sourceTU_fn_ossl_is_grease_value (ossl_is_grease_value_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.SslStatemExtensionsClnt
