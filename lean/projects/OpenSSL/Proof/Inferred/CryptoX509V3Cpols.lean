import OpenSSL.Code.crypto.x509.«v3_cpols.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/v3_cpols.c`: bodies proved under an inferred footprint

`CERTIFICATEPOLICIES_it`, `NOTICEREF_it`, `POLICYINFO_it`, `POLICYQUALINFO_adb`,
`POLICYQUALINFO_it`, `USERNOTICE_it`, `ossl_check_ASN1_INTEGER_sk_type`,
`ossl_check_ASN1_INTEGER_type`, `ossl_check_POLICYINFO_compfunc_type`,
`ossl_check_POLICYQUALINFO_type`, `ossl_check_const_ASN1_INTEGER_sk_type`,
`ossl_check_const_POLICYQUALINFO_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509V3Cpols

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CERTIFICATEPOLICIES_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CERTIFICATEPOLICIES_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_CERTIFICATEPOLICIES_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_CERTIFICATEPOLICIES_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_CERTIFICATEPOLICIES_it.retTy rv⌝

theorem CERTIFICATEPOLICIES_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CERTIFICATEPOLICIES_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CERTIFICATEPOLICIES_it" OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_CERTIFICATEPOLICIES_it (CERTIFICATEPOLICIES_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `NOTICEREF_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def NOTICEREF_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_NOTICEREF_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_NOTICEREF_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_NOTICEREF_it.retTy rv⌝

theorem NOTICEREF_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "NOTICEREF_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "NOTICEREF_it" OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_NOTICEREF_it (NOTICEREF_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `POLICYINFO_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def POLICYINFO_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_POLICYINFO_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_POLICYINFO_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_POLICYINFO_it.retTy rv⌝

theorem POLICYINFO_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "POLICYINFO_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "POLICYINFO_it" OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_POLICYINFO_it (POLICYINFO_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `POLICYQUALINFO_adb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def POLICYQUALINFO_adb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_POLICYQUALINFO_adb.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_POLICYQUALINFO_adb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_POLICYQUALINFO_adb.retTy rv⌝

theorem POLICYQUALINFO_adb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "POLICYQUALINFO_adb" ++ prog.globalEnv).lookup "internal_adb" = some (b0, (.const_ (.typedef "ASN1_ADB" (.structTy "ASN1_ADB_st"))))) :
    PCMBodyValid prog cfg ext n "POLICYQUALINFO_adb" OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_POLICYQUALINFO_adb (POLICYQUALINFO_adb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `POLICYQUALINFO_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def POLICYQUALINFO_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_POLICYQUALINFO_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_POLICYQUALINFO_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_POLICYQUALINFO_it.retTy rv⌝

theorem POLICYQUALINFO_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "POLICYQUALINFO_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "POLICYQUALINFO_it" OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_POLICYQUALINFO_it (POLICYQUALINFO_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `USERNOTICE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def USERNOTICE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_USERNOTICE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_USERNOTICE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_USERNOTICE_it.retTy rv⌝

theorem USERNOTICE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "USERNOTICE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "USERNOTICE_it" OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_USERNOTICE_it (USERNOTICE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_ASN1_INTEGER_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_ASN1_INTEGER_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_ASN1_INTEGER_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_ASN1_INTEGER_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_ASN1_INTEGER_sk_type.retTy rv⌝

theorem ossl_check_ASN1_INTEGER_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_ASN1_INTEGER_sk_type" OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_ASN1_INTEGER_sk_type (ossl_check_ASN1_INTEGER_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_ASN1_INTEGER_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_ASN1_INTEGER_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_ASN1_INTEGER_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_ASN1_INTEGER_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_ASN1_INTEGER_type.retTy rv⌝

theorem ossl_check_ASN1_INTEGER_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_ASN1_INTEGER_type" OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_ASN1_INTEGER_type (ossl_check_ASN1_INTEGER_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_POLICYINFO_compfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_POLICYINFO_compfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_POLICYINFO_compfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_POLICYINFO_compfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_POLICYINFO_compfunc_type.retTy rv⌝

theorem ossl_check_POLICYINFO_compfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_POLICYINFO_compfunc_type" OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_POLICYINFO_compfunc_type (ossl_check_POLICYINFO_compfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_POLICYQUALINFO_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_POLICYQUALINFO_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_POLICYQUALINFO_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_POLICYQUALINFO_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_POLICYQUALINFO_type.retTy rv⌝

theorem ossl_check_POLICYQUALINFO_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_POLICYQUALINFO_type" OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_POLICYQUALINFO_type (ossl_check_POLICYQUALINFO_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_ASN1_INTEGER_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_ASN1_INTEGER_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_const_ASN1_INTEGER_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_const_ASN1_INTEGER_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_const_ASN1_INTEGER_sk_type.retTy rv⌝

theorem ossl_check_const_ASN1_INTEGER_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_ASN1_INTEGER_sk_type" OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_const_ASN1_INTEGER_sk_type (ossl_check_const_ASN1_INTEGER_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_POLICYQUALINFO_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_POLICYQUALINFO_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_const_POLICYQUALINFO_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_const_POLICYQUALINFO_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_const_POLICYQUALINFO_sk_type.retTy rv⌝

theorem ossl_check_const_POLICYQUALINFO_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_POLICYQUALINFO_sk_type" OpenSSL.CryptoX509.V3Cpols.sourceTU_fn_ossl_check_const_POLICYQUALINFO_sk_type (ossl_check_const_POLICYQUALINFO_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509V3Cpols
