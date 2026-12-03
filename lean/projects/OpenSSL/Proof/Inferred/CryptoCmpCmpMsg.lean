import OpenSSL.Code.crypto.cmp.«cmp_msg.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/cmp/cmp_msg.c`: bodies proved under an inferred footprint

`ossl_check_OSSL_CMP_CERTRESPONSE_sk_type`, `ossl_check_OSSL_CMP_CERTRESPONSE_type`,
`ossl_check_OSSL_CMP_CERTSTATUS_sk_type`, `ossl_check_OSSL_CMP_CERTSTATUS_type`,
`ossl_check_OSSL_CMP_PKISI_sk_type`, `ossl_check_OSSL_CMP_PKISI_type`,
`ossl_check_OSSL_CRMF_CERTID_sk_type`, `ossl_check_OSSL_CRMF_CERTID_type`,
`ossl_check_OSSL_CRMF_MSG_sk_type`, `ossl_check_OSSL_CRMF_MSG_type`,
`ossl_check_const_OSSL_CRMF_MSG_sk_type`, `ossl_check_const_X509_EXTENSION_sk_type`,
`ossl_cmp_bodytype_to_string`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoCmpCmpMsg

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_OSSL_CMP_CERTRESPONSE_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CMP_CERTRESPONSE_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_CERTRESPONSE_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_CERTRESPONSE_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_CERTRESPONSE_sk_type.retTy rv⌝

theorem ossl_check_OSSL_CMP_CERTRESPONSE_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CMP_CERTRESPONSE_sk_type" OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_CERTRESPONSE_sk_type (ossl_check_OSSL_CMP_CERTRESPONSE_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OSSL_CMP_CERTRESPONSE_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CMP_CERTRESPONSE_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_CERTRESPONSE_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_CERTRESPONSE_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_CERTRESPONSE_type.retTy rv⌝

theorem ossl_check_OSSL_CMP_CERTRESPONSE_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CMP_CERTRESPONSE_type" OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_CERTRESPONSE_type (ossl_check_OSSL_CMP_CERTRESPONSE_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OSSL_CMP_CERTSTATUS_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CMP_CERTSTATUS_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_CERTSTATUS_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_CERTSTATUS_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_CERTSTATUS_sk_type.retTy rv⌝

theorem ossl_check_OSSL_CMP_CERTSTATUS_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CMP_CERTSTATUS_sk_type" OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_CERTSTATUS_sk_type (ossl_check_OSSL_CMP_CERTSTATUS_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OSSL_CMP_CERTSTATUS_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CMP_CERTSTATUS_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_CERTSTATUS_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_CERTSTATUS_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_CERTSTATUS_type.retTy rv⌝

theorem ossl_check_OSSL_CMP_CERTSTATUS_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CMP_CERTSTATUS_type" OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_CERTSTATUS_type (ossl_check_OSSL_CMP_CERTSTATUS_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OSSL_CMP_PKISI_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CMP_PKISI_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_PKISI_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_PKISI_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_PKISI_sk_type.retTy rv⌝

theorem ossl_check_OSSL_CMP_PKISI_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CMP_PKISI_sk_type" OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_PKISI_sk_type (ossl_check_OSSL_CMP_PKISI_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OSSL_CMP_PKISI_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CMP_PKISI_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_PKISI_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_PKISI_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_PKISI_type.retTy rv⌝

theorem ossl_check_OSSL_CMP_PKISI_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CMP_PKISI_type" OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CMP_PKISI_type (ossl_check_OSSL_CMP_PKISI_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OSSL_CRMF_CERTID_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CRMF_CERTID_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CRMF_CERTID_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CRMF_CERTID_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CRMF_CERTID_sk_type.retTy rv⌝

theorem ossl_check_OSSL_CRMF_CERTID_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CRMF_CERTID_sk_type" OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CRMF_CERTID_sk_type (ossl_check_OSSL_CRMF_CERTID_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OSSL_CRMF_CERTID_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CRMF_CERTID_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CRMF_CERTID_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CRMF_CERTID_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CRMF_CERTID_type.retTy rv⌝

theorem ossl_check_OSSL_CRMF_CERTID_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CRMF_CERTID_type" OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CRMF_CERTID_type (ossl_check_OSSL_CRMF_CERTID_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OSSL_CRMF_MSG_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CRMF_MSG_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CRMF_MSG_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CRMF_MSG_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CRMF_MSG_sk_type.retTy rv⌝

theorem ossl_check_OSSL_CRMF_MSG_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CRMF_MSG_sk_type" OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CRMF_MSG_sk_type (ossl_check_OSSL_CRMF_MSG_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OSSL_CRMF_MSG_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CRMF_MSG_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CRMF_MSG_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CRMF_MSG_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CRMF_MSG_type.retTy rv⌝

theorem ossl_check_OSSL_CRMF_MSG_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CRMF_MSG_type" OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_OSSL_CRMF_MSG_type (ossl_check_OSSL_CRMF_MSG_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_OSSL_CRMF_MSG_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_OSSL_CRMF_MSG_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_const_OSSL_CRMF_MSG_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_const_OSSL_CRMF_MSG_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_const_OSSL_CRMF_MSG_sk_type.retTy rv⌝

theorem ossl_check_const_OSSL_CRMF_MSG_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_OSSL_CRMF_MSG_sk_type" OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_const_OSSL_CRMF_MSG_sk_type (ossl_check_const_OSSL_CRMF_MSG_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_X509_EXTENSION_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_X509_EXTENSION_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_const_X509_EXTENSION_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_const_X509_EXTENSION_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_const_X509_EXTENSION_sk_type.retTy rv⌝

theorem ossl_check_const_X509_EXTENSION_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_X509_EXTENSION_sk_type" OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_check_const_X509_EXTENSION_sk_type (ossl_check_const_X509_EXTENSION_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_cmp_bodytype_to_string`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_cmp_bodytype_to_string_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_cmp_bodytype_to_string.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_cmp_bodytype_to_string.retTy
  ghost := BitVec 32 × Frac × List Val
  pre := fun g args =>
    ⌜args = [.int .i32 g.1] ∧ g.2.2.length = 27⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.ptr (.const_ (.int .i8))) g.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_cmp_bodytype_to_string.retTy rv⌝

theorem ossl_cmp_bodytype_to_string_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "ossl_cmp_bodytype_to_string" ++ prog.globalEnv).lookup "type_names" = some (b1, (.array (.const_ (.ptr (.const_ (.int .i8)))) (some 27)))) :
    PCMBodyValid prog cfg ext n "ossl_cmp_bodytype_to_string" OpenSSL.CryptoCmp.CmpMsg.sourceTU_fn_ossl_cmp_bodytype_to_string (ossl_cmp_bodytype_to_string_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, vs0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoCmpCmpMsg
