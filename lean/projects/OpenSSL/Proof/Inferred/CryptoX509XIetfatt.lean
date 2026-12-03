import OpenSSL.Code.crypto.x509.«x_ietfatt.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/x_ietfatt.c`: bodies proved under an inferred footprint

`OSSL_IETF_ATTR_SYNTAX_VALUE_it`, `OSSL_IETF_ATTR_SYNTAX_get0_policyAuthority`,
`OSSL_IETF_ATTR_SYNTAX_it`, `ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type`,
`ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_type`,
`ossl_check_const_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509XIetfatt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_IETF_ATTR_SYNTAX_VALUE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_IETF_ATTR_SYNTAX_VALUE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_OSSL_IETF_ATTR_SYNTAX_VALUE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_OSSL_IETF_ATTR_SYNTAX_VALUE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_OSSL_IETF_ATTR_SYNTAX_VALUE_it.retTy rv⌝

theorem OSSL_IETF_ATTR_SYNTAX_VALUE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_IETF_ATTR_SYNTAX_VALUE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_IETF_ATTR_SYNTAX_VALUE_it" OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_OSSL_IETF_ATTR_SYNTAX_VALUE_it (OSSL_IETF_ATTR_SYNTAX_VALUE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_IETF_ATTR_SYNTAX_get0_policyAuthority`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_IETF_ATTR_SYNTAX_get0_policyAuthority_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_OSSL_IETF_ATTR_SYNTAX_get0_policyAuthority.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_OSSL_IETF_ATTR_SYNTAX_get0_policyAuthority.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "GENERAL_NAMES" (.structTy "stack_st_GENERAL_NAME"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_OSSL_IETF_ATTR_SYNTAX_get0_policyAuthority.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "GENERAL_NAMES" (.structTy "stack_st_GENERAL_NAME"))) g.2.2.2

theorem OSSL_IETF_ATTR_SYNTAX_get0_policyAuthority_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "OSSL_IETF_ATTR_SYNTAX_st") "policyAuthority" = some (0, (.ptr (.typedef "GENERAL_NAMES" (.structTy "stack_st_GENERAL_NAME"))))) :
    PCMBodyValid prog cfg ext n "OSSL_IETF_ATTR_SYNTAX_get0_policyAuthority" OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_OSSL_IETF_ATTR_SYNTAX_get0_policyAuthority (OSSL_IETF_ATTR_SYNTAX_get0_policyAuthority_inferred_spec prog.tags) := by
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

/-- `OSSL_IETF_ATTR_SYNTAX_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_IETF_ATTR_SYNTAX_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_OSSL_IETF_ATTR_SYNTAX_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_OSSL_IETF_ATTR_SYNTAX_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_OSSL_IETF_ATTR_SYNTAX_it.retTy rv⌝

theorem OSSL_IETF_ATTR_SYNTAX_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_IETF_ATTR_SYNTAX_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_IETF_ATTR_SYNTAX_it" OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_OSSL_IETF_ATTR_SYNTAX_it (OSSL_IETF_ATTR_SYNTAX_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type.retTy rv⌝

theorem ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type" OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type (ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_type.retTy rv⌝

theorem ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_type" OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_type (ossl_check_OSSL_IETF_ATTR_SYNTAX_VALUE_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_ossl_check_const_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_ossl_check_const_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_ossl_check_const_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type.retTy rv⌝

theorem ossl_check_const_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type" OpenSSL.CryptoX509.XIetfatt.sourceTU_fn_ossl_check_const_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type (ossl_check_const_OSSL_IETF_ATTR_SYNTAX_VALUE_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509XIetfatt
