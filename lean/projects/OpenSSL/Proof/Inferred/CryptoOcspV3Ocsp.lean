import OpenSSL.Code.crypto.ocsp.«v3_ocsp.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ocsp/v3_ocsp.c`: bodies proved under an inferred footprint

`i2r_ocsp_nocheck`, `ossl_check_const_ACCESS_DESCRIPTION_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoOcspV3Ocsp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `i2r_ocsp_nocheck`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def i2r_ocsp_nocheck_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.V3Ocsp.sourceTU_fn_i2r_ocsp_nocheck.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.V3Ocsp.sourceTU_fn_i2r_ocsp_nocheck.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.V3Ocsp.sourceTU_fn_i2r_ocsp_nocheck.retTy rv⌝

theorem i2r_ocsp_nocheck_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "i2r_ocsp_nocheck" OpenSSL.CryptoOcsp.V3Ocsp.sourceTU_fn_i2r_ocsp_nocheck (i2r_ocsp_nocheck_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_const_ACCESS_DESCRIPTION_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_ACCESS_DESCRIPTION_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.V3Ocsp.sourceTU_fn_ossl_check_const_ACCESS_DESCRIPTION_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.V3Ocsp.sourceTU_fn_ossl_check_const_ACCESS_DESCRIPTION_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.V3Ocsp.sourceTU_fn_ossl_check_const_ACCESS_DESCRIPTION_sk_type.retTy rv⌝

theorem ossl_check_const_ACCESS_DESCRIPTION_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_ACCESS_DESCRIPTION_sk_type" OpenSSL.CryptoOcsp.V3Ocsp.sourceTU_fn_ossl_check_const_ACCESS_DESCRIPTION_sk_type (ossl_check_const_ACCESS_DESCRIPTION_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoOcspV3Ocsp
