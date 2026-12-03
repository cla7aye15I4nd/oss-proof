import OpenSSL.Code.crypto.bn.«bn_prime.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/bn/bn_prime.c`: bodies proved under an inferred footprint

`bn_mr_min_checks`, `calc_trial_divisions`, `ossl_bn_get0_small_factors`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoBnBnPrime

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bn_mr_min_checks`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def bn_mr_min_checks_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnPrime.sourceTU_fn_bn_mr_min_checks.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnPrime.sourceTU_fn_bn_mr_min_checks.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBn.BnPrime.sourceTU_fn_bn_mr_min_checks.retTy rv⌝

theorem bn_mr_min_checks_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "bn_mr_min_checks" OpenSSL.CryptoBn.BnPrime.sourceTU_fn_bn_mr_min_checks (bn_mr_min_checks_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `calc_trial_divisions`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def calc_trial_divisions_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnPrime.sourceTU_fn_calc_trial_divisions.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnPrime.sourceTU_fn_calc_trial_divisions.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBn.BnPrime.sourceTU_fn_calc_trial_divisions.retTy rv⌝

theorem calc_trial_divisions_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "calc_trial_divisions" OpenSSL.CryptoBn.BnPrime.sourceTU_fn_calc_trial_divisions (calc_trial_divisions_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_bn_get0_small_factors`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_bn_get0_small_factors_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnPrime.sourceTU_fn_ossl_bn_get0_small_factors.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnPrime.sourceTU_fn_ossl_bn_get0_small_factors.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBn.BnPrime.sourceTU_fn_ossl_bn_get0_small_factors.retTy rv⌝

theorem ossl_bn_get0_small_factors_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ossl_bn_get0_small_factors" ++ prog.globalEnv).lookup "_bignum_small_prime_factors" = some (b0, (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_bn_get0_small_factors" OpenSSL.CryptoBn.BnPrime.sourceTU_fn_ossl_bn_get0_small_factors (ossl_bn_get0_small_factors_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoBnBnPrime
