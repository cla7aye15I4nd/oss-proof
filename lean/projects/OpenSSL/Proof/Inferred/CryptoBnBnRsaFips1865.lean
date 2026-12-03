import OpenSSL.Code.crypto.bn.«bn_rsa_fips186_5.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/bn/bn_rsa_fips186_5.c`: bodies proved under an inferred footprint

`bn_rsa_fips186_5_aux_prime_MR_rounds`,
`bn_rsa_fips186_5_aux_prime_max_sum_size_for_prob_primes`, `bn_rsa_fips186_5_aux_prime_min_size`,
`bn_rsa_fips186_5_prime_MR_rounds`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoBnBnRsaFips1865

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bn_rsa_fips186_5_aux_prime_MR_rounds`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def bn_rsa_fips186_5_aux_prime_MR_rounds_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnRsaFips1865.sourceTU_fn_bn_rsa_fips186_5_aux_prime_MR_rounds.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnRsaFips1865.sourceTU_fn_bn_rsa_fips186_5_aux_prime_MR_rounds.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBn.BnRsaFips1865.sourceTU_fn_bn_rsa_fips186_5_aux_prime_MR_rounds.retTy rv⌝

theorem bn_rsa_fips186_5_aux_prime_MR_rounds_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "bn_rsa_fips186_5_aux_prime_MR_rounds" OpenSSL.CryptoBn.BnRsaFips1865.sourceTU_fn_bn_rsa_fips186_5_aux_prime_MR_rounds (bn_rsa_fips186_5_aux_prime_MR_rounds_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bn_rsa_fips186_5_aux_prime_max_sum_size_for_prob_primes`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def bn_rsa_fips186_5_aux_prime_max_sum_size_for_prob_primes_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnRsaFips1865.sourceTU_fn_bn_rsa_fips186_5_aux_prime_max_sum_size_for_prob_primes.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnRsaFips1865.sourceTU_fn_bn_rsa_fips186_5_aux_prime_max_sum_size_for_prob_primes.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBn.BnRsaFips1865.sourceTU_fn_bn_rsa_fips186_5_aux_prime_max_sum_size_for_prob_primes.retTy rv⌝

theorem bn_rsa_fips186_5_aux_prime_max_sum_size_for_prob_primes_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "bn_rsa_fips186_5_aux_prime_max_sum_size_for_prob_primes" OpenSSL.CryptoBn.BnRsaFips1865.sourceTU_fn_bn_rsa_fips186_5_aux_prime_max_sum_size_for_prob_primes (bn_rsa_fips186_5_aux_prime_max_sum_size_for_prob_primes_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bn_rsa_fips186_5_aux_prime_min_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def bn_rsa_fips186_5_aux_prime_min_size_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnRsaFips1865.sourceTU_fn_bn_rsa_fips186_5_aux_prime_min_size.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnRsaFips1865.sourceTU_fn_bn_rsa_fips186_5_aux_prime_min_size.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBn.BnRsaFips1865.sourceTU_fn_bn_rsa_fips186_5_aux_prime_min_size.retTy rv⌝

theorem bn_rsa_fips186_5_aux_prime_min_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "bn_rsa_fips186_5_aux_prime_min_size" OpenSSL.CryptoBn.BnRsaFips1865.sourceTU_fn_bn_rsa_fips186_5_aux_prime_min_size (bn_rsa_fips186_5_aux_prime_min_size_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bn_rsa_fips186_5_prime_MR_rounds`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def bn_rsa_fips186_5_prime_MR_rounds_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnRsaFips1865.sourceTU_fn_bn_rsa_fips186_5_prime_MR_rounds.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnRsaFips1865.sourceTU_fn_bn_rsa_fips186_5_prime_MR_rounds.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBn.BnRsaFips1865.sourceTU_fn_bn_rsa_fips186_5_prime_MR_rounds.retTy rv⌝

theorem bn_rsa_fips186_5_prime_MR_rounds_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "bn_rsa_fips186_5_prime_MR_rounds" OpenSSL.CryptoBn.BnRsaFips1865.sourceTU_fn_bn_rsa_fips186_5_prime_MR_rounds (bn_rsa_fips186_5_prime_MR_rounds_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoBnBnRsaFips1865
