import OpenSSL.Code.crypto.bn.«bn_nist.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/bn/bn_nist.c`: bodies proved under an inferred footprint

`BN_get0_nist_prime_192`, `BN_get0_nist_prime_224`, `BN_get0_nist_prime_256`,
`BN_get0_nist_prime_384`, `BN_get0_nist_prime_521`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoBnBnNist

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_get0_nist_prime_192`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BN_get0_nist_prime_192_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_192.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_192.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_192.retTy rv⌝

theorem BN_get0_nist_prime_192_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "BN_get0_nist_prime_192" ++ prog.globalEnv).lookup "ossl_bignum_nist_p_192" = some (b0, (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "BN_get0_nist_prime_192" OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_192 (BN_get0_nist_prime_192_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_get0_nist_prime_224`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BN_get0_nist_prime_224_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_224.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_224.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_224.retTy rv⌝

theorem BN_get0_nist_prime_224_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "BN_get0_nist_prime_224" ++ prog.globalEnv).lookup "ossl_bignum_nist_p_224" = some (b0, (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "BN_get0_nist_prime_224" OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_224 (BN_get0_nist_prime_224_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_get0_nist_prime_256`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BN_get0_nist_prime_256_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_256.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_256.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_256.retTy rv⌝

theorem BN_get0_nist_prime_256_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "BN_get0_nist_prime_256" ++ prog.globalEnv).lookup "ossl_bignum_nist_p_256" = some (b0, (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "BN_get0_nist_prime_256" OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_256 (BN_get0_nist_prime_256_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_get0_nist_prime_384`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BN_get0_nist_prime_384_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_384.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_384.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_384.retTy rv⌝

theorem BN_get0_nist_prime_384_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "BN_get0_nist_prime_384" ++ prog.globalEnv).lookup "ossl_bignum_nist_p_384" = some (b0, (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "BN_get0_nist_prime_384" OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_384 (BN_get0_nist_prime_384_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BN_get0_nist_prime_521`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BN_get0_nist_prime_521_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_521.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_521.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_521.retTy rv⌝

theorem BN_get0_nist_prime_521_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "BN_get0_nist_prime_521" ++ prog.globalEnv).lookup "ossl_bignum_nist_p_521" = some (b0, (.const_ (.typedef "BIGNUM" (.structTy "bignum_st"))))) :
    PCMBodyValid prog cfg ext n "BN_get0_nist_prime_521" OpenSSL.CryptoBn.BnNist.sourceTU_fn_BN_get0_nist_prime_521 (BN_get0_nist_prime_521_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoBnBnNist
