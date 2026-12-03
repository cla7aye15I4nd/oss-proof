import OpenSSL.Code.crypto.rand.«rand_meth.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/rand/rand_meth.c`: bodies proved under an inferred footprint

`RAND_OpenSSL`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoRandRandMeth

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RAND_OpenSSL`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RAND_OpenSSL_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRand.RandMeth.sourceTU_fn_RAND_OpenSSL.params.map (·.ty)
  retTy := OpenSSL.CryptoRand.RandMeth.sourceTU_fn_RAND_OpenSSL.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoRand.RandMeth.sourceTU_fn_RAND_OpenSSL.retTy rv⌝

theorem RAND_OpenSSL_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "RAND_OpenSSL" ++ prog.globalEnv).lookup "ossl_rand_meth" = some (b0, (.typedef "RAND_METHOD" (.structTy "rand_meth_st")))) :
    PCMBodyValid prog cfg ext n "RAND_OpenSSL" OpenSSL.CryptoRand.RandMeth.sourceTU_fn_RAND_OpenSSL (RAND_OpenSSL_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoRandRandMeth
