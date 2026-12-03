import OpenSSL.Code.crypto.ml_kem.«ml_kem.c»
import OpenSSL.Proof.Inferred.CryptoMlKemMlKem
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ml_kem/ml_kem.c`: bodies that call functions

`constant_time_lt_32`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenSSL/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred2.CryptoMlKemMlKem

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `constant_time_lt_32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `constant_time_msb_32`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def constant_time_lt_32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlKem.MlKem.sourceTU_fn_constant_time_lt_32.params.map (·.ty)
  retTy := OpenSSL.CryptoMlKem.MlKem.sourceTU_fn_constant_time_lt_32.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoMlKem.MlKem.sourceTU_fn_constant_time_lt_32.retTy rv⌝

theorem constant_time_lt_32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "constant_time_lt_32" ++ prog.globalEnv).lookup "constant_time_msb_32" = none)
    (hce0 : enumConst? prog.tags "constant_time_msb_32" = none)
    (hcp0 : prog.fnProtos "constant_time_msb_32" = some ((OpenSSL.Proof.Inferred.CryptoMlKemMlKem.constant_time_msb_32_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoMlKemMlKem.constant_time_msb_32_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoMlKemMlKem.constant_time_msb_32_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "constant_time_msb_32" (OpenSSL.Proof.Inferred.CryptoMlKemMlKem.constant_time_msb_32_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "constant_time_lt_32" OpenSSL.CryptoMlKem.MlKem.sourceTU_fn_constant_time_lt_32 (constant_time_lt_32_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoMlKemMlKem
