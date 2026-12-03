import OpenSSL.Code.crypto.modes.«siv128.c»
import OpenSSL.Proof.Inferred.CryptoModesSiv128
import SepLogic.PCM.AutoSegment

/-!
# `crypto/modes/siv128.c`: bodies that call functions

`byteswap8`.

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

namespace OpenSSL.Proof.Inferred2.CryptoModesSiv128

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `byteswap8`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `rotl8`, `rotr8`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def byteswap8_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoModes.Siv128.sourceTU_fn_byteswap8.params.map (·.ty)
  retTy := OpenSSL.CryptoModes.Siv128.sourceTU_fn_byteswap8.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoModes.Siv128.sourceTU_fn_byteswap8.retTy rv⌝

theorem byteswap8_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "byteswap8" ++ prog.globalEnv).lookup "rotl8" = none)
    (hce0 : enumConst? prog.tags "rotl8" = none)
    (hcp0 : prog.fnProtos "rotl8" = some ((OpenSSL.Proof.Inferred.CryptoModesSiv128.rotl8_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoModesSiv128.rotl8_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoModesSiv128.rotl8_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "rotl8" (OpenSSL.Proof.Inferred.CryptoModesSiv128.rotl8_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "byteswap8" ++ prog.globalEnv).lookup "rotr8" = none)
    (hce1 : enumConst? prog.tags "rotr8" = none)
    (hcp1 : prog.fnProtos "rotr8" = some ((OpenSSL.Proof.Inferred.CryptoModesSiv128.rotr8_inferred_spec prog.tags).retTy, (OpenSSL.Proof.Inferred.CryptoModesSiv128.rotr8_inferred_spec prog.tags).paramTys, (OpenSSL.Proof.Inferred.CryptoModesSiv128.rotr8_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "rotr8" (OpenSSL.Proof.Inferred.CryptoModesSiv128.rotr8_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "byteswap8" OpenSSL.CryptoModes.Siv128.sourceTU_fn_byteswap8 (byteswap8_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred2.CryptoModesSiv128
