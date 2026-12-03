import Krb5.Code.src.lib.crypto.builtin.sha2.«sha256.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/crypto/builtin/sha2/sha256.c`: bodies that call functions

`swap_uint32_t`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Krb5/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred2.LibCryptoBuiltinSha2Sha256

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `swap_uint32_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `cshift`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def swap_uint32_t_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibCryptoBuiltinSha2.Sha256.sourceTU_fn_swap_uint32_t.params.map (·.ty)
  retTy := Krb5.LibCryptoBuiltinSha2.Sha256.sourceTU_fn_swap_uint32_t.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 16).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 16).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibCryptoBuiltinSha2.Sha256.sourceTU_fn_swap_uint32_t.retTy rv⌝

theorem swap_uint32_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "swap_uint32_t" ++ prog.globalEnv).lookup "cshift" = none)
    (hce0 : enumConst? prog.tags "cshift" = none)
    (hcp0 : prog.fnProtos "cshift" = some ((PCMFnSpec.handed [(.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.int .u32)] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).retTy, (PCMFnSpec.handed [(.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.int .u32)] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).paramTys, (PCMFnSpec.handed [(.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.int .u32)] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "cshift" (PCMFnSpec.handed [(.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.int .u32)] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0)) :
    PCMBodyValid prog cfg ext n "swap_uint32_t" Krb5.LibCryptoBuiltinSha2.Sha256.sourceTU_fn_swap_uint32_t (swap_uint32_t_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

end Krb5.Proof.Inferred2.LibCryptoBuiltinSha2Sha256
