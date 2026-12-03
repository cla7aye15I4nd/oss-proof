import Ngtcp2.Code.lib.«ngtcp2_fmt.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/ngtcp2_fmt.c`: bodies that call functions

`fill_zero`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Ngtcp2/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Ngtcp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof.Inferred2.Fmt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `fill_zero`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_setmem`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def fill_zero_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Fmt.sourceTU_fn_fill_zero.params.map (·.ty)
  retTy := Ngtcp2.Fmt.sourceTU_fn_fill_zero.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u8   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 48).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 48).toNat : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    ((if IntKind.u64.signed = true then      (BitVec.ofInt IntKind.u64.bits (if IntKind.u64.signed = true then g.2.2.2.1.toInt else (↑g.2.2.2.1.toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u64.bits          (if IntKind.u64.signed = true then g.2.2.2.1.toInt else (↑g.2.2.2.1.toNat : Int))).toNat :       Int)) -     if IntKind.u64.signed = true then      (BitVec.ofInt IntKind.u64.bits (if IntKind.u64.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u64.bits          (if IntKind.u64.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int))).toNat :       Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Fmt.sourceTU_fn_fill_zero.retTy rv⌝

theorem fill_zero_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "fill_zero" ++ prog.globalEnv).lookup "ngtcp2_setmem" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_setmem" = none)
    (hcp0 : prog.fnProtos "ngtcp2_setmem" = some ((PCMFnSpec.handed [(.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "size_t" (.int .u64))] false (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "size_t" (.int .u64))] false (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "size_t" (.int .u64))] false (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_setmem" (PCMFnSpec.handed [(.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "size_t" (.int .u64))] false (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) P0)) :
    PCMBodyValid prog cfg ext n "fill_zero" Ngtcp2.Fmt.sourceTU_fn_fill_zero (fill_zero_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

end Ngtcp2.Proof.Inferred2.Fmt
