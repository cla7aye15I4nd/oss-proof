import Libunistring.Code.lib.unistr.«u32-move.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/unistr/u32-move.c`: bodies that call functions

`u32_move`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Libunistring/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libunistring/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libunistring.Proof.Inferred2.LibUnistrU32Move

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `u32_move`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memmove`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def u32_move_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.LibUnistr.U32Move.sourceTU_fn_u32_move.params.map (·.ty)
  retTy := Libunistring.LibUnistr.U32Move.sourceTU_fn_u32_move.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    ((if IntKind.u64.signed = true then      (BitVec.ofInt IntKind.u64.bits (if IntKind.u64.signed = true then g.2.2.2.2.1.toInt else (↑g.2.2.2.2.1.toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u64.bits          (if IntKind.u64.signed = true then g.2.2.2.2.1.toInt else (↑g.2.2.2.2.1.toNat : Int))).toNat :       Int)) *     if IntKind.u64.signed = true then      (BitVec.ofInt IntKind.u64.bits        (if IntKind.u64.signed = true then (BitVec.ofNat 64 (IntKind.u32.bits / 8)).toInt        else (↑(BitVec.ofNat 64 (IntKind.u32.bits / 8)).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u64.bits          (if IntKind.u64.signed = true then (BitVec.ofNat 64 (IntKind.u32.bits / 8)).toInt          else (↑(BitVec.ofNat 64 (IntKind.u32.bits / 8)).toNat : Int))).toNat :       Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.LibUnistr.U32Move.sourceTU_fn_u32_move.retTy rv⌝

theorem u32_move_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "u32_move" ++ prog.globalEnv).lookup "memmove" = none)
    (hce0 : enumConst? prog.tags "memmove" = none)
    (hcp0 : prog.fnProtos "memmove" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memmove" (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "u32_move" Libunistring.LibUnistr.U32Move.sourceTU_fn_u32_move (u32_move_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

end Libunistring.Proof.Inferred2.LibUnistrU32Move
