import Libunistring.Code.lib.unilbrk.«u32-possible-linebreaks.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/unilbrk/u32-possible-linebreaks.c`: bodies that call functions

`u32_possible_linebreaks`, `u32_possible_linebreaks_v2`.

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

namespace Libunistring.Proof.Inferred2.LibUnilbrkU32PossibleLinebreaks

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `u32_possible_linebreaks`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `libunistring_u32_possible_linebreaks_loop`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def u32_possible_linebreaks_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.LibUnilbrk.U32PossibleLinebreaks.sourceTU_fn_u32_possible_linebreaks.params.map (·.ty)
  retTy := Libunistring.LibUnilbrk.U32PossibleLinebreaks.sourceTU_fn_u32_possible_linebreaks.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32)   (BitVec.ofInt (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).bits    (-if true = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))),  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.LibUnilbrk.U32PossibleLinebreaks.sourceTU_fn_u32_possible_linebreaks.retTy rv⌝

theorem u32_possible_linebreaks_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "u32_possible_linebreaks" ++ prog.globalEnv).lookup "libunistring_u32_possible_linebreaks_loop" = none)
    (hce0 : enumConst? prog.tags "libunistring_u32_possible_linebreaks_loop" = none)
    (hcp0 : prog.fnProtos "libunistring_u32_possible_linebreaks_loop" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.int .i8))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.int .i8))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.int .i8))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "libunistring_u32_possible_linebreaks_loop" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.int .i8))] false .void P0)) :
    PCMBodyValid prog cfg ext n "u32_possible_linebreaks" Libunistring.LibUnilbrk.U32PossibleLinebreaks.sourceTU_fn_u32_possible_linebreaks (u32_possible_linebreaks_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha2
  subst _ha3
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `u32_possible_linebreaks_v2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `libunistring_u32_possible_linebreaks_loop`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def u32_possible_linebreaks_v2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.LibUnilbrk.U32PossibleLinebreaks.sourceTU_fn_u32_possible_linebreaks_v2.params.map (·.ty)
  retTy := Libunistring.LibUnilbrk.U32PossibleLinebreaks.sourceTU_fn_u32_possible_linebreaks_v2.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.i32 (BitVec.ofInt 32 44), Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.LibUnilbrk.U32PossibleLinebreaks.sourceTU_fn_u32_possible_linebreaks_v2.retTy rv⌝

theorem u32_possible_linebreaks_v2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "u32_possible_linebreaks_v2" ++ prog.globalEnv).lookup "libunistring_u32_possible_linebreaks_loop" = none)
    (hce0 : enumConst? prog.tags "libunistring_u32_possible_linebreaks_loop" = none)
    (hcp0 : prog.fnProtos "libunistring_u32_possible_linebreaks_loop" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.int .i8))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.int .i8))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.int .i8))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "libunistring_u32_possible_linebreaks_loop" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.int .i8))] false .void P0))
    (hen0 : enumConst? prog.tags "LBP_CR" = some 44)
    (hgl0 : (prog.fnStatics "u32_possible_linebreaks_v2" ++ prog.globalEnv).lookup "LBP_CR" = none) :
    PCMBodyValid prog cfg ext n "u32_possible_linebreaks_v2" Libunistring.LibUnilbrk.U32PossibleLinebreaks.sourceTU_fn_u32_possible_linebreaks_v2 (u32_possible_linebreaks_v2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha2
  subst _ha3
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Libunistring.Proof.Inferred2.LibUnilbrkU32PossibleLinebreaks
