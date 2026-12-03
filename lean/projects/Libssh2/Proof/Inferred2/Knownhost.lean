import Libssh2.Code.src.«knownhost.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/knownhost.c`: bodies that call functions

`libssh2_knownhost_add`, `libssh2_knownhost_addc`, `libssh2_knownhost_check`,
`libssh2_knownhost_checkp`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Libssh2/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libssh2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libssh2.Proof.Inferred2.Knownhost

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libssh2_knownhost_add`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `knownhost_add`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libssh2_knownhost_add_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Knownhost.sourceTU_fn_libssh2_knownhost_add.params.map (·.ty)
  retTy := Libssh2.Knownhost.sourceTU_fn_libssh2_knownhost_add.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.null,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1, Val.null,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Knownhost.sourceTU_fn_libssh2_knownhost_add.retTy rv⌝

theorem libssh2_knownhost_add_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libssh2_knownhost_add" ++ prog.globalEnv).lookup "knownhost_add" = none)
    (hce0 : enumConst? prog.tags "knownhost_add" = none)
    (hcp0 : prog.fnProtos "knownhost_add" = some ((PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_KNOWNHOSTS" (.structTy "_LIBSSH2_KNOWNHOSTS"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.ptr (.structTy "libssh2_knownhost")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_KNOWNHOSTS" (.structTy "_LIBSSH2_KNOWNHOSTS"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.ptr (.structTy "libssh2_knownhost")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_KNOWNHOSTS" (.structTy "_LIBSSH2_KNOWNHOSTS"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.ptr (.structTy "libssh2_knownhost")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "knownhost_add" (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_KNOWNHOSTS" (.structTy "_LIBSSH2_KNOWNHOSTS"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.ptr (.structTy "libssh2_knownhost")))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libssh2_knownhost_add" Libssh2.Knownhost.sourceTU_fn_libssh2_knownhost_add (libssh2_knownhost_add_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, _x5, b6, o6, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha6
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libssh2_knownhost_addc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `knownhost_add`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libssh2_knownhost_addc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Knownhost.sourceTU_fn_libssh2_knownhost_addc.params.map (·.ty)
  retTy := Libssh2.Knownhost.sourceTU_fn_libssh2_knownhost_addc.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.null,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Knownhost.sourceTU_fn_libssh2_knownhost_addc.retTy rv⌝

theorem libssh2_knownhost_addc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libssh2_knownhost_addc" ++ prog.globalEnv).lookup "knownhost_add" = none)
    (hce0 : enumConst? prog.tags "knownhost_add" = none)
    (hcp0 : prog.fnProtos "knownhost_add" = some ((PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_KNOWNHOSTS" (.structTy "_LIBSSH2_KNOWNHOSTS"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.ptr (.structTy "libssh2_knownhost")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_KNOWNHOSTS" (.structTy "_LIBSSH2_KNOWNHOSTS"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.ptr (.structTy "libssh2_knownhost")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_KNOWNHOSTS" (.structTy "_LIBSSH2_KNOWNHOSTS"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.ptr (.structTy "libssh2_knownhost")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "knownhost_add" (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_KNOWNHOSTS" (.structTy "_LIBSSH2_KNOWNHOSTS"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.ptr (.structTy "libssh2_knownhost")))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libssh2_knownhost_addc" Libssh2.Knownhost.sourceTU_fn_libssh2_knownhost_addc (libssh2_knownhost_addc_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, b5, o5, _x6, _x7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha5
  subst _ha8
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  injection _ha7 with _ _hb7
  replace _hb7 := _hb7.symm
  subst _hb7
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libssh2_knownhost_check`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `knownhost_check`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libssh2_knownhost_check_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Knownhost.sourceTU_fn_libssh2_knownhost_check.params.map (·.ty)
  retTy := Libssh2.Knownhost.sourceTU_fn_libssh2_knownhost_check.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32)   (BitVec.ofInt (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).bits    (-if true = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))),  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Knownhost.sourceTU_fn_libssh2_knownhost_check.retTy rv⌝

theorem libssh2_knownhost_check_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libssh2_knownhost_check" ++ prog.globalEnv).lookup "knownhost_check" = none)
    (hce0 : enumConst? prog.tags "knownhost_check" = none)
    (hcp0 : prog.fnProtos "knownhost_check" = some ((PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_KNOWNHOSTS" (.structTy "_LIBSSH2_KNOWNHOSTS"))), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.ptr (.structTy "libssh2_knownhost")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_KNOWNHOSTS" (.structTy "_LIBSSH2_KNOWNHOSTS"))), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.ptr (.structTy "libssh2_knownhost")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_KNOWNHOSTS" (.structTy "_LIBSSH2_KNOWNHOSTS"))), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.ptr (.structTy "libssh2_knownhost")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "knownhost_check" (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_KNOWNHOSTS" (.structTy "_LIBSSH2_KNOWNHOSTS"))), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.ptr (.structTy "libssh2_knownhost")))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libssh2_knownhost_check" Libssh2.Knownhost.sourceTU_fn_libssh2_knownhost_check (libssh2_knownhost_check_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, _x4, b5, o5, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha5
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libssh2_knownhost_checkp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `knownhost_check`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libssh2_knownhost_checkp_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libssh2.Knownhost.sourceTU_fn_libssh2_knownhost_checkp.params.map (·.ty)
  retTy := Libssh2.Knownhost.sourceTU_fn_libssh2_knownhost_checkp.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Libssh2.Knownhost.sourceTU_fn_libssh2_knownhost_checkp.retTy rv⌝

theorem libssh2_knownhost_checkp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libssh2_knownhost_checkp" ++ prog.globalEnv).lookup "knownhost_check" = none)
    (hce0 : enumConst? prog.tags "knownhost_check" = none)
    (hcp0 : prog.fnProtos "knownhost_check" = some ((PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_KNOWNHOSTS" (.structTy "_LIBSSH2_KNOWNHOSTS"))), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.ptr (.structTy "libssh2_knownhost")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_KNOWNHOSTS" (.structTy "_LIBSSH2_KNOWNHOSTS"))), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.ptr (.structTy "libssh2_knownhost")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_KNOWNHOSTS" (.structTy "_LIBSSH2_KNOWNHOSTS"))), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.ptr (.structTy "libssh2_knownhost")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "knownhost_check" (PCMFnSpec.handed [(.ptr (.typedef "LIBSSH2_KNOWNHOSTS" (.structTy "_LIBSSH2_KNOWNHOSTS"))), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.ptr (.structTy "libssh2_knownhost")))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libssh2_knownhost_checkp" Libssh2.Knownhost.sourceTU_fn_libssh2_knownhost_checkp (libssh2_knownhost_checkp_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, _x5, b6, o6, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  subst _ha3
  subst _ha6
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

end Libssh2.Proof.Inferred2.Knownhost
