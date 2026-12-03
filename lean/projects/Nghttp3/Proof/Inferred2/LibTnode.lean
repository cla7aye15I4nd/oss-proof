import Nghttp3.Code.lib.«nghttp3_tnode.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/nghttp3_tnode.c`: bodies that call functions

`nghttp3_tnode_schedule`, `nghttp3_tnode_unschedule`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Nghttp3/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp3/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp3.Proof.Inferred2.LibTnode

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_tnode_schedule`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pq_get_first_cycle`, `nghttp3_pq_push`, `nghttp3_max_unsigned_long_int`, `nghttp3_pq_size`, `nghttp3_pq_remove`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_tnode_schedule_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) {G4 : Type} (P4 : G4 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Tnode.tnodeTU_fn_nghttp3_tnode_schedule.params.map (·.ty)
  retTy := Nghttp3.Lib.Tnode.tnodeTU_fn_nghttp3_tnode_schedule.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × BitVec 64 × BitVec 64 × BitVec 8 × G0 × G1 × G2 × G3 × G4
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 + 28 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 16) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 28) g.2.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.1 [ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    ((if IntKind.u64.signed = true then       (BitVec.ofInt IntKind.u64.bits (if IntKind.u64.signed = true then g.2.2.2.2.1.toInt else (↑g.2.2.2.2.1.toNat : Int))).toInt      else       (↑(BitVec.ofInt IntKind.u64.bits           (if IntKind.u64.signed = true then g.2.2.2.2.1.toInt else (↑g.2.2.2.2.1.toNat : Int))).toNat :        Int)).tdiv     (if IntKind.u64.signed = true then      (BitVec.ofInt IntKind.u64.bits        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 800).toInt        else (↑(BitVec.ofInt IntKind.i32.bits 800).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u64.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 800).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 800).toNat : Int))).toNat :       Int))))] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P4 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Tnode.tnodeTU_fn_nghttp3_tnode_schedule.retTy rv⌝

theorem nghttp3_tnode_schedule_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp} {G4 : Type} {P4 : G4 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_tnode_schedule" ++ prog.globalEnv).lookup "pq_get_first_cycle" = none)
    (hce0 : enumConst? prog.tags "pq_get_first_cycle" = none)
    (hcp0 : prog.fnProtos "pq_get_first_cycle" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pq_get_first_cycle" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))))] false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0))
    (hcl1 : (prog.fnStatics "nghttp3_tnode_schedule" ++ prog.globalEnv).lookup "nghttp3_pq_push" = none)
    (hce1 : enumConst? prog.tags "nghttp3_pq_push" = none)
    (hcp1 : prog.fnProtos "nghttp3_pq_push" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))), (.ptr (.typedef "nghttp3_pq_entry" (.structTy "nghttp3_pq_entry")))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))), (.ptr (.typedef "nghttp3_pq_entry" (.structTy "nghttp3_pq_entry")))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))), (.ptr (.typedef "nghttp3_pq_entry" (.structTy "nghttp3_pq_entry")))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_pq_push" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))), (.ptr (.typedef "nghttp3_pq_entry" (.structTy "nghttp3_pq_entry")))] false (.int .i32) P1))
    (hcl2 : (prog.fnStatics "nghttp3_tnode_schedule" ++ prog.globalEnv).lookup "nghttp3_max_unsigned_long_int" = none)
    (hce2 : enumConst? prog.tags "nghttp3_max_unsigned_long_int" = none)
    (hcp2 : prog.fnProtos "nghttp3_max_unsigned_long_int" = some ((PCMFnSpec.handed [(.int .u64), (.int .u64)] false (.int .u64) P2).retTy, (PCMFnSpec.handed [(.int .u64), (.int .u64)] false (.int .u64) P2).paramTys, (PCMFnSpec.handed [(.int .u64), (.int .u64)] false (.int .u64) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_max_unsigned_long_int" (PCMFnSpec.handed [(.int .u64), (.int .u64)] false (.int .u64) P2))
    (hcl3 : (prog.fnStatics "nghttp3_tnode_schedule" ++ prog.globalEnv).lookup "nghttp3_pq_size" = none)
    (hce3 : enumConst? prog.tags "nghttp3_pq_size" = none)
    (hcp3 : prog.fnProtos "nghttp3_pq_size" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))))] false (.typedef "size_t" (.int .u64)) P3).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))))] false (.typedef "size_t" (.int .u64)) P3).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))))] false (.typedef "size_t" (.int .u64)) P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_pq_size" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))))] false (.typedef "size_t" (.int .u64)) P3))
    (hcl4 : (prog.fnStatics "nghttp3_tnode_schedule" ++ prog.globalEnv).lookup "nghttp3_pq_remove" = none)
    (hce4 : enumConst? prog.tags "nghttp3_pq_remove" = none)
    (hcp4 : prog.fnProtos "nghttp3_pq_remove" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))), (.ptr (.typedef "nghttp3_pq_entry" (.structTy "nghttp3_pq_entry")))] false .void P4).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))), (.ptr (.typedef "nghttp3_pq_entry" (.structTy "nghttp3_pq_entry")))] false .void P4).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))), (.ptr (.typedef "nghttp3_pq_entry" (.structTy "nghttp3_pq_entry")))] false .void P4).variadic))
    (hcv4 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_pq_remove" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_pq" (.structTy "nghttp3_pq"))), (.ptr (.typedef "nghttp3_pq_entry" (.structTy "nghttp3_pq_entry")))] false .void P4))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_tnode") "pe" = some (0, (.typedef "nghttp3_pq_entry" (.structTy "nghttp3_pq_entry"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_pq_entry") "index" = some (0, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp3_tnode") "cycle" = some (16, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "nghttp3_tnode") "pri" = some (24, (.typedef "nghttp3_pri" (.structTy "nghttp3_pri"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "nghttp3_pri") "inc" = some (4, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) :
    PCMBodyValid prog cfg ext n "nghttp3_tnode_schedule" Nghttp3.Lib.Tnode.tnodeTU_fn_nghttp3_tnode_schedule (nghttp3_tnode_schedule_inferred_spec prog.tags P0 P1 P2 P3 P4) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  have _hcv4 := hcv4 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v0, v1, v2, gc0, gc1, gc2, gc3, gc4⟩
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_tnode_unschedule`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `tnode_unschedule`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_tnode_unschedule_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Tnode.tnodeTU_fn_nghttp3_tnode_unschedule.params.map (·.ty)
  retTy := Nghttp3.Lib.Tnode.tnodeTU_fn_nghttp3_tnode_unschedule.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Tnode.tnodeTU_fn_nghttp3_tnode_unschedule.retTy rv⌝

theorem nghttp3_tnode_unschedule_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_tnode_unschedule" ++ prog.globalEnv).lookup "tnode_unschedule" = none)
    (hce0 : enumConst? prog.tags "tnode_unschedule" = none)
    (hcp0 : prog.fnProtos "tnode_unschedule" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_tnode" (.structTy "nghttp3_tnode"))), (.ptr (.typedef "nghttp3_pq" (.structTy "nghttp3_pq")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_tnode" (.structTy "nghttp3_tnode"))), (.ptr (.typedef "nghttp3_pq" (.structTy "nghttp3_pq")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_tnode" (.structTy "nghttp3_tnode"))), (.ptr (.typedef "nghttp3_pq" (.structTy "nghttp3_pq")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "tnode_unschedule" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_tnode" (.structTy "nghttp3_tnode"))), (.ptr (.typedef "nghttp3_pq" (.structTy "nghttp3_pq")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_tnode") "pe" = some (0, (.typedef "nghttp3_pq_entry" (.structTy "nghttp3_pq_entry"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_pq_entry") "index" = some (0, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "nghttp3_tnode_unschedule" Nghttp3.Lib.Tnode.tnodeTU_fn_nghttp3_tnode_unschedule (nghttp3_tnode_unschedule_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Nghttp3.Proof.Inferred2.LibTnode
