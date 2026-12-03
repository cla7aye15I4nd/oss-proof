import Ngtcp2.Code.lib.«ngtcp2_rob.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/ngtcp2_rob.c`: bodies that call functions

`ngtcp2_rob_data_buffered`, `rob_data_del`, `rob_data_new`.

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

namespace Ngtcp2.Proof.Inferred2.Rob

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_rob_data_buffered`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_ksl_len`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ngtcp2_rob_data_buffered_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Rob.sourceTU_fn_ngtcp2_rob_data_buffered.params.map (·.ty)
  retTy := Ngtcp2.Rob.sourceTU_fn_ngtcp2_rob_data_buffered.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 128) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Rob.sourceTU_fn_ngtcp2_rob_data_buffered.retTy rv⌝

theorem ngtcp2_rob_data_buffered_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_rob_data_buffered" ++ prog.globalEnv).lookup "ngtcp2_ksl_len" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_ksl_len" = none)
    (hcp0 : prog.fnProtos "ngtcp2_ksl_len" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl"))))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl"))))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl"))))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_ksl_len" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl"))))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_rob") "dataksl" = some (128, (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl")))) :
    PCMBodyValid prog cfg ext n "ngtcp2_rob_data_buffered" Ngtcp2.Rob.sourceTU_fn_ngtcp2_rob_data_buffered (ngtcp2_rob_data_buffered_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `rob_data_del`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_mem_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def rob_data_del_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Rob.sourceTU_fn_rob_data_del.params.map (·.ty)
  retTy := Ngtcp2.Rob.sourceTU_fn_rob_data_del.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Rob.sourceTU_fn_rob_data_del.retTy rv⌝

theorem rob_data_del_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "rob_data_del" ++ prog.globalEnv).lookup "ngtcp2_mem_free" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_mem_free" = none)
    (hcp0 : prog.fnProtos "ngtcp2_mem_free" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem")))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem")))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem")))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_mem_free" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem")))), (.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "rob_data_del" Ngtcp2.Rob.sourceTU_fn_rob_data_del (rob_data_del_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `rob_data_new`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_mem_malloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def rob_data_new_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Rob.sourceTU_fn_rob_data_new.params.map (·.ty)
  retTy := Ngtcp2.Rob.sourceTU_fn_rob_data_new.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) ∗
    P0 g.2.2.2.2.2 [Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Rob.sourceTU_fn_rob_data_new.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))

theorem rob_data_new_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "rob_data_new" ++ prog.globalEnv).lookup "ngtcp2_mem_malloc" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_mem_malloc" = none)
    (hcp0 : prog.fnProtos "ngtcp2_mem_malloc" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem")))), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem")))), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem")))), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_mem_malloc" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem")))), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "rob_data_new" Ngtcp2.Rob.sourceTU_fn_rob_data_new (rob_data_new_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Ngtcp2.Proof.Inferred2.Rob
