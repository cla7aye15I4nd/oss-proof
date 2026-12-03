import Nghttp3.Code.lib.«nghttp3_ksl.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/nghttp3_ksl.c`: bodies that call functions

`ksl_blk_objalloc_del`, `nghttp3_ksl_clear`, `nghttp3_ksl_int64_greater_search`,
`nghttp3_ksl_range_exclusive_search`, `nghttp3_ksl_uint64_less_search`.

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

namespace Nghttp3.Proof.Inferred2.LibKsl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ksl_blk_objalloc_del`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_objalloc_ksl_blk_release`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ksl_blk_objalloc_del_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Ksl.kslTU_fn_ksl_blk_objalloc_del.params.map (·.ty)
  retTy := Nghttp3.Lib.Ksl.kslTU_fn_ksl_blk_objalloc_del.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Ksl.kslTU_fn_ksl_blk_objalloc_del.retTy rv⌝

theorem ksl_blk_objalloc_del_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ksl_blk_objalloc_del" ++ prog.globalEnv).lookup "nghttp3_objalloc_ksl_blk_release" = none)
    (hce0 : enumConst? prog.tags "nghttp3_objalloc_ksl_blk_release" = none)
    (hcp0 : prog.fnProtos "nghttp3_objalloc_ksl_blk_release" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_objalloc" (.structTy "nghttp3_objalloc"))), (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_objalloc" (.structTy "nghttp3_objalloc"))), (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_objalloc" (.structTy "nghttp3_objalloc"))), (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_objalloc_ksl_blk_release" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_objalloc" (.structTy "nghttp3_objalloc"))), (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_ksl") "blkalloc" = some (0, (.typedef "nghttp3_objalloc" (.structTy "nghttp3_objalloc")))) :
    PCMBodyValid prog cfg ext n "ksl_blk_objalloc_del" Nghttp3.Lib.Ksl.kslTU_fn_ksl_blk_objalloc_del (ksl_blk_objalloc_del_inferred_spec prog.tags P0) := by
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

/-- `nghttp3_ksl_clear`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_objalloc_clear`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_ksl_clear_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Ksl.kslTU_fn_nghttp3_ksl_clear.params.map (·.ty)
  retTy := Nghttp3.Lib.Ksl.kslTU_fn_nghttp3_ksl_clear.retTy
  ghost := BlockId × Nat × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 64) (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk"))) g.2.2.1 ∗
    PointsToAny tags g.1 (g.2.1 + 72) (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk"))) ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk"))) ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.typedef "size_t" (.int .u64)) ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Ksl.kslTU_fn_nghttp3_ksl_clear.retTy rv⌝

theorem nghttp3_ksl_clear_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_ksl_clear" ++ prog.globalEnv).lookup "nghttp3_objalloc_clear" = none)
    (hce0 : enumConst? prog.tags "nghttp3_objalloc_clear" = none)
    (hcp0 : prog.fnProtos "nghttp3_objalloc_clear" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_objalloc" (.structTy "nghttp3_objalloc")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_objalloc" (.structTy "nghttp3_objalloc")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_objalloc" (.structTy "nghttp3_objalloc")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_objalloc_clear" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_objalloc" (.structTy "nghttp3_objalloc")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp3_ksl") "root" = some (64, (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp3_ksl") "front" = some (72, (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp3_ksl") "back" = some (80, (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "nghttp3_ksl") "n" = some (104, (.typedef "size_t" (.int .u64))))
    (hfl4 : fieldLayout? prog.tags (.structTy "nghttp3_ksl") "blkalloc" = some (0, (.typedef "nghttp3_objalloc" (.structTy "nghttp3_objalloc")))) :
    PCMBodyValid prog cfg ext n "nghttp3_ksl_clear" Nghttp3.Lib.Ksl.kslTU_fn_nghttp3_ksl_clear (nghttp3_ksl_clear_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_ksl_int64_greater_search`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ksl_int64_greater_search`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_ksl_int64_greater_search_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Ksl.kslTU_fn_nghttp3_ksl_int64_greater_search.params.map (·.ty)
  retTy := Nghttp3.Lib.Ksl.kslTU_fn_nghttp3_ksl_int64_greater_search.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Ksl.kslTU_fn_nghttp3_ksl_int64_greater_search.retTy rv⌝

theorem nghttp3_ksl_int64_greater_search_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_ksl_int64_greater_search" ++ prog.globalEnv).lookup "ksl_int64_greater_search" = none)
    (hce0 : enumConst? prog.tags "ksl_int64_greater_search" = none)
    (hcp0 : prog.fnProtos "ksl_int64_greater_search" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_ksl" (.structTy "nghttp3_ksl")))), (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk"))), (.ptr (.const_ (.typedef "nghttp3_ksl_key" .void)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_ksl" (.structTy "nghttp3_ksl")))), (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk"))), (.ptr (.const_ (.typedef "nghttp3_ksl_key" .void)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_ksl" (.structTy "nghttp3_ksl")))), (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk"))), (.ptr (.const_ (.typedef "nghttp3_ksl_key" .void)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ksl_int64_greater_search" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_ksl" (.structTy "nghttp3_ksl")))), (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk"))), (.ptr (.const_ (.typedef "nghttp3_ksl_key" .void)))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "nghttp3_ksl_int64_greater_search" Nghttp3.Lib.Ksl.kslTU_fn_nghttp3_ksl_int64_greater_search (nghttp3_ksl_int64_greater_search_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_ksl_range_exclusive_search`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ksl_range_exclusive_search`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_ksl_range_exclusive_search_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Ksl.kslTU_fn_nghttp3_ksl_range_exclusive_search.params.map (·.ty)
  retTy := Nghttp3.Lib.Ksl.kslTU_fn_nghttp3_ksl_range_exclusive_search.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Ksl.kslTU_fn_nghttp3_ksl_range_exclusive_search.retTy rv⌝

theorem nghttp3_ksl_range_exclusive_search_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_ksl_range_exclusive_search" ++ prog.globalEnv).lookup "ksl_range_exclusive_search" = none)
    (hce0 : enumConst? prog.tags "ksl_range_exclusive_search" = none)
    (hcp0 : prog.fnProtos "ksl_range_exclusive_search" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_ksl" (.structTy "nghttp3_ksl")))), (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk"))), (.ptr (.const_ (.typedef "nghttp3_ksl_key" .void)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_ksl" (.structTy "nghttp3_ksl")))), (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk"))), (.ptr (.const_ (.typedef "nghttp3_ksl_key" .void)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_ksl" (.structTy "nghttp3_ksl")))), (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk"))), (.ptr (.const_ (.typedef "nghttp3_ksl_key" .void)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ksl_range_exclusive_search" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_ksl" (.structTy "nghttp3_ksl")))), (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk"))), (.ptr (.const_ (.typedef "nghttp3_ksl_key" .void)))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "nghttp3_ksl_range_exclusive_search" Nghttp3.Lib.Ksl.kslTU_fn_nghttp3_ksl_range_exclusive_search (nghttp3_ksl_range_exclusive_search_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_ksl_uint64_less_search`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ksl_uint64_less_search`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_ksl_uint64_less_search_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Ksl.kslTU_fn_nghttp3_ksl_uint64_less_search.params.map (·.ty)
  retTy := Nghttp3.Lib.Ksl.kslTU_fn_nghttp3_ksl_uint64_less_search.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Ksl.kslTU_fn_nghttp3_ksl_uint64_less_search.retTy rv⌝

theorem nghttp3_ksl_uint64_less_search_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_ksl_uint64_less_search" ++ prog.globalEnv).lookup "ksl_uint64_less_search" = none)
    (hce0 : enumConst? prog.tags "ksl_uint64_less_search" = none)
    (hcp0 : prog.fnProtos "ksl_uint64_less_search" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_ksl" (.structTy "nghttp3_ksl")))), (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk"))), (.ptr (.const_ (.typedef "nghttp3_ksl_key" .void)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_ksl" (.structTy "nghttp3_ksl")))), (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk"))), (.ptr (.const_ (.typedef "nghttp3_ksl_key" .void)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_ksl" (.structTy "nghttp3_ksl")))), (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk"))), (.ptr (.const_ (.typedef "nghttp3_ksl_key" .void)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ksl_uint64_less_search" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "nghttp3_ksl" (.structTy "nghttp3_ksl")))), (.ptr (.typedef "nghttp3_ksl_blk" (.structTy "nghttp3_ksl_blk"))), (.ptr (.const_ (.typedef "nghttp3_ksl_key" .void)))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "nghttp3_ksl_uint64_less_search" Nghttp3.Lib.Ksl.kslTU_fn_nghttp3_ksl_uint64_less_search (nghttp3_ksl_uint64_less_search_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

end Nghttp3.Proof.Inferred2.LibKsl
