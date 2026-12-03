import Ngtcp2.Code.lib.«ngtcp2_transport_params.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/ngtcp2_transport_params.c`: bodies that call functions

`cid_paramlen`, `ngtcp2_transport_params_convert_to_latest`, `ngtcp2_transport_params_copy_new`,
`ngtcp2_transport_params_del`, `zero_paramlen`.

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

namespace Ngtcp2.Proof.Inferred2.TransportParams

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cid_paramlen`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_put_uvarintlen`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cid_paramlen_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.TransportParams.sourceTU_fn_cid_paramlen.params.map (·.ty)
  retTy := Ngtcp2.TransportParams.sourceTU_fn_cid_paramlen.retTy
  ghost := BitVec 64 × BlockId × Nat × Frac × BitVec 64 × G0 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.1 (g.2.2.1 + 0) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.1 [Val.int IntKind.u64 g.1] ∗
    P0 g.2.2.2.2.2.2 [Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.TransportParams.sourceTU_fn_cid_paramlen.retTy rv⌝ ∗
    PointsTo tags g.2.1 (g.2.2.1 + 0) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1)

theorem cid_paramlen_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cid_paramlen" ++ prog.globalEnv).lookup "ngtcp2_put_uvarintlen" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_put_uvarintlen" = none)
    (hcp0 : prog.fnProtos "ngtcp2_put_uvarintlen" = some ((PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_put_uvarintlen" (PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cid") "datalen" = some (0, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "cid_paramlen" Ngtcp2.TransportParams.sourceTU_fn_cid_paramlen (cid_paramlen_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_transport_params_convert_to_latest`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_transport_params_default_versioned`, `transport_params_copy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ngtcp2_transport_params_convert_to_latest_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.TransportParams.sourceTU_fn_ngtcp2_transport_params_convert_to_latest.params.map (·.ty)
  retTy := Ngtcp2.TransportParams.sourceTU_fn_ngtcp2_transport_params_convert_to_latest.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.1 [Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.TransportParams.sourceTU_fn_ngtcp2_transport_params_convert_to_latest.retTy rv⌝

theorem ngtcp2_transport_params_convert_to_latest_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_transport_params_convert_to_latest" ++ prog.globalEnv).lookup "ngtcp2_transport_params_default_versioned" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_transport_params_default_versioned" = none)
    (hcp0 : prog.fnProtos "ngtcp2_transport_params_default_versioned" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params")))] false .void P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params")))] false .void P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_transport_params_default_versioned" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params")))] false .void P0))
    (hcl1 : (prog.fnStatics "ngtcp2_transport_params_convert_to_latest" ++ prog.globalEnv).lookup "transport_params_copy" = none)
    (hce1 : enumConst? prog.tags "transport_params_copy" = none)
    (hcp1 : prog.fnProtos "transport_params_copy" = some ((PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params"))), (.ptr (.const_ (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params")))), (.int .i32)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params"))), (.ptr (.const_ (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params")))), (.int .i32)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params"))), (.ptr (.const_ (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params")))), (.int .i32)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "transport_params_copy" (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params"))), (.ptr (.const_ (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params")))), (.int .i32)] false .void P1)) :
    PCMBodyValid prog cfg ext n "ngtcp2_transport_params_convert_to_latest" Ngtcp2.TransportParams.sourceTU_fn_ngtcp2_transport_params_convert_to_latest (ngtcp2_transport_params_convert_to_latest_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, gc0, gc1⟩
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_transport_params_copy_new`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `transport_params_copy_new`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ngtcp2_transport_params_copy_new_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.TransportParams.sourceTU_fn_ngtcp2_transport_params_copy_new.params.map (·.ty)
  retTy := Ngtcp2.TransportParams.sourceTU_fn_ngtcp2_transport_params_copy_new.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.TransportParams.sourceTU_fn_ngtcp2_transport_params_copy_new.retTy rv⌝

theorem ngtcp2_transport_params_copy_new_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_transport_params_copy_new" ++ prog.globalEnv).lookup "transport_params_copy_new" = none)
    (hce0 : enumConst? prog.tags "transport_params_copy_new" = none)
    (hcp0 : prog.fnProtos "transport_params_copy_new" = some ((PCMFnSpec.handed [(.ptr (.ptr (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params")))), (.ptr (.const_ (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params")))), (.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params")))), (.ptr (.const_ (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params")))), (.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params")))), (.ptr (.const_ (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params")))), (.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "transport_params_copy_new" (PCMFnSpec.handed [(.ptr (.ptr (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params")))), (.ptr (.const_ (.typedef "ngtcp2_transport_params" (.structTy "ngtcp2_transport_params")))), (.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem"))))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ngtcp2_transport_params_copy_new" Ngtcp2.TransportParams.sourceTU_fn_ngtcp2_transport_params_copy_new (ngtcp2_transport_params_copy_new_inferred_spec prog.tags P0) := by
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

/-- `ngtcp2_transport_params_del`: footprint inferred by `pcm_infer_fn`.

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
def ngtcp2_transport_params_del_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.TransportParams.sourceTU_fn_ngtcp2_transport_params_del.params.map (·.ty)
  retTy := Ngtcp2.TransportParams.sourceTU_fn_ngtcp2_transport_params_del.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.TransportParams.sourceTU_fn_ngtcp2_transport_params_del.retTy rv⌝

theorem ngtcp2_transport_params_del_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_transport_params_del" ++ prog.globalEnv).lookup "ngtcp2_mem_free" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_mem_free" = none)
    (hcp0 : prog.fnProtos "ngtcp2_mem_free" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem")))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem")))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem")))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_mem_free" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem")))), (.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ngtcp2_transport_params_del" Ngtcp2.TransportParams.sourceTU_fn_ngtcp2_transport_params_del (ngtcp2_transport_params_del_inferred_spec prog.tags P0) := by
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

/-- `zero_paramlen`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_put_uvarintlen`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def zero_paramlen_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.TransportParams.sourceTU_fn_zero_paramlen.params.map (·.ty)
  retTy := Ngtcp2.TransportParams.sourceTU_fn_zero_paramlen.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.TransportParams.sourceTU_fn_zero_paramlen.retTy rv⌝

theorem zero_paramlen_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "zero_paramlen" ++ prog.globalEnv).lookup "ngtcp2_put_uvarintlen" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_put_uvarintlen" = none)
    (hcp0 : prog.fnProtos "ngtcp2_put_uvarintlen" = some ((PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_put_uvarintlen" (PCMFnSpec.handed [(.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "zero_paramlen" Ngtcp2.TransportParams.sourceTU_fn_zero_paramlen (zero_paramlen_inferred_spec prog.tags P0) := by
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

end Ngtcp2.Proof.Inferred2.TransportParams
