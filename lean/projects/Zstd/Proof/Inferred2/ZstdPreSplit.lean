import Zstd.Code.lib.compress.«zstd_preSplit.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/compress/zstd_preSplit.c`: bodies that call functions

`ZSTD_recordFingerprint_1`, `ZSTD_recordFingerprint_11`, `ZSTD_recordFingerprint_43`,
`ZSTD_recordFingerprint_5`, `compareFingerprints`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Zstd/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred2.ZstdPreSplit

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_recordFingerprint_1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `recordFingerprint_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_recordFingerprint_1_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdPreSplit.sourceTU_fn_ZSTD_recordFingerprint_1.params.map (·.ty)
  retTy := Zstd.ZstdPreSplit.sourceTU_fn_ZSTD_recordFingerprint_1.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 10).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 10).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdPreSplit.sourceTU_fn_ZSTD_recordFingerprint_1.retTy rv⌝

theorem ZSTD_recordFingerprint_1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_recordFingerprint_1" ++ prog.globalEnv).lookup "recordFingerprint_generic" = none)
    (hce0 : enumConst? prog.tags "recordFingerprint_generic" = none)
    (hcp0 : prog.fnProtos "recordFingerprint_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .u32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .u32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .u32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "recordFingerprint_generic" (PCMFnSpec.handed [(.ptr (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .u32)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_recordFingerprint_1" Zstd.ZstdPreSplit.sourceTU_fn_ZSTD_recordFingerprint_1 (ZSTD_recordFingerprint_1_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_recordFingerprint_11`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `recordFingerprint_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_recordFingerprint_11_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdPreSplit.sourceTU_fn_ZSTD_recordFingerprint_11.params.map (·.ty)
  retTy := Zstd.ZstdPreSplit.sourceTU_fn_ZSTD_recordFingerprint_11.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 11).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 11).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 9).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 9).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdPreSplit.sourceTU_fn_ZSTD_recordFingerprint_11.retTy rv⌝

theorem ZSTD_recordFingerprint_11_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_recordFingerprint_11" ++ prog.globalEnv).lookup "recordFingerprint_generic" = none)
    (hce0 : enumConst? prog.tags "recordFingerprint_generic" = none)
    (hcp0 : prog.fnProtos "recordFingerprint_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .u32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .u32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .u32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "recordFingerprint_generic" (PCMFnSpec.handed [(.ptr (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .u32)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_recordFingerprint_11" Zstd.ZstdPreSplit.sourceTU_fn_ZSTD_recordFingerprint_11 (ZSTD_recordFingerprint_11_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_recordFingerprint_43`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `recordFingerprint_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_recordFingerprint_43_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdPreSplit.sourceTU_fn_ZSTD_recordFingerprint_43.params.map (·.ty)
  retTy := Zstd.ZstdPreSplit.sourceTU_fn_ZSTD_recordFingerprint_43.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 43).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 43).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 8).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdPreSplit.sourceTU_fn_ZSTD_recordFingerprint_43.retTy rv⌝

theorem ZSTD_recordFingerprint_43_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_recordFingerprint_43" ++ prog.globalEnv).lookup "recordFingerprint_generic" = none)
    (hce0 : enumConst? prog.tags "recordFingerprint_generic" = none)
    (hcp0 : prog.fnProtos "recordFingerprint_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .u32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .u32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .u32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "recordFingerprint_generic" (PCMFnSpec.handed [(.ptr (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .u32)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_recordFingerprint_43" Zstd.ZstdPreSplit.sourceTU_fn_ZSTD_recordFingerprint_43 (ZSTD_recordFingerprint_43_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_recordFingerprint_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `recordFingerprint_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_recordFingerprint_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdPreSplit.sourceTU_fn_ZSTD_recordFingerprint_5.params.map (·.ty)
  retTy := Zstd.ZstdPreSplit.sourceTU_fn_ZSTD_recordFingerprint_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 10).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 10).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdPreSplit.sourceTU_fn_ZSTD_recordFingerprint_5.retTy rv⌝

theorem ZSTD_recordFingerprint_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_recordFingerprint_5" ++ prog.globalEnv).lookup "recordFingerprint_generic" = none)
    (hce0 : enumConst? prog.tags "recordFingerprint_generic" = none)
    (hcp0 : prog.fnProtos "recordFingerprint_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .u32)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .u32)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .u32)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "recordFingerprint_generic" (PCMFnSpec.handed [(.ptr (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.int .u32)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_recordFingerprint_5" Zstd.ZstdPreSplit.sourceTU_fn_ZSTD_recordFingerprint_5 (ZSTD_recordFingerprint_5_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `compareFingerprints`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
No specification is known here for `fpDistance`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def compareFingerprints_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdPreSplit.sourceTU_fn_compareFingerprints.params.map (·.ty)
  retTy := Zstd.ZstdPreSplit.sourceTU_fn_compareFingerprints.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × Frac × BitVec 64 × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1, .int .u32 g.2.2.2.2.2.1] ∧ g.2.1 + 4096 < ptrDiffLimit ∧ g.2.2.2.1 + 4096 < ptrDiffLimit ∧ (-2147483648 ≤ 14 + g.2.2.2.2.1.toInt ∧ 14 + g.2.2.2.2.1.toInt ≤ 2147483647)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4096) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4096) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdPreSplit.sourceTU_fn_compareFingerprints.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4096) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4096) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.1)

theorem compareFingerprints_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "compareFingerprints" ++ prog.globalEnv).lookup "fpDistance" = none)
    (hce0 : enumConst? prog.tags "fpDistance" = none)
    (hcp0 : prog.fnProtos "fpDistance" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))])))), (.ptr (.const_ (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))])))), (.int .u32)] false (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))])))), (.ptr (.const_ (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))])))), (.int .u32)] false (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))])))), (.ptr (.const_ (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))])))), (.int .u32)] false (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "fpDistance" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))])))), (.ptr (.const_ (.typedef "Fingerprint" (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))])))), (.int .u32)] false (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("events", (.array (.int .u32) (some 1024))), ("nbEvents", (.typedef "size_t" (.int .u64)))]) "nbEvents" = some (4096, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "compareFingerprints" Zstd.ZstdPreSplit.sourceTU_fn_compareFingerprints (compareFingerprints_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, q, v0, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

end Zstd.Proof.Inferred2.ZstdPreSplit
