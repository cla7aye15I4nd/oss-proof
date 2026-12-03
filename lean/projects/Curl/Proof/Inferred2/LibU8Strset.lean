import Curl.Code.lib.«u8_strset.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/u8_strset.c`: bodies that call functions

`Curl_u8_strset_init`, `Curl_u8_strset_unset`, `Curl_u8_strset_unset0`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Curl/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred2.LibU8Strset

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_u8_strset_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_u8_strset_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.U8Strset.sourceTU_fn_Curl_u8_strset_init.params.map (·.ty)
  retTy := Curl.Lib.U8Strset.sourceTU_fn_Curl_u8_strset_init.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 107 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.ptr (.int .i8))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) ∗
    PointsToAny tags g.1 (g.2.1 + 106) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    PointsToAny tags g.1 (g.2.1 + 107) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  Val.int IntKind.u64 (BitVec.ofNat 64 (sizeofTy tags (CTy.structTy "u8_strset")))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.U8Strset.sourceTU_fn_Curl_u8_strset_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.ptr (.int .i8))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) ∗
    PointsToAny tags g.1 (g.2.1 + 106) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    PointsToAny tags g.1 (g.2.1 + 107) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))

theorem Curl_u8_strset_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_u8_strset_init" ++ prog.globalEnv).lookup "memset" = none)
    (hce0 : enumConst? prog.tags "memset" = none)
    (hcp0 : prog.fnProtos "memset" = some ((PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memset" (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "u8_strset") "data" = some (0, (.ptr (.ptr (.int .i8)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "u8_strset") "sdata" = some (24, (.array (.ptr (.int .i8)) (some 8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "u8_strset") "ids" = some (8, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "u8_strset") "sids" = some (88, (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 8))))
    (hfl4 : fieldLayout? prog.tags (.structTy "u8_strset") "psl" = some (16, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl5 : fieldLayout? prog.tags (.structTy "u8_strset") "spsl" = some (96, (.array (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (some 8))))
    (hfl6 : fieldLayout? prog.tags (.structTy "u8_strset") "slotbits" = some (106, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl7 : fieldLayout? prog.tags (.structTy "u8_strset") "slotmask" = some (107, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl8 : fieldLayout? prog.tags (.structTy "u8_strset") "count" = some (104, (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))) :
    PCMBodyValid prog cfg ext n "Curl_u8_strset_init" Curl.Lib.U8Strset.sourceTU_fn_Curl_u8_strset_init (Curl_u8_strset_init_inferred_spec prog.tags P0) := by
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

/-- `Curl_u8_strset_unset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `u8_strset_unset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_u8_strset_unset_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.U8Strset.sourceTU_fn_Curl_u8_strset_unset.params.map (·.ty)
  retTy := Curl.Lib.U8Strset.sourceTU_fn_Curl_u8_strset_unset.retTy
  ghost := BlockId × Nat × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u8 g.2.2.1,  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.U8Strset.sourceTU_fn_Curl_u8_strset_unset.retTy rv⌝

theorem Curl_u8_strset_unset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_u8_strset_unset" ++ prog.globalEnv).lookup "u8_strset_unset" = none)
    (hce0 : enumConst? prog.tags "u8_strset_unset" = none)
    (hcp0 : prog.fnProtos "u8_strset_unset" = some ((PCMFnSpec.handed [(.ptr (.structTy "u8_strset")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), .bool] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "u8_strset")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), .bool] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "u8_strset")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), .bool] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "u8_strset_unset" (PCMFnSpec.handed [(.ptr (.structTy "u8_strset")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), .bool] false .void P0)) :
    PCMBodyValid prog cfg ext n "Curl_u8_strset_unset" Curl.Lib.U8Strset.sourceTU_fn_Curl_u8_strset_unset (Curl_u8_strset_unset_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_u8_strset_unset0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `u8_strset_unset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_u8_strset_unset0_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.U8Strset.sourceTU_fn_Curl_u8_strset_unset0.params.map (·.ty)
  retTy := Curl.Lib.U8Strset.sourceTU_fn_Curl_u8_strset_unset0.retTy
  ghost := BlockId × Nat × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u8 g.2.2.1,  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 1).toNat == 0) = true then 0 else 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.U8Strset.sourceTU_fn_Curl_u8_strset_unset0.retTy rv⌝

theorem Curl_u8_strset_unset0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_u8_strset_unset0" ++ prog.globalEnv).lookup "u8_strset_unset" = none)
    (hce0 : enumConst? prog.tags "u8_strset_unset" = none)
    (hcp0 : prog.fnProtos "u8_strset_unset" = some ((PCMFnSpec.handed [(.ptr (.structTy "u8_strset")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), .bool] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "u8_strset")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), .bool] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "u8_strset")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), .bool] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "u8_strset_unset" (PCMFnSpec.handed [(.ptr (.structTy "u8_strset")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), .bool] false .void P0)) :
    PCMBodyValid prog cfg ext n "Curl_u8_strset_unset0" Curl.Lib.U8Strset.sourceTU_fn_Curl_u8_strset_unset0 (Curl_u8_strset_unset0_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Curl.Proof.Inferred2.LibU8Strset
