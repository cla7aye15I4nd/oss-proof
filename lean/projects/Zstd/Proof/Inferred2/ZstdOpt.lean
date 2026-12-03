import Zstd.Code.lib.compress.«zstd_opt.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/compress/zstd_opt.c`: bodies that call functions

`ZSTD_bitWeight`, `ZSTD_btGetAllMatches_dictMatchState_3`,
`ZSTD_btGetAllMatches_dictMatchState_4`, `ZSTD_btGetAllMatches_dictMatchState_5`,
`ZSTD_btGetAllMatches_dictMatchState_6`, `ZSTD_btGetAllMatches_extDict_3`,
`ZSTD_btGetAllMatches_extDict_4`, `ZSTD_btGetAllMatches_extDict_5`,
`ZSTD_btGetAllMatches_extDict_6`, `ZSTD_btGetAllMatches_noDict_3`,
`ZSTD_btGetAllMatches_noDict_4`, `ZSTD_btGetAllMatches_noDict_5`,
`ZSTD_btGetAllMatches_noDict_6`, `ZSTD_compressBlock_btopt_dictMatchState`,
`ZSTD_compressBlock_btopt_extDict`, `ZSTD_compressBlock_btultra_dictMatchState`,
`ZSTD_compressBlock_btultra_extDict`, `ZSTD_compressBlock_opt0`, `ZSTD_compressBlock_opt2`,
`ZSTD_updateTree`.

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

namespace Zstd.Proof.Inferred2.ZstdOpt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_bitWeight`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_highbit32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_bitWeight_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_bitWeight.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_bitWeight.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32   (BitVec.ofInt IntKind.u32.bits    ((if IntKind.u32.signed = true then      (BitVec.ofInt IntKind.u32.bits        (if IntKind.u32.signed = true then BitVec.toInt g.1 else (↑(BitVec.toNat g.1) : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u32.bits          (if IntKind.u32.signed = true then BitVec.toInt g.1 else (↑(BitVec.toNat g.1) : Int))).toNat :       Int)) +     if IntKind.u32.signed = true then      (BitVec.ofInt IntKind.u32.bits        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt        else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u32.bits          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))).toNat :       Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_bitWeight.retTy rv⌝

theorem ZSTD_bitWeight_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_bitWeight" ++ prog.globalEnv).lookup "ZSTD_highbit32" = none)
    (hce0 : enumConst? prog.tags "ZSTD_highbit32" = none)
    (hcp0 : prog.fnProtos "ZSTD_highbit32" = some ((PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0).retTy, (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0).paramTys, (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_highbit32" (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_bitWeight" Zstd.ZstdOpt.sourceTU_fn_ZSTD_bitWeight (ZSTD_bitWeight_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_btGetAllMatches_dictMatchState_3`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_btGetAllMatches_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_btGetAllMatches_dictMatchState_3_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_dictMatchState_3.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_dictMatchState_3.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 3).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 3).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_dictMatchState_3.retTy rv⌝

theorem ZSTD_btGetAllMatches_dictMatchState_3_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_btGetAllMatches_dictMatchState_3" ++ prog.globalEnv).lookup "ZSTD_btGetAllMatches_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_btGetAllMatches_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_btGetAllMatches_internal" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_btGetAllMatches_internal" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_btGetAllMatches_dictMatchState_3" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_btGetAllMatches_dictMatchState_3" Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_dictMatchState_3 (ZSTD_btGetAllMatches_dictMatchState_3_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, _x6, _x7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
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

/-- `ZSTD_btGetAllMatches_dictMatchState_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_btGetAllMatches_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_btGetAllMatches_dictMatchState_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_dictMatchState_4.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_dictMatchState_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_dictMatchState_4.retTy rv⌝

theorem ZSTD_btGetAllMatches_dictMatchState_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_btGetAllMatches_dictMatchState_4" ++ prog.globalEnv).lookup "ZSTD_btGetAllMatches_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_btGetAllMatches_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_btGetAllMatches_internal" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_btGetAllMatches_internal" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_btGetAllMatches_dictMatchState_4" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_btGetAllMatches_dictMatchState_4" Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_dictMatchState_4 (ZSTD_btGetAllMatches_dictMatchState_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, _x6, _x7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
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

/-- `ZSTD_btGetAllMatches_dictMatchState_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_btGetAllMatches_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_btGetAllMatches_dictMatchState_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_dictMatchState_5.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_dictMatchState_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_dictMatchState_5.retTy rv⌝

theorem ZSTD_btGetAllMatches_dictMatchState_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_btGetAllMatches_dictMatchState_5" ++ prog.globalEnv).lookup "ZSTD_btGetAllMatches_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_btGetAllMatches_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_btGetAllMatches_internal" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_btGetAllMatches_internal" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_btGetAllMatches_dictMatchState_5" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_btGetAllMatches_dictMatchState_5" Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_dictMatchState_5 (ZSTD_btGetAllMatches_dictMatchState_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, _x6, _x7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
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

/-- `ZSTD_btGetAllMatches_dictMatchState_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_btGetAllMatches_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_btGetAllMatches_dictMatchState_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_dictMatchState_6.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_dictMatchState_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_dictMatchState_6.retTy rv⌝

theorem ZSTD_btGetAllMatches_dictMatchState_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_btGetAllMatches_dictMatchState_6" ++ prog.globalEnv).lookup "ZSTD_btGetAllMatches_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_btGetAllMatches_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_btGetAllMatches_internal" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_btGetAllMatches_internal" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_btGetAllMatches_dictMatchState_6" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_btGetAllMatches_dictMatchState_6" Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_dictMatchState_6 (ZSTD_btGetAllMatches_dictMatchState_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, _x6, _x7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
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

/-- `ZSTD_btGetAllMatches_extDict_3`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_btGetAllMatches_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_btGetAllMatches_extDict_3_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_extDict_3.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_extDict_3.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 3).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 3).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_extDict_3.retTy rv⌝

theorem ZSTD_btGetAllMatches_extDict_3_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_btGetAllMatches_extDict_3" ++ prog.globalEnv).lookup "ZSTD_btGetAllMatches_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_btGetAllMatches_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_btGetAllMatches_internal" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_btGetAllMatches_internal" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_btGetAllMatches_extDict_3" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_btGetAllMatches_extDict_3" Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_extDict_3 (ZSTD_btGetAllMatches_extDict_3_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, _x6, _x7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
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

/-- `ZSTD_btGetAllMatches_extDict_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_btGetAllMatches_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_btGetAllMatches_extDict_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_extDict_4.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_extDict_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_extDict_4.retTy rv⌝

theorem ZSTD_btGetAllMatches_extDict_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_btGetAllMatches_extDict_4" ++ prog.globalEnv).lookup "ZSTD_btGetAllMatches_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_btGetAllMatches_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_btGetAllMatches_internal" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_btGetAllMatches_internal" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_btGetAllMatches_extDict_4" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_btGetAllMatches_extDict_4" Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_extDict_4 (ZSTD_btGetAllMatches_extDict_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, _x6, _x7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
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

/-- `ZSTD_btGetAllMatches_extDict_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_btGetAllMatches_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_btGetAllMatches_extDict_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_extDict_5.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_extDict_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_extDict_5.retTy rv⌝

theorem ZSTD_btGetAllMatches_extDict_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_btGetAllMatches_extDict_5" ++ prog.globalEnv).lookup "ZSTD_btGetAllMatches_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_btGetAllMatches_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_btGetAllMatches_internal" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_btGetAllMatches_internal" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_btGetAllMatches_extDict_5" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_btGetAllMatches_extDict_5" Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_extDict_5 (ZSTD_btGetAllMatches_extDict_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, _x6, _x7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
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

/-- `ZSTD_btGetAllMatches_extDict_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_btGetAllMatches_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_btGetAllMatches_extDict_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_extDict_6.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_extDict_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_extDict_6.retTy rv⌝

theorem ZSTD_btGetAllMatches_extDict_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_btGetAllMatches_extDict_6" ++ prog.globalEnv).lookup "ZSTD_btGetAllMatches_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_btGetAllMatches_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_btGetAllMatches_internal" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_btGetAllMatches_internal" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_btGetAllMatches_extDict_6" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_btGetAllMatches_extDict_6" Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_extDict_6 (ZSTD_btGetAllMatches_extDict_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, _x6, _x7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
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

/-- `ZSTD_btGetAllMatches_noDict_3`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_btGetAllMatches_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_btGetAllMatches_noDict_3_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_noDict_3.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_noDict_3.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 3).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 3).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_noDict_3.retTy rv⌝

theorem ZSTD_btGetAllMatches_noDict_3_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_btGetAllMatches_noDict_3" ++ prog.globalEnv).lookup "ZSTD_btGetAllMatches_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_btGetAllMatches_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_btGetAllMatches_internal" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_btGetAllMatches_internal" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_btGetAllMatches_noDict_3" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_btGetAllMatches_noDict_3" Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_noDict_3 (ZSTD_btGetAllMatches_noDict_3_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, _x6, _x7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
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

/-- `ZSTD_btGetAllMatches_noDict_4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_btGetAllMatches_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_btGetAllMatches_noDict_4_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_noDict_4.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_noDict_4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_noDict_4.retTy rv⌝

theorem ZSTD_btGetAllMatches_noDict_4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_btGetAllMatches_noDict_4" ++ prog.globalEnv).lookup "ZSTD_btGetAllMatches_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_btGetAllMatches_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_btGetAllMatches_internal" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_btGetAllMatches_internal" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_btGetAllMatches_noDict_4" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_btGetAllMatches_noDict_4" Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_noDict_4 (ZSTD_btGetAllMatches_noDict_4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, _x6, _x7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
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

/-- `ZSTD_btGetAllMatches_noDict_5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_btGetAllMatches_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_btGetAllMatches_noDict_5_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_noDict_5.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_noDict_5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 5).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 5).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_noDict_5.retTy rv⌝

theorem ZSTD_btGetAllMatches_noDict_5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_btGetAllMatches_noDict_5" ++ prog.globalEnv).lookup "ZSTD_btGetAllMatches_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_btGetAllMatches_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_btGetAllMatches_internal" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_btGetAllMatches_internal" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_btGetAllMatches_noDict_5" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_btGetAllMatches_noDict_5" Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_noDict_5 (ZSTD_btGetAllMatches_noDict_5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, _x6, _x7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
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

/-- `ZSTD_btGetAllMatches_noDict_6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_btGetAllMatches_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_btGetAllMatches_noDict_6_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_noDict_6.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_noDict_6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_noDict_6.retTy rv⌝

theorem ZSTD_btGetAllMatches_noDict_6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_btGetAllMatches_noDict_6" ++ prog.globalEnv).lookup "ZSTD_btGetAllMatches_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_btGetAllMatches_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_btGetAllMatches_internal" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_btGetAllMatches_internal" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_match_t" (.anonStruct [("off", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), ("len", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) P0))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_btGetAllMatches_noDict_6" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_btGetAllMatches_noDict_6" Zstd.ZstdOpt.sourceTU_fn_ZSTD_btGetAllMatches_noDict_6 (ZSTD_btGetAllMatches_noDict_6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, _x6, _x7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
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

/-- `ZSTD_compressBlock_btopt_dictMatchState`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_opt0`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_btopt_dictMatchState_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_btopt_dictMatchState.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_btopt_dictMatchState.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_btopt_dictMatchState.retTy rv⌝

theorem ZSTD_compressBlock_btopt_dictMatchState_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_btopt_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_compressBlock_opt0" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_opt0" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_opt0" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_opt0" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_btopt_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_btopt_dictMatchState" Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_btopt_dictMatchState (ZSTD_compressBlock_btopt_dictMatchState_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_btopt_extDict`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_opt0`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_btopt_extDict_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_btopt_extDict.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_btopt_extDict.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_btopt_extDict.retTy rv⌝

theorem ZSTD_compressBlock_btopt_extDict_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_btopt_extDict" ++ prog.globalEnv).lookup "ZSTD_compressBlock_opt0" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_opt0" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_opt0" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_opt0" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_btopt_extDict" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_btopt_extDict" Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_btopt_extDict (ZSTD_compressBlock_btopt_extDict_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_btultra_dictMatchState`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_opt2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_btultra_dictMatchState_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_btultra_dictMatchState.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_btultra_dictMatchState.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_btultra_dictMatchState.retTy rv⌝

theorem ZSTD_compressBlock_btultra_dictMatchState_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_btultra_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_compressBlock_opt2" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_opt2" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_opt2" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_opt2" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_dictMatchState" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_btultra_dictMatchState" ++ prog.globalEnv).lookup "ZSTD_dictMatchState" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_btultra_dictMatchState" Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_btultra_dictMatchState (ZSTD_compressBlock_btultra_dictMatchState_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_btultra_extDict`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_opt2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_btultra_extDict_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_btultra_extDict.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_btultra_extDict.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_btultra_extDict.retTy rv⌝

theorem ZSTD_compressBlock_btultra_extDict_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_btultra_extDict" ++ prog.globalEnv).lookup "ZSTD_compressBlock_opt2" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_opt2" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_opt2" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_opt2" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0))
    (hen0 : enumConst? prog.tags "ZSTD_extDict" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_compressBlock_btultra_extDict" ++ prog.globalEnv).lookup "ZSTD_extDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_btultra_extDict" Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_btultra_extDict (ZSTD_compressBlock_btultra_extDict_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_compressBlock_opt0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_opt_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_opt0_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_opt0.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_opt0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_opt0.retTy rv⌝

theorem ZSTD_compressBlock_opt0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_opt0" ++ prog.globalEnv).lookup "ZSTD_compressBlock_opt_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_opt_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_opt_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.int .i32)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.int .i32)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.int .i32)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_opt_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.int .i32)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_opt0" Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_opt0 (ZSTD_compressBlock_opt0_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, _x5, gc0⟩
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
  subst _ha3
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

/-- `ZSTD_compressBlock_opt2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_compressBlock_opt_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_compressBlock_opt2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_opt2.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_opt2.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 2),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_opt2.retTy rv⌝

theorem ZSTD_compressBlock_opt2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_compressBlock_opt2" ++ prog.globalEnv).lookup "ZSTD_compressBlock_opt_generic" = none)
    (hce0 : enumConst? prog.tags "ZSTD_compressBlock_opt_generic" = none)
    (hcp0 : prog.fnProtos "ZSTD_compressBlock_opt_generic" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.int .i32)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.int .i32)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.int .i32)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_compressBlock_opt_generic" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.ptr (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.const_ (.int .i32)), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_compressBlock_opt2" Zstd.ZstdOpt.sourceTU_fn_ZSTD_compressBlock_opt2 (ZSTD_compressBlock_opt2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, _x5, gc0⟩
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
  subst _ha3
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

/-- `ZSTD_updateTree`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_updateTree_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_updateTree_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdOpt.sourceTU_fn_ZSTD_updateTree.params.map (·.ty)
  retTy := Zstd.ZstdOpt.sourceTU_fn_ZSTD_updateTree.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 272 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 272) g.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdOpt.sourceTU_fn_ZSTD_updateTree.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 272) g.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.1)

theorem ZSTD_updateTree_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_updateTree" ++ prog.globalEnv).lookup "ZSTD_updateTree_internal" = none)
    (hce0 : enumConst? prog.tags "ZSTD_updateTree_internal" = none)
    (hcp0 : prog.fnProtos "ZSTD_updateTree_internal" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_updateTree_internal" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.ptr (.const_ (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))), (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "ZSTD_dictMode_e" (.int .u32)))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_MatchState_t") "cParams" = some (256, (.typedef "ZSTD_compressionParameters" (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "minMatch" = some (16, (.int .u32)))
    (hen0 : enumConst? prog.tags "ZSTD_noDict" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_updateTree" ++ prog.globalEnv).lookup "ZSTD_noDict" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_updateTree" Zstd.ZstdOpt.sourceTU_fn_ZSTD_updateTree (ZSTD_updateTree_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, gc0⟩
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

end Zstd.Proof.Inferred2.ZstdOpt
